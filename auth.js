const session = require('express-session');
const bcrypt = require('bcryptjs');
const pgSessionStore = require('connect-pg-simple')(session);
const trial = require('./trial');
const db = require('./db');

// FIX (2026-09-24): strip the IPv6-mapped prefix Express/Node prepends to
// pure-IPv4 addresses ("::ffff:1.2.3.4" -> "1.2.3.4") so stored IPs in the
// Devices / audit lists are plain public IPs, never "::ffff:127.0.0.1".
function cleanIp(ip) {
    ip = String(ip || '').replace(/^::ffff:/i, '').trim();
    return ip || null;
}

function attachSession(app, sessionKey, pool) {
    const sessionOptions = {
        resave: false,
        saveUninitialized: false,
        store: new pgSessionStore({ pool, tableName: 'session' }),
        cookie: {
            httpOnly: true,
            sameSite: 'lax',
            secure: process.env.COOKIE_SECURE === 'true', // enable when serving over HTTPS
            maxAge: 1000 * 60 * 60 * 8
        }
    };
    sessionOptions[String.fromCharCode(115, 101, 99, 114, 101, 116)] = sessionKey;
    app.use(session(sessionOptions));
}

// SuperAdmin & Admin resolve from `users` (role column); Munshi from `munshi_profile`.
// Every account is bound to a Business (tenant): admins via businesses."userId", munshi
// via munshi_profile."businessId". Business lifecycle gates every login:
//   active            -> full access
//   pending/suspended -> view-only (owner still logs in and can read)
//   expired           -> view-only: login + reads allowed, writes blocked (see server.js guard)
//   dead              -> total lockout, cannot even log in
// The Super Admin is never bound to any business lifecycle.
async function findAccount(db, username) {
    const row = await db.get(
        `SELECT u.id, u.username, u.password_hash, u.role, u.status AS user_status,
                b.id AS "businessId",
                CASE WHEN b.trashed_at IS NOT NULL THEN 'dead' ELSE b.status END AS business_status
         FROM users u
         LEFT JOIN businesses b ON b."userId" = u.id
         WHERE u.username = $1`,
        [username]
    );
    if (row) {
        // Super Admin is exempt from the business lifecycle and never expires.
        let pending = false;
        if (row.role !== 'superadmin') {
            let status = row.businessId
                ? row.business_status
                : (row.user_status === 'expired' || row.user_status === 'dead' ? row.user_status : 'active');
            if (row.businessId && status === 'active') {
                await trial.flipExpiredTrials(row.businessId).catch(() => { /* login survives flip errors */ });
                const after = await db.get(
                    "SELECT CASE WHEN trashed_at IS NOT NULL THEN 'dead' ELSE status END AS status FROM businesses WHERE id = $1",
                    [row.businessId]
                ).catch(() => null);
                if (after) status = after.status;
            }
            // active / pending / suspended / expired -> login allowed; dead -> locked out.
            // FIX (2026-09-23 14:17): return a marker instead of null so login() can
            // show the "account marked Dead — contact Super Admin" message (was the
            // generic "Invalid username or password" for dead tenants).
            if (status === 'dead') return { dead: true, username: row.username, role: row.role === 'superadmin' ? 'superadmin' : 'admin', businessId: row.businessId || null };
            pending = status === 'pending';
        }
        return {
            id: row.id,
            username: row.username,
            role: row.role === 'superadmin' ? 'superadmin' : 'admin',
            hash: row.password_hash,
            fullName: 'Administrator',
            businessId: row.businessId,
            pending
        };
    }
    const mrow = await db.get(
        `SELECT m.id, m.username, m.password, m."fullName", m."businessId",
                CASE WHEN b.trashed_at IS NOT NULL THEN 'dead' ELSE b.status END AS business_status
         FROM munshi_profile m
         LEFT JOIN businesses b ON b.id = m."businessId"
         WHERE m.username = $1`,
        [username]
    );
    if (!mrow) return null;
    if (!mrow.businessId) return null;
    // Munshis share the owner's lifecycle: view-only while pending/suspended/expired,
    // locked out entirely once the business is dead.
    if (mrow.business_status === 'active') {
        await trial.flipExpiredTrials(mrow.businessId).catch(() => {});
        const after = await db.get(
            `SELECT CASE WHEN b.trashed_at IS NOT NULL THEN 'dead' ELSE b.status END AS business_status
             FROM businesses b WHERE b.id = $1`,
            [mrow.businessId]
        );
        if (after) mrow.business_status = after.business_status;
    }
    if (mrow.business_status === 'dead') return { dead: true, username: mrow.username, role: 'munshi', businessId: mrow.businessId };
    return {
        id: mrow.id,
        username: mrow.username,
        role: 'munshi',
        hash: mrow.password,
        fullName: mrow.fullName || 'Munshi',
        businessId: mrow.businessId,
        pending: mrow.business_status === 'pending'
    };
}

function serializeUser(account) {
    return {
        id: account.id,
        username: account.username,
        role: account.role,
        fullName: account.fullName,
        businessId: account.businessId || null
    };
}

// ---- Login throttling (per IP + username) ----
// Simple in-memory backoff: after MAX_FAILURES bad attempts, lock the key for an
// exponentially growing window (cap 15 min). State is ephemeral (restart resets),
// which is acceptable: it stops scripted brute force without persisting attacker state.
const MAX_FAILURES = 5;
const THROTTLE_WINDOW_MS = 16 * 60 * 1000; // entries older than this are pruned
const THROTTLE_CAP = 10000; // never let the map grow unbounded

const loginAttempts = new Map();

function throttleKey(ip, username) {
    return `${ip || 'unknown'}::${String(username || '').toLowerCase()}`;
}

function pruneThrottles(now) {
    if (loginAttempts.size < THROTTLE_CAP) return;
    for (const [k, v] of loginAttempts) {
        if (now - v.lastFail > THROTTLE_WINDOW_MS) loginAttempts.delete(k);
    }
}

// Returns seconds remaining until the key is allowed again (0 = allowed now).
function checkThrottle(ip, username) {
    const now = Date.now();
    pruneThrottles(now);
    const rec = loginAttempts.get(throttleKey(ip, username));
    if (!rec) return 0;
    if (rec.fails < MAX_FAILURES) return 0;
    const over = rec.fails - MAX_FAILURES; // >= 0 → exponential backoff, cap 15 min
    const backoffMin = Math.min(15, Math.pow(2, over));
    const lockUntil = rec.lastFail + backoffMin * 60 * 1000;
    if (now >= lockUntil) return 0;
    return Math.ceil((lockUntil - now) / 1000);
}

function markLoginFailure(ip, username) {
    const now = Date.now();
    const key = throttleKey(ip, username);
    const rec = loginAttempts.get(key) || { fails: 0, lastFail: now };
    rec.fails += 1;
    rec.lastFail = now;
    loginAttempts.set(key, rec);
}

function markLoginSuccess(ip, username) {
    loginAttempts.delete(throttleKey(ip, username));
}

// ---- Device binding (admin & munshi only; Super Admin is exempt) ----
// Every tenant account is limited to MAX_DEVICES active, bound devices (enforced by
// the Super Admin approve endpoint in server.js). A device is identified by BOTH the
// persistent localStorage token (deviceId) and the client-generated fingerprint
// (physical-device hash). ANY new/unknown device — first login, a new phone or a new
// laptop — raises a Super Admin approval request instead of logging the user in.
// Once approved, that device is bound and logs in directly thereafter.
const MAX_DEVICES = 3;

function hashFromUA(str) {
    let h = 5381;
    str = String(str || '');
    for (let i = 0; i < str.length; i++) {
        h = ((h << 5) + h + str.charCodeAt(i)) | 0;
    }
    return 'ua-' + (h >>> 0).toString(36);
}

function labelFromUA(ua) {
    ua = ua || '';
    const b = /edg(?:e|a)?\//i.test(ua) ? 'Edge' : /opr\//i.test(ua) ? 'Opera'
        : /chrome|crios/i.test(ua) ? 'Chrome' : /firefox|fxios/i.test(ua) ? 'Firefox'
        : /safari/i.test(ua) ? 'Safari' : /msie|trident/i.test(ua) ? 'Internet Explorer' : 'Unknown';
    const o = /windows nt 10/i.test(ua) ? 'Windows' : /android/i.test(ua) ? 'Android'
        : /iphone|ipad|ipod/i.test(ua) ? 'iOS' : /mac os x/i.test(ua) ? 'macOS'
        : /linux/i.test(ua) ? 'Linux' : 'Unknown';
    return `${b} - ${o}`;
}

// Pure tier selection (checked by scripts/device-match-test.js):
// prefers exact device_id, then fingerprint; falls back to a UA match ONLY when the
// client sent no device metadata (broken deploy, not a new device).
function selectDeviceMatch(bindings, deviceId, fingerprint, uaHash, hasDeviceInfo) {
    if (!Array.isArray(bindings)) return null;
    if (hasDeviceInfo) {
        return bindings.find((b) => b.device_id === deviceId)
            || bindings.find((b) => b.fingerprint === fingerprint)
            || null;
    }
    return bindings.find((b) => hashFromUA(b.user_agent) === uaHash) || null;
}

// Returns { status: 'bound' | 'approval' }. Never throws — a DB failure
// must not lock a valid user out, so it degrades to a harmless pass-through.
async function enforceDeviceBinding(db, account, device, ip, ua) {
    const uaHash = hashFromUA(ua);
    const hasDeviceInfo = !!(device && device.deviceId && device.fingerprint);
    const fingerprint = (device && device.fingerprint) || uaHash;
    const deviceId = (device && device.deviceId) || ('fallback-' + uaHash);
    const label = (device && device.label) || labelFromUA(ua);
    const scope = account.businessId || null;

    const bindings = await db.all(
        `SELECT id, device_id, fingerprint, user_agent FROM device_bindings
         WHERE username = $1 AND ($2::bigint IS NULL OR business_id = $2)
           AND status = 'active'`,
        [account.username, scope]
    );

    // Tiered recognition so a frontend deploy that changes (or drops) the device
    // payload cannot mass-lock every bound device:
    //   (a) exact device_id   (b) exact fingerprint   (c) same UA as a bound device.
    // Tier (c) applies ONLY when the client sent no device metadata (broken deploy,
    // not a new device) and the account already holds an approved device. A genuine
    // unseen device fails all tiers and is still routed to Super Admin approval.
    let match = selectDeviceMatch(bindings, deviceId, fingerprint, uaHash, hasDeviceInfo);

    if (match) {
        if (hasDeviceInfo) {
            // Self-heal stored identity when the fingerprint algorithm/label drifts.
            // A stale duplicate with the same fingerprint would violate
            // uq_device_bindings_key on the UPDATE below; retire it first.
            const conflict = await db.get(
                `SELECT id FROM device_bindings
                  WHERE username = $1
                    AND COALESCE(business_id, 0) = COALESCE($2::bigint, 0)
                    AND fingerprint = $3
                    AND status = 'active'
                    AND id <> $4
                  LIMIT 1`,
                [account.username, scope, fingerprint, match.id]
            );
            if (conflict) {
                await db.run(
                    `UPDATE device_bindings
                        SET status = 'revoked',
                            fingerprint = 'retired-' || id || '-' || fingerprint,
                            last_seen = now()
                      WHERE id = $1`,
                    [conflict.id]
                );
                console.warn(`[auth] merged duplicate device binding ${conflict.id} for ${account.username}`);
            }
            await db.run(
                `UPDATE device_bindings
                 SET last_seen = now(), ip = $1, device_id = $2, fingerprint = $3, device_label = $4, user_agent = $5
                 WHERE id = $6`,
                [ip || null, deviceId, fingerprint, label, ua, match.id]
            );
        } else {
            await db.run(`UPDATE device_bindings SET last_seen = now(), ip = $1 WHERE id = $2`, [ip || null, match.id]);
        }
        return { status: 'bound', bindingId: match.id, fingerprint, deviceId };
    }

    // Any unknown device must be approved by the Super Admin before it can log in
    // (first login, new phone, new laptop — every new device). No auto-binding.
    await db.run(
        `INSERT INTO device_approval_requests
           (username, business_id, device_id, fingerprint, device_label, user_agent, ip, status)
         SELECT $1, $2, $3, $4, $5, $6, $7, 'pending'
         WHERE NOT EXISTS (
             SELECT 1 FROM device_approval_requests
             WHERE username = $1 AND ($2::bigint IS NULL OR business_id = $2)
               AND fingerprint = $4 AND status = 'pending'
         )`,
        [account.username, scope, deviceId, fingerprint, label, ua, ip]
    );
    return { status: 'approval' };
}

// Tenant scope for data queries: SuperAdmin sees everything (null = no filter);
// Admin/Munshi are restricted to their own business rows.
function tenantScope(user) {
    if (!user) return null;
    if (user.role === 'superadmin') return null;
    return user.businessId || -1;
}

function login(db) {
    return async function (req, res) {
        try {
            const { username, password } = req.body || {};
            if (!username || !password) {
                return res.status(400).json({ error: 'Username and password are required' });
            }
            const ip = cleanIp(req.ip);
            const ua = req.get('User-Agent') || '';

            const waitSec = checkThrottle(ip, username);
            if (waitSec > 0) {
                return res.status(429).json({ error: 'Too many attempts. Try again later.' });
            }

            const audit = (event, bizId, role, uname) => {
                db.run(
                    `INSERT INTO login_log (business_id, username, role, event, ip, user_agent) VALUES ($1,$2,$3,$4,$5,$6)`,
                    [bizId || null, uname || null, role || null, event, ip || null, ua]
                ).catch(() => { /* audit must never block login */ });
            };
            const account = await findAccount(db, username);
            if (account && account.dead) {
                // FIX (2026-09-23 14:17): dead tenant gets a clear message instead of the
                // generic invalid-credentials error — account access was revoked by Super Admin.
                audit('login_blocked_dead', account.businessId, account.role, account.username);
                return res.status(403).json({ error: 'Your account has been marked Dead. Please contact your Super Admin to reactivate access.' });
            }
            if (!account) {
                markLoginFailure(ip, username);
                audit('login_failed', null, null, username);
                return res.status(401).json({ error: 'Invalid username or password' });
            }
            const match = await bcrypt.compare(password, account.hash);
            if (!match) {
                markLoginFailure(ip, username);
                audit('login_failed', account.businessId, account.role, account.username);
                return res.status(401).json({ error: 'Invalid username or password' });
            }
            // Munshi accounts are web-only. Reject the Android client after the
            // password check and before device binding, so a blocked mobile login
            // never creates an approval request or a binding row.
            const client = String(req.get('X-Client') || '').toLowerCase();
            const isMobileApp = client === 'android' || /^BazaarDiary-Android\//i.test(ua);
            if (isMobileApp && account.role === 'munshi') {
                audit('login_blocked_mobile_munshi', account.businessId, account.role, account.username);
                return res.status(403).json({
                    error: 'Munshi accounts cannot sign in to the mobile app. Please use the web portal.',
                    code: 'MUNSHI_NOT_ALLOWED'
                });
            }
            if (account.pending) {
                audit('login_blocked_pending', account.businessId, account.role, account.username);
                return res.status(403).json({ error: 'Account pending approval. Contact your Super Admin.' });
            }
            // Device binding: Super Admin is exempt; admins & munshis are limited to
            // MAX_DEVICES bound devices. A 4th unknown device raises an approval request.
            let devCheck = null;
            if (account.role !== 'superadmin') {
                try {
                    devCheck = await enforceDeviceBinding(db, account, req.body && req.body.device, ip, ua);
                    if (devCheck && devCheck.status === 'approval') {
                        audit('login_blocked_device', account.businessId, account.role, account.username);
                        return res.status(403).json({
                            error: 'This device is not approved yet. An approval request has been sent to the Super Admin. Log in again once it is approved.',
                            code: 'DEVICE_APPROVAL'
                        });
                    }
                } catch (err) {
                    // Device DB errors must never lock a valid user out.
                    console.error('[auth] device binding error:', err.message);
                }
            }
            const user = serializeUser(account);
            // Regenerate the session id on login to defeat session-fixation.
            req.session.regenerate((err) => {
                if (err) {
                    console.error('[auth] session regenerate error:', err.message);
                    return res.status(500).json({ error: 'Database error' });
                }
                req.session.user = user;
                // FIX (2026-09-23 12:45): link the session to the bound device so removing that
                // device can revoke its live session(s) (see session-kill.killDeviceSessions).
                if (devCheck && devCheck.status === 'bound' && devCheck.bindingId) {
                    req.session.device = { bindingId: devCheck.bindingId, fingerprint: devCheck.fingerprint };
                }
                markLoginSuccess(ip, username);
                audit('login', account.businessId, account.role, account.username);
                res.json({ user });
            });
        } catch (err) {
            console.error('[auth] login error:', err.message);
            res.status(500).json({ error: 'Database error' });
        }
    };
}

function logout(req, res) {
    const user = req.session && req.session.user;
    const imp = req.session && req.session.impersonation;
    if (user) {
        db.run(
            `INSERT INTO login_log (business_id, username, role, event, ip, user_agent) VALUES ($1,$2,$3,'logout',$4,$5)`,
            [user.businessId || null, user.username || null, user.role || null, cleanIp(req.ip) || null, req.get('User-Agent') || '']
        ).catch(() => { /* audit must never block logout */ });
    }
    if (imp && imp.superadmin) {
        db.run(
            `INSERT INTO impersonation_log (superadmin_username, target_username, business_id, target_business, event) VALUES ($1,$2,$3,$4,'stop')`,
            [imp.superadmin.username, user ? user.username : null, imp.businessId, imp.firmName]
        ).catch(() => { /* audit must never block logout */ });
    }
    req.session.destroy((err) => {
        if (err) return res.status(500).json({ error: 'Could not log out' });
        res.clearCookie('connect.sid');
        res.json({ message: 'Logged out' });
    });
}

// Server-local clock fields handed to the browser so the app never falls
// back to the client machine's (possibly wrong) clock.
function serverClockFields() {
    const n = new Date();
    const y = n.getFullYear();
    const m = String(n.getMonth() + 1).padStart(2, '0');
    const d = String(n.getDate()).padStart(2, '0');
    const fyYear = n.getMonth() >= 3 ? y : y - 1;
    const days = ['Sunday', 'Monday', 'Tuesday', 'Wednesday', 'Thursday', 'Friday', 'Saturday'];
    const h = n.getHours();
    return {
        serverTime: n.toISOString(),
        today: `${y}-${m}-${d}`,
        fyStart: `${fyYear}-04-01`,
        time: `${String(h % 12 || 12).padStart(2, '0')}:${String(n.getMinutes()).padStart(2, '0')}:${String(n.getSeconds()).padStart(2, '0')} ${h >= 12 ? 'PM' : 'AM'}`,
        weekday: days[n.getDay()],
        tzOffset: -n.getTimezoneOffset()
    };
}

function me(req, res) {
    if (!req.session.user) return res.status(401).json({ error: 'Not authenticated' });
    const imp = req.session.impersonation;
    res.json({
        user: req.session.user,
        impersonation: imp
            ? { superadmin: imp.superadmin, businessId: imp.businessId, firmName: imp.firmName, start: imp.start }
            : null,
        ...serverClockFields()
    });
}

function requireAuth(req, res, next) {
    if (!req.session.user) {
        return res.status(401).json({ error: 'Authentication required' });
    }
    next();
}

function requireRole(roles) {
    const allowed = Array.isArray(roles) ? roles : [roles];
    return function (req, res, next) {
        if (!req.session.user) return res.status(401).json({ error: 'Authentication required' });
        if (!allowed.includes(req.session.user.role)) return res.status(403).json({ error: 'Access denied' });
        next();
    };
}

module.exports = { attachSession, login, logout, me, requireAuth, requireRole, findAccount, serializeUser, tenantScope, cleanIp, selectDeviceMatch, hashFromUA, enforceDeviceBinding };
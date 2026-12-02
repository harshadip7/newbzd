const fs = require('fs');
const path = require('path');

let admin = null;
let messaging = null;
let initTried = false;
let initWarned = false;
const INVALID_CODES = new Set([
    'messaging/registration-token-not-registered',
    'messaging/invalid-registration-token',
    'messaging/invalid-argument'
]);

function initPush() {
    if (initTried) return messaging;
    initTried = true;
    const rel = process.env.FIREBASE_SERVICE_ACCOUNT || './secrets/firebase-service-account.json';
    const file = path.isAbsolute(rel) ? rel : path.join(__dirname, rel);
    try {
        if (!fs.existsSync(file)) {
            if (!initWarned) { console.warn('[push] FIREBASE_SERVICE_ACCOUNT not found, push disabled:', file); initWarned = true; }
            return null;
        }
        admin = require('firebase-admin');
        if (!admin.apps.length) {
            const serviceAccount = JSON.parse(fs.readFileSync(file, 'utf8'));
            admin.initializeApp({ credential: admin.credential.cert(serviceAccount) });
        }
        messaging = admin.messaging();
        console.log('[push] Firebase messaging initialized');
    } catch (err) {
        if (!initWarned) { console.warn('[push] init failed, push disabled:', err.message); initWarned = true; }
        messaging = null;
    }
    return messaging;
}

function isConfigured() { return !!initPush(); }

async function claimDailyPush(db, businessId, alertKey) {
    const row = await db.get(
        `INSERT INTO push_log (business_id, alert_key) VALUES ($1, $2)
         ON CONFLICT (business_id, alert_key) DO NOTHING RETURNING id`,
        [Number(businessId), String(alertKey)]
    );
    return !!row;
}

async function pushToBusiness(db, businessId, opts = {}) {
    const msg = initPush();
    const result = { sent: 0, failed: 0, pruned: 0, skipped: true, reason: null };
    if (!msg) { result.reason = 'not_configured'; return result; }

    const bid = Number(businessId);
    if (!Number.isFinite(bid) || bid <= 0) { result.reason = 'invalid_business'; return result; }

    // D1: admin-role devices only, munshi excluded.
    const tokens = await db.all(
        `SELECT dt.fcm_token
         FROM device_tokens dt
         JOIN users u ON u.username = dt.username
         WHERE dt.business_id = $1 AND u.role = 'admin'`,
        [bid]
    );
    const rows = Array.isArray(tokens) ? tokens : [];
    const tokenList = rows.map(r => r.fcm_token).filter(Boolean);
    if (!tokenList.length) { result.reason = 'no_tokens'; return result; }
    result.skipped = false;

    const title = String(opts.title || 'Bazaar Diary');
    const body = String(opts.body || '');
    const data = {};
    if (opts.data && typeof opts.data === 'object') {
        for (const [k, v] of Object.entries(opts.data)) data[String(k)] = String(v == null ? '' : v);
    }

    for (let i = 0; i < tokenList.length; i += 500) {
        const batch = tokenList.slice(i, i + 500);
        const resp = await msg.sendEachForMulticast({
            tokens: batch,
            notification: { title, body },
            data,
            android: { priority: 'high' }
        });
        result.sent += resp.successCount || 0;
        result.failed += resp.failureCount || 0;
        const bad = [];
        resp.responses.forEach((r, idx) => {
            if (r.success) return;
            const code = r.error && r.error.code;
            if (INVALID_CODES.has(code)) bad.push(batch[idx]);
        });
        if (bad.length) {
            await db.run(`DELETE FROM device_tokens WHERE fcm_token = ANY($1::text[])`, [bad]);
            result.pruned += bad.length;
        }
    }
    return result;
}

function addDays(ymd, n) {
  const d = new Date(ymd + 'T00:00:00Z');
  d.setUTCDate(d.getUTCDate() + n);
  return d.toISOString().slice(0, 10);
}

async function scheduleDailyPush(db, todayIST) {
  async function sendDailyAlerts() {
    const day = typeof todayIST === 'function' ? todayIST() : new Date().toISOString().slice(0, 10);
    const end7 = addDays(day, 7);
    if (!isConfigured()) {
      console.warn('[push] daily alerts skipped (not configured)');
      return;
    }
    const rows = await db.all(
      `SELECT b.id, b."firmName", b.trial_ends_on,
              (SELECT COUNT(*)::int FROM login_log ll WHERE ll.business_id = b.id) AS login_count,
              (NOT EXISTS (SELECT 1 FROM sales s WHERE s."businessId" = b.id)
               AND NOT EXISTS (SELECT 1 FROM purchases p WHERE p."businessId" = b.id)
               AND NOT EXISTS (SELECT 1 FROM receipts r WHERE r."businessId" = b.id)) AS no_bills
         FROM businesses b
        WHERE b.status <> 'dead' AND b.trashed_at IS NULL`
    );
    for (const b of rows || []) {
      const firm = b.firmName || 'your firm';
      try {
        const trialEnd = b.trial_ends_on ? String(b.trial_ends_on).slice(0, 10) : null;
        if (trialEnd && trialEnd >= day && trialEnd <= end7) {
          const alertKey = `trial-expiry-${day}`;
          if (await claimDailyPush(db, b.id, alertKey)) {
            await pushToBusiness(db, b.id, {
              title: 'Subscription Expiry',
              body: `${firm}: Your subscription is expiring on ${trialEnd}. Please renew to avoid interruption.`,
              data: { type: 'reminder', kind: 'expiry', businessId: String(b.id) }
            });
          }
        }
        if ((b.login_count || 0) === 0) {
          const alertKey = `no-login-${day}`;
          if (await claimDailyPush(db, b.id, alertKey)) {
            await pushToBusiness(db, b.id, {
              title: 'Reminder',
              body: `${firm}: You haven't logged in yet. Log in to start managing your business.`,
              data: { type: 'reminder', kind: 'no-login', businessId: String(b.id) }
            });
          }
        }
        if (b.no_bills) {
          const alertKey = `no-bills-${day}`;
          if (await claimDailyPush(db, b.id, alertKey)) {
            await pushToBusiness(db, b.id, {
              title: 'Reminder',
              body: `${firm}: No bills recorded yet. Start adding your sales and purchases.`,
              data: { type: 'reminder', kind: 'no-bills', businessId: String(b.id) }
            });
          }
        }
      } catch (e) {
        console.warn('[push] daily alert failed for business', b.id, e.message);
      }
    }
    console.log('[push] daily alerts run complete', day);
  }

  let cron;
  try { cron = require('node-cron'); } catch (_) {
    console.warn('[push] daily alerts disabled (node-cron not installed)');
    return;
  }
  cron.schedule('0 9 * * *', () => {
    sendDailyAlerts().catch(e => console.warn('[push] daily alerts failed:', e.message));
  }, { timezone: 'Asia/Kolkata' });
  console.log('[push] daily alerts scheduled 09:00 IST');
}

module.exports = { initPush, isConfigured, pushToBusiness, claimDailyPush, scheduleDailyPush };

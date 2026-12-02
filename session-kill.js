// Live session revocation: destroy every open session bound to a business that has
// just transitioned to a locked state (dead / expired). Called from the PATCH status
// handler and from the trial auto-flip so locked accounts cannot keep using stale
// sessions. A per-request lifecycle check in server.js is the belt-and-braces net.
const db = require('./db');

async function killBusinessSessions(businessId) {
    if (!businessId) return 0;
    try {
        const r = await db.run(
            `DELETE FROM session WHERE "sess"::jsonb @> $1::jsonb`,
            [JSON.stringify({ user: { businessId } })]
        );
        return r.rowCount || 0;
    } catch (err) {
        console.error('[session-kill]', err.message);
        return 0;
    }
}

// Revoke the live session(s) of ONE removed device. Sessions are linked to their
// device at login (auth.js stores req.session.device = { bindingId, fingerprint }).
// Existing sessions created BEFORE this feature do NOT carry the device link, so
// they cannot be matched here — only sessions from a login after deployment.
// FIX (2026-09-23 12:45): added for the superadmin "Remove device" force-logout flow.
async function killDeviceSessions(bindingId, executor = db) {
    if (!bindingId) return 0;
    const result = await executor.query(
        `DELETE FROM session WHERE "sess"::jsonb #>> '{device,bindingId}' = $1`,
        [String(bindingId)]
    );
    return result.rowCount || 0;
}

module.exports = { killBusinessSessions, killDeviceSessions };
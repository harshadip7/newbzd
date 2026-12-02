// Trial lifecycle for Businesses (SaaS tier).
// A Super Admin sets a trial duration (7/15/30/90/180/365) from the Businesses page,
// or types an exact End Date directly. Periods are calendar-correct: 30/90/180/365 add
// whole calendar months (1/3/6/12), 7/15 add plain days. Expiry is derived, not
// cron-driven: once trial_ends_on passes while the business is 'active', the business
// (and its linked user) flip to 'expired'. An expired business is view-only —
// owners/munshis keep login and reads but lose write access (guarded in server.js) —
// until a Super Admin renews it with a future end date. Only 'dead' is a total lockout.
const db = require('./db');

const TRIAL_OPTIONS = [
    { value: 7, label: '7 days' },
    { value: 15, label: '15 days' },
    { value: 30, label: '1 month' },
    { value: 90, label: '3 months' },
    { value: 180, label: '6 months' },
    { value: 365, label: 'Yearly' }
];

const TRIAL_DAYS = TRIAL_OPTIONS.map((o) => o.value);

const sweepStats = { scheduledSweeps: 0, lazyRuns: 0, lastRun: null, lastFlipped: 0 };

const PERIOD_UNITS = {
    7: ['days', 7],
    15: ['days', 15],
    30: ['months', 1],
    90: ['months', 3],
    180: ['months', 6],
    365: ['months', 12]
};

function isoLocal(d) {
    const y = d.getFullYear();
    const m = String(d.getMonth() + 1).padStart(2, '0');
    const da = String(d.getDate()).padStart(2, '0');
    return `${y}-${m}-${da}`;
}

// Calendar-accurate period addition: empty/blank baseDate = today. Month periods
// clamp the day to the target month's last day (Jan 31 + 1 month = Feb 28/29).
function addTrialPeriod(baseDate, period) {
    const spec = PERIOD_UNITS[period];
    if (!spec) return null;
    const d = baseDate ? new Date(String(baseDate).slice(0, 10) + 'T00:00:00') : new Date();
    if (Number.isNaN(d.getTime())) return null;
    if (spec[0] === 'days') {
        d.setDate(d.getDate() + spec[1]);
        return isoLocal(d);
    }
    const day = d.getDate();
    const target = new Date(d.getFullYear(), d.getMonth() + spec[1], 1);
    const last = new Date(target.getFullYear(), target.getMonth() + 1, 0).getDate();
    target.setDate(Math.min(day, last));
    return isoLocal(target);
}

function trialEndDate(days) {
    return addTrialPeriod(null, days);
}

// Flip active trials whose end date has passed to 'expired' (business + user).
// Sessions are NOT revoked here: expiry is a view-only state, only 'dead' kills
// sessions. Pass a businessId to flip just that one (lazy flip on login/read/write);
// pass nothing to flip every overdue trial (startup + daily sweep).
async function flipExpiredTrials(businessId) {
    const mode = businessId ? 'lazy' : 'sweep';
    const rows = await db.all(
        `SELECT id, "userId" FROM businesses
         WHERE status = 'active' AND trashed_at IS NULL AND COALESCE(plan, 'Free') <> 'Paid'
           AND trial_ends_on IS NOT NULL AND trial_ends_on < CURRENT_DATE
         ${businessId ? 'AND id = $1' : ''}`,
        businessId ? [businessId] : []
    );
    for (const biz of rows) {
        await db.withTransaction(async (client) => {
            const result = await client.query(
                "UPDATE businesses SET status = 'expired' WHERE id = $1 AND status = 'active' AND trashed_at IS NULL",
                [biz.id]
            );
            if (!result.rowCount) return;
            if (biz.userId) {
                await client.query(`UPDATE users SET status = 'expired' WHERE id = $1`, [biz.userId]);
            }
        });
        console.log('[trial] Business #' + biz.id + ' end date passed -> status=expired (view-only until renewed)');
    }
    sweepStats.lastRun = new Date().toISOString();
    sweepStats.lastFlipped = rows.length;
    if (mode === 'sweep') sweepStats.scheduledSweeps += 1;
    else sweepStats.lazyRuns += 1;
    return rows.length;
}

function getSweepInfo() {
    let nextSweepAt = null;
    if (sweepStats.lastRun) {
        nextSweepAt = new Date(new Date(sweepStats.lastRun).getTime() + 24 * 3600 * 1000).toISOString();
    }
    return Object.assign({}, sweepStats, { nextSweepAt });
}

module.exports = { flipExpiredTrials, trialEndDate, addTrialPeriod, TRIAL_OPTIONS, TRIAL_DAYS, getSweepInfo };
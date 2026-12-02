const { createHash } = require('node:crypto');
const express = require('express');
const path = require('path');
const bcrypt = require('bcryptjs');
const auth = require('./auth');
const trial = require('./trial');
const { killBusinessSessions, killDeviceSessions } = require('./session-kill');
const authRoutes = require('./authRoutes');
const db = require('./db');
const push = require('./push');
const { CESS_RATE, calcCess, nextSaleCess } = require('./lib/saleCess');
const directSales = require('./lib/directSales');
const mobileSnapshot = require('./mobileSnapshot');
const avatars = require('./avatar-store');
const businessRecycle = require('./business-recycle');
const multer = require('multer');
const admZip = require('adm-zip');
const fs = require('fs');
const { spawn } = require('child_process');

// ---- Python SVSoft migration (migrate_svsoft.py) ---------------------------
const MIGRATION_STEP_TIMEOUT_MS = 20 * 60 * 1000;

function runPy(cmd, args, opts = {}) {
    return new Promise((resolve, reject) => {
        const p = spawn(cmd, args, { ...opts, stdio: ['ignore', 'pipe', 'pipe'] });
        let out = '', err = '', done = false;
        const finish = (fn, val) => { if (!done) { done = true; fn(val); } };
        const timer = setTimeout(() => {
            p.kill('SIGKILL');
            finish(reject, new Error(`${cmd} timed out after 20 minutes`));
        }, MIGRATION_STEP_TIMEOUT_MS);
        p.stdout.on('data', d => out += d);
        p.stderr.on('data', d => err += d);
        p.on('error', e => { clearTimeout(timer); finish(reject, e); });
        p.on('close', code => {
            clearTimeout(timer);
            code === 0 ? finish(resolve, out) : finish(reject, new Error(`${cmd} exit ${code}: ${err || out}`));
        });
    });
}

// Tag a migration failure with the step that died, so the reason the super admin
// reads is "which stage" + "why" and not a bare "python3 exit 1".
function stage(name, fn) {
    return fn().catch((err) => {
        err.message = `[${name}] ` + (err.message || err);
        throw err;
    });
}

// FIX (2026-09-24): psql cannot parse a DATABASE_URL whose password contains an
// unescaped reserved char (libpq splits on '@'). Re-encode the password so the
// DSN survives ('Hsk@2027' -> password "Hsk" + host "2027@..." otherwise).
function psqlUrl() {
    const raw = process.env.DATABASE_URL || '';
    try {
        const u = new URL(raw);
        if (u.username || u.password) {
            let pw = u.password ? decodeURIComponent(u.password) : '';
            let un = u.username ? decodeURIComponent(u.username) : '';
            const host = u.hostname + (u.port ? ':' + u.port : '');
            const scheme = u.protocol.replace(/:$/, '').toLowerCase();
            const enc = (s) => encodeURIComponent(s);
            return `${scheme}://${un ? enc(un) + ':' : ''}${pw ? enc(pw) + '@' : ''}${u.hostname}${u.port ? ':' + u.port : ''}/${u.pathname.replace(/^\//, '')}`;
        }
    } catch (_) { /* fall through to raw */ }
    return raw;
}

// =====================================================
// ASYNC LEGACY MIGRATION JOBS (2026-09-24)
// Business creation returns immediately; the heavy S.V.SOFT
// import runs in a background worker so a huge upload never
// blocks the HTTP request / hits nginx timeouts. Progress and
// status are written to migration_jobs + businesses so the
// existing /api/businesses/:id/migration-status poll keeps
// working unchanged.
// =====================================================
let migrationQueueChain = Promise.resolve();

function enqueueMigrationJob(jobId) {
    migrationQueueChain = migrationQueueChain
        .then(() => processMigrationJob(jobId))
        .catch((err) => console.error('[migration] process failed for job', jobId, ':', err && err.message, err));
}

// multer writes each upload to uploads/<random> and only the migration path unlinks it.
// A request that dies between the two (client abort, crash, a 4xx from another handler)
// leaves a full-size file there forever — a 62 MB orphan was found on 2026-09-29.
// Sweep anything in uploads/ that is not one of our own subdirectories.
function sweepOrphanUploads() {
    try {
        const root = path.join(__dirname, 'uploads');
        let freed = 0, n = 0;
        for (const name of fs.readdirSync(root)) {
            if (name === 'jobs' || name === 'migration') continue;
            const p = path.join(root, name);
            if (!fs.statSync(p).isFile()) continue;
            freed += fs.statSync(p).size;
            fs.unlinkSync(p);
            n++;
        }
        if (n) console.log(`[migration] swept ${n} orphan upload file(s), freed ${(freed / 1048576).toFixed(1)} MB.`);
    } catch (err) {
        console.error('[migration] upload sweep failed:', err.message);
    }
}

async function resumeMigrationJobs() {
    try {
        const rows = await db.all(
            `SELECT id FROM migration_jobs WHERE status IN ('queued','running') ORDER BY id ASC`
        );
        await db.run(`UPDATE migration_jobs SET status = 'queued' WHERE status = 'running'`);
        for (const r of rows) enqueueMigrationJob(Number(r.id));
        if (rows.length) console.log(`[migration] resumed ${rows.length} queued job(s).`);
    } catch (err) {
        console.error('[migration] resume failed:', err.message);
    }
}

// A Hindi conversion runs in-process, so a restart leaves its business stuck at
// 'running' forever and the Approve button unretryable. Mark it failed on boot.
async function recoverHindiConversions() {
    try {
        const r = await db.run(
            `UPDATE businesses SET hindi_status='failed', hindi_progress='Conversion interrupted',
                 hindi_error='Server restarted during conversion — retry.', hindi_finished_at=now()
             WHERE hindi_status='running'`
        );
        if (r.rowCount) console.log(`[hindi] marked ${r.rowCount} interrupted conversion(s) as failed.`);
    } catch (err) {
        console.error('[hindi] recovery failed:', err.message);
    }
}

async function updateJob(jobId, patch) {
    const cols = Object.keys(patch);
    if (!cols.length) return;
    const set = cols.map((c, i) => `${c} = $${i + 2}`).join(', ');
    const vars = cols.map((c) => patch[c]);
    await db.run(`UPDATE migration_jobs SET ${set} WHERE id = $1`, [jobId, ...vars]);
}

async function updateBizMigration(bizId, patch) {
    if (!bizId) return;
    const cols = Object.keys(patch);
    if (!cols.length) return;
    const set = cols.map((c, i) => `"${c}" = $${i + 2}`).join(', ');
    const vars = cols.map((c) => patch[c]);
    await db.run(`UPDATE businesses SET ${set} WHERE id = $1`, [bizId, ...vars]).catch((err) => console.error('[migration] updateBizMigration query failed biz', bizId, ':', err && err.message));
}

// Keep a compressed copy of every extracted upload before it is deleted
// (success or failure). Job 13 (umesh-baliram-nipane-2) failed at parse and its
// upload tree was auto-deleted, so the root cause (bill 15663) could not be
// inspected. One tar.gz per job under ~/backups/job-uploads/; never fatal.
function archiveUpload(jobId, slug, folder) {
    return new Promise((resolve) => {
        try {
            if (!folder || !fs.existsSync(folder)) return resolve();
            const dir = '/home/hsk/backups/job-uploads';
            fs.mkdirSync(dir, { recursive: true });
            const dest = path.join(dir, `${jobId}-${slug || 'upload'}.tar.gz`);
            if (fs.existsSync(dest)) return resolve();
            const p = spawn('tar', ['-czf', dest, '-C', path.dirname(folder), path.basename(folder)]);
            p.on('error', (e) => { console.error('[migration] archive spawn failed job', jobId, '(non-fatal):', e.message); resolve(); });
            p.on('close', (code) => {
                if (code !== 0) console.error('[migration] archive tar exit', code, 'job', jobId, '(non-fatal)');
                else console.log('[migration] archived upload job', jobId, '->', dest);
                resolve();
            });
        } catch (e) {
            console.error('[migration] archive failed job', jobId, '(non-fatal):', e.message);
            resolve();
        }
    });
}

// Extract a legacy upload into uploads/jobs/<bizId>, record a migration_jobs row and
// flip the business to 'queued'. Shared by business creation and the retry endpoint so
// both paths extract identically. Returns { jobId } or { error }.
async function lockMigrationFirm(client, bizId) {
    const { rows: [biz] } = await client.query(
        'SELECT id, slug, migration_status, trashed_at FROM businesses WHERE id = $1 FOR UPDATE', [bizId]
    );
    if (!biz) throw Object.assign(new Error('Business not found'), { status: 404 });
    if (biz.trashed_at) throw stockError('Restore the firm from the Recycle Bin before migrating.');
    if (['queued', 'running'].includes(biz.migration_status)) {
        throw stockError('A migration is already in progress for this business.');
    }
    const active = await client.query(
        "SELECT 1 FROM migration_jobs WHERE business_id=$1 AND status IN ('queued','running') LIMIT 1", [biz.id]
    );
    if (active.rowCount) throw stockError('A migration is already in progress for this business.');
    return biz;
}

async function discardMigrationUpload(filePath, recursive = false) {
    if (!filePath) return;
    try { await fs.promises.rm(filePath, { recursive, force: true }); }
    catch (error) { console.error('[migration] upload cleanup failed:', error.message); }
}

async function withLegacyUpload(file, useUpload) {
    let folder;
    try {
        return await useUpload(bizId => {
            const jobsRoot = path.join(__dirname, 'uploads', 'jobs');
            fs.mkdirSync(jobsRoot, { recursive: true });
            folder = fs.mkdtempSync(path.join(jobsRoot, String(bizId) + '-'));
            try {
                if (file.mimetype === 'application/zip' || (file.originalname || '').toLowerCase().endsWith('.zip')) {
                    new admZip(file.path).extractAllTo(folder, true);
                } else {
                    fs.renameSync(file.path, path.join(folder, 'data.csv'));
                }
            } catch (error) {
                throw Object.assign(new Error('Could not read the legacy data archive: ' + String(error.message).slice(0, 300)), { status: 400 });
            }
            return folder;
        });
    } catch (error) {
        await discardMigrationUpload(folder, true);
        throw error;
    } finally {
        await discardMigrationUpload(file?.path);
    }
}

async function queueMigrationFromUpload(bizId, file, createdBy) {
    return withLegacyUpload(file, stage => db.withTransaction(async client => {
        const biz = await lockMigrationFirm(client, bizId);
        return insertMigrationJob(client, biz, stage(biz.id), createdBy);
    }));
}

async function insertMigrationJob(client, biz, folder, createdBy) {
    const queued = 'Queued for migration';
    const { rows: [job] } = await client.query(
        `INSERT INTO migration_jobs (business_id, slug, folder_path, mode, status, progress, percent, created_by)
          VALUES ($1,$2,$3,'upload','queued',$4,5,$5) RETURNING id`,
        [biz.id, biz.slug, folder, queued, createdBy]
    );
    await client.query(
        `UPDATE businesses SET migration_status='queued', migration_progress=$3, migration_percent=5,
             migration_job_id=$2, migration_error=NULL WHERE id=$1`, [biz.id, job.id, queued]
    );
    return { jobId: job.id };
}

const ADITYA_ID = 7;
const ADITYA_SLUG = 'aditya-enterprise';
const ADITYA_SERVER_SOURCE = path.join(__dirname, 'migration', 'sources', ADITYA_SLUG);
const ADITYA_SERVER_PROFILE = path.join(__dirname, 'migration', 'profiles', 'aditya-enterprise.server.json');

async function queueServerRemigration(createdBy) {
    return db.withTransaction(async client => {
        const biz = await lockMigrationFirm(client, ADITYA_ID);
        if (biz.slug !== ADITYA_SLUG) throw Object.assign(new Error('Business not found'), { status: 404 });
        try { await adityaPreflight(); }
        catch (err) { throw stockError(err.message); }
        return insertMigrationJob(client, biz, ADITYA_SERVER_SOURCE, createdBy);
    });
}

async function adityaPreflight() {
    const checks = [
        ['receipts with saleId', `SELECT count(*)::int AS n FROM receipts WHERE "tenantId" = $1 AND "saleId" IS NOT NULL`],
        ['containers outside LEG-', `SELECT count(*)::int AS n FROM containers WHERE "tenantId" = $1 AND "refNo" NOT LIKE 'LEG-%'`],
        ['sales with cess', `SELECT count(*)::int AS n FROM sales WHERE "tenantId" = $1 AND COALESCE(NULLIF(cess, ''), '0')::numeric <> 0`],
        ['sales with containerData', `SELECT count(*)::int AS n FROM sales WHERE "tenantId" = $1 AND "containerData" IS NOT NULL AND "containerData"::text NOT IN ('{}', 'null')`],
        ['non-migration adjustments', `SELECT count(*)::int AS n FROM party_ledger_adjustments WHERE "tenantId" = $1 AND note IS NOT NULL AND note NOT LIKE 'S.V.SOFT%' AND note NOT LIKE 'migration:%'`]
    ];
    const bad = [];
    for (const [label, sql] of checks) {
        const row = await db.get(sql, [ADITYA_ID]);
        if (row && row.n) bad.push(`${label}: ${row.n}`);
    }
    if (bad.length) throw new Error('Aditya preflight failed: ' + bad.join('; '));
}

async function backupAdityaTables(jobId) {
    for (const table of ['sales', 'receipts', 'purchases', 'purchase_invoices', 'containers', 'party_ledger_adjustments', 'party_aliases']) {
        const exists = await db.get('SELECT to_regclass($1) AS t', [table]);
        if (!exists || !exists.t) continue;
        const name = `bak_aditya_${jobId}_${table}`;
        await db.run(`DROP TABLE IF EXISTS ${name}`);
        await db.run(`CREATE TABLE ${name} AS SELECT * FROM ${table} WHERE "tenantId" = ${ADITYA_ID}`);
    }
}

async function processMigrationJob(jobId) {
    const job = await db.get('SELECT * FROM migration_jobs WHERE id = $1', [jobId]);
    if (!job || !job.business_id || !job.folder_path) return;
    const bizId = job.business_id;

    const sync = async (jp, bp) => {
        await updateJob(jobId, jp);
        await updateBizMigration(bizId, bp);
    };

    await sync({ status: 'running', started_at: new Date(), percent: 15, progress: 'Scanning legacy data...', error: null },
        { migration_status: 'running', migration_progress: 'Scanning legacy data...', migration_job_id: jobId, migration_started_at: new Date(), migration_error: null, migration_finished_at: null });

    const folder = job.folder_path;
    const slug = job.slug;
    const isServerRemigrate = slug === ADITYA_SLUG && folder === ADITYA_SERVER_SOURCE;

    try {
        const outdir = isServerRemigrate
            ? path.join(__dirname, 'migration', 'runs', ADITYA_SLUG, String(jobId))
            : path.join(folder, 'migration');
        await fs.promises.mkdir(outdir, { recursive: true });
        if (isServerRemigrate) await backupAdityaTables(jobId);

        await sync({ percent: 30, progress: 'Parsing legacy data (S.V.SOFT)...' },
            { migration_progress: 'Parsing legacy data (S.V.SOFT)...' });

        const toolOut = await stage('parse', () => runPy('python3', isServerRemigrate ? [
            path.join(__dirname, 'tools', 'migrate_svsoft.py'),
            '--profile', ADITYA_SERVER_PROFILE,
            '--out', outdir,
            '--run-key', String(jobId),
            '--replace-tenant',
            '--noninteractive'
        ] : [
            path.join(__dirname, 'tools', 'migrate_svsoft.py'),
            '--folder', folder,
            '--slug', slug,
            '--out', outdir,
            '--replace',
            '--noninteractive'
        ]));

        await sync({ percent: 75, progress: 'Importing data into the database...', logs: String(toolOut || '').slice(-6000) },
            { migration_progress: 'Importing data into the database...' });

        const loadSql = path.join(outdir, 'load.sql');
        if (!fs.existsSync(loadSql)) throw new Error('[load] migrate_svsoft.py produced no load.sql — nothing to import');
        await stage('load', () => runPy('psql', ['-d', psqlUrl(), '-1', '-v', 'ON_ERROR_STOP=1', '-v', 'slug=' + slug, '-f', loadSql], { cwd: outdir }));

        await sync({ percent: 92, progress: 'Verifying source totals...' },
            { migration_progress: 'Verifying source totals...' });

        const verifySql = path.join(outdir, 'verify.sql');
        if (fs.existsSync(verifySql)) {
            await stage('verify', () => runPy('psql', ['-d', psqlUrl(), '-v', 'ON_ERROR_STOP=1', '-v', 'slug=' + slug, '-f', verifySql], { cwd: outdir }));
        }

        const summaryPath = path.join(outdir, 'summary.txt');
        const summary = fs.existsSync(summaryPath) ? fs.readFileSync(summaryPath, 'utf8') : '';
        const mismatchesPath = path.join(outdir, 'mismatches.json');
        let mismatches = [];
        if (fs.existsSync(mismatchesPath)) {
            try { mismatches = JSON.parse(fs.readFileSync(mismatchesPath, 'utf8')); } catch (e) { /* keep [] */ }
        }

        await sync({ status: 'completed', percent: 100, progress: 'Migration completed', finished_at: new Date(), result: { summary, mismatches } },
            { migration_status: 'completed', migration_progress: 'Migration completed', migration_percent: 100, migration_finished_at: new Date(), migration_error: null });

        if (!isServerRemigrate) {
            await archiveUpload(jobId, slug, folder);
            fs.rmSync(folder, { recursive: true, force: true });
        }
    } catch (err) {
        console.error('[migration-job]', jobId, err.message);
        const msg = String(err.message || err).slice(0, 2000);
        await sync({ status: 'failed', percent: 0, progress: 'Migration failed', error: msg, finished_at: new Date() },
            { migration_status: 'failed', migration_progress: 'Migration failed', migration_error: msg, migration_finished_at: new Date() });
        // FIX (2026-09-29): the extracted tree is hundreds of MB. A retry re-uploads
        // (POST /api/businesses/:id/migration), so keeping it after a failure only
        // leaks disk -- remove it here too, not just on the success path above.
        // `folder` is block-scoped to the try, so use job.folder_path here.
        if (!isServerRemigrate) {
            await archiveUpload(jobId, slug, job.folder_path);
            try { fs.rmSync(job.folder_path, { recursive: true, force: true }); } catch (e2) { /* best effort */ }
        }
        throw err;
    }
}

const app = express();
const PORT = process.env.PORT || 3000;

// FIX (2026-09-24): app runs behind an nginx reverse proxy on the same host.
// Trusting only loopback proxies makes req.ip resolve the real client address
// from nginx's X-Forwarded-For instead of the raw socket ("::ffff:127.0.0.1").
// Devices list / audit IPs now show the user's public IP.
app.set('trust proxy', process.env.RENDER === 'true' ? 1 : 'loopback');

// Cess (bill surcharge) rate applied to a sale row's Items Subtotal, i.e. on
// goods value (qty x rate) only — never on expenses. Stored per row at write time.

// ---- Cess convention -------------------------------------------------------
//   native rows  : amount = qty x rate + expenses, cess = qty x rate x CESS_RATE
//                  stored by calcCess() at write time, so the total is exactly
//                  `amount + cess` with no second expenses add.
//   imported rows: the SVS migration folded GATEPASS.CESS into `amount`, so that
//                  cess is ALREADY inside the amount, and stores cess = '0'.
//                  With cess left NULL the COALESCE fallback below re-derived it
//                  from `amount` and billed every migrated bill twice — measured
//                  Rs 5,12,66,042.66 over 349,828 rows, 1.05% on top of the real
//                  total. Never re-derive cess for an imported row: `amount` IS
//                  the bill total there.
const NEW_CONVENTION_FROM_ID = 103324;

// Canonical per-row bill total, with the cutover already applied.
//   new rows : amount already contains expenses -> total = amount + cess.
//              The cess fallback uses (amount - expenses), which the
//              POST /api/sales/batch guard guarantees is exactly qty x rate.
//   legacy   : dead branch as of 2026-09-29 — the lowest id in the table is
//              969,606, far above the cutover. Kept only so a re-import that
//              lands below it cannot silently change a bill total.
// The COALESCE fallback is the trap this table already fell into once: it fires
// only when `cess` is NULL, and for a migrated row that is a cess already
// counted inside `amount`. See the convention block above.
// @param {string} p optional column prefix, e.g. 's.' for an aliased FROM.
const billNetSql = (p = '') => `CASE WHEN ${p}"directBillId" IS NOT NULL OR ${p}id >= ${NEW_CONVENTION_FROM_ID} THEN
     COALESCE(CAST(NULLIF(${p}amount,'') AS NUMERIC),0)
   + COALESCE(CAST(NULLIF(${p}cess,'') AS NUMERIC),
              ROUND((COALESCE(CAST(NULLIF(${p}amount,'') AS NUMERIC),0)
               - COALESCE(CAST(NULLIF(${p}expenses,'') AS NUMERIC),0)) * ${CESS_RATE}, 2))
 ELSE
     COALESCE(CAST(NULLIF(${p}amount,'') AS NUMERIC),0)
   + COALESCE(CAST(NULLIF(${p}cess,'') AS NUMERIC),
              COALESCE(CAST(NULLIF(${p}amount,'') AS NUMERIC),0) * ${CESS_RATE})
   + COALESCE(CAST(NULLIF(${p}expenses,'') AS NUMERIC),0)
 END`;

// Blank iss/ret ("") in a saved bill's containerData breaks every ::numeric
// cast in /api/ledger/container (bills saved with the container field left
// empty store {"iss":"",...} — ''::numeric is a SQL error). Normalise at the
// write surface so '' never lands in sales."containerData" again. Read side
// (2026-11-10) additionally guards with NULLIF for rows already stored.
function normaliseContainerData(cd) {
    if (!cd || typeof cd !== 'object' || Array.isArray(cd)) return cd;
    if (cd.iss === '' || cd.iss == null) cd.iss = '0';
    if (cd.ret === '' || cd.ret == null) cd.ret = '0';
    return cd;
}

async function openingAdjustments(tenantId, party, before, opts = {}) {
    // opts.inclusive (ISS-002, 2026-11-14): the printed bill's Old Balance counts
    // an opening dated ON the bill's own day (decision (a): as_of <= bill date),
    // while every other caller keeps the strict as_of < window-start rule.
    const conds = [`a.approved = true`, `a.scope IN ('APP','BOTH')`, `a.as_of ${opts.inclusive ? '<=' : '<'} $1`];
    const params = [before];
    if (tenantId != null) { conds.push(`a."tenantId" = $${params.length + 1}`); params.push(tenantId); }
    if (party) { conds.push(`UPPER(BTRIM(a.party)) = UPPER(BTRIM($${params.length + 1}))`); params.push(party); }
    return db.all(
        `SELECT UPPER(BTRIM(a.party)) AS party, SUM(a.amount) AS opening
           FROM party_ledger_adjustments a
          WHERE ${conds.join(' AND ')}
          GROUP BY 1`,
        params
    );
}

// Dated adjustments inside the window, selected by opts.mode:
//   'ALL'      (default) EVERY approved adjustment dated in the window — CASH_OUT
//              debits AND opening kinds (NEW_PARTY_OPENING, CUTOFF_OPENING,
//              OPENING_GAP, ...). DECISION (2026-11-10): an opening entered
//              mid-FY is a dated entry of that day, so it must show in the
//              Balance Ledger / Balance Sheet without touching the FY-start
//              From Date. Mutually exclusive with openingAdjustments() by date
//              (pre-window rows never appear here), so nothing double-counts.
//   'CASH_OUT' only CASH_OUT rows (legacy subset, kept for callers that want it).
//   'OTHERS'   every kind EXCEPT CASH_OUT.
// Negative amounts are party credits (advances) — callers render them as Credit.
async function windowDebitAdjustments(tenantId, party, from, to, opts = {}) {
    const mode = opts.mode || 'ALL';
    const conds = [`a.approved = true`, `a.scope IN ('APP','BOTH')`,
                   `a.as_of >= $1`, `a.as_of <= $2`];
    if (mode === 'CASH_OUT') conds.push(`a.kind = 'CASH_OUT'`);
    else if (mode === 'OTHERS') conds.push(`a.kind <> 'CASH_OUT'`);
    const params = [from, to];
    if (tenantId != null) { conds.push(`a."tenantId" = $${params.length + 1}`); params.push(tenantId); }
    if (party) { conds.push(`UPPER(BTRIM(a.party)) = UPPER(BTRIM($${params.length + 1}))`); params.push(party); }
    return db.all(
        `SELECT UPPER(BTRIM(a.party)) AS party,
                to_char(a.as_of, 'YYYY-MM-DD') AS date,
                a.kind,
                CAST(a.amount AS NUMERIC) AS amount, a.note
           FROM party_ledger_adjustments a
           WHERE ${conds.join(' AND ')}
           ORDER BY a.as_of, a.party`,
        params
    );
}

// ISS-002 (2026-11-14): printed Old Balance / पुराना बाकी for GET /api/sales/bill.
// The old formula summed raw sales.amount - sales.received over prior bills,
// which dropped the cess column, ignored the receipts journal (Add Cash
// advances) and ignored approved party openings. Canonical identity instead:
//   canonical  = Σ billNet(bills up to & incl. this bill)
//              − Σ receipts(dated ≤ D, against ≤ this bill or standalone)
//              + Σ approved party_ledger_adjustments (as_of ≤ D)
//   prevCredit = canonical − billNet(this bill) + received(this bill)
// so printed old + current credit (netTotal − received) == canonical exactly,
// and the bill's own payment — mirrored into receipts on every write path — is
// never subtracted twice. Payments come from receipts ONLY, never sales.received.
// opts.billId            single-bill form: cutoff id <= billId on date D
// opts.groupIds          multi-bill form (date+party group): all of the party's
//                        rows on D ARE the bill, so the cutoff is date <= D
// opts.groupNet          this bill's own billNet (from the loaded rows)
// opts.groupReceived     this bill's own received (from the loaded rows)
async function billPrevCredit(scope, party, date, opts = {}) {
    const p = [party, date]; // $1 party, $2 date
    const orderOperator = opts.priorOnly ? '<' : '<=';
    const billCut = opts.billId != null
        ? `(s.date < $2 OR (s.date = $2 AND
            COALESCE((SELECT first_sale_id FROM direct_sale_bills WHERE id=s."directBillId"),s.id)
                ${orderOperator} $${p.push(opts.billId)}))`
        : `(s.date < $2 OR (s.date = $2 AND s."directBillId" IS NULL))`;
    let billWhere = `WHERE UPPER(BTRIM(s.party)) = UPPER(BTRIM($1)) AND ${billCut}`;
    if (scope != null) { p.push(scope); billWhere += ` AND s."tenantId" = $${p.length}`; }
    const bills = await db.get(
        `SELECT COALESCE(SUM(${billNetSql('s.')}), 0) AS net FROM sales s ${billWhere}`, p);

    // Linked receipts carry their bill's date, so "dated < D" == "against a prior
    // bill". On date D count only standalone advances (saleId IS NULL — Add Cash)
    // and receipts whose bill is at/before this one; never a later same-day
    // bill's payment (its bill sits outside the canonical cutoff).
    const r = [party, date];
    let rcptCut;
    if (opts.billId != null) {
        rcptCut = `(date < $2 OR (date = $2 AND ("saleId" IS NULL OR COALESCE(
            (SELECT d.first_sale_id FROM sales s JOIN direct_sale_bills d ON d.id=s."directBillId" WHERE s.id=r."saleId"),
            "saleId") ${orderOperator} $${r.push(opts.billId)})))`;
        if (opts.priorOnly) {
            rcptCut += ` AND ("saleId" IS NULL OR NOT ("saleId" = ANY($${r.push(opts.groupIds)}::bigint[])))`;
        }
    } else {
        const ids = (opts.groupIds || []).filter(v => v != null).map(String);
        if (ids.length) {
            const list = ids.map(id => `$${r.push(id)}`).join(',');
            rcptCut = `(date < $2 OR (date = $2 AND ("saleId" IS NULL OR "saleId"::text IN (${list}))))`;
        } else {
            rcptCut = `date < $2`;
        }
    }
    let rcptWhere = `WHERE UPPER(BTRIM(party)) = UPPER(BTRIM($1)) AND ${rcptCut}`;
    if (scope != null) { r.push(scope); rcptWhere += ` AND "tenantId" = $${r.length}`; }
    const receipts = await db.get(
        `SELECT COALESCE(SUM(CAST(NULLIF(amount,'') AS NUMERIC)), 0) AS amt FROM receipts r ${rcptWhere}`, r);

    const adjRows = await openingAdjustments(scope, party, date, { inclusive: true });
    const adj = adjRows.length ? (parseFloat(adjRows[0].opening) || 0) : 0;

    const canonical = (parseFloat(bills ? bills.net : 0) || 0)
        - (parseFloat(receipts ? receipts.amt : 0) || 0)
        + adj;
    return canonical - (parseFloat(opts.groupNet) || 0) + (parseFloat(opts.groupReceived) || 0);
}



app.use(express.json({ limit: '10mb' }));

// ---- FIX (2026-09-23 12:55): desktop-only pages ---------------------------------
// This software is meant for PC/desktop/laptop Browsers only. Any mobile browser
// (phone/tablet) hitting a page gets a completely blank screen — the app must not
// open on phones. Runs BEFORE static serving + auth redirects, so it covers every
// page including /login.html and /. API routes (/api/*) are unaffected.
const MOBILE_UA = /Mobi|Android|iPhone|iPod|BlackBerry|IEMobile|Opera Mini|Silk|PlayBook/i;
app.use((req, res, next) => {
    const isPage = req.path === '/' || /\.html$/i.test(req.path);
    if (isPage) res.vary('User-Agent');
    const userAgent = req.get('User-Agent') || '';
    const androidWorkspace = /^BazaarDiary-Android\/\d+(?:\.\d+)+(?=\s|$)/i.test(userAgent);
    // Android workspace HTML is opt-in. Authorization remains with the existing
    // device, role and tenant guards below and applies to every API request.
    if (isPage && androidWorkspace && process.env.ENABLE_ANDROID_WORKSPACE !== '1') {
        res.set('Cache-Control', 'no-store');
        return res.status(503).type('html').send('<!doctype html><html lang="en"><meta charset="utf-8"><title>Bazaar Diary</title><body><h1>Bazaar Diary</h1><p>The Android workspace has not been enabled yet.</p></body></html>');
    }
    if (isPage && !androidWorkspace && MOBILE_UA.test(userAgent)) {
        res.set('Cache-Control', 'no-store, no-cache, must-revalidate');
        return res.type('html').send('<!DOCTYPE html><html lang="en"><head><meta charset="UTF-8"><title></title></head><body></body></html>');
    }
    next();
});

// Session auth — bcrypt credentials + pg-backed sessions (survive restarts).
const sessionKey = process.env.SESSION_SECRET;
if (!sessionKey) {
    console.error('FATAL: SESSION_SECRET is not set. Add a long random SESSION_SECRET to .env before starting.');
    process.exit(1);
}
auth.attachSession(app, sessionKey, db.pool);

// A request that began before the removal can still save its session. Check
// the binding as well as deleting the saved sessions during revocation.
app.use(async (req, res, next) => {
    const bindingId = req.session.device?.bindingId;
    if (!req.session.user || !bindingId) return next();
    const api = /^\/api(?:\/|$)/i.test(req.path);
    if (!api && req.path !== '/' && !/\.html$|^\/uploads(?:\/|$)/i.test(req.path)) return next();
    if (/^\/api\/auth\/(login|logout)\/?$/i.test(req.path)) return next();
    const active = await db.get("SELECT 1 FROM device_bindings WHERE id = $1 AND status = 'active'", [bindingId]);
    if (active) return next();
    req.session.destroy(error => {
        if (error) return next(error);
        if (api) return res.status(401).json({ error: 'This device is no longer approved.' });
        return res.redirect('/login.html');
    });
});

// ---- Static single-origin serving (every HTML page is guarded except login) ----
const SUPER_ADMIN_PAGES = ['/superAdminDashboard.html', '/businesses.html', '/subscriptionPlans.html', '/createBusiness.html', '/infoBusiness.html',
    '/customers.html', '/subscriptions.html', '/billing.html', '/users.html', '/analytics.html',
    '/notifications.html', '/support.html', '/system.html', '/security.html', '/settings.html',
    '/customerHealth.html', '/migrationReview.html']; // FIX (2026-09-18): Customer Health page (superadmin only)
// Munshi can VIEW masters/data-entry/kisan pages, but never edit-bill/profile.
const MUNSHI_EDIT_PAGES = ['/editBill.html', '/profile.html', '/directSale.html'];
app.use((req, res, next) => {
    if (req.method !== 'GET') return next();
    const htmlPath = req.path.replace(/^\/HTML(?=\/)/i, '').toLowerCase();
    if (req.session.user) {
        const role = req.session.user.role;
        const isHtml = htmlPath.endsWith('.html');
        let blocked = false;
        if (isHtml) {
            if (role === 'munshi' && (SUPER_ADMIN_PAGES.some(page => page.toLowerCase() === htmlPath) || MUNSHI_EDIT_PAGES.some(page => page.toLowerCase() === htmlPath))) blocked = true;
            if (role === 'admin' && SUPER_ADMIN_PAGES.some(page => page.toLowerCase() === htmlPath)) blocked = true;
        }
        if (blocked) return res.redirect('/dashboard.html');
        return next();
    }
    if (htmlPath.endsWith('.html') && htmlPath !== '/login.html') {
        return res.redirect('/login.html');
    }
    next();
});

// ---- Maintenance mode gate (C6): when System > Maintenance Mode is ON, only the
// Super Admin keeps working. Business users get a maintenance page (HTML) or a 503
// (API). /login.html, the maintenance page itself and static assets stay reachable so
// the Super Admin can always log in and switch the flag back off. Flag is read from
// app_settings with a 5s cache so the toggle takes effect almost immediately.
let maintenanceCache = { value: false, at: 0 };
app.use((req, res, next) => {
    (async () => {
        const now = Date.now();
        if (now - maintenanceCache.at > 5000) {
            let row = null;
            try { row = await db.get(`SELECT value FROM app_settings WHERE key = 'maintenanceMode'`); } catch (_) { row = null; }
            maintenanceCache.value = row ? String(row.value) === '1' : false;
            maintenanceCache.at = now;
        }
        if (!maintenanceCache.value) return next();
        const u = req.session && req.session.user;
        if (u && u.role === 'superadmin') return next();
        if (req.path === '/maintenance.html' || req.path === '/login.html' || req.path === '/') return next();
        if (req.path.startsWith('/CSS') || req.path.startsWith('/JS') || req.path.startsWith('/assets') || req.path.startsWith('/HTML')) return next();
        if (req.path.startsWith('/api/auth')) return next();
        if (req.path.startsWith('/api/')) return res.status(503).json({ error: 'System under maintenance. Please try again later.', maintenance: true });
        return res.redirect('/maintenance.html');
    })().catch(next);
});
app.use('/', express.static(path.join(__dirname, 'HTML')));
app.use('/HTML', express.static(path.join(__dirname, 'HTML')));
app.use('/CSS', express.static(path.join(__dirname, 'CSS')));
app.use('/JS', express.static(path.join(__dirname, 'JS')));
app.use('/assets', express.static(path.join(__dirname, 'assets')));

// ---- File Upload Middleware ----
const upload = multer({ dest: 'uploads/' });

// FIX (2026-09-23): all "today"/date writes use IST (the server is in India).
// toISOString() would return the UTC day — wrong for 00:00-05:29 IST.
function istDate(d) { return d.toLocaleDateString('en-CA', { timeZone: 'Asia/Kolkata' }); }
const todayIST = () => istDate(new Date());
app.use('/uploads', express.static('uploads'));

// ---- API guard: every /api route needs a live session, except /api/auth ----
// FIX (2026-09-24): removed the broken "/api/businesses POST" fake-superadmin
// special case. Inside app.use('/api', ...) req.path is mount-relative
// ('/businesses'), so the old condition never matched; business creation is a
// Super Admin page and must use a real session like everything else.
app.use('/api', (req, res, next) => {
    if (req.path.startsWith('/auth')) return next();
    return auth.requireAuth(req, res, next);
});

// Munshi accounts are web-only. Block them on the Android client before any
// data route (including /api/auth/me) can answer. Web requests are untouched.
app.use('/api', (req, res, next) => {
    const user = req.session && req.session.user;
    if (!user || user.role !== 'munshi') return next();
    const client = String(req.get('X-Client') || '').toLowerCase();
    const ua = String(req.get('User-Agent') || '');
    if (client === 'android' || /^BazaarDiary-Android\//i.test(ua)) {
        return res.status(403).json({
            error: 'Munshi accounts cannot use the mobile app. Please use the web portal.',
            code: 'MUNSHI_NOT_ALLOWED'
        });
    }
    next();
});

// RESTORED (2026-11-10): lifecycle and write-guard middlewares back on — the test
// session that disabled them is over, and nothing was ever verified on the backend
// while they were off.
app.use('/api', (req, res, next) => {
    if (req.path.startsWith('/auth') && req.path !== '/auth/me') return next();
    const u = req.session && req.session.user;
    if (!u || u.role === 'superadmin' || !u.businessId) return next();
    Promise.resolve(trial.flipExpiredTrials(u.businessId))
        .then(() => db.get('SELECT status AS st, plan, trashed_at FROM businesses WHERE id = $1', [u.businessId]))
        .then((biz) => {
            const status = !biz || biz.trashed_at ? 'dead' : biz.st;
            if (status === 'dead' || status === 'pending') {
                req.session.destroy(() => {});
                return res.status(401).json({ error: status === 'pending' ? 'Account pending approval. Contact your Super Admin.' : 'Account locked: this business is no longer active.' });
            }
            req.session.lifecycle = { status, plan: normalizePlan(biz.plan) };
            next();
        })
        .catch(next);
});

app.use('/api', (req, res, next) => {
    if (req.path.startsWith('/auth')) return next();
    if (req.method === 'GET' || req.method === 'HEAD' || !req.session.user) return next();
    if (req.session.user.role !== 'superadmin') {
        const lc = req.session.lifecycle || {};
        const status = lc.status || 'active';
        const plan = lc.plan || 'Free';
        if (status !== 'active') {
            return res.status(403).json({ error: 'View-only mode: contact your Super Admin to renew your plan.' });
        }
        if (plan !== 'Paid') {
            return res.status(403).json({ error: 'Free plan: this business is view-only. Contact your Super Admin to upgrade to the Paid plan.' });
        }
    }
    next();
});

app.get('/', (req, res) => res.redirect(req.session.user ? '/dashboard.html' : '/login.html'));

function businessWriteTarget(req) {
    if (!['POST', 'PUT', 'PATCH', 'DELETE'].includes(req.method) || !req.session?.user) return null;
    if (req.session.user.role !== 'superadmin') return req.session.user.businessId || null;
    if (req.path.toLowerCase().startsWith('/api/recycle-bin/')) return null;
    const pathId = /^\/api\/businesses\/(\d+)(?:\/|$)/i.exec(req.path)?.[1];
    return pathId || req.body?.businessId || req.query.businessId || null;
}

const handle = (fn) => (req, res, next) =>
    Promise.resolve().then(() => businessRecycle.withActiveBusiness(businessWriteTarget(req), () => fn(req, res, next))).catch((err) => {
        console.error('[api]', err.message);
        db.run(
            `INSERT INTO error_log (method, path, code, message, stack) VALUES ($1, $2, $3, $4, $5)`,
            [req.method || null, (req.path || '/api').slice(0, 500), Number(err.status) || 500,
             String(err.message || err).slice(0, 2000), String(err.stack || '').slice(0, 4096)]
        ).catch(() => { /* error logging must never crash the response */ });
        res.status(err.status || 500).json({ error: err.message });
    });

function isIfNoneMatch(req, etag) {
    const header = req.get('If-None-Match');
    if (!header) return false;
    return header.split(',').some((value) => {
        const v = value.trim();
        return v === '*' || v === etag || v === `W/${etag}`;
    });
}

app.get('/api/mobile/snapshot/meta', handle(async (req, res) => {
    const user = req.session.user;
    if (user.role !== 'admin') {
        return res.status(403).json({ error: 'Mobile snapshots are available to admin accounts only.' });
    }
    const meta = await mobileSnapshot.ensureSnapshot(user.businessId, {
        maxAgeMs: mobileSnapshot.DEFAULT_MAX_AGE_MS
    });
    res.set('Cache-Control', 'private, max-age=0, must-revalidate');
    res.json(meta);
}));

app.get('/api/mobile/snapshot', handle(async (req, res, next) => {
    const user = req.session.user;
    if (user.role !== 'admin') {
        return res.status(403).json({ error: 'Mobile snapshots are available to admin accounts only.' });
    }
    const meta = await mobileSnapshot.ensureSnapshot(user.businessId, {
        maxAgeMs: mobileSnapshot.DEFAULT_MAX_AGE_MS
    });
    const file = await mobileSnapshot.getSnapshotFile(user.businessId);
    const size = fs.statSync(file).size;
    res.set('ETag', meta.etag);
    res.set('Cache-Control', 'private, max-age=0, must-revalidate');
    res.set('Vary', 'Cookie');
    if (isIfNoneMatch(req, meta.etag)) return res.status(304).end();

    res.set('Content-Type', 'application/json; charset=utf-8');
    res.set('Content-Encoding', 'gzip');
    res.set('Content-Length', String(size));
    const stream = fs.createReadStream(file);
    stream.on('error', (err) => {
        if (!res.headersSent) return next(err);
        res.destroy(err);
    });
    stream.pipe(res);
}));

// FIX (2026-09-26): transliteration logic extracted to lib/hindi-translate.js
// so scripts/backfill-party-hindi.js reuses the exact same provider pair and
// chooseTranslation conjunct heuristic — backfilled data and the Party Masters
// UI stay identical.
const { translateToHindi } = require('./lib/hindi-translate');
// Party-name Hindi conversion (approval popup) reuses the backfill core so the
// CLI script and this endpoint can never drift apart.
const { run: backfillHindi } = require('./scripts/backfill-party-hindi');

app.post('/api/translate', handle(async (req, res) => {
    const text = typeof req.body?.text === 'string' ? req.body.text.trim() : '';
    if (!text) return res.status(400).json({ error: 'text is required' });
    if (text.length > 500) return res.status(400).json({ error: 'text must be 500 characters or fewer' });
    const apiKey = process.env.GOOGLE_TRANSLATE_API_KEY;
    if (!apiKey) return res.status(500).json({ error: 'Translation service is not configured' });

    try {
        return res.json(await translateToHindi(text, apiKey));
    } catch (e) {
        // translateToHindi() tags its own errors (500 not-configured, 502 provider
        // down); honour them so the client can tell "restart the server" apart
        // from "Google is unreachable". Everything else stays a 502.
        if (!e.status) console.error('Translation failed:', e);
        else console.error(`[translate] ${e.status} for "${text}":`, e.message);
        return res.status(e.status || 502).json({ error: e.message || 'Translation service unavailable' });
    }
}));

// ---- Multi-tenant helpers (SaaS from day 1) ----
// Read scope: SuperAdmin sees the aggregate across Businesses; Admin/Munshi see only
// their own Business rows. Write tenant: explicit for SuperAdmin, auto for the rest.
function tenantScope(user) {
    return auth.tenantScope(user);
}
function tenantIdFor(req) {
    const scope = tenantScope(req.session.user);
    return scope == null ? (Number(req.body && req.body.businessId) || 1) : scope;
}

// FIX (2026-11-10): Option-1 business picker. SuperAdmin writes MUST name a real,
// active business — the silent tenant-1 fallback is gone for every money route
// that uses this. Admin/Munshi: session business always wins; body/query
// businessId is ignored (tenant isolation). Accepts businessId from body OR
// query so callers never have to reshape payloads.
async function resolveWriteTenantId(req) {
    const scope = tenantScope(req.session.user);
    if (scope != null) return scope;
    const raw = (req.body && req.body.businessId !== undefined)
        ? req.body.businessId : (req.query || {}).businessId;
    const bid = Number(raw);
    if (!Number.isInteger(bid) || bid <= 0) {
        throw Object.assign(new Error('Select a business before saving entries.'), { status: 400 });
    }
    const biz = await db.get('SELECT status FROM businesses WHERE id = $1 AND trashed_at IS NULL', [bid]);
    if (!biz || biz.status !== 'active') {
        throw Object.assign(new Error('Selected business is not active.'), { status: 400 });
    }
    return bid;
}

// Optional read filter: superadmin + ?businessId=N (validated) narrows a GET to
// one firm; without the param the aggregate view is unchanged.
async function resolveReadScope(req) {
    const scope = tenantScope(req.session.user);
    if (scope != null) return scope;
    const q = req.query || {};
    if (q.businessId === undefined || q.businessId === '') return null;
    const bid = Number(q.businessId);
    if (!Number.isInteger(bid) || bid <= 0) return null;
    const biz = await db.get('SELECT id, trashed_at FROM businesses WHERE id = $1', [bid]);
    if (biz?.trashed_at) throw Object.assign(new Error('This firm is in the Recycle Bin.'), { status: 409 });
    return biz ? bid : null;
}

// Optional safety cap for the mobile client: ?limit=N. Without the param the
// legacy full response is unchanged, so the web pages keep working exactly as
// before. 1..5000, default 1000 when the param is present but unparseable.
const LEDGER_ROW_CAP = 5000;
function ledgerLimit(req) {
    if (req.query.limit === undefined) return null;
    const n = parseInt(req.query.limit, 10);
    if (!Number.isFinite(n)) return 1000;
    return Math.min(LEDGER_ROW_CAP, Math.max(1, n));
}

// Every tenant's container catalog must always carry the bag-type brands
// ("Plastic Bag", "Bori"). Idempotent; safe to call on company/container creation.
const BAG_CONTAINER_BRANDS = ['Plastic Bag', 'Bori'];
async function ensureBagContainerBrands(queryable, tenantId) {
    if (tenantId == null) return;
    await queryable.query(
        `INSERT INTO container_masters ("brandName", description, "tenantId")
         SELECT b.brandName, '', $1
         FROM (VALUES ${BAG_CONTAINER_BRANDS.map((_, i) => `($${i + 2})`).join(', ')}) AS b(brandName)
         WHERE NOT EXISTS (
             SELECT 1 FROM container_masters cm
             WHERE cm."tenantId" = $1
               AND lower(trim(cm."brandName")) = lower(b.brandName)
         )`,
        [tenantId, ...BAG_CONTAINER_BRANDS]
    );
}

// Normalizes a tenant's enabled Modules Permissions ('sales' / 'kisan') with NO
// implicit default — stores exactly what the Super Admin picked. Both the CREATE
// and EDIT business routes reject an empty selection with a 400 so a tenant can
// never exist without at least one enabled module.
function normalizeModules(v) {
    const set = new Set();
    let arr = Array.isArray(v) ? v : [];
    if (!Array.isArray(v) && typeof v === 'string') {
        const t = v.trim();
        if (t.startsWith('[')) {
            try { const p = JSON.parse(t); if (Array.isArray(p)) arr = p; } catch (_) { /* keep [] */ }
        } else if (t === 'sales' || t === 'kisan') {
            arr = [t];
        }
    }
    for (const m of arr) {
        const s = String(m);
        if (s === 'sales' || s === 'kisan') set.add(s);
    }
    return JSON.stringify([...set]);
}

// Gate a route group behind an enabled module (Super Admin always bypasses).
const requireModule = (moduleName) => (req, res, next) => {
    const u = req.session && req.session.user;
    if (!u) return res.status(401).json({ error: 'Authentication required' });
    if (u.role === 'superadmin') return next();
    db.get('SELECT modules FROM businesses WHERE id = $1', [u.businessId])
        .then((biz) => {
            const mods = (biz && biz.modules) || [];
            if (Array.isArray(mods) && mods.includes(moduleName)) return next();
            return res.status(403).json({ error: 'Module is not enabled for this business. Contact your Super Admin.' });
        })
        .catch(() => res.status(500).json({ error: 'Could not verify module access' }));
};

// ---- Subscription plan model (B2) ----
// Exactly two plans: 'Free' (Active but view-only) and 'Paid' (full CRUD, amount set
// manually by the Super Admin). Free is the safe default for unknown values.
function normalizePlan(v) {
    return String(v || '').toLowerCase() === 'paid' ? 'Paid' : 'Free';
}

function isNumericAmount(v) {
    if (v === undefined || v === null || String(v).trim() === '') return false;
    return !Number.isNaN(Number(String(v).replace(/,/g, '')));
}

// Plan end-date resolution: an explicit `endsOn` (ISO yyyy-mm-dd) wins; otherwise a
// valid trialDays preset (7/15/30/90/180/365) computes (baseDate || today) + period,
// calendar-correct (30/90/180/365 = whole months, 7/15 = plain days). Blank or past
// dates → null (no end date = never auto-expires).
function resolvePlanEndsOn(trialDays, endsOn, baseDate) {
    if (endsOn && /^\d{4}-\d{2}-\d{2}$/.test(String(endsOn))) {
        const today = new Date();
        today.setHours(0, 0, 0, 0);
        const d = new Date(String(endsOn) + 'T00:00:00');
        if (!Number.isNaN(d.getTime()) && d >= today) return String(endsOn);
        return null;
    }
    if (trialDays !== undefined && trialDays !== null && trialDays !== '' && trialDays !== 'No trial') {
        const n = parseInt(trialDays, 10);
        if (n && trial.TRIAL_DAYS.includes(n)) {
            if (baseDate && /^\d{4}-\d{2}-\d{2}$/.test(String(baseDate))) {
                const end = trial.addTrialPeriod(baseDate, n);
                if (end) return end;
            }
            return trial.trialEndDate(n);
        }
    }
    return null;
}

// Normalize DATE values (JS Date or ISO text) to 'YYYY-MM-DD' (or null) for comparisons.
function dateStr(v) {
    if (!v) return null;
    if (v instanceof Date) {
        const y = v.getFullYear();
        const m = String(v.getMonth() + 1).padStart(2, '0');
        const d = String(v.getDate()).padStart(2, '0');
        return `${y}-${m}-${d}`;
    }
    const s = String(v);
    const m = /^(\d{4})-(\d{2})-(\d{2})/.exec(s);
    return m ? `${m[1]}-${m[2]}-${m[3]}` : null;
}

// Validated plan + amount for create/update. Returns { plan, planAmount } or
// { error } (caller returns 400 with the message).
function planInput(body, existing) {
    const plan = normalizePlan(body.plan !== undefined ? body.plan : (existing ? existing.plan : 'Free'));
    let amount = body.planAmount;
    if (amount === undefined || amount === null || String(amount).trim() === '') {
        amount = existing && existing.plan_amount != null ? String(existing.plan_amount).trim() : '';
    } else {
        if (!isNumericAmount(amount)) return { error: 'Plan amount must be a number' };
        amount = String(amount).replace(/,/g, '').trim();
    }
    if (plan === 'Paid' && !amount) return { error: 'The Paid plan requires a plan amount' };
    if (plan === 'Free') amount = '';
    return { plan, planAmount: amount };
}

// JSON columns come back as ::text so the wire format is byte-identical to the
// old sqlite (TEXT) API — the frontend's JSON.parse calls keep working.
const PURCHASE_COLS = 'id, date, party, item, container, bags, weight, rate, amount, balance, paid, credit, "containerData"::text AS "containerData", "initialBags"::text AS "initialBags", "initialWeight"::text AS "initialWeight"';
const SALE_COLS = 'id, date, party, item, bags, weight, rate, amount, received, expenses, cess, "containerData"::text AS "containerData", "purchaseId", "billNo", "directBillId", ' + billNetSql() + ' AS "billNet"';
const KISAN_COLS = 'id, "entryNo", date, "partyCode", "kisanName", "itemsData"::text AS "itemsData", "adatAmount", "hamaliAmount", "otherCharges", "grandTotal", "amountGiven", "creditBalance", "postageAmount", "freightAmount", "railFreightAmount", "cashAmount", "paymentMode", remarks';

// ==========================================
// SERVER-CANONICAL SALE BILL NUMBERS (SP)
// Single source of truth — the frontend no longer computes FY/sequence.
// Mirrors the retired client rule exactly: FY = Apr–Mar, order = (date, id),
// sequence -> 'SP' + YYYY + '-' + chr(65 + (seq-1)/9999) + '-' + pad4((seq-1)%9999+1).
// Blocks are 9,999: A-0001..A-9999, then B-0001 (no A-10000).
// scope == null covers ALL tenants (superadmin); otherwise one tenant's rows.
// ==========================================
// FIX (2026-09-26): the bill-number map is recomputed per request, which is a
// ~217 ms window-scan over every sale row. Memoize per tenant with a 30 s TTL and
// explicitly drop the cache on any sale write (batch/bill/:id) so displayed numbers
// stay immediately correct after a save. Serial-invariant: bill numbers are derived
// only from (date, id), so a cached map never changes for the SAME data.
const BILL_NO_TTL = 30000;
const billNoMemo = new Map(); // key -> { at, map }
async function buildSaleBillNoMap(scope) {
    const key = scope == null ? 'SA' : 'T' + scope;
    const now = Date.now();
    const hit = billNoMemo.get(key);
    if (hit && now - hit.at < BILL_NO_TTL) return hit.map;
    const map = await computeSaleBillNoMap(scope);
    // simple cap — never grows past 20 entries whatever the tenant rotation
    if (billNoMemo.size >= 20) billNoMemo.clear();
    billNoMemo.set(key, { at: now, map });
    return map;
}
function invalidateBillNoMemo() {
    billNoMemo.clear();
}

async function computeSaleBillNoMap(scope) {
    const where = scope == null ? '' : 'WHERE "tenantId" = $1';
    const params = scope == null ? [] : [scope];
    const rows = await db.all(
        `WITH source AS (
             SELECT id, date, "billNo", "tenantId", false AS removed FROM sales ${where}
             UNION ALL
             SELECT id, date, "billNo", "tenantId", true AS removed FROM deleted_sale_bill_numbers ${where}
         ), numbered AS (
             SELECT id,
                    removed,
                    "billNo" AS existing_no,
                    EXTRACT(YEAR FROM (CASE WHEN date ~ '^[0-9]{4}-[0-9]{2}-[0-9]{2}$' THEN date::date END))::int
                        - (CASE WHEN EXTRACT(MONTH FROM (CASE WHEN date ~ '^[0-9]{4}-[0-9]{2}-[0-9]{2}$' THEN date::date END))::int < 4 THEN 1 ELSE 0 END) AS fy,
                    SUM(CASE WHEN COALESCE("billNo", '') = '' THEN 1 ELSE 0 END) OVER (
                        PARTITION BY EXTRACT(YEAR FROM (CASE WHEN date ~ '^[0-9]{4}-[0-9]{2}-[0-9]{2}$' THEN date::date END))::int
                            - (CASE WHEN EXTRACT(MONTH FROM (CASE WHEN date ~ '^[0-9]{4}-[0-9]{2}-[0-9]{2}$' THEN date::date END))::int < 4 THEN 1 ELSE 0 END)
                        ORDER BY date ASC, id ASC
                        ROWS BETWEEN UNBOUNDED PRECEDING AND CURRENT ROW
                    ) AS rn
             FROM source
         )
         SELECT id,
                COALESCE(NULLIF(existing_no, ''), 'SP' || LPAD((fy % 100)::text, 2, '0') ||
                LPAD(((fy + 1) % 100)::text, 2, '0') ||
                '-' || CHR(65 + ((rn - 1) / 9999)::int) ||
                '-' || LPAD((((rn - 1) % 9999) + 1)::text, 4, '0')) AS "billNo"
         FROM numbered WHERE NOT removed`,
        params
    );
    const map = new Map();
    for (const r of rows) map.set(r.id, r.billNo);
    return map;
}

// FIX (2026-09-17): Option B — receipts = payments ka single source of truth (SSOT).
// Ye helper ek sale row ke received ko receipts journal mein ek dated event ki tarah
// likhta hai. q = transaction ka query fn, jaise (t,p) => client.query(t,p).
// amount negative bhi ho sakta hai (received ghatne par 'adjustment').
async function insertSaleReceipt(q, { saleId, date, party, amount, type, mode, tenantId }) {
    const amt = Number(amount) || 0;
    if (!amt) return;
    await q(
        `INSERT INTO receipts (date, party, amount, "saleId", type, mode, "tenantId")
         VALUES ($1,$2,$3,$4,$5,$6,$7)`,
        [
            date || todayIST(),
            party,
            amt.toFixed(2),
            saleId != null ? saleId : null,
            type || 'payment',
            mode || null,
            tenantId != null ? tenantId : 1
        ]
    );
}

// Async error guard so a rejected promise never silently kills the process.
process.on('unhandledRejection', (reason) => {
    console.error('UNHANDLED REJECTION:', reason && reason.message ? reason.message : reason);
});

app.use('/api/auth', authRoutes(db));

// ==========================================
// 0. DATABASE BOOTSTRAP
// ==========================================
db.ensureSchema()
    .then(() => db.assertAuditSchema())
    .then(() => {
        console.log('✅ Connected to AgriTrade PostgreSQL database.');
        sweepOrphanUploads();
        app.listen(PORT, () => console.log(`Production API Server running on http://localhost:${PORT}`));
        push.scheduleDailyPush(db, todayIST).catch(e => console.warn('[push] schedule init failed:', e.message));
        // Trial expiry sweep: once at startup + every 24h so overdue trials flip to
        // 'expired' even if nobody logs in. Lazy flips still cover login/read/write.
        // Resume any queued legacy-migration jobs left from a restart (2026-09-24).
        resumeMigrationJobs().catch(e => console.error('[migration] resume error', e.message));
        recoverHindiConversions();
        trial.flipExpiredTrials()
            .then((n) => { if (n > 0) console.log('[trial] startup sweep expired ' + n + ' trial(s).'); })
            .catch((e) => console.error('[trial] startup sweep error:', e.message));
        setInterval(() => {
            trial.flipExpiredTrials()
                .then((n) => { if (n > 0) console.log('[trial] daily sweep expired ' + n + ' trial(s).'); })
                .catch((e) => console.error('[trial] daily sweep error:', e.message));
        }, 24 * 60 * 60 * 1000);
    })
    .catch((err) => {
        console.error('Database init failed: ' + err.message);
        process.exit(1);
    });

// ==========================================
// 1. ITEM & PARTY MASTERS APIs
// ==========================================

app.get('/api/items', handle(async (req, res) => {
    const scope = await resolveReadScope(req);
    const rows = scope == null
        ? await db.all('SELECT * FROM items ORDER BY id DESC')
        : await db.all('SELECT * FROM items WHERE "tenantId" = $1 ORDER BY id DESC', [scope]);
    res.json(rows || []);
}));

app.post('/api/items', handle(async (req, res) => {
    const r = await db.run(
        `INSERT INTO items (name, category, description, "hindiName", "tenantId") VALUES ($1, $2, $3, $4, $5) RETURNING id`,
        [req.body.name, req.body.category, req.body.description || '', req.body.hindiName || '', tenantIdFor(req)]
    );
    res.json({ id: r.rows[0].id });
}));

app.put('/api/items/:id', handle(async (req, res) => {
    const scope = tenantScope(req.session.user);
    const query = scope == null
        ? `UPDATE items SET name=$1, category=$2, description=$3, "hindiName"=$4 WHERE id=$5`
        : `UPDATE items SET name=$1, category=$2, description=$3, "hindiName"=$4 WHERE id=$5 AND "tenantId"=$6`;
    const params = scope == null
        ? [req.body.name, req.body.category, req.body.description || '', req.body.hindiName || '', req.params.id]
        : [req.body.name, req.body.category, req.body.description || '', req.body.hindiName || '', req.params.id, scope];
    await db.run(query, params);
    res.json({ message: "Updated" });
}));

app.delete('/api/items/:id', handle(async (req, res) => {
    const scope = tenantScope(req.session.user);
    const query = scope == null
        ? `DELETE FROM items WHERE id = $1`
        : `DELETE FROM items WHERE id = $1 AND "tenantId" = $2`;
    const params = scope == null ? [req.params.id] : [req.params.id, scope];
    await db.run(query, params);
    res.json({ message: "Deleted" });
}));

app.get('/api/parties', handle(async (req, res) => {
    const scope = await resolveReadScope(req);
    const rows = scope == null
        ? await db.all('SELECT * FROM parties ORDER BY id DESC')
        : await db.all('SELECT * FROM parties WHERE "tenantId" = $1 ORDER BY id DESC', [scope]);
    res.json(rows || []);
}));

app.post('/api/parties', handle(async (req, res) => {
    const tid = tenantIdFor(req);
    const hasOpening = req.body.opening !== undefined && req.body.opening !== null && req.body.opening !== '';
    const opening = hasOpening ? Number(req.body.opening) : 0;
    if (hasOpening && !Number.isFinite(opening)) {
        return res.status(400).json({ error: 'Opening balance must be a number' });
    }
    const today = new Date().toISOString().slice(0, 10);
    let asOf = req.body.openingAsOf || new Date(Date.now() - 86400000).toISOString().slice(0, 10);
    if (!/^\d{4}-\d{2}-\d{2}$/.test(asOf) || asOf > today) {
        return res.status(400).json({ error: 'Opening "as on" date must be YYYY-MM-DD and not in the future' });
    }
    const out = await db.withTransaction(async client => {
        const r = await client.query(
            `INSERT INTO parties (name, mobile, address, email, gstin, description, "hindiName", "tenantId")
             VALUES ($1, $2, $3, $4, $5, $6, $7, $8) RETURNING id`,
            [req.body.name, req.body.mobile || '', req.body.address || '', req.body.email || '', req.body.gstin || '', req.body.description || '', req.body.hindiName || '', tid]
        );
        let adjustmentId = null;
        if (Math.abs(opening) >= 0.01) {
            const a = await client.query(
                `INSERT INTO party_ledger_adjustments (party, amount, as_of, kind, scope, note, approved, "tenantId")
                 VALUES ($1, $2, $3, 'NEW_PARTY_OPENING', 'BOTH', $4, true, $5) RETURNING id`,
                [req.body.name, opening, asOf, 'Entered at party onboarding', tid]
            );
            adjustmentId = a.rows[0].id;
        }
        return { id: r.rows[0].id, adjustmentId };
    });
    res.json({ id: out.id, opening: Math.abs(opening) >= 0.01 ? opening : null, openingAsOf: out.adjustmentId ? asOf : null, adjustmentId: out.adjustmentId });
}));

app.put('/api/parties/:id', handle(async (req, res) => {
    const scope = tenantScope(req.session.user);
    const newName = String(req.body.name || '').trim();
    const query = scope == null
        ? `UPDATE parties SET name=$1, mobile=$2, address=$3, email=$4, gstin=$5, "hindiName"=$6 WHERE id=$7`
        : `UPDATE parties SET name=$1, mobile=$2, address=$3, email=$4, gstin=$5, "hindiName"=$6 WHERE id=$7 AND "tenantId"=$8`;
    const params = scope == null
        ? [req.body.name, req.body.mobile || '', req.body.address || '', req.body.email || '', req.body.gstin || '', req.body.hindiName || '', req.params.id]
        : [req.body.name, req.body.mobile || '', req.body.address || '', req.body.email || '', req.body.gstin || '', req.body.hindiName || '', req.params.id, scope];

    const ex = scope == null
        ? await db.get('SELECT name FROM parties WHERE id = $1', [req.params.id])
        : await db.get('SELECT name FROM parties WHERE id = $1 AND "tenantId" = $2', [req.params.id, scope]);
    const oldName = ex ? String(ex.name || '').trim() : '';

    await db.withTransaction(async (client) => {
        const q = (text, p) => client.query(text, p);
        await q(query, params);
        // FIX (2026-11-09): Renaming a party in Party Masters — every party-keyed
        // store follows the new name (exact trim-trim match), otherwise debit,
        // credit, openings and container balances split across two identities.
        // purchase_invoices keys on `supplier`, party_aliases on alias/canonical.
        if (oldName && newName && oldName.toUpperCase() !== newName.toUpperCase()) {
            for (const table of ['sales', 'purchases', 'receipts', 'containers', 'party_ledger_adjustments']) {
                if (scope == null) {
                    await q(`UPDATE ${table} SET party = $1 WHERE UPPER(BTRIM(party)) = UPPER(BTRIM($2))`, [req.body.name, oldName]);
                } else {
                    await q(`UPDATE ${table} SET party = $1 WHERE UPPER(BTRIM(party)) = UPPER(BTRIM($2)) AND "tenantId" = $3`, [req.body.name, oldName, scope]);
                }
            }
        }
    });
    res.json({ message: "Updated" });
}));

app.delete('/api/parties/:id', handle(async (req, res) => {
    const scope = tenantScope(req.session.user);
    const query = scope == null
        ? `DELETE FROM parties WHERE id = $1`
        : `DELETE FROM parties WHERE id = $1 AND "tenantId" = $2`;
    const params = scope == null ? [req.params.id] : [req.params.id, scope];
    await db.run(query, params);
    res.json({ message: "Deleted" });
}));

// ==========================================
// 2. CONTAINER APIs
// ==========================================
app.get('/api/container-masters', handle(async (req, res) => {
    const scope = await resolveReadScope(req);
    const rows = scope == null
        ? await db.all('SELECT * FROM container_masters ORDER BY id DESC')
        : await db.all('SELECT * FROM container_masters WHERE "tenantId" = $1 ORDER BY id DESC', [scope]);
    res.json(rows || []);
}));

app.post('/api/container-masters', handle(async (req, res) => {
    const tid = tenantIdFor(req);
    const r = await db.run(
        `INSERT INTO container_masters ("brandName", description, "tenantId") VALUES ($1, $2, $3) RETURNING id`,
        [req.body.brandName, req.body.description || '', tid]
    );
    await ensureBagContainerBrands(db, tid);
    res.json({ id: r.rows[0].id });
}));

app.put('/api/container-masters/:id', handle(async (req, res) => {
    const scope = tenantScope(req.session.user);
    const query = scope == null
        ? `UPDATE container_masters SET "brandName"=$1, description=$2 WHERE id=$3`
        : `UPDATE container_masters SET "brandName"=$1, description=$2 WHERE id=$3 AND "tenantId"=$4`;
    const params = scope == null
        ? [req.body.brandName, req.body.description || '', req.params.id]
        : [req.body.brandName, req.body.description || '', req.params.id, scope];
    await db.run(query, params);
    res.json({ message: "Updated" });
}));

app.delete('/api/container-masters/:id', handle(async (req, res) => {
    const scope = tenantScope(req.session.user);
    const query = scope == null
        ? `DELETE FROM container_masters WHERE id = $1`
        : `DELETE FROM container_masters WHERE id = $1 AND "tenantId" = $2`;
    const params = scope == null ? [req.params.id] : [req.params.id, scope];
    await db.run(query, params);
    res.json({ message: "Deleted" });
}));

// ==========================================
// 3. PURCHASE & SALE BATCH APIs
// ==========================================

app.get('/api/purchases', handle(async (req, res) => {
    const scope = await resolveReadScope(req);
    // ?live=1 → only unsold lots (balance > 0). Used by Purchase/Sale for the live
    // pending-purchases list; keeps the payload at ~6.8k rows for tenant 20 to ~window.
    const live = req.query.live === '1';
    let rows;
    if (scope == null) {
        rows = await db.all(
            live
                ? `SELECT ${PURCHASE_COLS} FROM purchases WHERE balance ~ '^[0-9]+(\\.[0-9]+)?$' AND balance::numeric > 0 ORDER BY id ASC`
                : `SELECT ${PURCHASE_COLS} FROM purchases ORDER BY id ASC`
        );
    } else {
        rows = await db.all(
            live
                ? `SELECT ${PURCHASE_COLS} FROM purchases WHERE "tenantId" = $1 AND balance ~ '^[0-9]+(\\.[0-9]+)?$' AND balance::numeric > 0 ORDER BY id ASC`
                : `SELECT ${PURCHASE_COLS} FROM purchases WHERE "tenantId" = $1 ORDER BY id ASC`,
            [scope]
        );
    }
    res.json(rows || []);
}));

// Compatibility for older clients: the sale transaction owns stock now.
app.put('/api/purchases/update-balances', requireModule('sales'), handle(async (req, res) => {
    if (!Array.isArray(req.body) || !req.body.length) return res.json({ message: 'Balances are managed by sales' });
    const tenantId = await resolveWriteTenantId(req);
    const ids = [...new Set(req.body.map(row => purchaseStockId(row.id)))];
    const rows = await db.all('SELECT id FROM purchases WHERE "tenantId" = $1 AND id = ANY($2::bigint[])', [tenantId, ids]);
    if (rows.length !== ids.length) throw Object.assign(new Error('Purchase not found in the selected business.'), { status: 404 });
    res.json({ message: 'Balances are managed by sales' });
}));

app.post('/api/purchases/batch', requireModule('sales'), handle(async (req, res) => {
    if (!Array.isArray(req.body) || req.body.length === 0) {
        return res.json({ message: "Purchases saved successfully" });
    }
    // FIX (2026-11-10): backend trust-boundary mirror of the sales convention guard —
    // a forged client can no longer inject junk amounts, blank parties, or a
    // businessId that does not exist. Server-side only; the UI can say anything.
    const tenantId = await resolveWriteTenantId(req);
    const badPurchase = (party, item, m) => { throw Object.assign(
        new Error(`Purchase line "${party || '(blank)'}" / "${item || '(blank)'}": ${m}`), { status: 400 }); };
    for (const r of req.body) {
        const party = String(r.party || '').trim();
        const item = String(r.item || '').trim();
        const pDate = String(r.date || '').slice(0, 10);
        if (!/^\d{4}-\d{2}-\d{2}$/.test(pDate)) badPurchase(party, item, 'a valid date is required.');
        if (!party || !item) badPurchase(party, item, 'blank lines cannot be saved — party and item are required.');
        const container = String(r.container || '').trim();
        const isBags = !['', 'no'].includes(container.toLowerCase());
        const rate = parseFloat(r.rate);
        const qty = (isBags ? parseFloat(r.bags) : parseFloat(r.weight)) || 0;
        const amount = parseFloat(r.amount);
        const balance = parseFloat(r.balance) || 0;
        const qtyName = isBags ? 'Bag' : 'KG';
        if (!Number.isFinite(rate) || rate < 0) badPurchase(party, item, 'rate must be 0 or more.');
        if (!(qty > 0)) badPurchase(party, item, `enter a ${qtyName} quantity — it cannot be 0.`);
        if (!Number.isFinite(amount) || amount < 0) badPurchase(party, item, 'amount must be 0.00 or more.');
        if (Math.abs(amount - (qty * rate)) >= 0.01) {
            badPurchase(party, item, `amount ${amount.toFixed(2)} does not match ${qty} x ${rate}.`);
        }
        if (!(balance >= 0 && balance <= qty)) badPurchase(party, item, `balance must be between 0 and ${qty}.`);
    }
    await db.withTransaction(async (client) => {
        const rows = req.body.map((r) => [
            r.date, r.party, r.item, r.container || '', r.bags, r.weight, r.rate, r.amount, r.balance,
            r.bags, r.weight, db.toJsonb(r.containerData), tenantId
        ]);
        const flat = rows.flat();
        const values = rows.map((_, i) => `($${i * 13 + 1},$${i * 13 + 2},$${i * 13 + 3},$${i * 13 + 4},$${i * 13 + 5},$${i * 13 + 6},$${i * 13 + 7},$${i * 13 + 8},$${i * 13 + 9},$${i * 13 + 10},$${i * 13 + 11},$${i * 13 + 12},$${i * 13 + 13})`).join(',');
        await client.query(
            `INSERT INTO purchases (date, party, item, container, bags, weight, rate, amount, balance, "initialBags", "initialWeight", "containerData", "tenantId") VALUES ${values}`,
            flat
        );
    });
    res.json({ message: "Purchases saved successfully" });
}));

const CORRECTION_PURCHASE_FIELDS = ['date','party','item','container','bags','weight','rate','amount','balance','initialBags','initialWeight','containerData'];
const CORRECTION_SALE_FIELDS = ['date','party','item','bags','weight','rate','amount','expenses','received','cess','containerData','purchaseId'];
function checkTradeCorrection(expected, current, fields) {
    if (expected == null) return;
    const equal = (a, b, key) => key === 'containerData'
        ? require('node:util').isDeepStrictEqual(db.parseJson(a) || null, db.parseJson(b) || null)
        : String(a ?? '') === String(b ?? '');
    if (typeof expected !== 'object' || fields.some(key => !Object.hasOwn(expected, key) || !equal(expected[key], current[key], key))) {
        throw stockError('This entry changed since you opened it. Refresh and review the latest values.');
    }
}
app.get('/api/trade/correction-capabilities', requireModule('sales'), (_req, res) => res.json({ tradeCorrections: true }));

app.put('/api/purchases/:id', requireModule('sales'), handle(async (req, res) => {
    // FIX (2026-11-10): no silent zero-clobber (missing fields used to become 0/"" and
    // corrupt the lot), and amount identity is enforced (amount = qty x rate).
    // Superadmin edits are pinned to the picked business instead of every tenant.
    const tenantId = await resolveWriteTenantId(req);
    const party = String(req.body.party || '').trim();
    const item = String(req.body.item || '').trim();
    const container = String(req.body.container || '').trim();
    const isBags = !['', 'no'].includes(container.toLowerCase());
    const rate = parseFloat(req.body.rate);
    const qty = (isBags ? parseFloat(req.body.bags) : parseFloat(req.body.weight)) || 0;
    const amount = parseFloat(req.body.amount);
    const balance = parseFloat(req.body.balance) || 0;
    const pDate = String(req.body.date || '').slice(0, 10);
    if (!/^\d{4}-\d{2}-\d{2}$/.test(pDate) || !party || !item) {
        return res.status(400).json({ error: 'Purchase edit: a valid date, party and item are required and cannot be blank.' });
    }
    if (!Number.isFinite(rate) || rate < 0 || !(qty > 0) || !Number.isFinite(amount) || amount < 0 ||
        Math.abs(amount - (qty * rate)) >= 0.01 || !(balance >= 0 && balance <= qty)) {
        return res.status(400).json({ error: 'Purchase edit: rate/amount must be 0 or more, quantity must be positive, and amount = qty x rate (balance within 0..qty).' });
    }
    await db.withTransaction(async client => {
        const [lot] = await lockStockPurchases(client, [req.params.id], tenantId);
        checkTradeCorrection(req.body.expected, lot.row, CORRECTION_PURCHASE_FIELDS);
        const unit = isBags ? 'bags' : 'weight';
        if (lot.linked && lot.unit !== unit) throw stockError('The billing unit cannot change once sales are linked.');
        if (lot.linked && qty + 0.000001 < lot.sold) throw stockError('Purchase quantity cannot be below the quantity already sold.');
        const remaining = lot.closed ? 0 : lot.linked ? qty - lot.sold : balance;
        const containerData = db.parseJson(db.toJsonb(req.body.containerData)) || {};
        if (lot.closed) containerData.wasteCleared = true;
        await client.query(
            `UPDATE purchases SET date=$1, party=$2, item=$3, container=$4, bags=$5, weight=$6, rate=$7,
              amount=$8, balance=$9, "initialBags"=$5, "initialWeight"=$6, "containerData"=$10
              WHERE id=$11 AND "tenantId"=$12`,
            [pDate, party, item, container, req.body.bags || '0', req.body.weight || '0.00',
                String(rate), String(amount), formatStock(remaining, unit), db.toJsonb(containerData), lot.id, tenantId]
        );
    });

    res.json({ message: "Purchase Updated successfully" });
}));

app.delete('/api/purchases/:id', requireModule('sales'), handle(async (req, res) => {
    const tenantId = await resolveWriteTenantId(req);
    await db.withTransaction(async client => {
        const [lot] = await lockStockPurchases(client, [req.params.id], tenantId);
        if (lot.linked) throw stockError('This purchase has saved sales. Delete the linked sales first, or use Clear Waste to write off remaining stock.');
        await client.query('DELETE FROM purchases WHERE id = $1 AND "tenantId" = $2', [lot.id, tenantId]);
    });
    res.json({ message: 'Purchase Deleted successfully' });
}));

// Preserve the original cost when writing off the remaining stock.
app.post('/api/purchases/:id/clear-waste', requireModule('sales'), handle(async (req, res) => {
    const tenantId = await resolveWriteTenantId(req);
    const result = await db.withTransaction(async client => {
        const [lot] = await lockStockPurchases(client, [req.params.id], tenantId);
        checkTradeCorrection(req.body?.expected, lot.row, CORRECTION_PURCHASE_FIELDS);
        if (req.body?.expected && !(Number(lot.row.balance) > 0)) throw stockError('There is no remaining stock to write off.');
        if (!(lot.sold > 0)) throw Object.assign(new Error('This purchase has no saved sales — delete it instead.'), { status: 400 });
        if (lot.closed) throw stockError('The remaining stock has already been cleared.');
        const amount = Number(lot.row.amount) || 0;
        const rate = (amount / lot.sold).toFixed(2);
        const qty = formatStock(lot.sold, lot.unit);
        const columns = lot.unit === 'bags' ? 'bags = $1, "initialBags" = $1' : 'weight = $1, "initialWeight" = $1';
        await client.query(
            `UPDATE purchases SET ${columns}, balance = '0', rate = $2,
              "containerData" = $3 WHERE id = $4 AND "tenantId" = $5`,
            [qty, rate, db.toJsonb({ ...(db.parseJson(lot.row.containerData) || {}), wasteCleared: true }), lot.id, tenantId]
        );
        return { message: 'Waste cleared', id: lot.id, qty, rate, amount: amount.toFixed(2) };
    });
    res.json(result);
}));

function stockError(message) {
    return Object.assign(new Error(message), { status: 409 });
}

function purchaseStockId(value) {
    const id = String(value ?? '').trim();
    if (!/^\d{1,19}$/.test(id) || BigInt(id) < 1n || BigInt(id) > 9223372036854775807n) {
        throw Object.assign(new Error('Invalid purchase ID.'), { status: 400 });
    }
    return BigInt(id).toString();
}

function formatStock(quantity, unit) {
    return quantity.toFixed(unit === 'bags' ? 0 : 2);
}

async function stockSales(client, id, tenantId, unit) {
    const { rows: [result] } = await client.query(
        `SELECT COUNT(*)::int AS linked,
            COALESCE(SUM(CASE WHEN ${unit} ~ '^-?[0-9]+(\\.[0-9]+)?$' THEN ${unit}::numeric ELSE 0 END), 0) AS sold
          FROM sales WHERE "purchaseId" = $1 AND "tenantId" = $2`, [id, tenantId]
    );
    return { linked: result.linked, sold: Number(result.sold) };
}

async function lockStockPurchases(client, purchases, tenantId) {
    const ids = [...new Set(purchases.filter(id => id != null && String(id).trim() !== '').map(purchaseStockId))];
    if (!ids.length) return [];
    // A consistent lock order also protects batches that touch multiple lots.
    const { rows } = await client.query(
        `SELECT id, date, party, item, container, bags, weight, rate, balance, amount, "initialBags", "initialWeight", "containerData"
          FROM purchases WHERE "tenantId" = $1 AND id = ANY($2::bigint[]) ORDER BY id FOR UPDATE`, [tenantId, ids]
    );
    if (rows.length !== ids.length) throw Object.assign(new Error('Purchase not found in the selected business.'), { status: 404 });
    const lots = [];
    for (const row of rows) {
        const id = String(row.id);
        const unit = !['', 'no'].includes(String(row.container || '').trim().toLowerCase()) ? 'bags' : 'weight';
        const { linked, sold } = await stockSales(client, id, tenantId, unit);
        const initial = Number(unit === 'bags' ? row.initialBags : row.initialWeight);
        // Reconstruct an older lot's original quantity using pre-write values.
        const basis = initial > 0 ? initial : Math.max(Number(row[unit]) || 0, sold + (Number(row.balance) || 0));
        lots.push({ id, unit, row, linked, sold, basis, closed: Boolean(db.parseJson(row.containerData)?.wasteCleared) });
    }
    return lots;
}

async function commitStockBalances(client, lots, tenantId) {
    for (const lot of lots) {
        const { sold } = await stockSales(client, lot.id, tenantId, lot.unit);
        if (lot.closed) {
            if (Math.abs(sold - lot.sold) > 0.000001) throw stockError('The quantity on a cleared purchase cannot change.');
            continue;
        }
        // Let already oversold historical lots be corrected incrementally.
        if (sold > lot.basis + 0.000001 && sold > lot.sold + 0.000001) {
            throw stockError('Quantity exceeds available stock. Refresh the purchase and try again.');
        }
        const column = lot.unit === 'bags' ? '"initialBags"' : '"initialWeight"';
        await client.query(
            `UPDATE purchases SET balance = $1, ${column} = $2 WHERE id = $3 AND "tenantId" = $4`,
            [formatStock(Math.max(0, lot.basis - sold), lot.unit), formatStock(lot.basis, lot.unit), lot.id, tenantId]
        );
    }
}

app.get('/api/sales', handle(async (req, res) => {
    const scope = await resolveReadScope(req);
    // FIX (2026-09-26): server-side filters + optional pagination. Backward compatible:
    // no filters/paging params => legacy bare array (existing callers unchanged).
    const filters = {};
    for (const k of ['party', 'from', 'to', 'date', 'purchaseId']) {
        if (req.query[k] !== undefined && req.query[k] !== '') filters[k] = String(req.query[k]);
    }
    const wantsPaging = req.query.page !== undefined || req.query.per_page !== undefined;

    const conds = [];
    const params = [];
    if (scope != null) { conds.push(`"tenantId" = $${params.length + 1}`); params.push(scope); }
    if (filters.purchaseId) { conds.push(`"purchaseId" = $${params.length + 1}`); params.push(filters.purchaseId); }
    if (filters.party) { conds.push(`UPPER(TRIM(party)) = UPPER(TRIM($${params.length + 1}))`); params.push(filters.party); }
    if (filters.from) { conds.push(`date >= $${params.length + 1}`); params.push(filters.from.slice(0, 10)); }
    if (filters.to) { conds.push(`date <= $${params.length + 1}`); params.push(filters.to.slice(0, 10)); }
    if (filters.date) { conds.push(`date = $${params.length + 1}`); params.push(filters.date.slice(0, 10)); }
    const where = conds.length ? ' WHERE ' + conds.join(' AND ') : '';

    // Filters without paging params => legacy bare array of the FULL filtered set
    // (editBill search, balanceLedger/balanceSheet windows). Only page/per_page
    // opts into the paginated {rows,total,page,pages} shape.
    if (!wantsPaging) {
        const rows = await db.all(`SELECT ${SALE_COLS} FROM sales${where} ORDER BY id ASC`, params);
        const billMap = await buildSaleBillNoMap(scope);
        return res.json((rows || []).map((r) => ({ ...r, fixedBillNo: r.billNo || "", billNo: billMap.get(r.id) || `SAL-${1000 + r.id}` })));
    }

    const totalRow = await db.get(`SELECT COUNT(*) AS n FROM sales${where}`, params);
    const total = totalRow ? Number(totalRow.n) : 0;
    const page = Math.max(1, parseInt(req.query.page, 10) || 1);
    const perPage = Math.min(1000, Math.max(1, parseInt(req.query.per_page, 10) || 500));

    let rows;
    if (filters.purchaseId) {
        rows = await db.all(`SELECT ${SALE_COLS} FROM sales${where} ORDER BY id ASC`, params);
    } else {
        const off = (page - 1) * perPage;
        rows = await db.all(`SELECT ${SALE_COLS} FROM sales${where} ORDER BY id ASC LIMIT ${perPage} OFFSET ${off}`, params);
    }
    const billMap = await buildSaleBillNoMap(scope);
    return res.json({
        rows: (rows || []).map((r) => ({ ...r, fixedBillNo: r.billNo || "", billNo: billMap.get(r.id) || `SAL-${1000 + r.id}` })),
        total,
        page,
        pages: Math.max(1, Math.ceil(total / perPage))
    });
}));

app.get('/api/receipts', handle(async (req, res) => {
    const scope = tenantScope(req.session.user);
    const { party, from, to } = req.query;
    const conds = [];
    const params = [];
    if (scope != null) { conds.push(`"tenantId" = $${params.length + 1}`); params.push(scope); }
    if (party && req.query.exactParty === '1') {
        conds.push(`UPPER(BTRIM(party)) = UPPER(BTRIM($${params.length + 1}))`);
        params.push(String(party));
    } else if (party) {
        conds.push(`party ILIKE $${params.length + 1}`);
        params.push(`%${party}%`);
    }
    if (from) { conds.push(`date >= $${params.length + 1}`); params.push(String(from).slice(0, 10)); }
    if (to) { conds.push(`date <= $${params.length + 1}`); params.push(String(to).slice(0, 10)); }
    // FIX (2026-09-17): saleId/type bhi fetch karo (Option B SSOT ke liye)
    let sql = 'SELECT id, date, party, amount, "saleId", type, mode FROM receipts';
    if (conds.length) sql += ' WHERE ' + conds.join(' AND ');
    sql += ' ORDER BY date ASC, id ASC';
    const rows = await db.all(sql, params);
    if (req.query.includeBillNo !== '1') return res.json(rows || []);
    const numbers = await buildSaleBillNoMap(scope);
    res.json((rows || []).map(row => ({ ...row, billNo: row.saleId == null ? null : numbers.get(row.saleId) || null })));
}));

function validRecordDate(value) {
    if (typeof value !== 'string' || !/^\d{4}-\d{2}-\d{2}$/.test(value)) return false;
    const date = new Date(value + 'T00:00:00Z');
    return Number.isFinite(date.getTime()) && date.toISOString().slice(0, 10) === value;
}

function receiptCorrection(remove) {
    return handle(async (req, res) => {
        const tenantId = await resolveWriteTenantId(req);
        const id = purchaseStockId(req.params.id);
        const date = req.body?.date;
        const amount = String(req.body?.amount ?? '').trim();
        const mode = String(req.body?.mode ?? '').trim();
        if (!remove && (!validRecordDate(date) || date > todayIST() ||
            !/^-?\d{1,12}(?:\.\d{1,2})?$/.test(amount) || Number(amount) === 0 || mode.length > 40)) {
            return res.status(400).json({ error: 'Enter a valid receipt date, amount and payment mode.' });
        }

        await db.withTransaction(async client => {
            const missing = () => Object.assign(new Error('Receipt not found.'), { status: 404 });
            const initial = (await client.query('SELECT "saleId" FROM receipts WHERE id=$1 AND "tenantId"=$2', [id, tenantId])).rows[0];
            if (!initial) throw missing();
            // Invoice edits and cash allocation must lock the bill before its receipts.
            if (initial.saleId != null) {
                const sale = (await client.query('SELECT id FROM sales WHERE id=$1 AND "tenantId"=$2 FOR UPDATE', [initial.saleId, tenantId])).rows[0];
                if (!sale) throw stockError('This receipt is linked to an unavailable bill.');
            }
            const row = (await client.query('SELECT amount, "saleId", type FROM receipts WHERE id=$1 AND "tenantId"=$2 FOR UPDATE', [id, tenantId])).rows[0];
            if (!row) throw missing();
            if (row.saleId !== initial.saleId) throw stockError('The receipt changed. Refresh and try again.');
            const type = String(row.type || '').toLowerCase();
            if (!['payment', 'advance', 'adjustment'].includes(type)) {
                throw stockError('Only payment, advance and adjustment receipts can be corrected here.');
            }
            if (!remove && type !== 'adjustment' && Number(amount) < 0) {
                throw stockError('Enter a positive payment amount.');
            }

            if (row.saleId != null) {
                const result = await client.query(
                    `UPDATE sales SET received=(COALESCE(NULLIF(received,''),'0')::numeric - $1::numeric + $2::numeric)::text
                     WHERE id=$3 AND "tenantId"=$4
                       AND COALESCE(NULLIF(received,''),'0')::numeric - $1::numeric + $2::numeric >= 0
                       AND ($5::boolean OR $2::numeric <= $1::numeric OR
                            COALESCE(NULLIF(received,''),'0')::numeric - $1::numeric + $2::numeric <= ${billNetSql('sales.')})`,
                    [row.amount, remove ? '0' : amount, row.saleId, tenantId, remove]);
                if (!result.rowCount) throw stockError('This correction would put the recorded payment outside the bill balance.');
            }
            if (remove) await client.query('DELETE FROM receipts WHERE id=$1 AND "tenantId"=$2', [id, tenantId]);
            else await client.query('UPDATE receipts SET date=$1, amount=$2, mode=$3 WHERE id=$4 AND "tenantId"=$5',
                [date, Number(amount).toFixed(2), mode || null, id, tenantId]);
        });
        res.json(remove ? { deleted: true } : { updated: true });
    });
}

app.put('/api/receipts/:id', requireModule('sales'), receiptCorrection(false));
app.delete('/api/receipts/:id', requireModule('sales'), receiptCorrection(true));

// GET /api/party-openings?from=YYYY-MM-DD&party=NAME
// Debtors carried INTO the filter window:
//     sum(billNet before `from`)  -  sum(receipts before `from`)
// A sundry-debtors statement must open on what was already owed on the from-date,
// otherwise every pre-window sale is silently dropped and a party who settled in
// the window looks like a fresh 0.00 debtor (this is how the report showed
// -Rs 2.67 crore against Rs 5.23 crore of billing).
// billNetSql('s.') is reused verbatim so the cess convention here cannot drift
// from the window rows in /api/sales. Aggregated in SQL so the page does not have
// to download the full history it deliberately stopped fetching on 2026-09-26.
app.get('/api/party-openings', handle(async (req, res) => {
    const from = String(req.query.from || '').slice(0, 10);
    if (!from) return res.json([]);   // no window boundary => nothing carried in
    const scope = tenantScope(req.session.user);
    const conds = [];
    const params = [];
    if (scope != null) { conds.push(`"tenantId" = $${params.length + 1}`); params.push(scope); }
    // Exact party match (no wildcards): a substring filter like '%RAJ%' also
    // captured RAJESH, inflating one party's opening with another's history.
    if (req.query.party) {
        conds.push(`UPPER(BTRIM(party)) = UPPER(BTRIM($${params.length + 1}))`);
        params.push(String(req.query.party).trim());
    }
    conds.push(`date < $${params.length + 1}`); params.push(from);
    const w = ' WHERE ' + conds.join(' AND ');
    const rows = await db.all(
        `SELECT party, SUM(dr) AS opening FROM (
             SELECT UPPER(BTRIM(s.party)) AS party, SUM(${billNetSql('s.')}) AS dr
               FROM sales s${w} GROUP BY 1
           UNION ALL
             SELECT UPPER(BTRIM(r.party)) AS party,
                    -COALESCE(SUM(CAST(NULLIF(r.amount, '') AS NUMERIC)), 0) AS dr
               FROM receipts r${w} GROUP BY 1
         ) t GROUP BY party HAVING SUM(dr) <> 0`,
        params
    );
    const adjRows = await openingAdjustments(scope, req.query.party ? String(req.query.party).trim() : null, from);
    const merged = new Map();
    for (const row of [...(rows || []), ...(adjRows || [])]) {
        const key = String(row.party || '').trim().toUpperCase();
        merged.set(key, (merged.get(key) || 0) + (parseFloat(row.opening) || 0));
    }
    res.json([...merged.entries()]
        .filter(([, opening]) => opening !== 0)
        .map(([party, opening]) => ({ party, opening: opening.toFixed(2) })));
}));

// Dated adjustment rows for the ledger/balance-sheet views. DECISION
// (2026-11-10): returns EVERY approved adjustment kind inside the window
// (CASH_OUT + opening kinds), so a mid-FY opening appears as a dated entry
// without changing the FY-start From Date. `kind` lets the UI label rows
// ('CASH OUT' vs 'OPENING'); negative amounts are party credits (advances).
app.get('/api/ledger/debit-adjustments', handle(async (req, res) => {
    const scope = tenantScope(req.session.user);
    const party = req.query.party && req.query.party !== 'all'
        ? String(req.query.party).trim() : null;
    const from = String(req.query.from || '').slice(0, 10);
    const to = String(req.query.to || '').slice(0, 10);
    if (!from || !to) return res.json([]);
    const rows = await windowDebitAdjustments(scope, party, from, to);
    res.json((rows || []).map(r => ({
        party: r.party,
        date: r.date,
        kind: r.kind || '',
        amount: Number(r.amount) || 0,
        note: r.note || ''
    })));
}));

app.post('/api/receipts', handle(async (req, res) => {
    const tenantId = tenantIdFor(req);
    // FIX (2026-09-17): saleId, type, mode accept (Option B — bill-less/advance entries ke liye)
    const { date, party, amount, saleId, type, mode } = req.body || {};
    if (!party || !(Number(amount) > 0)) return res.status(400).json({ error: 'party and amount > 0 required' });
    const r = await db.run(
        `INSERT INTO receipts (date, party, amount, "saleId", type, mode, "tenantId")
         VALUES ($1,$2,$3,$4,$5,$6,$7) RETURNING id`,
        [date || todayIST(), party, String(Number(amount).toFixed(2)),
         saleId != null ? saleId : null, type || 'advance', mode || null, tenantId]);
    res.json({ id: r.rows[0] ? r.rows[0].id : null });
}));

app.post('/api/sales/batch', requireModule('sales'), handle(async (req, res) => {
    if (!Array.isArray(req.body) || req.body.length === 0) {
        return res.json({ message: "Sales saved successfully" });
    }
    const tenantId = await resolveWriteTenantId(req);
    const saveKey = req.get('Idempotency-Key');
    if (saveKey && !/^[a-zA-Z0-9_-]{16,80}$/.test(saveKey)) {
        return res.status(400).json({ error: 'Invalid sale save reference.' });
    }
    const payloadHash = saveKey && createHash('sha256').update(JSON.stringify(req.body)).digest('hex');
    await db.withTransaction(async (client) => {
        if (saveKey) {
            const inserted = await client.query(
                'INSERT INTO sale_save_attempts ("tenantId", save_key, payload_hash) VALUES ($1,$2,$3) ON CONFLICT DO NOTHING',
                [tenantId, saveKey, payloadHash]
            );
            if (!inserted.rowCount) {
                const { rows: [saved] } = await client.query(
                    'SELECT payload_hash FROM sale_save_attempts WHERE "tenantId"=$1 AND save_key=$2',
                    [tenantId, saveKey]
                );
                if (saved?.payload_hash !== payloadHash) throw stockError('This save reference was used for a different sale.');
                return;
            }
        }
        const q = (text, params) => client.query(text, params);
        const lots = await lockStockPurchases(client, req.body.map(row => row.purchaseId), tenantId);
        // FIX (2026-09-17): per-row insert + RETURNING id taaki har sale ke received
        // ko uske apne saleId ke saath receipts journal mein likha jaa sake.
        for (const r of req.body) {
            // GUARD (2026-09-24): blank sale line (party/item) save ho hi nahi sakta —
            // client 'tick' bypass cross karne par bhi server 400 + rollback karega.
            const saleParty = String(r.party || "").trim();
            const saleItem  = String(r.item  || "").trim();
            if (!saleParty || !saleItem) {
                throw Object.assign(new Error("Blank sale line cannot be saved: party and item are required."), { status: 400 });
            }
            // GUARD (2026-09-26): convention (ii) write invariant.
            // Enforces the identity every report depends on:
            //     amount == qty x rate + expenses,   qty > 0,   rate/amount >= 0
            // so that (amount - expenses) is PROVABLY qty x rate on every new row,
            // which is what lets billNetSql() use it as the cess base with no unit
            // logic in SQL. Zero-value stock entries are allowed; malformed/negative
            // values are still refused.
            const badSale = (m) => { throw Object.assign(
                new Error(`Sale line "${saleParty}" / "${saleItem}": ${m}`), { status: 400 }); };

            // Strict: a sale with no unit cannot be priced, so refuse it rather
            // than guessing bags-vs-KG the way the retired heuristic did.
            const gUnit = r.unit === 'bags' ? 'bags' : r.unit === 'weight' ? 'weight' : null;
            const lot = r.purchaseId ? lots.find(p => p.id === purchaseStockId(r.purchaseId)) : null;
            if (lot && (lot.unit !== gUnit || lot.closed)) {
                throw stockError('Use the purchase billing unit and select a lot with stock available.');
            }
            if (!gUnit) {
                badSale('missing its billing unit (bags/weight). Reload the page and save again.');
            }
            const gRate = parseFloat(r.rate);
            const gQty  = (gUnit === 'bags' ? parseFloat(r.bags) : parseFloat(r.weight)) || 0;
            const gExp  = parseFloat(r.expenses) || 0;
            const gAmt  = parseFloat(r.amount);

            if (!Number.isFinite(gRate) || gRate < 0) { badSale('rate must be 0 or more.'); }
            if (!(gQty  > 0)) { badSale(`enter a ${gUnit === 'bags' ? 'Bag' : 'KG'} quantity — it cannot be 0.`); }
            if (!Number.isFinite(gAmt) || gAmt < 0) { badSale('amount must be 0.00 or more.'); }
            if (Math.abs(gAmt - (gQty * gRate + gExp)) >= 0.01) {
                badSale(`amount ${gAmt.toFixed(2)} does not match ${gQty} x ${gRate} + expenses ${gExp.toFixed(2)}.`);
            }
            const ins = await client.query(
                `INSERT INTO sales (date, party, item, bags, weight, rate, amount, received, expenses, cess, "containerData", "purchaseId", "tenantId")
                 VALUES ($1,$2,$3,$4,$5,$6,$7,$8,$9,$10,$11,$12,$13) RETURNING id`,
                [
                    r.date, r.party, r.item, r.bags, r.weight, r.rate, r.amount, r.received, r.expenses,
                    calcCess(r), db.toJsonb(normaliseContainerData(r.containerData)), lot?.id ?? null, tenantId
                ]
            );
            // FIX (2026-09-17): bill create par received -> receipts (SSOT)
            await insertSaleReceipt(q, {
                saleId: ins.rows[0].id, date: r.date, party: r.party,
                amount: r.received, type: 'payment', tenantId
            });
        }
        await commitStockBalances(client, lots, tenantId);
    });
    invalidateBillNoMemo();
    res.json({ message: "Sales saved successfully" });
}));


app.get('/api/me/direct-sales', handle(async (req, res) => {
    const scope = tenantScope(req.session.user);
    const business = scope == null ? null : await db.get(
        'SELECT direct_sales_enabled, modules FROM businesses WHERE id=$1 AND trashed_at IS NULL', [scope]
    );
    res.json({ enabled: Boolean(business?.direct_sales_enabled && business.modules?.includes('sales')) });
}));

app.get('/api/direct-sales/history', requireModule('sales'), handle(async (req, res) => {
    const tenantId = await resolveReadScope(req);
    if (tenantId == null) return res.status(400).json({ error: 'Select a firm to view its sales history.' });
    const { from, to, sort, direction, page } = req.query;
    const party = String(req.query.party || '').trim() || null;
    if ((from && !validRecordDate(from)) || (to && !validRecordDate(to)) || (from && to && from > to)) {
        return res.status(400).json({ error: 'Select a valid date range.' });
    }
    const columns = new Map([
        ['date', 's.date'], ['billNo', 'MIN(s."billNo")'], ['party', 's.party'],
        ['items', 'COUNT(*)'], ['total', 'SUM(' + billNetSql('s.') + ')'],
        ['received', "SUM(COALESCE(NULLIF(s.received,''),'0')::numeric)"], ['credit', 'credit']
    ]);
    const order = columns.get(sort) || 's.date';
    const descending = direction !== 'asc';
    const limit = 20;
    const current = Math.min(100000, Math.max(1, parseInt(page, 10) || 1));
    const rows = await db.all(
        `SELECT d.id, MIN(s.id) AS "saleId", s.date, s.party, MIN(s."billNo") AS "billNo",
                COUNT(*)::int AS items, SUM(${billNetSql('s.')}) AS total,
                SUM(COALESCE(NULLIF(s.received,''),'0')::numeric) AS received,
                SUM(${billNetSql('s.')} - COALESCE(NULLIF(s.received,''),'0')::numeric) AS credit
         FROM direct_sale_bills d
         JOIN sales s ON s."directBillId" = d.id AND s."tenantId" = d."tenantId"
         WHERE d."tenantId"=$1 AND d.deleted_at IS NULL
           AND ($2::text IS NULL OR s.date >= $2) AND ($3::text IS NULL OR s.date <= $3)
           AND ($6::text IS NULL OR UPPER(BTRIM(s.party)) = UPPER($6))
         GROUP BY d.id, s.date, s.party
         ORDER BY ${order} ${descending ? 'DESC' : 'ASC'}, d.id DESC
         LIMIT $4 OFFSET $5`,
        [tenantId, from || null, to || null, limit + 1, (current - 1) * limit, party]
    );
    res.json({ rows: rows.slice(0, limit), hasMore: rows.length > limit });
}));

app.post('/api/direct-sales/batch', requireModule('sales'), handle(async (req, res) => {
    const tenantId = await resolveWriteTenantId(req);
    const bills = await db.withTransaction(client => directSales.createBatch(
        client, tenantId, req.get('Idempotency-Key'), req.body?.bills, todayIST(), insertSaleReceipt
    ));
    invalidateBillNoMemo();
    res.status(201).json({ bills });
}));

app.put('/api/direct-sales/:id', requireModule('sales'), handle(async (req, res) => {
    const tenantId = await resolveWriteTenantId(req);
    const bill = await db.withTransaction(client => directSales.updateBill(client, tenantId, req.params.id, req.body, todayIST()));
    invalidateBillNoMemo();
    res.json(bill);
}));

app.delete('/api/direct-sales/:id', requireModule('sales'), handle(async (req, res) => {
    const tenantId = await resolveWriteTenantId(req);
    await db.withTransaction(client => directSales.deleteBill(client, tenantId, req.params.id));
    invalidateBillNoMemo();
    res.json({ deleted: true });
}));

app.get('/api/sales/bill', handle(async (req, res) => {
    const { date, party, id } = req.query;
    const billId = id === undefined || id === null || id === '' ? null : Number(id);
    const isSingle = billId !== null && !Number.isNaN(billId);
    if (!isSingle && (!date || !party)) {
        return res.status(400).json({ error: "date and party are required" });
    }
    // ISS-002 (2026-11-14): superadmin + ?businessId=N narrows the bill (and its
    // previous balance) to one firm; without the param the aggregate view stays.
    const scope = await resolveReadScope(req);

    const rows = isSingle
        ? await db.all(
            `SELECT ${SALE_COLS},
                     (SELECT version FROM direct_sale_bills WHERE id=sales."directBillId") AS direct_version,
                     (SELECT first_sale_id FROM direct_sale_bills WHERE id=sales."directBillId") AS direct_anchor
              FROM sales WHERE (id=$1 OR "directBillId"=COALESCE(
                  (SELECT "directBillId" FROM sales WHERE id=$1),
                  (SELECT id FROM direct_sale_bills WHERE first_sale_id=$1 AND deleted_at IS NULL)
              )) ${scope == null ? '' : 'AND "tenantId"=$2'} ORDER BY id ASC`,
            scope == null ? [billId] : [billId, scope]
        )
        : (scope == null
            ? await db.all(
                `SELECT ${SALE_COLS} FROM sales
                 WHERE LOWER(TRIM(date)) = LOWER(TRIM($1)) AND LOWER(TRIM(party)) = LOWER(TRIM($2))
                   AND "directBillId" IS NULL ORDER BY id ASC`,
                [date, party]
            )
            : await db.all(
                `SELECT ${SALE_COLS} FROM sales
                 WHERE LOWER(TRIM(date)) = LOWER(TRIM($1)) AND LOWER(TRIM(party)) = LOWER(TRIM($2)) AND "tenantId" = $3
                   AND "directBillId" IS NULL ORDER BY id ASC`,
                [date, party, scope]
            ));
    if (!rows || rows.length === 0) return res.json(null);

    const direct = rows[0].directBillId != null;
    const items = rows.map((r) => {
        const cd = db.parseJson(r.containerData);
        const container = cd && cd.brand ? cd : null;
        return {
            id: r.id,
            item: r.item,
            bags: parseFloat(r.bags) || 0,
            weight: parseFloat(r.weight) || 0,
            rate: parseFloat(r.rate) || 0,
            amount: parseFloat(r.amount) || 0,
            ...(direct ? { expenses: Number(r.expenses) || 0 } : {}),
            container: container
        };
    });

    const expenses = rows.reduce((s, r) => s + (parseFloat(r.expenses) || 0), 0);
    const received = rows.reduce((s, r) => s + (parseFloat(r.received) || 0), 0);
    const cess = rows.reduce((sum, row) => sum + (Number(row.cess) || 0), 0);
    const billMap = await buildSaleBillNoMap(scope);
    const billNo = billMap.get(rows[0].id) || `SAL-${1000 + rows[0].id}`;

    // ISS-002 (2026-11-14): canonical Old Balance — see billPrevCredit above.
    // Single-bill: rows[0] IS the bill. Date+party branch: ALL of the party's
    // rows on that date form one bill group.
    const prevCredit = (await billPrevCredit(scope, rows[0].party, rows[0].date, direct ? {
        billId: rows[0].direct_anchor,
        priorOnly: true,
        groupIds: rows.map(row => row.id)
    } : isSingle ? {
        billId: rows[0].id,
        groupNet: parseFloat(rows[0].billNet) || 0,
        groupReceived: parseFloat(rows[0].received) || 0
    } : {
        groupIds: rows.map(r => r.id),
        groupNet: rows.reduce((s, r) => s + (parseFloat(r.billNet) || 0), 0),
        groupReceived: received
    })) || 0;

    res.json({
        billNo,
        ...(direct ? { directBillId: rows[0].directBillId, version: rows[0].direct_version } : {}),
        date: rows[0].date,
        party: rows[0].party,
        items,
        expenses: expenses.toFixed(2),
        received: received.toFixed(2),
        cess: cess.toFixed(2),
        prevCredit: prevCredit.toFixed(2)
    });
}));

app.put('/api/sales/bill', handle(async (req, res) => {
    const { originalDate, originalParty, date, party, items, expenses, received } = req.body;
    if (!originalDate || !originalParty || !date || !party || !Array.isArray(items) || items.length === 0) {
        return res.status(400).json({ error: "Missing required fields" });
    }

    const tenantId = await resolveWriteTenantId(req);
    await db.withTransaction(async (client) => {
        const q = (text, params) => client.query(text, params);
        const { rows: oldRows } = await client.query(
            `SELECT id, "purchaseId" FROM sales WHERE LOWER(TRIM(date)) = LOWER(TRIM($1))
               AND LOWER(TRIM(party)) = LOWER(TRIM($2)) AND "tenantId" = $3 AND "directBillId" IS NULL ORDER BY id FOR UPDATE`,
            [originalDate, originalParty, tenantId]
        );
        if (!oldRows.length && (await client.query(
            'SELECT 1 FROM sales WHERE date=$1 AND UPPER(BTRIM(party))=UPPER(BTRIM($2)) AND "tenantId"=$3 AND "directBillId" IS NOT NULL LIMIT 1',
            [originalDate, originalParty, tenantId]
        )).rowCount) throw stockError('Edit this bill in Direct Sale.');
        const lots = await lockStockPurchases(client, oldRows.map(row => row.purchaseId), tenantId);
        const oldIds = oldRows.map(row => row.id);
        if (oldIds.length) {
            await client.query('DELETE FROM receipts WHERE "saleId" = ANY($1::bigint[])', [oldIds]);
            await client.query('DELETE FROM sales WHERE id = ANY($1::bigint[])', [oldIds]);
        }
        // FIX (2026-09-17): per-row insert + RETURNING id (receipt ko naye saleId se link karne ke liye)
        let firstId = null;
        for (let idx = 0; idx < items.length; idx++) {
            const it = items[idx];
            const ins = await client.query(
                `INSERT INTO sales (date, party, item, bags, weight, rate, amount, received, expenses, cess, "containerData", "purchaseId", "tenantId")
                 VALUES ($1,$2,$3,$4,$5,$6,$7,$8,$9,$10,$11,$12,$13) RETURNING id`,
                [
                    date, party,
                    it.item || '',
                    it.bags || 0,
                    it.weight || 0,
                    it.rate || 0,
                    it.amount || 0,
                    idx === 0 ? (received || '0') : '0',
                    idx === 0 ? (expenses || '0') : '0',
                    calcCess(it),
                    db.toJsonb(normaliseContainerData(it.container)),
                    (oldRows[idx] && oldRows[idx].purchaseId) ? String(oldRows[idx].purchaseId) : null,
                    tenantId
                ]
            );
            if (idx === 0) firstId = ins.rows[0].id;
        }

        // FIX (2026-09-17): naye bill ka received -> receipts (SSOT)
        if (firstId != null) {
            await insertSaleReceipt(q, { saleId: firstId, date, party, amount: received, type: 'payment', tenantId });
        }
        await commitStockBalances(client, lots, tenantId);
    });
    invalidateBillNoMemo();

    res.json({ message: "Bill updated successfully" });
}));

// Single-row sale update (per-entry billing) — never touches sibling rows.
// `purchaseId` is intentionally left out of SET so stock linkage is preserved.
app.put('/api/sales/:id', requireModule('sales'), handle(async (req, res) => {
    const { date, party, item, bags, weight, rate, amount, received, expenses, containerData } = req.body;
    if (!date || !party) {
        return res.status(400).json({ error: "date and party are required" });
    }
    // FIX (2026-11-10): superadmin edits are pinned to the picked business (never
    // tenant 1 by accident) and every money-write passes requireModule('sales').
    const tenantId = await resolveWriteTenantId(req);
    const query = `UPDATE sales SET date=$1, party=$2, item=$3, bags=$4, weight=$5, rate=$6, amount=$7, received=$8, expenses=$9, cess=$10, "containerData"=$11 WHERE id=$12 AND "tenantId"=$13`;
    const params = [date, party, item || '', bags || 0, weight || 0, rate || 0, amount || 0, received || '0', expenses || '0', calcCess(req.body), db.toJsonb(normaliseContainerData(containerData)), req.params.id, tenantId];

    // FIX (2026-09-17): update + receipt ek hi transaction mein, taaki received aur
    // receipts kabhi drift na karein. received ka delta receipts journal mein jaata hai.
    await db.withTransaction(async (client) => {
        const q = (text, p) => client.query(text, p);
        const existing = await client.query('SELECT date, party, item, "purchaseId", "billNo", "directBillId", "containerData", received, cess, bags, weight, rate, amount, expenses FROM sales WHERE id = $1 AND "tenantId" = $2 FOR UPDATE', [req.params.id, tenantId]);
        const prev = existing.rows[0] || {};
        if (!prev.party) {
            throw Object.assign(new Error('Sale not found in the selected business.'), { status: 404 });
        }
        if (prev.directBillId) throw stockError('Edit this bill in Direct Sale.');
        checkTradeCorrection(req.body.expected, prev, CORRECTION_SALE_FIELDS);
        if (req.body.expected && !String(prev.billNo || '').trim() && String(date) !== prev.date) {
            throw stockError('This sale uses a date-based bill number. Keep its original date to preserve the number.');
        }
        // FIX (2026-11-10): edits of the money numbers must satisfy the same
        // convention invariant as POST /api/sales/batch:
        //     amount == qty x rate + expenses   (cess is a separate column — the
        // bill total is amount + cess + expenses, but `amount` never holds cess).
        // Party/date-only edits (the mis-billed-name case) skip it, so a legacy row
        // whose charges were folded into `amount` stays editable while untouched.
        const lots = await lockStockPurchases(client, [prev.purchaseId], tenantId);
        const lot = lots[0];
        const same = (a, b) => Math.abs((parseFloat(a) || 0) - (parseFloat(b) || 0)) < 0.005;
        const numbersChanged = !same(bags, prev.bags) || !same(weight, prev.weight) ||
            !same(rate, prev.rate) || !same(amount, prev.amount) || !same(expenses, prev.expenses);
        if (numbersChanged) {
            const badSale = (m) => { throw Object.assign(
                new Error(`Sale line "${party}": ${m}`), { status: 400 }); };
            const unit = req.body.unit === 'bags' || req.body.unit === 'weight'
                ? req.body.unit : lot?.unit || (parseFloat(bags) > 0 ? 'bags' : 'weight');
            const newEffQty = parseFloat(unit === 'bags' ? bags : weight) || 0;
            const newRate = parseFloat(rate);
            const newExp = parseFloat(expenses) || 0;
            const newAmt = parseFloat(amount);
            const qtyName = unit === 'bags' ? 'Bag' : 'KG';
            if (!Number.isFinite(newRate) || newRate < 0) badSale('rate must be 0 or more.');
            if (!(newEffQty > 0)) badSale(`enter a ${qtyName} quantity — it cannot be 0.`);
            if (!Number.isFinite(newAmt) || newAmt < 0) badSale('amount must be 0.00 or more.');
            if (Math.abs(newAmt - (newEffQty * newRate + newExp)) >= 0.01) {
                badSale(`amount ${newAmt.toFixed(2)} does not match ${newEffQty} x ${newRate} + expenses ${newExp.toFixed(2)}.`);
            }
        }
        if (lot && !same(req.body[lot.unit], prev[lot.unit]) && !(Number(req.body[lot.unit]) > 0)) {
            throw stockError('Enter a quantity in the original purchase billing unit.');
        }
        const cessUnit = lot?.unit || (req.body.unit === 'bags' || req.body.unit === 'weight' ? req.body.unit : (Number(bags) > 0 ? 'bags' : 'weight'));
        params[9] = nextSaleCess(prev, { ...req.body, unit: cessUnit });
        await client.query(query, params);

        // FIX (2026-11-09): Editing a bill's party name — the receipts journal rows
        // written for that saleId must move too, otherwise credit stays with the old
        // name (ledger/balance sums receipts.party).
        if (prev.party && party &&
            prev.party.trim().toUpperCase() !== String(party).trim().toUpperCase()) {
            await q('UPDATE receipts SET party = $1 WHERE "saleId" = $2 AND "tenantId" = $3', [party, req.params.id, tenantId]);
        }

        // FIX (2026-09-17): received delta -> receipts (SSOT). Delta + = payment,
        // delta - = adjustment (negative amount, credit kam).
        const delta = (Number(received) || 0) - (parseFloat(prev.received) || 0);
        if (delta !== 0) {
            await insertSaleReceipt(q, {
                saleId: req.params.id, date: todayIST(), party: party,
                amount: delta, type: delta > 0 ? 'payment' : 'adjustment', tenantId
            });
        }
        await commitStockBalances(client, lots, tenantId);
    });
    invalidateBillNoMemo();

    res.json({ message: "Bill updated successfully" });
}));

app.delete('/api/sales/:id', requireModule('sales'), handle(async (req, res) => {
    const tenantId = await resolveWriteTenantId(req);
    const id = purchaseStockId(req.params.id);
    const purchase = await db.withTransaction(async client => {
        const sale = (await client.query(
            'SELECT id, date, "billNo", received, "purchaseId", "directBillId" FROM sales WHERE id=$1 AND "tenantId"=$2 FOR UPDATE',
            [id, tenantId])).rows[0];
        if (!sale) throw Object.assign(new Error('Sale not found.'), { status: 404 });
        if (sale.directBillId) throw stockError('Delete this bill in Direct Sale.');
        const receipt = (await client.query(
            'SELECT 1 FROM receipts WHERE "saleId"=$1 AND "tenantId"=$2 LIMIT 1',
            [id, tenantId])).rows[0];
        if (receipt || (Number(sale.received) || 0) !== 0) throw stockError('Delete the payments linked to this bill in Receipts first.');
        const lots = await lockStockPurchases(client, [sale.purchaseId], tenantId);
        if (lots.some(lot => lot.closed)) throw stockError('The linked purchase is closed and its stock cannot be reopened here.');
        // Preserve the original fiscal-year numbering position for later bills.
        await client.query(
            'INSERT INTO deleted_sale_bill_numbers (id, date, "billNo", "tenantId") VALUES ($1,$2,$3,$4)',
            [id, sale.date, sale.billNo, tenantId]);
        await client.query('DELETE FROM sales WHERE id=$1 AND "tenantId"=$2', [id, tenantId]);
        await commitStockBalances(client, lots, tenantId);
        if (!lots.length) return null;
        return (await client.query('SELECT id, balance FROM purchases WHERE id=$1 AND "tenantId"=$2', [lots[0].id, tenantId])).rows[0];
    });
    invalidateBillNoMemo();
    res.json({ deleted: true, purchase });
}));

// Cash-only writer: moves `received` and writes receipt rows, never touches the
// bill fields. AddCash uses this so imported `cess='0'` (already inside `amount`)
// can never be re-derived and receipts get today's date, not the bill's date.
app.post('/api/sales/receipts', requireModule('sales'), handle(async (req, res) => {
    const items = Array.isArray(req.body && req.body.items) ? req.body.items : [];
    if (!items.length) return res.status(400).json({ error: 'items required' });
    // FIX (2026-11-10): superadmin must name the business too — the payment is pinned
    // to a real row of that firm (404 otherwise), never to an accidental tenant.
    const tenantId = await resolveWriteTenantId(req);
    const out = [];
    await db.withTransaction(async (client) => {
        const q = (text, params) => client.query(text, params);
        for (const it of items) {
            const saleId = Number(it.saleId);
            const amount = Number(it.amount);
            if (!Number.isInteger(saleId) || !Number.isFinite(amount) || amount <= 0) {
                throw Object.assign(new Error('invalid saleId/amount'), { status: 400 });
            }
            // Backdated payment support: optional YYYY-MM-DD, today-or-earlier only.
            // Absent => todayIST() (backward compatible with existing callers).
            const rcvDate = it.date != null ? String(it.date).slice(0, 10) : todayIST();
            if (!/^\d{4}-\d{2}-\d{2}$/.test(rcvDate) || rcvDate > todayIST()) {
                throw Object.assign(new Error('invalid receipt date'), { status: 400 });
            }
            const sel = await q('SELECT party, received FROM sales WHERE id = $1 AND "tenantId" = $2 FOR UPDATE', [saleId, tenantId]);
            const prev = sel.rows[0];
            if (!prev) throw Object.assign(new Error(`Sale ${saleId} not found in the selected business`), { status: 404 });
            const next = (parseFloat(prev.received) || 0) + amount;
            const upd = await q(
                `UPDATE sales SET received = $1 WHERE id = $2 RETURNING received`,
                [next.toFixed(2), saleId]
            );
            // FIX (2026-11-09): stamp the real saleId so this cash follows the bill
            // when its party name is later corrected on EditBill.
            await insertSaleReceipt(q, {
                saleId, date: rcvDate, party: prev.party, amount,
                type: 'payment', tenantId
            });
            out.push({ saleId, received: upd.rows[0].received });
        }
    });
    invalidateBillNoMemo();
    res.json({ items: out });
}));

// ==========================================
// 4. KISAN PATTI APIs
// ==========================================
app.get('/api/kisan-patti', requireModule('kisan'), handle(async (req, res) => {
    const scope = tenantScope(req.session.user);
    const rows = scope == null
        ? await db.all(`SELECT ${KISAN_COLS} FROM kisan_patti ORDER BY id DESC`)
        : await db.all(`SELECT ${KISAN_COLS} FROM kisan_patti WHERE "tenantId" = $1 ORDER BY id DESC`, [scope]);
    res.json(rows || []);
}));

const saveKisanEntry = (native) => handle(async (req, res) => {
    const {
        date, kisanName, itemsData, adatAmount, postageAmount, freightAmount,
        railFreightAmount, hamaliAmount, cashAmount, otherCharges, grandTotal,
        amountGiven, creditBalance, paymentMode, remarks
    } = req.body;
    const tenantId = native ? await resolveWriteTenantId(req) : tenantIdFor(req);
    const requestKey = native ? String(req.get('Idempotency-Key') || '') : null;
    const payloadHash = native ? createHash('sha256').update(JSON.stringify(req.body)).digest('hex') : null;
    let { entryNo, partyCode } = req.body;
    const paymentSeries = 'C2627-A-';
    const paymentPattern = /^C2627-A-(\d+)$/;
    const isPayment = native ? itemsData == null : paymentPattern.test(entryNo || '');
    const bad = message => { throw Object.assign(new Error(message), { status: 400 }); };
    if (native) {
        if (!/^[a-zA-Z0-9_-]{16,80}$/.test(requestKey)) bad('Invalid Kisan save reference.');
        if (typeof date !== 'string' || !/^\d{4}-\d{2}-\d{2}$/.test(date) || date > todayIST()) bad('Choose a valid entry date.');
        if (typeof kisanName !== 'string' || !kisanName.trim()) bad('Select a supplier.');
        if (![grandTotal, amountGiven, creditBalance].every(v => typeof v === 'string' && /^-?\d+\.\d{2}$/.test(v))
            || Number(amountGiven) < 0 || Math.abs(Number(grandTotal) - Number(amountGiven) - Number(creditBalance)) > 0.011) bad('Invalid Kisan totals.');
        if (isPayment && (Number(grandTotal) !== 0 || Number(amountGiven) <= 0 || !['Cash','Bank Transfer / UPI','Cheque'].includes(paymentMode))) bad('Enter a positive supplier payment and its mode.');
        if (!isPayment && (!Array.isArray(itemsData) || itemsData.length === 0)) bad('Add a Kisan item.');
    }
    const saved = await db.withTransaction(async (client) => {
        // Serialize the web and Android saves for this firm before allocating a bill number.
        await client.query('SELECT pg_advisory_xact_lock(hashtextextended($1, 0))', ['kisan:' + tenantId]);
        if (native) {
            const { rows: [previous] } = await client.query(
                'SELECT id, "entryNo", "partyCode", android_payload_hash FROM kisan_patti WHERE "tenantId"=$1 AND android_save_key=$2',
                [tenantId, requestKey]
            );
            if (previous) {
                if (previous.android_payload_hash !== payloadHash) throw stockError('This save reference belongs to a different Kisan entry.');
                const { id, entryNo, partyCode } = previous;
                return { id, entryNo, partyCode };
            }
            const party = await client.query('SELECT 1 FROM parties WHERE "tenantId"=$1 AND name=$2', [tenantId, kisanName]);
            if (!party.rowCount) bad('The supplier is no longer in Party Masters.');
        }
        if (isPayment) {
            const { rows } = await client.query(
                'SELECT "entryNo" FROM kisan_patti WHERE "tenantId"=$1 AND "entryNo" LIKE $2',
                [tenantId, paymentSeries + '%']
            );
            const sequence = rows.reduce((max, row) => Math.max(max, Number(paymentPattern.exec(row.entryNo)?.[1] || 0)), 0);
            entryNo = paymentSeries + String(sequence + 1).padStart(4, '0');
        } else if (native || /^KP\d+$/.test(entryNo || '')) {
            const { rows } = await client.query(
                'SELECT "entryNo", "partyCode" FROM kisan_patti WHERE "tenantId"=$1 AND date=$2',
                [tenantId, date]
            );
            let entry = 0, party = 0;
            for (const row of rows) {
                const name = String(row.entryNo || '');
                if (/^C\d{4}-/.test(name) || name.toUpperCase().includes('CASH')) continue;
                entry = Math.max(entry, Number(name.replace(/\D/g, '')) || 0);
                party = Math.max(party, Number(String(row.partyCode || '').replace(/\D/g, '')) || 0);
            }
            entryNo = 'KP' + String(entry + 1).padStart(3, '0');
            partyCode = String(party + 1).padStart(3, '0');
        }
        const { rows: [row] } = await client.query(
            `INSERT INTO kisan_patti ("entryNo", date, "partyCode", "kisanName", "itemsData", "adatAmount", "postageAmount", "freightAmount", "railFreightAmount", "hamaliAmount", "cashAmount", "otherCharges", "grandTotal", "amountGiven", "creditBalance", "tenantId", "paymentMode", remarks, android_save_key, android_payload_hash)
             VALUES ($1,$2,$3,$4,$5,$6,$7,$8,$9,$10,$11,$12,$13,$14,$15,$16,$17,$18,$19,$20) RETURNING id, "entryNo", "partyCode"`,
            [entryNo, date, partyCode, kisanName, db.toJsonb(itemsData), adatAmount, postageAmount, freightAmount,
             railFreightAmount, hamaliAmount, cashAmount, otherCharges, grandTotal, amountGiven, creditBalance, tenantId,
             typeof paymentMode === 'string' ? paymentMode.trim() || null : null,
             typeof remarks === 'string' ? remarks.trim() || null : null, requestKey, payloadHash]
        );
        return row;
    });
    res.json({ ...saved, message: "Kisan Patti saved successfully" });
});
app.post('/api/kisan-patti', requireModule('kisan'), saveKisanEntry(false));
app.get('/api/kisan-patti/write-capabilities', requireModule('kisan'), (_req, res) => res.json({ nativeEntry: true }));
app.post('/api/kisan-patti/native', requireModule('kisan'), saveKisanEntry(true));

// ==========================================
// 5. PURCHASE LEDGER REAL-TIME API
// ==========================================
app.get('/api/ledger/purchase', handle(async (req, res) => {
    const { filterType, fromDate, toDate, party, selectDate } = req.query;
    const scope = tenantScope(req.session.user);

    let query = `
        SELECT
            p.id as "sr",
            p.date,
            p.party as "partyName",
            COALESCE(p.item, '—') as "itemName",
            p.bags,
            p.weight,
            p.amount as "totalAmount"
        FROM purchases p
        WHERE 1=1
    `;

    let params = [];
    let n = 1;

    if (scope != null) {
        query += ` AND p."tenantId" = $${n++}`;
        params.push(scope);
    }

    if (filterType === 'date_wise' && selectDate) {
        query += ` AND p.date = $${n++}`;
        params.push(selectDate);
        if (party && party !== 'all') {
            query += ` AND p.party = $${n++}`;
            params.push(party);
        }
    } else if (filterType === 'period_wise') {
        if (fromDate && toDate) {
            query += ` AND p.date BETWEEN $${n++} AND $${n++}`;
            params.push(fromDate, toDate);
        }
        if (party && party !== 'all') {
            query += ` AND p.party = $${n++}`;
            params.push(party);
        }
    } else if (filterType === 'party_wise' && party) {
        query += ` AND p.party = $${n++}`;
        params.push(party);
        if (fromDate && toDate) {
            query += ` AND p.date BETWEEN $${n++} AND $${n++}`;
            params.push(fromDate, toDate);
        }
    }

    query += ` ORDER BY p.date ASC, p.id ASC`;

    // Mobile cap: totals stay full-window, only the row payload is limited.
    const cap = ledgerLimit(req);
    let agg = null;
    if (cap != null) {
        const a = await db.get(
            `SELECT COUNT(*) AS n,
                    COALESCE(SUM(CAST(NULLIF("totalAmount", '') AS NUMERIC)), 0) AS amt
               FROM (${query}) q`, params);
        agg = { total: parseInt(a && a.n, 10) || 0, amount: parseFloat(a && a.amt) || 0 };
        query += ` LIMIT ${cap}`;
    }

    const rows = await db.all(query, params);

    let opening = 0;
    let boundary = null;
    if (filterType === 'period_wise' && fromDate) boundary = fromDate;
    else if (filterType === 'date_wise' && selectDate) boundary = selectDate;
    else if (filterType === 'party_wise' && fromDate) boundary = fromDate;

    if (boundary) {
        let oq = `SELECT COALESCE(SUM(CAST(NULLIF(amount,'') AS NUMERIC)), 0) AS amt FROM purchases WHERE date < $1`;
        const op = [boundary];
        let oi = 2;
        if (party && party !== 'all') {
            oq += ` AND party = $${oi++}`;
            op.push(party);
        }
        if (scope != null) {
            oq += ` AND "tenantId" = $${oi++}`;
            op.push(scope);
        }
        const opr = await db.get(oq, op);
        opening = parseFloat(opr ? opr.amt : 0) || 0;
    }

    let totalPurchase = agg ? agg.amount : 0;
    let runningBalance = opening;
    const formattedRows = rows.map((r, index) => {
        const billAmt = parseFloat(r.totalAmount || 0);
        if (!agg) totalPurchase += billAmt;
        runningBalance += billAmt;

        let qtyStr = "";
        if (parseFloat(r.bags) > 0) qtyStr = `${r.bags} Bags`;
        else if (parseFloat(r.weight) > 0) qtyStr = `${r.weight} Kg`;

        return {
            sr: index + 1,
            date: r.date,
            billNo: `PUR-${1000 + (r.sr || r.id || index + 1)}`,
            partyName: r.partyName,
            itemName: `${r.itemName}${qtyStr ? ' (' + qtyStr + ')' : ''}`,
            totalAmount: billAmt.toFixed(2),
            debit: billAmt > 0 ? billAmt.toFixed(2) : '—',
            credit: '—',
            balance: runningBalance.toFixed(2)
        };
    });

    const today = new Date();
    const todayStr = [
        today.getFullYear(),
        String(today.getMonth() + 1).padStart(2, '0'),
        String(today.getDate()).padStart(2, '0')
    ].join('-');

    let tq = `SELECT COALESCE(SUM(CAST(NULLIF(amount, '') AS NUMERIC)), 0) AS td
        FROM purchases
        WHERE date = $1`;
    const tp = [todayStr];
    if (scope != null) {
        tq += ` AND "tenantId" = $2`;
        tp.push(scope);
    }
    const tr = await db.get(tq, tp);
    const todayTotal = parseFloat(tr ? tr.td : 0) || 0;

    res.json({
        opening: opening.toFixed(2),
        purchase: totalPurchase.toFixed(2),
        paid: "0.00", // Not implemented yet
        closing: (agg ? opening + agg.amount : runningBalance).toFixed(2),
        fyTotal: totalPurchase.toFixed(2), // Simplified
        todayTotal: todayTotal.toFixed(2),
        ...(agg ? { total: agg.total, hasMore: rows.length < agg.total, limit: cap } : {}),
        rows: formattedRows
    });
}));

// ==========================================
// 5b. PURCHASE & SALE LEDGER REAL-TIME API
// A copy of the Purchase Ledger. Each purchase row additionally carries
// every sale connected to that purchase lot (sales."purchaseId"), so the
// UI can render the sales nested inside the purchase block. Columns and
// summary numbers are identical to the Purchase Ledger.
// ==========================================
app.get('/api/ledger/purchase-sale', handle(async (req, res) => {
    const { filterType, fromDate, toDate, party, selectDate } = req.query;
    const scope = tenantScope(req.session.user);

    let query = `
        SELECT
            p.id as "sr",
            p.date,
            p.party as "partyName",
            COALESCE(p.item, '—') as "itemName",
            p.bags,
            p.weight,
            p.rate,
            p.amount as "totalAmount"
        FROM purchases p
        WHERE 1=1
    `;

    let params = [];
    let n = 1;

    if (scope != null) {
        query += ` AND p."tenantId" = $${n++}`;
        params.push(scope);
    }

    if (filterType === 'date_wise' && selectDate) {
        query += ` AND p.date = $${n++}`;
        params.push(selectDate);
        if (party && party !== 'all') {
            query += ` AND p.party = $${n++}`;
            params.push(party);
        }
    } else if (filterType === 'period_wise') {
        if (fromDate && toDate) {
            query += ` AND p.date BETWEEN $${n++} AND $${n++}`;
            params.push(fromDate, toDate);
        }
        if (party && party !== 'all') {
            query += ` AND p.party = $${n++}`;
            params.push(party);
        }
    } else if (filterType === 'party_wise' && party) {
        query += ` AND p.party = $${n++}`;
        params.push(party);
        if (fromDate && toDate) {
            query += ` AND p.date BETWEEN $${n++} AND $${n++}`;
            params.push(fromDate, toDate);
        }
    }

    query += ` ORDER BY p.date ASC, p.id ASC`;

    const cap = ledgerLimit(req);
    let agg = null;
    if (cap != null) {
        const a = await db.get(
            `SELECT COUNT(*) AS n,
                    COALESCE(SUM(CAST(NULLIF("totalAmount", '') AS NUMERIC)), 0) AS amt
               FROM (${query}) q`, params);
        agg = { total: parseInt(a && a.n, 10) || 0, amount: parseFloat(a && a.amt) || 0 };
        query += ` LIMIT ${cap}`;
    }

    const rows = await db.all(query, params);

    // Fetch every sale connected to the returned purchase lots (sales."purchaseId"
    // is TEXT and stores the purchase id), bucket them per purchase id.
    const salesByPurchase = new Map();
    if (rows.length) {
        const purchaseIds = rows.map(r => String(r.sr));
        let sq = `
            SELECT s.id, s."purchaseId", s.date, s.party,
                   COALESCE(s.item, '—') AS "itemName",
                   s.bags, s.weight, s.rate,
                   ${billNetSql('s.')} AS "amount"
            FROM sales s
            WHERE s."purchaseId" = ANY($1::text[])
        `;
        const sp = [purchaseIds];
        if (scope != null) {
            sq += ` AND s."tenantId" = $2`;
            sp.push(scope);
        }
        sq += ` ORDER BY s.date ASC, s.id ASC`;
        const saleRows = await db.all(sq, sp);
        for (const s of saleRows) {
            const key = String(s.purchaseId);
            if (!salesByPurchase.has(key)) salesByPurchase.set(key, []);
            salesByPurchase.get(key).push(s);
        }
    }
    // Display-only fallback removed 2026-10-19: migrated purchases now carry a
    // real link (sales."purchaseId" set at migration via REC_NO=R..BILL_NO).

    const saleBillMap = await buildSaleBillNoMap(scope);

    let opening = 0;
    let boundary = null;
    if (filterType === 'period_wise' && fromDate) boundary = fromDate;
    else if (filterType === 'date_wise' && selectDate) boundary = selectDate;
    else if (filterType === 'party_wise' && fromDate) boundary = fromDate;

    if (boundary) {
        let oq = `SELECT COALESCE(SUM(CAST(NULLIF(amount,'') AS NUMERIC)), 0) AS amt FROM purchases WHERE date < $1`;
        const op = [boundary];
        let oi = 2;
        if (party && party !== 'all') {
            oq += ` AND party = $${oi++}`;
            op.push(party);
        }
        if (scope != null) {
            oq += ` AND "tenantId" = $${oi++}`;
            op.push(scope);
        }
        const opr = await db.get(oq, op);
        opening = parseFloat(opr ? opr.amt : 0) || 0;
    }

    let totalPurchase = agg ? agg.amount : 0;
    let runningBalance = opening;
    const formattedRows = rows.map((r, index) => {
        const billAmt = parseFloat(r.totalAmount || 0);
        if (!agg) totalPurchase += billAmt;
        runningBalance += billAmt;

        // Sales connected to this purchase lot, formatted like purchase rows.
        const connectedSales = (salesByPurchase.get(String(r.sr)) || []).map((s, si) => {
            return {
                sr: si + 1,
                date: s.date,
                billNo: saleBillMap.get(s.id) || `SAL-${s.id}`,
                partyName: s.party,
                itemName: s.itemName,
                bags: s.bags,
                weight: s.weight,
                rate: s.rate,
                totalAmount: (parseFloat(s.amount) || 0).toFixed(2),
                type: 'sale'
            };
        });

        return {
            sr: index + 1,
            date: r.date,
            billNo: `PUR-${1000 + (r.sr || r.id || index + 1)}`,
            partyName: r.partyName,
            itemName: r.itemName,
            bags: r.bags,
            weight: r.weight,
            rate: r.rate,
            totalAmount: billAmt.toFixed(2),
            debit: billAmt > 0 ? billAmt.toFixed(2) : '—',
            credit: '—',
            balance: runningBalance.toFixed(2),
            sales: connectedSales
        };
    });

    const today = new Date();
    const todayStr = [
        today.getFullYear(),
        String(today.getMonth() + 1).padStart(2, '0'),
        String(today.getDate()).padStart(2, '0')
    ].join('-');

    let tq = `SELECT COALESCE(SUM(CAST(NULLIF(amount, '') AS NUMERIC)), 0) AS td
        FROM purchases
        WHERE date = $1`;
    const tp = [todayStr];
    if (scope != null) {
        tq += ` AND "tenantId" = $2`;
        tp.push(scope);
    }
    const tr = await db.get(tq, tp);
    const todayTotal = parseFloat(tr ? tr.td : 0) || 0;

    res.json({
        opening: opening.toFixed(2),
        purchase: totalPurchase.toFixed(2),
        paid: "0.00", // Not implemented yet
        closing: (agg ? opening + agg.amount : runningBalance).toFixed(2),
        fyTotal: totalPurchase.toFixed(2), // Simplified
        todayTotal: todayTotal.toFixed(2),
        ...(agg ? { total: agg.total, hasMore: rows.length < agg.total, limit: cap } : {}),
        rows: formattedRows
    });
}));

// ==========================================
// 6. SALE LEDGER REAL-TIME API (STRICT USER LOGIC)
// ==========================================
app.get('/api/ledger/sale', handle(async (req, res) => {
    const { filterType, fromDate, toDate, party, selectDate } = req.query;
    const scope = tenantScope(req.session.user);

    let query = `
        SELECT
            s.id as "sr",
            s.date,
            s.party as "partyName",
            COALESCE(s.item, '—') as "itemName",
            s.bags,
            s.weight,
            s.rate,
            s.amount as "totalAmount",
            s.expenses,
            s.cess,
            ${billNetSql('s.')} AS "billNet",
            COALESCE(s.received, '0') as "received"
        FROM sales s
        WHERE 1=1
    `;

    let params = [];
    let n = 1;

    if (scope != null) {
        query += ` AND s."tenantId" = $${n++}`;
        params.push(scope);
    }

    if (filterType === 'date_wise' && selectDate) {
        query += ` AND s.date = $${n++}`;
        params.push(selectDate);
        if (party && party !== 'all') {
            query += ` AND s.party = $${n++}`;
            params.push(party);
        }
    } else if (filterType === 'period_wise') {
        // ⚠ WARNING (2026-09-24): a full 3,352-line duplicate copy of the whole app
        // (routes 1296–4648) was nested INSIDE this branch and has been deleted.
        // Never paste code inside if/else blocks here: sloppy-mode block
        // `function`s hoist as `var` into the enclosing function scope and shadow
        // module-level helpers (this is exactly how `tenantScope` broke).
        if (fromDate && toDate) {
            query += ` AND s.date BETWEEN $${n++} AND $${n++}`;
            params.push(fromDate, toDate);
        }
        if (party && party !== 'all') {
            query += ` AND s.party = $${n++}`;
            params.push(party);
        }
    } else if (filterType === 'party_wise' && party) {
        query += ` AND s.party = $${n++}`;
        params.push(party);
        if (fromDate && toDate) {
            query += ` AND s.date BETWEEN $${n++} AND $${n++}`;
            params.push(fromDate, toDate);
        }
    }

    query += ` ORDER BY s.date ASC, s.id ASC`;

    const cap = ledgerLimit(req);
    let agg = null;
    if (cap != null) {
        const a = await db.get(
            `SELECT COUNT(*) AS n,
                    COALESCE(SUM("billNet"), 0) AS amt,
                    COALESCE(SUM(CAST(NULLIF(received, '') AS NUMERIC)), 0) AS rcv
               FROM (${query}) q`, params);
        agg = {
            total: parseInt(a && a.n, 10) || 0,
            amount: parseFloat(a && a.amt) || 0,
            received: parseFloat(a && a.rcv) || 0
        };
        query += ` LIMIT ${cap}`;
    }

    const rows = await db.all(query, params);

    let opening = 0;
    let boundary = null;
    if (filterType === 'period_wise' && fromDate) boundary = fromDate;
    else if (filterType === 'date_wise' && selectDate) boundary = selectDate;
    else if (filterType === 'party_wise' && fromDate) boundary = fromDate;

    // Carry-forward opening: billed MINUS received for all history before the period floor.
    if (boundary) {
        let oq = `
            SELECT COALESCE(SUM(
                ${billNetSql()}
            ), 0) AS amt,
                   COALESCE(SUM(CAST(received AS NUMERIC)), 0) AS rcv
            FROM sales
            WHERE date < $1`;
        const op = [boundary];
        let oi = 2;
        if (party && party !== 'all') {
            oq += ` AND LOWER(TRIM(party)) = LOWER(TRIM($${oi++}))`;
            op.push(party);
        }
        if (scope != null) {
            oq += ` AND "tenantId" = $${oi++}`;
            op.push(scope);
        }
        const opr = await db.get(oq, op);
        opening = (parseFloat(opr ? opr.amt : 0) || 0) - (parseFloat(opr ? opr.rcv : 0) || 0);
    }

    let totalSale = agg ? agg.amount : 0;
    let totalReceived = agg ? agg.received : 0;
    let runningBalance = 0;

    const billMap = await buildSaleBillNoMap(scope);

    const formattedRows = rows.map((r, index) => {
        const billAmt = parseFloat(r.billNet != null ? r.billNet : r.totalAmount);
        const rcvAmt = parseFloat(r.received || 0);
        const udhaarAmt = billAmt - rcvAmt;

        if (!agg) totalSale += billAmt;
        if (!agg) totalReceived += rcvAmt;
        runningBalance += udhaarAmt;

        // HARMONIZED (company-books): Debit = Billed Amount, Credit = Received, Balance = Outstanding (Udhaar)
        return {
            sr: index + 1,
            date: r.date,
            billNo: billMap.get(r.sr) || `SAL-${1000 + r.sr}`,
            partyName: r.partyName,
            itemName: r.itemName,
            bags: (r.bags != null && r.bags !== '') ? r.bags : '—',
            weight: (r.weight != null && r.weight !== '') ? r.weight : '—',
            rate: (r.rate != null && r.rate !== '') ? r.rate : '—',
            totalAmount: billAmt.toFixed(2),
            debit: billAmt.toFixed(2),
            credit: rcvAmt.toFixed(2),
            balance: udhaarAmt.toFixed(2)
        };
    });

    const today = new Date();
    const fyStart = today.getMonth() >= 3
        ? `${today.getFullYear()}-04-01`
        : `${today.getFullYear() - 1}-04-01`;
    const todayStr = [
        today.getFullYear(),
        String(today.getMonth() + 1).padStart(2, '0'),
        String(today.getDate()).padStart(2, '0')
    ].join('-');

    let tq = `
        SELECT
            SUM(CASE WHEN date >= $1 AND date <= $2 THEN
                ${billNetSql()}
            ELSE 0 END) AS fy,
            SUM(CASE WHEN date = $3 THEN
                ${billNetSql()}
            ELSE 0 END) AS td
        FROM sales
        WHERE 1=1`;
    const tp = [fyStart, todayStr, todayStr];
    let ti = 4;
    if (scope != null) {
        tq += ` AND "tenantId" = $${ti++}`;
        tp.push(scope);
    }
    const tr = await db.get(tq, tp);
    const fyTotal = parseFloat(tr ? tr.fy : 0) || 0;
    const todayTotal = parseFloat(tr ? tr.td : 0) || 0;

    res.json({
        opening: opening.toFixed(2),
        sales: totalSale.toFixed(2),
        received: totalReceived.toFixed(2),
        closing: (opening + (agg ? agg.amount - agg.received : runningBalance)).toFixed(2),
        fyTotal: fyTotal.toFixed(2),
        todayTotal: todayTotal.toFixed(2),
        ...(agg ? { total: agg.total, hasMore: rows.length < agg.total, limit: cap } : {}),
        rows: formattedRows
    });
}));

// ==========================================
// 6b. BALANCE SHEET AGGREGATE (mobile)
// Mirrors JS/balanceSheet.js so a phone never downloads the whole window just
// to sum it:
//   Opening = SUM(billNet) - SUM(receipts) before the window start
//   Debit   = SUM(billNet) in the window
//   Credit  = SUM(receipts) in the window
//   Balance = Opening + Debit - Credit
// ==========================================
app.get('/api/ledger/balance', handle(async (req, res) => {
    const scope = tenantScope(req.session.user);
    const party = req.query.party && req.query.party !== 'all'
        ? String(req.query.party).trim() : null;
    const mode = String(req.query.filterType || 'period_wise');
    const todayStr = todayIST();
    const todayYear = parseInt(todayStr.slice(0, 4), 10);
    const todayMonth = parseInt(todayStr.slice(5, 7), 10);
    const fyStartYear = todayMonth >= 4 ? todayYear : todayYear - 1;
    const fyStart = `${fyStartYear}-04-01`;
    let from = String(req.query.from || fyStart).slice(0, 10);
    let to = String(req.query.to || todayStr).slice(0, 10);
    if (mode === 'date_wise') {
        const d = String(req.query.selectDate || req.query.from || todayStr).slice(0, 10);
        from = d;
        to = d;
    }
    if (!from) from = fyStart;
    if (!to) to = todayStr;

    const oConds = ['date < $1'];
    const oParams = [from];
    let oi = 2;
    if (scope != null) { oConds.push(`"tenantId" = $${oi++}`); oParams.push(scope); }
    if (party) { oConds.push(`UPPER(BTRIM(party)) = UPPER(BTRIM($${oi++}))`); oParams.push(party); }
    const ow = ' WHERE ' + oConds.join(' AND ');
    const openingRows = await db.all(
        `SELECT party, SUM(dr) AS opening FROM (
             SELECT UPPER(BTRIM(s.party)) AS party, SUM(${billNetSql('s.')}) AS dr
               FROM sales s${ow} GROUP BY 1
           UNION ALL
             SELECT UPPER(BTRIM(r.party)) AS party,
                    -COALESCE(SUM(CAST(NULLIF(r.amount, '') AS NUMERIC)), 0) AS dr
               FROM receipts r${ow} GROUP BY 1
         ) t GROUP BY party HAVING SUM(dr) <> 0`,
        oParams
    );

    const sConds = ['s.date >= $1', 's.date <= $2'];
    const sParams = [from, to];
    let si = 3;
    if (scope != null) { sConds.push(`s."tenantId" = $${si++}`); sParams.push(scope); }
    if (party) { sConds.push(`UPPER(BTRIM(s.party)) = UPPER(BTRIM($${si++}))`); sParams.push(party); }
    const salesRows = await db.all(
        `SELECT UPPER(BTRIM(s.party)) AS party, SUM(${billNetSql('s.')}) AS debit
           FROM sales s WHERE ${sConds.join(' AND ')} GROUP BY 1`,
        sParams
    );

    const rConds = ['r.date >= $1', 'r.date <= $2'];
    const rParams = [from, to];
    let ri = 3;
    if (scope != null) { rConds.push(`r."tenantId" = $${ri++}`); rParams.push(scope); }
    if (party) { rConds.push(`UPPER(BTRIM(r.party)) = UPPER(BTRIM($${ri++}))`); rParams.push(party); }
    const receiptRows = await db.all(
        `SELECT UPPER(BTRIM(r.party)) AS party,
                COALESCE(SUM(CAST(NULLIF(r.amount, '') AS NUMERIC)), 0) AS credit
           FROM receipts r WHERE ${rConds.join(' AND ')} GROUP BY 1`,
        rParams
    );

    const metaRows = await db.all(
        scope == null
            ? `SELECT name, mobile, "hindiName" FROM parties`
            : `SELECT name, mobile, "hindiName" FROM parties WHERE "tenantId" = $1`,
        scope == null ? [] : [scope]
    );
    const meta = new Map();
    for (const m of metaRows) {
        const k = String(m.name || '').trim().toUpperCase();
        if (k && !meta.has(k)) meta.set(k, m);
    }

    const map = new Map();
    const rowFor = (name) => {
        const k = String(name || '').trim().toUpperCase() || '(PARTY)';
        let r = map.get(k);
        if (!r) { r = { party: k, opening: 0, debit: 0, credit: 0 }; map.set(k, r); }
        return r;
    };
    for (const o of openingRows) rowFor(o.party).opening += parseFloat(o.opening) || 0;
    const adjRows = await openingAdjustments(scope, party, from);
    for (const o of adjRows) rowFor(o.party).opening += parseFloat(o.opening) || 0;
    for (const s of salesRows) rowFor(s.party).debit += parseFloat(s.debit) || 0;
    for (const r of receiptRows) rowFor(r.party).credit += parseFloat(r.credit) || 0;
    // FIX (2026-11-10): in-window adjustments of EVERY kind now count as window
    // debit. Before, only CASH_OUT was counted here, and opening kinds
    // (NEW_PARTY_OPENING ...) were counted nowhere — openingAdjustments() only
    // takes as_of < from, so an opening entered mid-FY never reached the
    // canonical balance Add Cash collects against (it surfaced on the Dashboard
    // only, whose cutoff is tomorrow). One ALL-kinds query replaces the old
    // CASH_OUT + excludeKind pair; no double-counting because pre-window rows
    // still land only in openingAdjustments() above.
    const debitAdjRows = await windowDebitAdjustments(scope, party, from, to);
    for (const a of debitAdjRows) rowFor(a.party).debit += parseFloat(a.amount) || 0;

    let totalOpening = 0;
    let totalDebit = 0;
    let totalCredit = 0;
    const rows = [];
    for (const r of map.values()) {
        if (r.opening === 0 && r.debit === 0 && r.credit === 0) continue;
        totalOpening += r.opening;
        totalDebit += r.debit;
        totalCredit += r.credit;
        const m = meta.get(r.party) || {};
        rows.push({
            party: r.party,
            mobile: m.mobile || '',
            hindiName: m.hindiName || '',
            opening: r.opening.toFixed(2),
            debit: r.debit.toFixed(2),
            credit: r.credit.toFixed(2),
            balance: (r.opening + r.debit - r.credit).toFixed(2)
        });
    }
    rows.sort((a, b) => a.party.localeCompare(b.party));

    res.json({
        from,
        to,
        fyStart,
        opening: totalOpening.toFixed(2),
        debit: totalDebit.toFixed(2),
        credit: totalCredit.toFixed(2),
        balance: (totalOpening + totalDebit - totalCredit).toFixed(2),
        count: rows.length,
        rows
    });
}));

// ==========================================
// 7. CONTAINER LEDGER REAL-TIME API
// ==========================================
app.get('/api/ledger/container', handle(async (req, res) => {
    const { filterType, fromDate, toDate, party, selectDate, item } = req.query;
    const scope = tenantScope(req.session.user);

    // JSONB filtering happens in the branch WHEREs (jsonb-to-jsonb); the SELECT
    // casts to ::text so the server code parses it exactly like it did with sqlite.
    // Bag-type brands (Plastic Bag, Bori) are not returnable containers, so they
    // never appear in the Container Ledger.
    const jsonbFilter = `"containerData" IS NOT NULL AND "containerData" <> '{}'::jsonb
        AND upper(trim(coalesce("containerData"->>'brand',''))) NOT IN ('PLASTIC BAG','BORI')`;

    // Standalone container entries (Add Container) folded into the same
    // containerData shape that bills carry.
    const manualBranch = `
        SELECT id, date, party, "tenantId",
               jsonb_build_object('brand', brand, 'iss', COALESCE(NULLIF(issued,''),'0')::bigint, 'ret', COALESCE(NULLIF(received,''),'0')::bigint) AS "containerData",
               'MANUAL' AS "type"
        FROM containers
        WHERE upper(trim(coalesce(brand,''))) NOT IN ('PLASTIC BAG','BORI')`;

    // Same normalisation as manualBranch, without the ledger-only columns, so
    // the opening aggregation can reuse it.
    const manualContainerData = `jsonb_build_object('brand', brand, 'iss', COALESCE(NULLIF(issued,''),'0')::bigint, 'ret', COALESCE(NULLIF(received,''),'0')::bigint)`;

    let query = `
        SELECT id, date, party, "tenantId", "containerData"::text AS "containerData", "type" FROM (
            SELECT id, date, party, "tenantId", "containerData", 'SALE' AS "type" FROM sales WHERE ${jsonbFilter}
            UNION ALL
            ${manualBranch}
        ) AS combined
        WHERE 1=1
    `;

    let params = [];
    let n = 1;

    if (scope != null) {
        query += ` AND "tenantId" = $${n++}`;
        params.push(scope);
    }

    if (filterType === 'date_wise' && selectDate) {
        query += ` AND date = $${n++}`;
        params.push(selectDate);
        if (party && party !== 'all') {
            query += ` AND party = $${n++}`;
            params.push(party);
        }
    } else if (filterType === 'period_wise') {
        if (fromDate && toDate) {
            query += ` AND date BETWEEN $${n++} AND $${n++}`;
            params.push(fromDate, toDate);
        }
        if (party && party !== 'all') {
            query += ` AND party = $${n++}`;
            params.push(party);
        }
    } else if (filterType === 'party_wise' && party) {
        query += ` AND party = $${n++}`;
        params.push(party);
        if (fromDate && toDate) {
            query += ` AND date BETWEEN $${n++} AND $${n++}`;
            params.push(fromDate, toDate);
        }
    } else if (filterType === 'item_wise') {
        if (fromDate && toDate) {
            query += ` AND date BETWEEN $${n++} AND $${n++}`;
            params.push(fromDate, toDate);
        }
    }

    query += ` ORDER BY date ASC, id ASC`;

    const cap = ledgerLimit(req);
    let agg = null;
    if (cap != null) {
        const a = await db.get(
            `SELECT COUNT(*) AS n,
                    COALESCE(SUM(COALESCE(NULLIF(q."containerData"::jsonb->>'iss',''),'0')::numeric), 0) AS iss,
                    COALESCE(SUM(COALESCE(NULLIF(q."containerData"::jsonb->>'ret',''),'0')::numeric), 0) AS ret
               FROM (${query}) q`, params);
        agg = {
            total: parseInt(a && a.n, 10) || 0,
            iss: parseFloat(a && a.iss) || 0,
            ret: parseFloat(a && a.ret) || 0
        };
        query += ` LIMIT ${cap}`;
    }

    const rows = await db.all(query, params);

    // FY boundary (Apr 1) is still used for the fyIssued / todayIssued KPI cards.
    const today = new Date();
    const fyStart = today.getMonth() >= 3
        ? `${today.getFullYear()}-04-01`
        : `${today.getFullYear() - 1}-04-01`;
    const todayStr = [
        today.getFullYear(),
        String(today.getMonth() + 1).padStart(2, '0'),
        String(today.getDate()).padStart(2, '0')
    ].join('-');

    // CHANGE (2026-11-02 18:33): Opening ab request ke From Date se pehle tak
    // measure hoti hai (pehle hamesha FY start par fixed thi). Reason: From Date
    // ab FY start se pehle bhi allowed hai (Purchase Ledger jaisa); FY-start
    // opening rakhte to pre-FY movements opening + window dono me ginte
    // (double count). date_wise me selectDate hi floor hai.
    const openingFrom = String(
        filterType === 'date_wise' ? (selectDate || '') : (fromDate || '')
    ).slice(0, 10) || fyStart;

    // Carried-forward opening: net container qty (issued − received) per
    // party|brand for every movement dated before the selected From Date (see
    // openingFrom above). Rows dated ON the From Date belong to the window.
    const openingByKey = {};
    let totalOpening = 0;
    {
        // Carry-forward (RESET) semantics: a party|brand's opening is the last
        // year-end snapshot (containers row dated the FY's last day, Mar 31)
        // plus every movement strictly after it. The snapshot REPLACES the
        // detailed movements that produced it, so it must not be added on top.
        let oq = `
            WITH cf AS (
                SELECT "tenantId", party, brand, MAX(date) AS last_cf
                FROM containers
                WHERE right(date, 5) = '03-31' AND date < $1
                GROUP BY "tenantId", party, brand
            )
            SELECT c.party AS party, (c."containerData"->>'brand') AS brand,
                   COALESCE(SUM(COALESCE(NULLIF(c."containerData"->>'iss',''),'0')::numeric), 0)
                 - COALESCE(SUM(COALESCE(NULLIF(c."containerData"->>'ret',''),'0')::numeric), 0) AS opening
            FROM (
                SELECT party, "tenantId", date, "containerData" FROM sales WHERE ${jsonbFilter}
                UNION ALL
                SELECT party, "tenantId", date, ${manualContainerData} AS "containerData" FROM containers
                WHERE upper(trim(coalesce(brand,''))) NOT IN ('PLASTIC BAG','BORI')
            ) c
            LEFT JOIN cf ON cf."tenantId" = c."tenantId"
                        AND cf.party = c.party
                        AND cf.brand = (c."containerData"->>'brand')
            WHERE c.date < $1
              AND (cf.last_cf IS NULL OR c.date >= cf.last_cf)`;
        // CHANGE (2026-11-02 18:33): opening floor = selected From Date (openingFrom),
        // FY start nahi — isliye purana period bhi sahi opening deta hai.
        const op = [openingFrom];
        let oi = 2;
        if (scope != null) { oq += ` AND c."tenantId" = $${oi++}`; op.push(scope); }
        // Exact party match (same operator the main query uses) so the key lines
        // up with balanceKey below.
        if (party && party !== 'all') { oq += ` AND c.party = $${oi++}`; op.push(party); }
        if (item && item !== 'all') { oq += ` AND (c."containerData"->>'brand') = $${oi++}`; op.push(item); }
        oq += ` GROUP BY 1, 2
                HAVING COALESCE(SUM(COALESCE(NULLIF(c."containerData"->>'iss',''),'0')::numeric), 0)
                     - COALESCE(SUM(COALESCE(NULLIF(c."containerData"->>'ret',''),'0')::numeric), 0) <> 0`;
        const openingRows = await db.all(oq, op);
        openingRows.forEach(o => {
            if (!o.brand) return;
            const key = (o.party || '') + '|' + o.brand;
            const val = parseFloat(o.opening) || 0;
            openingByKey[key] = (openingByKey[key] || 0) + val;
        });
        Object.keys(openingByKey).forEach(k => { totalOpening += openingByKey[k]; });
    }

    let totalIssued = 0;
    let totalReceived = 0;
    const balances = {};
    const openedKeys = {};
    let srCount = 0;
    const formattedRows = [];

    const pushOpeningRow = (partyName, brand, qty) => {
        formattedRows.push({
            type: 'opening',
            sr: '',
            date: '',
            refNo: '-',
            party: partyName,
            brand,
            movement: 'Opening Balance',
            issued: '',
            received: '',
            balance: qty.toFixed(0)
        });
    };

    rows.forEach(r => {
        let data = db.parseJson(r.containerData);
        if (!data || !data.brand) return;

        if ((filterType === 'party_wise' || filterType === 'item_wise') && item && item !== 'all' && data.brand !== item) return;

        const issuedQty = parseFloat(data.iss || 0);
        const returnedQty = parseFloat(data.ret || 0);
        const balanceKey = (r.party || '') + '|' + data.brand;

        // Seed the running balance from the carried-forward opening the first
        // time this party|brand is seen, and show that opening as a row above
        // its first movement.
        if (!(balanceKey in balances)) balances[balanceKey] = openingByKey[balanceKey] || 0;
        if (!openedKeys[balanceKey]) {
            openedKeys[balanceKey] = true;
            if (openingByKey[balanceKey]) pushOpeningRow(r.party, data.brand, openingByKey[balanceKey]);
        }

        if (issuedQty > 0) {
            if (!agg) totalIssued += issuedQty;
            balances[balanceKey] += issuedQty;
            srCount++;
            formattedRows.push({
                sr: srCount,
                date: r.date,
                refNo: r.type === 'MANUAL' ? `MAN-${parseInt(r.id) || r.id}` : `ISS-S${1000 + parseInt(r.id)}`,
                party: r.party,
                brand: data.brand,
                movement: "Container Issued",
                issued: issuedQty.toFixed(0),
                received: '—',
                balance: balances[balanceKey].toFixed(0)
            });
        }

        if (returnedQty > 0) {
            if (!agg) totalReceived += returnedQty;
            balances[balanceKey] -= returnedQty;
            srCount++;
            formattedRows.push({
                sr: srCount,
                date: r.date,
                refNo: r.type === 'MANUAL' ? `MAN-${parseInt(r.id) || r.id}` : `RET-S${1000 + parseInt(r.id)}`,
                party: r.party,
                brand: data.brand,
                movement: "Container Received",
                issued: '—',
                received: returnedQty.toFixed(0),
                balance: balances[balanceKey].toFixed(0)
            });
        }
    });

    if (agg) {
        totalIssued = agg.iss;
        totalReceived = agg.ret;
    }

    // Parties/brands that carry an opening but had no movement in the window
    // still appear, so their position is not silently dropped. Capped mobile
    // requests skip this: a big tenant has thousands of these rows and the
    // capped movement rows already carry their own opening rows.
    if (!agg) {
        Object.keys(openingByKey).forEach(key => {
            if (openedKeys[key]) return;
            const idx = key.indexOf('|');
            const p = key.slice(0, idx);
            const b = key.slice(idx + 1);
            if ((filterType === 'party_wise' || filterType === 'item_wise') && item && item !== 'all' && b !== item) return;
            openedKeys[key] = true;
            balances[key] = openingByKey[key];
            pushOpeningRow(p, b, openingByKey[key]);
        });
    }
    if (agg) formattedRows.length = Math.min(formattedRows.length, cap);

    let cq = `
        SELECT
            COALESCE(SUM(CASE WHEN c.date >= $1 AND c.date <= $2 THEN COALESCE(NULLIF(c."containerData"->>'iss',''),'0')::numeric ELSE 0 END), 0) AS fy,
            COALESCE(SUM(CASE WHEN c.date = $3 THEN COALESCE(NULLIF(c."containerData"->>'iss',''),'0')::numeric ELSE 0 END), 0) AS td
        FROM (
            SELECT date, "tenantId", "containerData" FROM sales WHERE ${jsonbFilter}
            UNION ALL
            SELECT date, "tenantId",
                   jsonb_build_object('brand', brand, 'iss', COALESCE(NULLIF(issued,''),'0')::bigint, 'ret', COALESCE(NULLIF(received,''),'0')::bigint) AS "containerData"
            FROM containers
            WHERE upper(trim(coalesce(brand,''))) NOT IN ('PLASTIC BAG','BORI')
        ) c
        WHERE 1=1`;
    const cp = [fyStart, todayStr, todayStr];
    let ci = 4;
    if (scope != null) {
        cq += ` AND c."tenantId" = $${ci++}`;
        cp.push(scope);
    }
    const cr = await db.get(cq, cp);
    const fyIssued = parseFloat(cr ? cr.fy : 0) || 0;
    const todayIssued = parseFloat(cr ? cr.td : 0) || 0;

    res.json({
        opening: totalOpening.toFixed(0),
        issued: totalIssued.toFixed(0),
        received: totalReceived.toFixed(0),
        // Total Balance = carried-forward opening + this window's net movement.
        pending: (totalOpening + totalIssued - totalReceived).toFixed(0),
        fyIssued: fyIssued.toFixed(0),
        todayIssued: todayIssued.toFixed(0),
        fyStart,
        // CHANGE (2026-11-02 18:33): client hint/PDF ke liye actual opening date.
        openingFrom,
        ...(agg ? { total: agg.total, hasMore: rows.length < agg.total, limit: cap } : {}),
        rows: formattedRows
    });
}));

app.get('/api/containers/balance', handle(async (req, res) => {
    const { party, brand } = req.query;
    if (!party) return res.json({ balance: 0 });
    const scope = tenantScope(req.session.user);

    const jsonbFilter = `"containerData" IS NOT NULL AND "containerData" <> '{}'::jsonb`;

    const query = scope == null
        ? `
        WITH cf AS (
            SELECT "tenantId", party, brand, MAX(date) AS last_cf
            FROM containers
            WHERE right(date, 5) = '03-31'
            GROUP BY "tenantId", party, brand
        )
        SELECT combined."containerData"::text AS "containerData" FROM (
            SELECT id, date, party, "tenantId", "containerData" FROM sales WHERE party = $1 AND ${jsonbFilter}
            UNION ALL
            SELECT id, date, party, "tenantId",
                   jsonb_build_object('brand', brand, 'iss', COALESCE(NULLIF(issued,''),'0')::bigint, 'ret', COALESCE(NULLIF(received,''),'0')::bigint) AS "containerData"
            FROM containers WHERE party = $1
        ) AS combined
        LEFT JOIN cf ON cf."tenantId" = combined."tenantId"
                    AND cf.party = combined.party
                    AND cf.brand = (combined."containerData"->>'brand')
        WHERE combined.date >= cf.last_cf OR cf.last_cf IS NULL
        ORDER BY combined.date ASC, combined.id ASC `
        : `
        WITH cf AS (
            SELECT "tenantId", party, brand, MAX(date) AS last_cf
            FROM containers
            WHERE right(date, 5) = '03-31'
            GROUP BY "tenantId", party, brand
        )
        SELECT combined."containerData"::text AS "containerData" FROM (
            SELECT id, date, party, "tenantId", "containerData" FROM sales WHERE party = $1 AND "tenantId" = $2 AND ${jsonbFilter}
            UNION ALL
            SELECT id, date, party, "tenantId",
                   jsonb_build_object('brand', brand, 'iss', COALESCE(NULLIF(issued,''),'0')::bigint, 'ret', COALESCE(NULLIF(received,''),'0')::bigint) AS "containerData"
            FROM containers WHERE party = $1 AND "tenantId" = $2
        ) AS combined
        LEFT JOIN cf ON cf."tenantId" = combined."tenantId"
                    AND cf.party = combined.party
                    AND cf.brand = (combined."containerData"->>'brand')
        WHERE combined.date >= cf.last_cf OR cf.last_cf IS NULL
        ORDER BY combined.date ASC, combined.id ASC `;

    const rows = await db.all(query, scope == null ? [party] : [party, scope]);
    const searchBrand = brand ? String(brand).trim().toLowerCase() : null;
    let totalBalance = 0;
    rows.forEach(r => {
        let data = db.parseJson(r.containerData);
        if (!data) return;
        if (searchBrand) {
            const dataBrand = String(data.brand || '').trim().toLowerCase();
            if (dataBrand !== searchBrand) return;
        }
        const issuedQty = parseFloat(data.iss || 0);
        const returnedQty = parseFloat(data.ret || 0);
        totalBalance += (issuedQty - returnedQty);
    });
    res.json({ balance: totalBalance });
}));

app.get('/api/containers/brands', handle(async (req, res) => {
    const { party } = req.query;
    if (!party) return res.json([]);
    const scope = tenantScope(req.session.user);

    const jsonbFilter = `"containerData" IS NOT NULL AND "containerData" <> '{}'::jsonb`;

    const query = scope == null
        ? `
        SELECT "containerData"::text AS "containerData" FROM (
            SELECT id, date, party, "containerData" FROM sales WHERE party = $1 AND ${jsonbFilter}
            UNION ALL
            SELECT id, date, party,
                   jsonb_build_object('brand', brand, 'iss', COALESCE(NULLIF(issued,''),'0')::bigint, 'ret', COALESCE(NULLIF(received,''),'0')::bigint) AS "containerData"
            FROM containers WHERE party = $1
        ) AS combined `
        : `
        SELECT "containerData"::text AS "containerData" FROM (
            SELECT id, date, party, "containerData" FROM sales WHERE party = $1 AND "tenantId" = $2 AND ${jsonbFilter}
            UNION ALL
            SELECT id, date, party,
                   jsonb_build_object('brand', brand, 'iss', COALESCE(NULLIF(issued,''),'0')::bigint, 'ret', COALESCE(NULLIF(received,''),'0')::bigint) AS "containerData"
            FROM containers WHERE party = $1 AND "tenantId" = $2
        ) AS combined `;

    const rows = await db.all(query, scope == null ? [party] : [party, scope]);
    const brandSet = new Set();
    rows.forEach(r => {
        let data = db.parseJson(r.containerData);
        if (data && data.brand) brandSet.add(data.brand);
    });
    res.json(Array.from(brandSet));
}));

// Per-brand container balance STRICTLY BEFORE a given date for a party.
// Feeds the "Prev. issued" column in Edit Bill / Print Bill container tables.
app.get('/api/containers/prev-balance', handle(async (req, res) => {
    const { party, beforeDate } = req.query;
    if (!party || !beforeDate) return res.json({});
    const scope = tenantScope(req.session.user);

    const jsonbFilter = `"containerData" IS NOT NULL AND "containerData" <> '{}'::jsonb`;

    const query = scope == null
        ? `
        WITH cf AS (
            SELECT "tenantId", party, brand, MAX(date) AS last_cf
            FROM containers
            WHERE right(date, 5) = '03-31' AND date < $2
            GROUP BY "tenantId", party, brand
        )
        SELECT combined.id, combined.date, combined.party, combined."containerData"::text AS "containerData" FROM (
            SELECT id, date, party, "tenantId", "containerData" FROM sales WHERE party = $1 AND ${jsonbFilter}
            UNION ALL
            SELECT id, date, party, "tenantId",
                   jsonb_build_object('brand', brand, 'iss', COALESCE(NULLIF(issued,''),'0')::bigint, 'ret', COALESCE(NULLIF(received,''),'0')::bigint) AS "containerData"
            FROM containers WHERE party = $1
        ) AS combined
        LEFT JOIN cf ON cf."tenantId" = combined."tenantId"
                    AND cf.party = combined.party
                    AND cf.brand = (combined."containerData"->>'brand')
        WHERE combined.date < $2
          AND (combined.date >= cf.last_cf OR cf.last_cf IS NULL)
        ORDER BY combined.date ASC, combined.id ASC `
        : `
        WITH cf AS (
            SELECT "tenantId", party, brand, MAX(date) AS last_cf
            FROM containers
            WHERE right(date, 5) = '03-31' AND date < $3
            GROUP BY "tenantId", party, brand
        )
        SELECT combined.id, combined.date, combined.party, combined."containerData"::text AS "containerData" FROM (
            SELECT id, date, party, "tenantId", "containerData" FROM sales WHERE party = $1 AND "tenantId" = $2 AND ${jsonbFilter}
            UNION ALL
            SELECT id, date, party, "tenantId",
                   jsonb_build_object('brand', brand, 'iss', COALESCE(NULLIF(issued,''),'0')::bigint, 'ret', COALESCE(NULLIF(received,''),'0')::bigint) AS "containerData"
            FROM containers WHERE party = $1 AND "tenantId" = $2
        ) AS combined
        LEFT JOIN cf ON cf."tenantId" = combined."tenantId"
                    AND cf.party = combined.party
                    AND cf.brand = (combined."containerData"->>'brand')
        WHERE combined.date < $3
          AND (combined.date >= cf.last_cf OR cf.last_cf IS NULL)
        ORDER BY combined.date ASC, combined.id ASC `;

    const rows = await db.all(query, scope == null ? [party, beforeDate] : [party, scope, beforeDate]);

    const balances = {};
    rows.forEach(r => {
        let data = db.parseJson(r.containerData);
        if (!data || !data.brand) return;

        const brand = data.brand;
        const iss = parseFloat(data.iss || 0);
        const ret = parseFloat(data.ret || 0);

        if (!balances[brand]) balances[brand] = { issued: 0, returned: 0, balance: 0 };
        balances[brand].issued += iss;
        balances[brand].returned += ret;
        balances[brand].balance += (iss - ret);
    });

    res.json(balances);
}));

// ==========================================
// ADD CONTAINER — standalone container entries (returns/issues without a bill)
// ==========================================
// Tamper-checks: no business/tenant ID is ever taken from the request body; it
// is always derived server-side. Rows carry tenantId + a generated MAN-<id>
// reference so the ledger, prev-balance and balance endpoints pick them up.

function containerRefNo(id) {
    return `MAN-${String(id)}`;
}

app.post('/api/containers', handle(async (req, res) => {
    const tenantId = tenantIdFor(req);
    const { date, party, brand, qty, direction } = req.body || {};
    const q = Number(qty);
    if (!party || !brand || !Number.isFinite(q) || q <= 0) {
        return res.status(400).json({ error: 'party, brand and qty (greater than 0) are required' });
    }
    if (direction !== 'issue' && direction !== 'return') {
        return res.status(400).json({ error: 'direction must be "issue" or "return"' });
    }
    const today = todayIST();
    const insertDate = date && date.trim() ? String(date).trim() : today;

    const result = await db.run(
        `INSERT INTO containers (date, party, brand, movement, issued, received, "tenantId")
         VALUES ($1, $2, $3, $4, $5, $6, $7) RETURNING id`,
        [insertDate, party, brand,
         direction === 'issue' ? 'Container Issued' : 'Container Received',
         direction === 'issue' ? String(q) : '0',
         direction === 'return' ? String(q) : '0',
         tenantId]
    );
    const id = result.rows[0].id;
    await db.run(`UPDATE containers SET "refNo" = $1 WHERE id = $2`, [containerRefNo(id), id]);
    res.json({ id, refNo: containerRefNo(id) });
}));

// Deletes the most recent USER-ADDED container entry for a party. Only rows the
// app itself created are eligible (refNo "MAN-<id>"); migrated history uses
// "LEG-<id>" and must never be removed by the Add-Container screen. Registered
// BEFORE '/api/containers/:id' so "last" is not captured as an id.
app.delete('/api/containers/last', handle(async (req, res) => {
    const tenantId = tenantIdFor(req);
    const { party } = req.query;
    if (!party) return res.status(400).json({ error: 'party is required' });
    const row = await db.get(
        `SELECT id FROM containers
         WHERE "tenantId" = $1 AND party = $2 AND "refNo" LIKE 'MAN-%'
         ORDER BY date DESC, id DESC LIMIT 1`,
        [tenantId, party]
    );
    if (!row) return res.json({ deleted: false });
    await db.run(
        `DELETE FROM containers WHERE id = $1 AND "tenantId" = $2`,
        [row.id, tenantId]
    );
    res.json({ deleted: true, id: row.id });
}));

app.delete('/api/containers/:id', handle(async (req, res) => {
    const tenantId = tenantIdFor(req);
    const result = await db.run(
        `DELETE FROM containers WHERE id = $1 AND "tenantId" = $2`,
        [req.params.id, tenantId]
    );
    res.json({ deleted: result.rowCount > 0 });
}));

app.get('/api/containers/manual', requireModule('sales'), handle(async (req, res) => {
    const tenantId = await resolveWriteTenantId(req);
    const party = String(req.query.party || '').trim();
    if (!party) return res.status(400).json({ error: 'Select a party.' });
    const page = Math.max(1, Number.parseInt(req.query.page, 10) || 1);
    const rows = await db.all(
        `SELECT id, date, "refNo", brand, issued, received
         FROM containers WHERE "tenantId"=$1 AND party=$2 AND "refNo" LIKE 'MAN-%'
         ORDER BY date DESC,id DESC LIMIT 11 OFFSET $3`, [tenantId, party, (page - 1) * 10]);
    res.json({ rows: rows.slice(0, 10), hasMore: rows.length > 10 });
}));

app.delete('/api/containers/manual/:id', requireModule('sales'), handle(async (req, res) => {
    const tenantId = await resolveWriteTenantId(req);
    const id = purchaseStockId(req.params.id);
    const result = await db.run(`DELETE FROM containers WHERE id=$1 AND "tenantId"=$2 AND "refNo" LIKE 'MAN-%'`, [id, tenantId]);
    if (!result.rowCount) return res.status(404).json({ error: 'Manual container entry not found.' });
    res.json({ deleted: true });
}));

// Per-party, per-brand container position incl. manually added entries.
const containerHistoryEditable = `("refNo" LIKE 'MAN-%' OR
    ("refNo" LIKE 'LEG-%' AND right(date, 5) <> '03-31'
      AND movement IN ('Container Issued','Container Received')
      AND (COALESCE(NULLIF(issued,''),'0')::numeric > 0) <> (COALESCE(NULLIF(received,''),'0')::numeric > 0)))`;

const containerHistoryOrder = new Map([
    ['date', 'date'],
    ['refNo', '"refNo"'],
    ['party', 'LOWER(party)'],
    ['brand', 'LOWER(brand)'],
    ['issued', "COALESCE(NULLIF(issued,''),'0')::numeric"],
    ['received', "COALESCE(NULLIF(received,''),'0')::numeric"]
]);

app.get('/api/containers/history', requireModule('sales'), handle(async (req, res) => {
    const tenantId = await resolveWriteTenantId(req);
    const party = String(req.query.party || '').trim() || null;
    const page = Math.max(1, Math.min(1000000, Number.parseInt(req.query.page, 10) || 1));
    const from = req.query.from || null, to = req.query.to || null;
    if ((from && !validRecordDate(from)) || (to && !validRecordDate(to)) || (from && to && from > to)) {
        return res.status(400).json({ error: 'Select a valid date range.' });
    }
    const orderBy = containerHistoryOrder.get(req.query.sort) || 'date';
    const order = req.query.direction === 'asc' ? 'ASC' : 'DESC';
    const rows = await db.all(
        `SELECT id, date, "refNo", brand, issued, received, party,
                COALESCE(${containerHistoryEditable},false) AS editable
         FROM containers WHERE "tenantId"=$1 AND ($2::text IS NULL OR party=$2)
              AND ($4::text IS NULL OR date >= $4) AND ($5::text IS NULL OR date <= $5)
         ORDER BY ${orderBy} ${order} NULLS LAST, date DESC, id DESC LIMIT 16 OFFSET $3`,
        [tenantId, party, (page - 1) * 15, from, to]);
    res.json({ rows: rows.slice(0, 15), hasMore: rows.length > 15 });
}));

function containerCorrection(remove) {
    return handle(async (req, res) => {
        const tenantId = await resolveWriteTenantId(req);
        const id = purchaseStockId(req.params.id);
        const {date, direction} = req.body || {};
        const brand = String(req.body?.brand || '').trim();
        const qty = Number(req.body?.qty);
        if (!remove && (!validRecordDate(date) || !brand || !Number.isSafeInteger(qty) ||
            qty <= 0 || !['issue','return'].includes(direction))) {
            return res.status(400).json({ error: 'Enter a valid date, brand, direction and whole quantity.' });
        }
        await db.withTransaction(async client => {
            const row = (await client.query(
                `SELECT date, "refNo", COALESCE(${containerHistoryEditable},false) AS editable
                 FROM containers WHERE id=$1 AND "tenantId"=$2 FOR UPDATE`, [id,tenantId])).rows[0];
            if (!row) throw Object.assign(new Error('Container entry not found.'), {status:404});
            if (!row.editable) throw stockError('Opening and linked container entries must be corrected at their source.');
            if (row.refNo?.startsWith('LEG-')) {
                const job = await client.query(
                    "SELECT 1 FROM migration_jobs WHERE business_id=$1 AND status IN ('queued','running') LIMIT 1",
                    [tenantId]);
                if (job.rowCount) throw stockError('Finish the active migration before correcting an imported movement.');
            }
            if (remove) {
                await client.query('DELETE FROM containers WHERE id=$1 AND "tenantId"=$2', [id,tenantId]);
            } else {
                if (row.refNo?.startsWith('LEG-') && date.endsWith('-03-31')) {
                    throw stockError('31 March is reserved for imported opening balances.');
                }
                const issue = direction === 'issue';
                await client.query(`UPDATE containers SET date=$1, brand=$2, movement=$3, issued=$4,
                    received=$5, balance=$6 WHERE id=$7 AND "tenantId"=$8`,
                [date, brand, issue ? 'Container Issued' : 'Container Received',
                 issue ? String(qty) : '0', issue ? '0' : String(qty), issue ? String(qty) : String(-qty), id, tenantId]);
            }
        });
        res.json(remove ? { deleted: true } : { updated: true });
    });
}

app.put('/api/containers/history/:id', requireModule('sales'), containerCorrection(false));
app.delete('/api/containers/history/:id', requireModule('sales'), containerCorrection(true));

app.get('/api/containers/summary', handle(async (req, res) => {
    const { party, brand } = req.query;
    const all = !party || party === 'all';
    const scope = tenantScope(req.session.user);

    const jsonbFilter = `"containerData" IS NOT NULL AND "containerData" <> '{}'::jsonb`;
    const manualData = `jsonb_build_object('brand', brand, 'iss', COALESCE(NULLIF(issued,''),'0')::bigint, 'ret', COALESCE(NULLIF(received,''),'0')::bigint) AS "containerData"`;

    // Carry-forward (RESET) semantics, matching the ledger / balance endpoints:
    // the latest Mar-31 snapshot for a party|brand REPLACES earlier movements so
    // year-end openings are not double-counted in the position totals.
    const cfCte = `
        WITH cf AS (
            SELECT "tenantId", party, brand, MAX(date) AS last_cf
            FROM containers
            WHERE right(date, 5) = '03-31'
            GROUP BY "tenantId", party, brand
        )`;

    let query, params;
    if (scope == null) {
        query = all ? `${cfCte}
        SELECT combined.party, combined."containerData"::text AS "containerData" FROM (
            SELECT id, date, party, "tenantId", "containerData" FROM sales WHERE ${jsonbFilter}
            UNION ALL
            SELECT id, date, party, "tenantId", ${manualData} FROM containers
        ) AS combined
        LEFT JOIN cf ON cf."tenantId" = combined."tenantId"
                    AND cf.party = combined.party
                    AND cf.brand = (combined."containerData"->>'brand')
        WHERE combined.date >= cf.last_cf OR cf.last_cf IS NULL`
        : `${cfCte}
        SELECT combined.party, combined."containerData"::text AS "containerData" FROM (
            SELECT id, date, party, "tenantId", "containerData" FROM sales WHERE party = $1 AND ${jsonbFilter}
            UNION ALL
            SELECT id, date, party, "tenantId", ${manualData} FROM containers WHERE party = $1
        ) AS combined
        LEFT JOIN cf ON cf."tenantId" = combined."tenantId"
                    AND cf.party = combined.party
                    AND cf.brand = (combined."containerData"->>'brand')
        WHERE combined.date >= cf.last_cf OR cf.last_cf IS NULL`;
        params = all ? [] : [party];
    } else {
        query = all ? `${cfCte}
        SELECT combined.party, combined."containerData"::text AS "containerData" FROM (
            SELECT id, date, party, "tenantId", "containerData" FROM sales WHERE "tenantId" = $1 AND ${jsonbFilter}
            UNION ALL
            SELECT id, date, party, "tenantId", ${manualData} FROM containers WHERE "tenantId" = $1
        ) AS combined
        LEFT JOIN cf ON cf."tenantId" = combined."tenantId"
                    AND cf.party = combined.party
                    AND cf.brand = (combined."containerData"->>'brand')
        WHERE combined.date >= cf.last_cf OR cf.last_cf IS NULL`
        : `${cfCte}
        SELECT combined.party, combined."containerData"::text AS "containerData" FROM (
            SELECT id, date, party, "tenantId", "containerData" FROM sales WHERE party = $1 AND "tenantId" = $2 AND ${jsonbFilter}
            UNION ALL
            SELECT id, date, party, "tenantId", ${manualData} FROM containers WHERE party = $1 AND "tenantId" = $2
        ) AS combined
        LEFT JOIN cf ON cf."tenantId" = combined."tenantId"
                    AND cf.party = combined.party
                    AND cf.brand = (combined."containerData"->>'brand')
        WHERE combined.date >= cf.last_cf OR cf.last_cf IS NULL`;
        params = all ? [scope] : [party, scope];
    }

    const rows = await db.all(query, params);
    const searchBrand = brand ? String(brand).trim().toLowerCase() : null;

    const map = {};
    rows.forEach(r => {
        const data = db.parseJson(r.containerData);
        if (!data || !data.brand) return;
        if (searchBrand && String(data.brand).trim().toLowerCase() !== searchBrand) return;

        const b = data.brand;
        const key = `${r.party || ''}|${b}`;
        if (!map[key]) map[key] = { party: r.party || '', brand: b, issued: 0, returned: 0, balance: 0 };
        map[key].issued += parseFloat(data.iss || 0);
        map[key].returned += parseFloat(data.ret || 0);
        map[key].balance += (parseFloat(data.iss || 0) - parseFloat(data.ret || 0));
    });

    const list = Object.values(map);
    list.sort((a, b) => a.party.localeCompare(b.party) || a.brand.localeCompare(b.brand));
    res.json(list);
}));

// ==========================================
// 8. BUSINESS (TENANT) MANAGEMENT — SUPER ADMIN
// ==========================================

// Maps a businesses row into the admin_profile shape the frontend expects
// (profile.html form + sideBar avatar endpoint stay unchanged).
function businessToProfile(b) {
    if (!b) {
        return {
            fullName: '', email: '', phone: '', role: 'Administrator', firmName: '',
            address: '', avatar: '', city: '', state: '', market: '', gstin: '', pan: '', plan: '', status: '', modules: [] // market: FIX (2026-09-17)
        };
    }
    return {
        id: b.id,
        userId: b.userId,
        slug: b.slug,
        fullName: b.ownerName || '',
        ownerName_hi: b.ownerName_hi || '',
        email: b.email || '',
        phone: b.phone || '',
        phone_hi: b.phone_hi || '',
        role: 'Administrator',
        firmName: b.firmName || '',
        firmName_hi: b.firmName_hi || '',
        address: b.address || '',
        address_hi: b.address_hi || '',
        city: b.city || '',
        state: b.state || '',
        market: b.market || '', // FIX (2026-09-17): Market/Mandi field
        gstin: b.gstin || '',
        pan: b.pan || '',
        plan: b.plan || 'Free',
        planAmount: b.plan_amount || '',
        endsOn: b.trial_ends_on || '',
        status: b.status || '',
        avatar: avatars.toUrl(b.avatar) || '',
        modules: (b.modules && Array.isArray(b.modules) && b.modules.length) ? b.modules : []
    };
}

function slugify(text) {
    return String(text || '').toLowerCase().trim().replace(/[^a-z0-9]+/g, '-').replace(/^-+|-+$/g, '');
}

app.get('/api/businesses', auth.requireRole(['superadmin']), handle(async (req, res) => {
    await trial.flipExpiredTrials();
    const rows = await db.all(
        `SELECT b.id, b."userId", b.slug, b."firmName", b."ownerName", b.email, b.phone, b.address,
                b."address_hi", b."ownerName_hi", b."firmName_hi", b."phone_hi", b.city, b.state,
                b.gstin, b.pan, b.plan, b.plan_amount, b.status, b.trial_days,
                -- FIX (2026-09-24): DATE columns cast to 'YYYY-MM-DD' so they never shift a day
                -- through JS Date/ISO timezone conversion on the customer list.
                to_char(b.trial_ends_on, 'YYYY-MM-DD') AS trial_ends_on,
                to_char(b.plan_started_on, 'YYYY-MM-DD') AS plan_started_on,
                b.avatar, b.modules, b."createdAt",
                -- FIX (2026-09-28): migration columns were missing here, so the list's
                -- "Migrated" badge never showed and its Approve button could never render.
                b.migration_status, b.migration_error,
                b.hindi_status, b.hindi_error,
                u.username,
                (SELECT COUNT(*) FROM munshi_profile m WHERE m."businessId" = b.id)::int AS "userCount",
                (SELECT COUNT(*)::int FROM login_log ll WHERE ll.business_id = b.id) AS "loginCount",
                (SELECT MAX(ll2.created_at)::text FROM login_log ll2 WHERE ll2.business_id = b.id) AS "lastLogin"
         FROM businesses b
         LEFT JOIN users u ON u.id = b."userId"
         WHERE b.trashed_at IS NULL
         ORDER BY b.id DESC`
    );
    res.json(rows || []);
}));

app.get('/api/businesses/:id', auth.requireRole(['superadmin']), handle(async (req, res) => {
    await trial.flipExpiredTrials();
    const row = await db.get(
        `SELECT b.id, b."userId", b.slug, b."firmName", b."ownerName", b.email, b.phone, b.address,
                b."address_hi", b."ownerName_hi", b."firmName_hi", b."phone_hi", b.city, b.state,
                b.gstin, b.pan, b.plan, b.plan_amount, b.status, b.trial_days,
                -- FIX (2026-09-24): DATE columns cast to 'YYYY-MM-DD' so the edit form never
                -- shows a timezone-shifted start/end day.
                to_char(b.trial_ends_on, 'YYYY-MM-DD') AS trial_ends_on,
                to_char(b.plan_started_on, 'YYYY-MM-DD') AS plan_started_on,
                b.avatar, b.modules, b.direct_sales_enabled, b."createdAt", b.hindi_status,
                u.username,
                (SELECT COUNT(*) FROM munshi_profile m WHERE m."businessId" = b.id)::int AS "userCount",
                COALESCE(
                    (SELECT jsonb_agg(jsonb_build_object('id', ms.id, 'fullName', ms."fullName",
                                                        'fullName_hi', ms."fullName_hi",
                                                        'username', ms.username, 'phone', ms.phone)
                                      ORDER BY ms."fullName")
                     FROM munshi_profile ms WHERE ms."businessId" = b.id),
                    '[]'::jsonb
                ) AS munshis
         FROM businesses b
         LEFT JOIN users u ON u.id = b."userId"
         WHERE b.id = $1 AND b.trashed_at IS NULL`,
        [req.params.id]
    );
    if (!row) return res.status(404).json({ error: 'Business not found' });
    res.json(row);
}));

// Reset a firm's Admin or Munshi password (superadmin only).
// Min length unified to 6 for both roles.
app.post('/api/businesses/:id/reset-password', auth.requireRole(['superadmin']), handle(async (req, res) => {
    const bid = req.params.id;
    const { kind, munshiId, password } = req.body || {};

    if (kind !== 'admin' && kind !== 'munshi') {
        return res.status(400).json({ error: 'Invalid kind — use "admin" or "munshi"' });
    }

    const pw = String(password == null ? '' : password);
    if (pw.length < 6) {
        return res.status(400).json({ error: 'Password must be at least 6 characters' });
    }

    const firm = await db.get(`SELECT id, "userId" FROM businesses WHERE id = $1`, [bid]);
    if (!firm) return res.status(404).json({ error: 'Business not found' });

    const hsh = bcrypt.hashSync(pw, 10);

    if (kind === 'admin') {
        if (!firm.userId) return res.status(404).json({ error: 'No admin account attached to this business' });
        await db.run(`UPDATE users SET password_hash = $1 WHERE id = $2`, [hsh, firm.userId]);
        return res.json({ message: 'Admin password updated successfully' });
    }

    const mid = Number(munshiId);
    if (!mid) return res.status(400).json({ error: 'Munshi is required' });
    const r = await db.run(
        `UPDATE munshi_profile SET password = $1 WHERE id = $2 AND "businessId" = $3`,
        [hsh, mid, bid]
    );
    // FIX (2026-09-16): pg Result exposes .rowCount, not .changes — .changes was always undefined,
    // so every munshi reset returned 404 even on success.
    if (!r || !r.rowCount) return res.status(404).json({ error: 'Munshi not found in this firm' });
    res.json({ message: 'Munshi password updated successfully' });
}));

app.get('/api/businesses/:id/history', auth.requireRole(['superadmin']), handle(async (req, res) => {
    const rows = await db.all(
        `SELECT p.id, p.business_id, p.plan,
                -- FIX (2026-09-24): DATE casts + IST change time, so plan history never shows a
                -- shifted start/end/when day.
                to_char(p.plan_started_on, 'YYYY-MM-DD') AS plan_started_on,
                to_char(p.trial_ends_on, 'YYYY-MM-DD') AS trial_ends_on,
                to_char(p.changed_at AT TIME ZONE 'Asia/Kolkata', 'YYYY-MM-DD') AS changed_at,
                p.plan_amount, p.action, p.changed_by
         FROM plan_log p WHERE p.business_id = $1 ORDER BY p.changed_at DESC, p.id DESC`,
        [req.params.id]
    );
    res.json(rows || []);
}));

// Per-business usage counts (Farmers/Contacts/Items/Purchases/Sales/Kisanpatti),
// scoped to the tenant the business belongs to.
app.get('/api/businesses/:id/usage', auth.requireRole(['superadmin']), handle(async (req, res) => {
    const biz = await db.get('SELECT id FROM businesses WHERE id = $1', [req.params.id]);
    if (!biz) return res.status(404).json({ error: 'Business not found' });
    const scope = biz.id;
    const [contacts, items, purchases, sales, kisanPatti] = await Promise.all([
        db.get(`SELECT COUNT(*)::int AS c FROM parties WHERE "tenantId" = $1`, [scope]),
        db.get(`SELECT COUNT(*)::int AS c FROM items WHERE "tenantId" = $1`, [scope]),
        db.get(`SELECT COUNT(*)::int AS c FROM purchases WHERE "tenantId" = $1`, [scope]),
        db.get(`SELECT COUNT(*)::int AS c FROM sales WHERE "tenantId" = $1`, [scope]),
        db.get(`SELECT COUNT(*)::int AS c FROM kisan_patti WHERE "tenantId" = $1`, [scope])
    ]);
    res.json({
        contacts: contacts ? contacts.c : 0,
        items: items ? items.c : 0,
        purchases: purchases ? purchases.c : 0,
        sales: sales ? sales.c : 0,
        kisanPatti: kisanPatti ? kisanPatti.c : 0
    });
}));

app.get('/api/businesses/:id/migration-status', auth.requireRole(['superadmin']), handle(async (req, res) => {
    const row = await db.get(
        `SELECT migration_status, migration_progress, migration_percent, migration_error, migration_started_at, migration_finished_at, migration_job_id,
                hindi_status, hindi_progress, hindi_percent, hindi_error, hindi_started_at, hindi_finished_at
         FROM businesses WHERE id = $1`,
        [req.params.id]
    );
    if (!row) return res.status(404).json({ error: 'Business not found' });
    // MIGRATION_MISMATCH review list from the latest job's result (empty when
    // the run had no uncovered LEDGER posts).
    const job = await db.get(
        `SELECT result FROM migration_jobs WHERE business_id = $1 ORDER BY id DESC LIMIT 1`,
        [req.params.id]
    );
    row.mismatches = (job && job.result && Array.isArray(job.result.mismatches)) ? job.result.mismatches : [];
    res.json(row);
}));

// Migration review list for the superadmin console page (all tenants in one
// table — Migration Review in the sidebar). Live view of party_ledger_adjustments
// rows the SVSoft pipeline imported: uncovered LEDGER posts (MIGRATION_MISMATCH)
// and unapproved trial-balance reconcile residuals (approved = false, note
// S.V.SOFT ...), so it stays correct even after rows are deleted.
app.get('/api/ledger/migration-mismatches', auth.requireRole(['superadmin']), handle(async (req, res) => {
    const rows = await db.all(
        `SELECT a.id, a.party, a.amount::float8 AS amount,
                to_char(a.as_of, 'YYYY-MM-DD') AS as_of, a.note, a.approved,
                a."tenantId", b."firmName", b.slug
         FROM party_ledger_adjustments a
         LEFT JOIN businesses b ON b.id = a."tenantId"
         WHERE a.migration_reviewed_at IS NULL AND b.trashed_at IS NULL
           AND (a.kind = 'MIGRATION_MISMATCH'
                OR (a.approved = false AND (a.note LIKE 'S.V.SOFT%' OR a.note LIKE 'migration:%')))
         ORDER BY a."tenantId", a.as_of, a.id`
    );
    res.json(rows || []);
}));

app.post('/api/ledger/migration-mismatches/:id/keep', auth.requireRole(['superadmin']), handle(async (req, res) => {
    const r = await db.run(
        `UPDATE party_ledger_adjustments
         SET migration_reviewed_at = COALESCE(migration_reviewed_at, now())
         WHERE id = $1 AND kind = 'MIGRATION_MISMATCH' AND approved = true AND migration_reviewed_at IS NULL
           AND NOT EXISTS (SELECT 1 FROM businesses b
                           WHERE b.id = party_ledger_adjustments."tenantId" AND b.trashed_at IS NOT NULL)
         RETURNING id, party, amount::float8 AS amount, migration_reviewed_at, "tenantId"`,
        [req.params.id]
    );
    if (!r.rows.length) return res.status(404).json({ error: 'Migration adjustment not found' });
    res.json({ message: 'Kept', adjustment: r.rows[0] });
}));

// Approve a migration-derived trial-balance reconcile residual (superadmin
// checked it against the legacy print). Scoped to unapproved migration-owned
// rows so this endpoint can never touch manually created adjustments.
app.post('/api/ledger/migration-mismatches/:id/approve', auth.requireRole(['superadmin']), handle(async (req, res) => {
    const r = await db.run(
        `UPDATE party_ledger_adjustments
         SET approved = true, migration_reviewed_at = COALESCE(migration_reviewed_at, now())
         WHERE id = $1 AND approved = false AND migration_reviewed_at IS NULL
           AND (note LIKE 'S.V.SOFT%' OR note LIKE 'migration:%')
           AND NOT EXISTS (SELECT 1 FROM businesses b
                           WHERE b.id = party_ledger_adjustments."tenantId" AND b.trashed_at IS NOT NULL)
         RETURNING id, party, amount::float8 AS amount, approved, migration_reviewed_at, "tenantId"`,
        [req.params.id]
    );
    if (!r.rows.length) return res.status(404).json({ error: 'Migration adjustment not found' });
    res.json({ message: 'Approved', adjustment: r.rows[0] });
}));

// Remove a migration review row (superadmin decided the legacy LEDGER post was
// a duplicate / wrong, or rejected a reconcile residual). Old MIGRATION_MISMATCH
// rows stay deletable by kind; unapproved migration-derived rows by ownership
// note — approved opening-balance / CASH_OUT adjustments can never be touched.
app.delete('/api/ledger/adjustments/:id', auth.requireRole(['superadmin']), handle(async (req, res) => {
    const r = await db.run(
        `UPDATE party_ledger_adjustments
         SET approved = false, migration_reviewed_at = now()
         WHERE id = $1 AND migration_reviewed_at IS NULL
           AND (kind = 'MIGRATION_MISMATCH'
                OR (approved = false AND (note LIKE 'S.V.SOFT%' OR note LIKE 'migration:%')))
           AND NOT EXISTS (SELECT 1 FROM businesses b
                           WHERE b.id = party_ledger_adjustments."tenantId" AND b.trashed_at IS NOT NULL)
         RETURNING id, party, amount::float8 AS amount, "tenantId"`,
        [req.params.id]
    );
    if (!r.rows.length) return res.status(404).json({ error: 'Migration adjustment not found' });
    res.json({ message: 'Deleted', adjustment: r.rows[0] });
}));

// Convert all of a tenant's party names to Hindi (Google translation, same
// provider pair as Party Masters). Runs in the background; poll
// /migration-status for hindi_status / hindi_percent. Idempotent: names that
// already contain Devanagari are skipped by the backfill's NEEDS filter.
const hindiRunning = new Set();
app.post('/api/businesses/:id/convert-hindi', auth.requireRole(['superadmin']), handle(async (req, res) => {
    const biz = await db.get('SELECT id FROM businesses WHERE id = $1', [req.params.id]);
    if (!biz) return res.status(404).json({ error: 'Business not found' });
    if (hindiRunning.has(biz.id)) {
        return res.status(409).json({ error: 'A Hindi conversion is already running for this business.' });
    }
    const current = await db.get('SELECT hindi_status FROM businesses WHERE id = $1', [biz.id]);
    if (current && current.hindi_status === 'running') {
        return res.status(409).json({ error: 'A Hindi conversion is already running for this business.' });
    }

    hindiRunning.add(biz.id);
    try {
        await db.run(
            `UPDATE businesses SET hindi_status='running', hindi_progress='Starting conversion...', hindi_percent=1,
                 hindi_error=NULL, hindi_started_at=now(), hindi_finished_at=NULL WHERE id=$1`,
            [biz.id]
        );
    } catch (error) {
        hindiRunning.delete(biz.id);
        throw error;
    }

    res.json({ started: true, hindi_status: 'running' });

    // Background job — same core as npm run db:backfill-hindi (party names only,
    // scoped to this tenant). onProgress throttles DB writes to every 100 names.
    backfillHindi({
        apply: true,
        tables: ['parties'],
        tenantId: biz.id,
        pool: db.pool,
        quiet: true,
        onProgress: ({ done, total }) => {
            const pct = Math.max(2, Math.min(99, Math.round((done / Math.max(total, 1)) * 100)));
            db.run(`UPDATE businesses SET hindi_percent=$2, hindi_progress=$3 WHERE id=$1 AND hindi_status='running'`,
                [biz.id, pct, `Converting party names (${done}/${total})...`])
                .catch((err) => console.error('[hindi] progress write failed biz', biz.id, ':', err && err.message));
        }
    })
        .then(({ converted, failed, failures }) => {
            const msg = `Converted ${converted}, failed ${failed}`;
            console.log(`[hindi] biz ${biz.id}: ${msg}`);
            return db.run(
                `UPDATE businesses SET hindi_status='completed', hindi_percent=100, hindi_progress=$2,
                     hindi_error=$3, hindi_finished_at=now() WHERE id=$1`,
                [biz.id, msg, failed ? failures.slice(0, 10).map(f => `${f.name}: ${f.error}`).join('; ').slice(0, 1900) : null]
            );
        })
        .catch((err) => {
            console.error('[hindi] conversion failed biz', biz.id, ':', err.message);
            return db.run(
                `UPDATE businesses SET hindi_status='failed', hindi_progress='Conversion failed',
                     hindi_error=$2, hindi_finished_at=now() WHERE id=$1`,
                [biz.id, String(err.message || err).slice(0, 2000)]
            );
        })
        .finally(() => hindiRunning.delete(biz.id));
}));

app.post('/api/businesses', auth.requireRole(['superadmin']), upload.single('legacyData'), handle(async (req, res) => {
    const created = await withLegacyUpload(req.file, async stage => {
        // FIX (2026-09-17): Market/Mandi field — destructure
        const { companyName, ownerName, mobileNumber, emailAddress, address, city, state, market, gstin, pan, username, password, plan, planAmount, trialDays, endsOn, planStartedOn, modules, companyNameHi, ownerNameHi } = req.body || {};

        // No default Modules Permission (2026-09-14): the Super Admin must explicitly
        // pick at least one of Sales Patti / Kisan Patti. normalizeModules never injects
        // Sales, so an empty pick yields '[]' which is rejected with a 400 — a tenant
        // cannot be completed without at least one Modules Permission.
        // FIX (2026-09-15): replaced undefined strictModules() with normalizeModules()
        // — strictModules() did not exist anywhere, so save always crashed with a
        // ReferenceError instead of reaching this validation.
        const pickedModules = normalizeModules(modules);
        if (pickedModules === '[]') {
            return { status: 400, error: 'Select at least one Modules Permission (Sales Patti and/or Kisan Patti).' };
        }
        if (!companyName || !username || !password) {
            return { status: 400, error: 'Firm/Company name, username and password are required' };
        }
        if (password.length < 6) return { status: 400, error: 'Password must be at least 6 characters' };

        // VALIDATION: Mobile number must be exactly 10 digits, first digit 6/7/8/9
        const mobStr = String(mobileNumber || '').trim();
        if (!mobStr || !/^[6-9]\d{9}$/.test(mobStr)) {
            return { status: 400, error: 'Mobile number must be exactly 10 digits and start with 6, 7, 8, or 9.' };
        }

        const pi = planInput(req.body, null);
        if (pi.error) return { status: 400, error: pi.error };
        const planNorm = pi.plan;
        const planAmt = pi.planAmount;
        const trialEnd = resolvePlanEndsOn(trialDays, endsOn);
        // FIX (2026-09-15): added trialDays !== null guard — the create form sends
        // trialDays: null when "No trial / I will set the date" is picked, and
        // parseInt(null) = NaN crashed the integer column. trial_days stays null;
        // the manually-set end date is what matters.
        const trialDayNum = (trialEnd && trialDays !== undefined && trialDays !== null && trialDays !== '' && trialDays !== 'No trial') ? parseInt(trialDays, 10) : null;
        let planStarted = (planNorm === 'Paid' && trialEnd)
            ? (planStartedOn && /^\d{4}-\d{2}-\d{2}$/.test(String(planStartedOn)) ? String(planStartedOn) : todayIST())
            : null;

        const existingUser = await db.get('SELECT id FROM users WHERE username = $1', [username]);
        if (existingUser) return { status: 409, error: 'Username already taken' };

        const baseSlug = slugify(companyName) || 'business';
        let slug = baseSlug;
        for (let i = 2; i < 1000; i++) {
            const dup = await db.get('SELECT id FROM businesses WHERE slug = $1', [slug]);
            if (!dup) break;
            slug = baseSlug + '-' + i;
        }

        const hsh = bcrypt.hashSync(password, 10);
        // CHANGE (2026-10-29 11:19): Firm/Owner ka Hindi naam create ke waqt hi save karo.
        // Reason: Hindi bill firmName_hi/ownerName_hi use karta hai; pehle naya business
        // bina Hindi naam ke banta tha aur Hindi bill me English naam aata tha.
        // Columns businesses table me pehle se hain (db/schema.sql) — koi migration nahi.
        const companyNameHiVal = String(companyNameHi || '').trim().slice(0, 200);
        const ownerNameHiVal = String(ownerNameHi || '').trim().slice(0, 200);
        // Commit the firm and its queued job together. Unreadable archives
        // roll back the new firm and login, while parsing still happens in the worker.
        return db.withTransaction(async client => {
            const u = await client.query(
                `INSERT INTO users (username, password_hash, role, status) VALUES ($1, $2, 'admin', 'pending') ON CONFLICT (username) DO NOTHING RETURNING id`,
                [username, hsh]
            );
            if (!u.rowCount) return { status: 409, error: 'Username already taken' };
            // FIX (2026-09-17): Market/Mandi saved at business creation
            const b = await client.query(
                `INSERT INTO businesses ("userId", slug, "firmName", "ownerName", email, phone, address, city, state, market, gstin, pan, plan, plan_amount, status, modules, trial_days, trial_ends_on, plan_started_on, "firmName_hi", "ownerName_hi")
                 VALUES ($1, $2, $3, $4, $5, $6, $7, $8, $9, $10, $11, $12, $13, $14, 'pending', $15, $16, $17, $18, $19, $20) RETURNING id`,
                [u.rows[0].id, slug, companyName, ownerName || '', emailAddress || '', mobileNumber || '', address || '', city || '', state || '', market || '', gstin || '', pan || '', planNorm, planAmt, pickedModules, trialDayNum, trialEnd, planStarted, companyNameHiVal, ownerNameHiVal]
            );
            const bizId = b.rows[0].id;
            await ensureBagContainerBrands(client, bizId);
            if (planStarted) {
                await client.query(
                    `INSERT INTO plan_log (business_id, plan, plan_started_on, trial_ends_on, plan_amount, action, changed_by)
                     VALUES ($1, $2, $3, $4, $5, 'set', $6)`,
                    [bizId, planNorm, planStarted, trialEnd, planAmt,
                     req.session.user ? `${req.session.user.username || 'superadmin'} (superadmin)` : 'superadmin (superadmin)']
                );
            }
            const migration = req.file
                ? await insertMigrationJob(client, { id: bizId, slug }, stage(bizId),
                    `${req.session.user.username || 'superadmin'} (superadmin)`)
                : null;
            return { bizId, jobId: migration?.jobId };
        });
    });
    if (created.error) return res.status(created.status).json({ error: created.error });
    const { bizId, jobId } = created;
    res.json({
        id: bizId,
        message: 'Business created. Pending Super Admin approval.',
        migration: jobId ? 'queued' : 'No legacy data imported.',
        ...(jobId ? { jobId } : {})
    });
    if (jobId) enqueueMigrationJob(jobId);
}));

// Re-run the legacy S.V.SOFT import for a business that already exists. The upload is
// required (no reuse of the previous folder) so the button can also fix an upload that
// was itself wrong. Only meaningful once a previous attempt failed.
app.post('/api/businesses/:id/migration', auth.requireRole(['superadmin']), upload.single('legacyData'), handle(async (req, res) => {
    if (!req.file) return res.status(400).json({ error: 'Choose a .zip file or a legacy data folder first.' });
    const { jobId } = await queueMigrationFromUpload(req.params.id, req.file,
        `${req.session.user.username || 'superadmin'} (superadmin)`);
    res.json({ ok: true, jobId });
    enqueueMigrationJob(jobId);
}));

app.post('/api/businesses/7/re-migrate', auth.requireRole(['superadmin']), handle(async (req, res) => {
    const { jobId } = await queueServerRemigration(`${req.session.user.username || 'superadmin'} (superadmin)`);
    res.json({ ok: true, jobId });
    enqueueMigrationJob(jobId);
}));

app.put('/api/businesses/:id', auth.requireRole(['superadmin']), handle(async (req, res) => {
    // FIX (2026-09-17): Market/Mandi field — destructure (superadmin edit)
    const { companyName, ownerName, mobileNumber, emailAddress, address, city, state, market, gstin, pan, plan, planAmount, trialDays, endsOn, planStartedOn, planLogAction, modules, companyNameHi, ownerNameHi } = req.body || {};
    const existing = await db.get('SELECT * FROM businesses WHERE id = $1', [req.params.id]);
    if (!existing) return res.status(404).json({ error: 'Business not found' });

    // VALIDATION: Mobile number must be exactly 10 digits, first digit 6/7/8/9 (edit route)
    const mobEdit = String(mobileNumber || existing.phone || '').trim();
    if (!mobEdit || !/^[6-9]\d{9}$/.test(mobEdit)) {
        return res.status(400).json({ error: 'Mobile number must be exactly 10 digits and start with 6, 7, 8, or 9.' });
    }

    if (planStartedOn !== undefined && planStartedOn !== null && planStartedOn !== ''
        && !/^\d{4}-\d{2}-\d{2}$/.test(String(planStartedOn))) {
        return res.status(400).json({ error: 'planStartedOn must be YYYY-MM-DD (or blank to clear)' });
    }
    const planStart = planStartedOn === undefined
        ? existing.plan_started_on
        : (planStartedOn === '' ? null : String(planStartedOn));

    // Plan model: explicit `endsOn` (date box) wins; otherwise the trialDays dropdown
    // (7/15/30/90/180/365) computes planStart + period (calendar-correct);
    // blank/past = no end date (never auto-expires).
    const trialEnd = resolvePlanEndsOn(trialDays, endsOn, planStart);
    const trialDayNum = (trialEnd && trialDays !== undefined && trialDays !== null && trialDays !== '' && trialDays !== 'No trial')
        ? parseInt(trialDays, 10) : null;

    const pi = planInput(req.body, existing);
    if (pi.error) return res.status(400).json({ error: pi.error });

    let modsJson = normalizeModules(existing.modules);
    if (modules !== undefined) {
        if (JSON.parse(normalizeModules(modules)).length === 0) {
            return res.status(400).json({ error: 'At least one Modules Permission (Sales Patti / Kisan Patti) is required' });
        }
        modsJson = normalizeModules(modules);
    }

    // FIX (2026-09-17): Market/Mandi saved on superadmin edit
    // CHANGE (2026-10-29 11:19): Hindi naam (firm/owner) bhi update karo. Khaali bheja
    // gaya to purana Hindi naam delete NAHI hota — purane tenants jinki Hindi abhi
    // khaali hai ya translation down hai, unka saved data accidentally na ude.
    const hiFirmVal = (typeof companyNameHi === 'string' && companyNameHi.trim())
        ? companyNameHi.trim().slice(0, 200)
        : (existing.firmName_hi || '');
    const hiOwnerVal = (typeof ownerNameHi === 'string' && ownerNameHi.trim())
        ? ownerNameHi.trim().slice(0, 200)
        : (existing.ownerName_hi || '');
    await db.run(
        `UPDATE businesses SET "firmName"=$1, "ownerName"=$2, email=$3, phone=$4, address=$5, city=$6, state=$7, market=$8, gstin=$9, pan=$10, plan=$11, plan_amount=$12, trial_days=$13, trial_ends_on=$14, modules=$15, plan_started_on=$16, "firmName_hi"=$17, "ownerName_hi"=$18 WHERE id=$19`,
        [
            companyName || existing.firmName,
            ownerName || existing.ownerName || '',
            emailAddress || existing.email || '',
            mobileNumber || existing.phone || '',
            address || existing.address || '',
            city || existing.city || '',
            state || existing.state || '',
            market !== undefined ? (market || '') : (existing.market || ''),
            gstin !== undefined ? (gstin || '') : (existing.gstin || ''),
            pan !== undefined ? (pan || '') : (existing.pan || ''),
            pi.plan,
            pi.planAmount,
            trialDayNum,
            trialEnd,
            modsJson,
            planStart,
            hiFirmVal,
            hiOwnerVal,
            req.params.id
        ]
    );

    // Plan change audit: log only when something (plan / dates / amount) actually changed.
    const changed = dateStr(planStart) !== dateStr(existing.plan_started_on)
        || dateStr(trialEnd) !== dateStr(existing.trial_ends_on)
        || pi.plan !== existing.plan
        || String(pi.planAmount).trim() !== String(existing.plan_amount || '').trim();
    if (changed) {
        let action = String(planLogAction || 'edit');
        if (!['set', 'renew', 'edit'].includes(action)) action = existing.trial_ends_on ? 'edit' : 'set';
        await db.run(
            `INSERT INTO plan_log (business_id, plan, plan_started_on, trial_ends_on, plan_amount, action, changed_by)
             VALUES ($1, $2, $3, $4, $5, $6, $7)`,
            [req.params.id, pi.plan, planStart, trialEnd, pi.planAmount, action,
             req.session.user ? `${req.session.user.username || 'superadmin'} (${req.session.user.role || 'superadmin'})` : 'superadmin (superadmin)']
        );
    }

    // Setting a new future end date on an expired business reactivates it (owner regains write access).
    if (trialEnd && !['active', 'dead'].includes(existing.status)) {
        await db.withTransaction(async (client) => {
            await client.query(`UPDATE businesses SET status = 'active' WHERE id = $1`, [req.params.id]);
            if (existing.userId) {
                await client.query(`UPDATE users SET status = 'active' WHERE id = $1`, [existing.userId]);
            }
        });
        return res.json({ message: 'Business updated and reactivated (new plan period started)' });
    }
    res.json({ message: 'Business updated successfully' });
}));

// Modules-only save: updates ONLY the module flags — never touches plan, dates or
// plan_log, so toggling permissions does not append a new Plan & Payment History row.
app.put('/api/businesses/:id/modules', auth.requireRole(['superadmin']), handle(async (req, res) => {
    const modsJson = normalizeModules(req.body && req.body.modules);
    if (JSON.parse(modsJson).length === 0) {
        return res.status(400).json({ error: 'At least one Modules Permission (Sales Patti / Kisan Patti) is required' });
    }
    const direct = req.body?.directSalesEnabled;
    if (direct === true && !JSON.parse(modsJson).includes('sales')) {
        return res.status(400).json({ error: 'Enable Sales Patti to use Direct Sale.' });
    }
    await db.run(
        `UPDATE businesses SET modules=$1, direct_sales_enabled=COALESCE($3,direct_sales_enabled) WHERE id=$2`,
        [modsJson, req.params.id, typeof direct === 'boolean' ? direct : null]
    );
    res.json({ message: 'Modules saved successfully' });
}));

app.patch('/api/businesses/:id/status', auth.requireRole(['superadmin']), handle(async (req, res) => {
    const { status } = req.body || {};
    if (!['active', 'suspended', 'expired', 'dead'].includes(status)) {
        return res.status(400).json({ error: "status must be 'active', 'suspended', 'expired' or 'dead'" });
    }
    const biz = await db.get('SELECT status AS st, id, "userId" FROM businesses WHERE id = $1', [req.params.id]);
    if (!biz) return res.status(404).json({ error: 'Business not found' });
    await db.withTransaction(async (client) => {
        if (status === 'active') {
            // Reactivation: a lapsed trial stays consumed (clear it) so the business
            // does not immediately re-expire; a future trial_ends_on is preserved.
            await client.query(
                `UPDATE businesses SET status = 'active',
                    trial_days = CASE WHEN trial_ends_on IS NOT NULL AND trial_ends_on < CURRENT_DATE THEN NULL ELSE trial_days END,
                    trial_ends_on = CASE WHEN trial_ends_on IS NOT NULL AND trial_ends_on < CURRENT_DATE THEN NULL ELSE trial_ends_on END
                 WHERE id = $1`,
                [req.params.id]
            );
        } else {
            await client.query(`UPDATE businesses SET status = $1 WHERE id = $2`, [status, req.params.id]);
        }
        if (biz.userId) {
            await client.query(`UPDATE users SET status = $1 WHERE id = $2`, [status, biz.userId]);
        }
    });
    // Only 'dead' is a full lockout — destroy every live session of this tenant.
    // 'expired' keeps login + reads and only loses write access (guarded at request time),
    // so its sessions stay alive. Super Admin force-setting 'expired' also revalidates.
    if (status === 'dead') {
        const killed = await killBusinessSessions(biz.id);
        if (killed) console.log(`[session-kill] status=${status}: ${killed} session(s) destroyed for Business #${biz.id}`);
    }
    const msg = status === 'active' ? 'Business approved and activated'
        : status === 'dead' ? 'Business marked dead — account access revoked (sessions destroyed)'
        : status === 'expired' ? 'Business expired — access limited to view-only until renewed'
        : 'Business suspended (view-only)';
    res.json({ message: msg });
}));

// ==========================================
// 9a. SUPER ADMIN STATS + ANNOUNCEMENTS
// ==========================================

// Live dashboard stats.
// - totalUsers = every registered admin login + every munshi profile. Super Admin
//   logins are excluded; an admin with no business yet (e.g. a prepared login that
//   has not been attached to a tenant) is intentionally counted.
// - Revenue = manual collections ledger: SUM(payments.amount) inside the current
//   calendar month / Indian FY (Apr 1 -> Mar 31) / lifetime.
app.get('/api/stats', auth.requireRole(['superadmin']), handle(async (req, res) => {
    const now = new Date();
    const fyStartYear = now.getMonth() >= 3 ? now.getFullYear() : now.getFullYear() - 1;
    const toYMD = (d) => istDate(d);
    const fyStart = toYMD(new Date(Date.UTC(fyStartYear, 3, 1))); // Apr 1 of FY
    const monthStart = todayIST().slice(0, 7) + '-01';

    const [{ count: adminCount }, { count: munshiCount }, rev] = await Promise.all([
        db.get(`SELECT COUNT(*)::int AS count FROM users WHERE role = 'admin'`),
        db.get('SELECT COUNT(*)::int AS count FROM munshi_profile'),
        db.get(
            `SELECT COALESCE(SUM(CASE WHEN paid_on >= $1 THEN amount END)::float8, 0) AS month,
                    COALESCE(SUM(CASE WHEN paid_on >= $2 THEN amount END)::float8, 0) AS fy,
                    COALESCE(SUM(amount)::float8, 0) AS lifetime,
                    MAX(paid_on) AS lastPaymentDate
             FROM payments`,
            [monthStart, fyStart]
        )
    ]);
    res.json({
        totalUsers: adminCount + munshiCount,
        fyPeriod: `${fyStartYear}-${String((fyStartYear + 1) % 100).padStart(2, '0')}`,
        monthRevenue: rev ? rev.month : 0,
        fyRevenue: rev ? rev.fy : 0,
        lifetimeRevenue: rev ? rev.lifetime : 0,
        lastPaymentDate: rev && rev.lastPaymentDate ? toYMD(new Date(rev.lastPaymentDate)) : null
    });
}));

// Manual collections ledger (offline billing). Super Admin only.
const PAYMENT_MODES = ['Cash', 'UPI', 'Bank', 'Cheque', 'Adjust'];

app.get('/api/payments', auth.requireRole(['superadmin']), handle(async (req, res) => {
    const limit = Math.min(Math.max(parseInt(req.query.limit, 10) || 5, 1), 50);
    const rows = await db.all(
        `SELECT p.id, p.business_id, p.amount::float8 AS amount, p.mode,
                to_char(p.paid_on, 'YYYY-MM-DD') AS paid_on, p.remark, p.created_at,
                p.invoice_no,
                -- FIX (2026-09-23 15:35): stored bank Transaction / UTR No. returned with
                -- the payment so the invoice prints it without a print-time prompt.
                p.utr_no AS "utrNo",
                -- FIX (2026-09-22 12:57): manual Subscription UN (superadmin-typed), shown on the invoice
                p.subscription_un AS "subscriptionUn", b.modules,
                -- FIX (2026-09-22 12:36): billing period as plain 'YYYY-MM-DD' strings via to_char,
                -- so DATE columns never shift a day through JS Date/ISO timezone conversion.
                to_char(b.plan_started_on, 'YYYY-MM-DD') AS "planStartedOn",
                to_char(b.trial_ends_on, 'YYYY-MM-DD') AS "planEndsOn",
                -- FIX (2026-09-22 12:36): Contact Person / email were missing from the invoice
                b."firmName", b.gstin, b.address, b."phone", b."ownerName", b.email
         FROM payments p
         LEFT JOIN businesses b ON b.id = p.business_id
         ORDER BY p.paid_on DESC, p.id DESC
         LIMIT $1`,
        [limit]
    );
    res.json(rows || []);
}));

app.post('/api/payments', auth.requireRole(['superadmin']), handle(async (req, res) => {
    const { businessId, amount, mode, paidOn, remark, subscriptionUn, utrNo } = req.body || {};
    const bizId = Number(businessId);
    if (!bizId || Number.isNaN(bizId)) return res.status(400).json({ error: 'Select a business' });
    const biz = await db.get('SELECT id FROM businesses WHERE id = $1', [bizId]);
    if (!biz) return res.status(404).json({ error: 'Business not found' });
    const amt = Number(String(amount).replace(/,/g, ''));
    if (!Number.isFinite(amt) || amt <= 0) return res.status(400).json({ error: 'Enter a valid amount greater than zero' });
    const payMode = PAYMENT_MODES.includes(mode) ? mode : 'Cash';
    let paid = paidOn ? String(paidOn).trim() : '';
    if (paid && !/^\d{4}-\d{2}-\d{2}$/.test(paid)) return res.status(400).json({ error: 'paidOn must be a valid YYYY-MM-DD date' });
    if (!paid) paid = todayIST();

    // FIX (2026-09-22 12:36): invoice_no generated inside a transaction guarded by an
    // advisory xact lock so two payments can never receive the same HSK<FY> number.
    const invoiceNo = await db.withTransaction(async (client) => {
        await client.query(`SELECT pg_advisory_xact_lock(hashtext('bd_invoice_no'))`);
        const fy = db.invoiceFySuffix(paid);
        const prefix = db.invoicePrefix(fy);
        const ax = await client.query(
            `SELECT invoice_no FROM payments WHERE invoice_no LIKE $1 ORDER BY invoice_no DESC LIMIT 1`,
            [prefix + '-%']
        );
        const nextNo = db.invoiceNext(ax.rows && ax.rows[0] ? ax.rows[0].invoice_no : null, fy);
        const ins = await client.query(
            `INSERT INTO payments (business_id, amount, mode, paid_on, remark, invoice_no, subscription_un, utr_no)
             VALUES ($1, $2, $3, $4, $5, $6, $7, $8) RETURNING id`,
            [bizId, amt.toFixed(2), payMode, paid, remark ? String(remark).trim() : null, nextNo,
             subscriptionUn ? String(subscriptionUn).trim().slice(0, 100) : null,
             utrNo ? String(utrNo).trim().slice(0, 50) : null]
        );
        return { id: ins.rows && ins.rows[0] ? ins.rows[0].id : null, invoice_no: nextNo };
    });
    res.status(201).json({ id: invoiceNo.id, invoice_no: invoiceNo.invoice_no, message: 'Payment recorded' });
}));

app.delete('/api/payments/:id', auth.requireRole(['superadmin']), handle(async (req, res) => {
    const pid = Number(req.params.id);
    const existing = await db.get('SELECT id FROM payments WHERE id = $1', [pid]);
    if (!existing) return res.status(404).json({ error: 'Payment not found' });
    await db.run('DELETE FROM payments WHERE id = $1', [pid]);
    res.json({ message: 'Payment deleted' });
}));

// ---- BILLING: collection due per Paid firm ----
// plan_amount is TEXT commerce; only trust rows that are pure numbers.
const PLAN_AMT_CAST = `CASE WHEN b.plan_amount ~ '^[0-9]+(\\.[0-9]+)?$' THEN b.plan_amount::float8 ELSE 0 END`;

app.get('/api/billing/due', auth.requireRole(['superadmin']), handle(async (req, res) => {
    const rows = await db.all(
        `SELECT b.id, b."firmName", b.plan, b.status,
                ${PLAN_AMT_CAST} AS expected,
                COALESCE(SUM(p.amount::float8), 0) AS received,
                COALESCE(COUNT(p.id)::int, 0) AS "paymentCount",
                GREATEST(${PLAN_AMT_CAST} - COALESCE(SUM(p.amount::float8), 0), 0) AS due
         FROM businesses b
         LEFT JOIN payments p ON p.business_id = b.id
         WHERE b.trashed_at IS NULL AND COALESCE(b.plan, 'Free') = 'Paid' AND b.status <> 'dead'
         GROUP BY b.id, b."firmName", b.plan, b.status, b.plan_amount
         ORDER BY expected DESC, b.id ASC`
    );
    const totals = await db.get(
        `SELECT COALESCE(SUM(${PLAN_AMT_CAST}), 0) AS expected,
                COALESCE(SUM(p.amount::float8), 0) AS collected
         FROM businesses b
         LEFT JOIN payments p ON p.business_id = b.id
         WHERE b.trashed_at IS NULL AND COALESCE(b.plan, 'Free') = 'Paid' AND b.status <> 'dead'`
    );
    const expected = totals ? totals.expected || 0 : 0;
    const collected = totals ? totals.collected || 0 : 0;
    res.json({
        firms: rows || [],
        totals: { expected, collected, due: Math.max(expected - collected, 0) }
    });
}));

// Resolve the send-time target list for an announcement audience.
// - 'all'         → every business
// - 'active'      → only status='active'
// - 'suspended'   → suspended + dead + expired (any account that is not actively usable)
// - 'custom'      → the explicitly checked businesses
async function resolveAnnouncementTargets({ audience, businessIds }) {
    switch (audience) {
        case 'all': {
            const rows = await db.all('SELECT id FROM businesses WHERE trashed_at IS NULL');
            return rows.map(r => r.id);
        }
        case 'active': {
            const rows = await db.all(`SELECT id FROM businesses WHERE status = 'active' AND trashed_at IS NULL`);
            return rows.map(r => r.id);
        }
        case 'suspended': {
            const rows = await db.all(`SELECT id FROM businesses WHERE status IN ('suspended', 'dead', 'expired') AND trashed_at IS NULL`);
            return rows.map(r => r.id);
        }
        case 'custom': {
            const ids = Array.isArray(businessIds) ? businessIds.map(Number).filter(Boolean) : [];
            if (ids.length === 0) throw Object.assign(new Error('Select at least one business'), { status: 400 });
            const rows = await db.all(`SELECT id FROM businesses WHERE id = ANY($1::int[]) AND trashed_at IS NULL`, [ids]);
            return rows.map(r => r.id);
        }
        default:
            throw Object.assign(new Error("audience must be 'all', 'active', 'suspended' or 'custom'"), { status: 400 });
    }
}

app.post('/api/announcements', auth.requireRole(['superadmin']), handle(async (req, res) => {
    // FIX (2026-09-18): optional durationHours => announcement auto-expires (expires_at = now + hours).
    const { message, audience, businessIds, durationHours } = req.body || {};
    if (!message || !String(message).trim()) {
        return res.status(400).json({ error: 'Announcement message is required' });
    }
    const aud = audience && audience !== 'all' ? audience : 'all';
    let expiresAt = null;
    if (Number(durationHours) > 0) {
        expiresAt = new Date(Date.now() + Number(durationHours) * 3600000);
    }
    let targets;
    try {
        targets = await resolveAnnouncementTargets({ audience: aud, businessIds });
    } catch (err) {
        return res.status(err.status || 500).json({ error: err.message });
    }
    if (targets.length === 0) {
        return res.status(400).json({ error: 'No businesses currently match this audience' });
    }
    const announcementId = await db.withTransaction(async (client) => {
        const a = await client.query(
            `INSERT INTO announcements (message, audience, expires_at) VALUES ($1, $2, $3) RETURNING id`,
            [String(message).trim(), aud, expiresAt] // FIX (2026-09-18): expires_at stored
        );
        const annId = a.rows[0].id;
        for (const bid of targets) {
            await client.query(
                `INSERT INTO announcement_recipients (announcement_id, business_id) VALUES ($1, $2)
                 ON CONFLICT DO NOTHING`,
                [annId, bid]
            );
        }
        return annId;
    });
    // D2/D7: await push to admin devices of targeted businesses (D1: munshi excluded).
    let pushStats = { sent: 0, failed: 0, pruned: 0, businesses: 0 };
    try {
        const msg = String(message).trim();
        const body = msg.length > 180 ? msg.slice(0, 177) + '...' : msg;
        for (const bid of targets) {
            const r = await push.pushToBusiness(db, bid, {
                title: 'Announcement',
                body,
                data: { type: 'announcement', announcementId: String(announcementId) }
            });
            pushStats.sent += r.sent || 0;
            pushStats.failed += r.failed || 0;
            pushStats.pruned += r.pruned || 0;
            if (!r.skipped || r.reason === 'not_configured') pushStats.businesses += 1;
        }
    } catch (e) { console.warn('[push] announcement hook failed:', e.message); }
    res.status(201).json({ message: 'Announcement sent', sentTo: targets.length, push: pushStats });
}));

// FIX (2026-09-18): return expires_at + expired flag for expiry display in UI.
app.get('/api/announcements', auth.requireRole(['superadmin']), handle(async (req, res) => {
    const rows = await db.all(
        `SELECT a.id, a.message, a.audience, a.created_at, a.expires_at,
                (a.expires_at IS NOT NULL AND a.expires_at <= now()) AS expired,
                (SELECT COUNT(*)::int FROM announcement_recipients r WHERE r.announcement_id = a.id) AS "recipientCount",
                (SELECT COALESCE(array_agg(b."firmName" ORDER BY b."firmName"), '{}'::text[])::text[]
                 FROM announcement_recipients r2
                 JOIN businesses b ON b.id = r2.business_id
                 WHERE r2.announcement_id = a.id) AS "recipientNames"
         FROM announcements a
         ORDER BY a.id DESC`
    );
    res.json(rows || []);
}));

// ==========================================
// 8.5 ADMIN DASHBOARD LIVE API
// ==========================================

// Amount/qty columns are TEXT (sqlite heritage); parse like the ledgers do.
const NUM = (v) => {
    const n = Number(String(v == null ? '' : v).replace(/[^\d.-]/g, ''));
    return Number.isFinite(n) ? n : 0;
};

app.get('/api/dashboard', handle(async (req, res) => {
    const u = req.session.user;
    const scope = tenantScope(u);

    // FIX (2026-09-26): server-side aggregation. Previously this endpoint shipped
    // EVERY purchase + sale row (tenant 20: 57,424 rows ≈ 7.4 MB) and summed them
    // in the browser. Now all KPIs are computed in SQL; only a tiny recent-window
    // and the notifications payload are returned. Output shape is byte-identical.
    const tWhere = scope == null ? 'TRUE' : '"tenantId" = $1';
    const tParams = scope == null ? [] : [scope];

    // Numeric cast that mirrors the retired client NUM() exactly, including negative
    // adjustment rows ('-24'), which NUM_CAST deliberately ignores. Tolerant pattern.
    const DC = (c) => `(CASE WHEN ${c} ~ '^-?[0-9]+(\\.[0-9]+)?$' THEN ${c}::float8 ELSE 0 END)`;

    const todayStr = todayIST();
    // Day after today, for "as of today" adjustment cutoffs: as_of < tomorrow
    // counts every approved adjustment through today, none from tomorrow on.
    const tomorrowStr = new Date(new Date(todayStr + 'T00:00:00Z').getTime() + 86400000).toISOString().slice(0, 10);
    const monthStr = `${todayStr.slice(0, 7)}-01`;
    const [ty, tm] = todayStr.split('-').map(Number);
    const fyStart = `${tm >= 4 ? ty : ty - 1}-04-01`;

    const [pAgg, sAgg, stock, partyRows, receiptRows, adjRows, recentP, recentS, biz, annRows] = await Promise.all([
        db.get(
            `SELECT COUNT(*) FILTER (WHERE date >= $${tParams.length + 3} AND date <= $${tParams.length + 1}) AS n,
                    COALESCE(SUM(${DC('"amount"')}) FILTER (WHERE date >= $${tParams.length + 3} AND date <= $${tParams.length + 1}), 0) AS amount,
                    COALESCE(SUM(${DC('"amount"')}) FILTER (WHERE date = $${tParams.length + 1}), 0) AS today_amount,
                    COALESCE(SUM(${DC('"amount"')}) FILTER (WHERE date >= $${tParams.length + 2}), 0) AS month_amount
             FROM purchases WHERE ${tWhere}`,
            [...tParams, todayStr, monthStr, fyStart]
        ),
        db.get(
            `SELECT COUNT(*) FILTER (WHERE date >= $${tParams.length + 3} AND date <= $${tParams.length + 1}) AS n,
                    COALESCE(SUM(${DC('"amount"')}) FILTER (WHERE date >= $${tParams.length + 3} AND date <= $${tParams.length + 1}), 0) AS amount,
                    COALESCE(SUM(${DC('"amount"')}) FILTER (WHERE date >= $${tParams.length + 2}), 0) AS month_amount,
                    COALESCE(SUM(${billNetSql()}) FILTER (WHERE date >= $${tParams.length + 3} AND date <= $${tParams.length + 1}), 0) AS bill_net,
                    COALESCE(SUM(${billNetSql()}) FILTER (WHERE date = $${tParams.length + 1}), 0) AS today_bill_net,
                    COALESCE(SUM(${billNetSql()}) FILTER (WHERE date >= $${tParams.length + 2}), 0) AS month_bill_net
             FROM sales WHERE ${tWhere}`,
            [...tParams, todayStr, monthStr, fyStart]
        ),
        db.get(
            `SELECT COUNT(*) AS items,
                    COALESCE(SUM(${DC('"balance"')} * ${DC('"rate"')}), 0) AS value,
                    COALESCE(SUM(CASE WHEN ${DC('"weight"')} > 0 THEN ${DC('"balance"')} ELSE 0 END), 0) AS weight,
                    COALESCE(SUM(CASE WHEN ${DC('"weight"')} = 0 THEN ${DC('"balance"')} ELSE 0 END), 0) AS bags
             FROM purchases WHERE ${tWhere} AND ${DC('"balance"')} > 0`,
            tParams
        ),
        db.all(
            `SELECT UPPER(BTRIM(party)) AS party,
                    COALESCE(SUM(${billNetSql()}), 0) AS billed
             FROM sales WHERE ${tWhere}
             GROUP BY 1`,
            tParams
        ),
        db.all(
            `SELECT UPPER(BTRIM(party)) AS party,
                    COALESCE(SUM(CAST(NULLIF(amount,'') AS NUMERIC)), 0) AS received
             FROM receipts WHERE ${tWhere}
             GROUP BY 1`,
            tParams
        ),
        openingAdjustments(scope == null ? null : scope, null, tomorrowStr),
        db.all(
            `SELECT date, party, item, bags, weight, amount FROM purchases WHERE ${tWhere} ORDER BY date DESC, party DESC, id DESC LIMIT 30`,
            tParams
        ),
        db.all(
            `SELECT date, party, item, bags, weight, amount FROM sales WHERE ${tWhere} ORDER BY date DESC, party DESC, id DESC LIMIT 30`,
            tParams
        ),
        scope == null
            ? db.get(`SELECT *, to_char(trial_ends_on, 'YYYY-MM-DD') AS trial_end_txt FROM businesses WHERE id = $1`, [1])
            : db.get(`SELECT *, to_char(trial_ends_on, 'YYYY-MM-DD') AS trial_end_txt FROM businesses WHERE id = $1`, [scope]),
        scope == null
            ? db.all('SELECT id, message, created_at FROM announcements WHERE (expires_at IS NULL OR expires_at > now()) ORDER BY id DESC LIMIT 10')
            : db.all(
                `SELECT a.id, a.message, a.created_at
                 FROM announcements a
                 JOIN announcement_recipients r ON r.announcement_id = a.id
                WHERE r.business_id = $1 AND (a.expires_at IS NULL OR a.expires_at > now()) ORDER BY a.id DESC LIMIT 10`, [scope]
            )
    ]);

    const toNum = (x) => Number(x) || 0;
    const purchaseAmount = toNum(pAgg.amount);      // current FY
    const todayPurchase = toNum(pAgg.today_amount);
    const monthPurchase = toNum(pAgg.month_amount);
    // Sales/Purchase cards = current FY (Apr–Mar IST). Sales = full bill value (amount + cess).
    // Profit is pass-through-safe (cess remitted): FY profit uses cess-free gross `amount`.
    const salesAmount = toNum(sAgg.bill_net);       // current FY
    const todaySales = toNum(sAgg.today_bill_net);
    const grossSales = toNum(sAgg.amount);          // current FY gross (cess-free)
    const grossMonthSales = toNum(sAgg.month_amount);

    // Stock: mirrors purchaseSale.html Live Stock — each purchase lot's Balance
    // column (remaining units) × its Rate. Only live lots (balance > 0) count.
    const stockValue = Math.max(0, toNum(stock.value));
    const stockBags = toNum(stock.bags);
    const stockWeight = toNum(stock.weight);
    const stockItems = toNum(stock.items);

    const profitTotal = grossSales - purchaseAmount; // current FY
    const profitMonth = grossMonthSales - monthPurchase;

    // Recent transactions: newest 7 across both ledgers.
    const trimNum = (n) => Number(n.toFixed(3));
    const fmtQty = (r) => {
        const b = NUM(r.bags), w = NUM(r.weight);
        return b > 0 ? `${trimNum(b)} Bags` : w > 0 ? `${trimNum(w)} Kg` : '';
    };
    const recent = [
        ...recentP.map(p => ({ type: 'purchase', date: p.date, party: p.party || '', item: p.item || '', qty: fmtQty(p), amount: NUM(p.amount) })),
        ...recentS.map(s => ({ type: 'sale', date: s.date, party: s.party || '', item: s.item || '', qty: fmtQty(s), amount: NUM(s.amount) }))
    ]
        .sort((a, b) => (String(b.date) + String(b.party)).localeCompare(String(a.date) + String(a.party)))
        .slice(0, 7);

    // Notifications: announcements for this business + logical alerts.
    // FIX (2026-09-18): expired announcements (expires_at <= now) auto-hidden from the bell.

    const notifications = annRows.map((a) => ({
        key: 'ann:' + a.id,
        icon: 'notif-bell',
        text: a.message,
        time: a.created_at || null
    }));

    if (todaySales === 0) {
        notifications.push({ key: 'nosale:' + todayStr, icon: 'notif-doc', text: 'No sale recorded today yet.', time: null });
    }
    if (biz) {
        if (biz.plan !== 'Paid') {
            notifications.push({ key: 'plan:free', icon: 'notif-user', text: 'Free plan: this business is view-only. Contact your Super Admin to upgrade.', time: null });
        }
        if (biz.status && biz.status !== 'active') {
            notifications.push({ key: 'plan:viewonly:' + biz.status, icon: 'notif-user', text: `View-only mode (${biz.status}): contact your Super Admin to renew your plan.`, time: null });
        }
        if (biz.trial_ends_on) {
            const endTxt = biz.trial_end_txt || '';
            const endStr = endTxt || (biz.trial_ends_on instanceof Date
                ? `${biz.trial_ends_on.getFullYear()}-${pad(biz.trial_ends_on.getMonth() + 1)}-${pad(biz.trial_ends_on.getDate())}`
                : String(biz.trial_ends_on));
            const end = new Date(endStr + 'T00:00:00+05:30');
            const diff = (end.getTime() - new Date(todayStr + 'T00:00:00+05:30').getTime()) / 86400000;
            if (!Number.isNaN(diff) && diff >= 0 && diff <= 7) {
                const leftMsg = diff < 1
                    ? 'ends today (access till end of day)'
                    : `${Math.ceil(diff)} day(s) left`;
                notifications.push({ key: 'trial:' + endStr, icon: 'notif-bell', text: `Your trial ends on ${endStr} (${leftMsg}).`, time: null });
            }
        }
    }
    // Credits: Outstanding = SUM(billNet(sales)) − SUM(receipts) + SUM(approved
    // party_ledger_adjustments), per party, ALL dates — the same formula as the
    // Balance Sheet (export-balance-sheet-csv.js / /api/party-openings). Party
    // names fold with UPPER(BTRIM) on every source. Payments live in the receipts
    // table (2026-09-17 SSOT); sales.received is legacy and must not be used.
    // A fully/over-paid party nets to <= 0 and is dropped from the outstanding
    // list. scripts/check-dashboard-credits.js asserts this parity.
    const partyNet = new Map();
    const foldCredit = (key, billed, received, adjust) => {
        const e = partyNet.get(key) || { party: key, billed: 0, received: 0, adjust: 0 };
        e.billed += toNum(billed);
        e.received += toNum(received);
        e.adjust += toNum(adjust);
        partyNet.set(key, e);
    };
    for (const s of partyRows) foldCredit(s.party || '(party)', s.billed, 0, 0);
    for (const r of receiptRows) foldCredit(r.party || '(party)', 0, r.received, 0);
    for (const a of adjRows || []) foldCredit(a.party || '(party)', 0, 0, a.opening);
    const byParty = [];
    let creditsTotal = 0;
    for (const e of partyNet.values()) {
        const net = e.billed - e.received + e.adjust;
        if (net > 0) {
            e.credit = net;
            byParty.push(e);
            creditsTotal += net;
        }
    }
    byParty.sort((a, b) => b.credit - a.credit);
    for (const e of byParty.slice(0, 3)) {
        if (e.credit >= 50000) {
            notifications.push({ key: 'credit:' + e.party + ':' + monthStr, icon: 'notif-rupee', text: `High credit: ${e.party} owes ₹${e.credit.toLocaleString('en-IN')}.`, time: null });
        }
    }

    res.json({
        totals: { purchaseCount: toNum(pAgg.n), purchaseAmount, todayPurchase, salesCount: toNum(sAgg.n), salesAmount, todaySales },
        stock: { value: stockValue, bags: stockBags, weight: stockWeight, items: stockItems },
        profit: { total: profitTotal, thisMonth: profitMonth },
        credits: { total: creditsTotal, byParty: byParty.slice(0, 6) },
        recent,
        firm: businessToProfile(biz),
        notifications
    });
}));

// ==========================================
// 9. ADMIN & MUNSHI PROFILE APIs (folded into businesses)
// ==========================================

app.get('/api/profile/admin', handle(async (req, res) => {
    const u = req.session.user;
    let row = null;
    if (!u.businessId) {
        if (u.role !== 'superadmin') {
            return res.json(businessToProfile(null));
        }
        row = await db.get(`SELECT * FROM businesses WHERE id = $1`, [1]);
    } else {
        row = await db.get(`SELECT * FROM businesses WHERE id = $1`, [u.businessId]);
    }
    const profile = businessToProfile(row);
    if (row && row.id) {
        profile.tenantId = row.id;
        profile.slug = row.slug || '';
        const cutoff = await db.get(
            `SELECT GREATEST(
                COALESCE((SELECT MAX(date)::text FROM sales WHERE "tenantId" = $1), ''),
                COALESCE((SELECT MAX(date)::text FROM receipts WHERE "tenantId" = $1), '')
             ) AS d`,
            [row.id]
        );
        profile.dataCutoff = (cutoff && cutoff.d) ? String(cutoff.d).slice(0, 10) : '';
    }
    res.json(profile);
}));

// Enabled modules for the logged-in account (used by the sidebar to hide gated pages).
app.get('/api/me/modules', handle(async (req, res) => {
    const u = req.session.user;
    if (u.role === 'superadmin') return res.json(['sales', 'kisan']);
    const biz = await db.get('SELECT modules FROM businesses WHERE id = $1', [u.businessId]);
    res.json((biz && Array.isArray(biz.modules) && biz.modules.length) ? biz.modules : []);
}));

app.put('/api/profile/admin', auth.requireRole(['superadmin', 'admin']), handle(async (req, res) => {
    const u = req.session.user;
    if (!u.businessId && u.role !== 'superadmin') {
        return res.status(400).json({ error: 'No business profile is attached to this account' });
    }
    // FIX (2026-09-17): Market/Mandi field — destructure (admin profile)
    const { fullName, email, phone, firmName, address, market, avatar, city, state, gstin, pan, firmName_hi, ownerName_hi, address_hi, phone_hi } = req.body;
    const bid = Number(u.businessId) || 1;
    const cur = await db.get('SELECT avatar, market FROM businesses WHERE id = $1', [bid]); // market: FIX (2026-09-17)
    const storedAvatar = await avatars.resolveAvatar(cur ? cur.avatar : '', avatar);
    // FIX (2026-09-17): Market/Mandi saved on admin profile update
    await db.run(
        `UPDATE businesses SET "ownerName"=$1, email=$2, phone=$3, "firmName"=$4, address=$5, avatar=$6, city=$7, state=$8, market=$9, gstin=$10, pan=$11, "ownerName_hi"=$13, "firmName_hi"=$14, "address_hi"=$15, "phone_hi"=$16 WHERE id=$12`,
        [fullName || '', email || '', phone || '', firmName || '', address || '', storedAvatar, city || '', state || '', market !== undefined ? (market || '') : (cur && cur.market) || '', gstin || '', pan || '', bid, ownerName_hi || '', firmName_hi || '', address_hi || '', phone_hi || '']
    );
    res.json({ message: "Admin profile saved successfully" });
}));

// CHANGE (2026-10-29 12:17): Hindi naam (firm/owner/address/phone) khud save karo.
// Reason: profile page par Hindi sirf auto-filled DIKH raha tha (Save nahi hua),
// isliye Hindi bill me firm/owner English chhap rahe the. Ab wahi Google translation
// jo profile page dikhata hai, server yahan DB me save kar deta hai — Hindi bill
// asli Hindi naam padhta hai. Purani saved Hindi kabhi overwrite nahi hoti;
// sirf khaali slots bharte hain. Body me values bheje to wahi save hote hain.
app.post('/api/profile/admin/hindi-names', auth.requireRole(['superadmin', 'admin']), handle(async (req, res) => {
    const u = req.session.user;
    if (!u.businessId && u.role !== 'superadmin') {
        return res.status(400).json({ error: 'No business profile is attached to this account' });
    }
    const bid = Number(u.businessId) || 1;
    const row = await db.get(
        `SELECT "firmName", "firmName_hi", "ownerName", "ownerName_hi", address, address_hi, phone, phone_hi
         FROM businesses WHERE id = $1`,
        [bid]
    );
    if (!row) return res.status(404).json({ error: 'Business not found' });

    const body = req.body || {};
    const clean = (v) => String(v || '').trim();
    const apiKey = process.env.GOOGLE_TRANSLATE_API_KEY;
    const devaDigits = (s) => String(s || '').replace(/[0-9]/g, (d) => '०१२३४५६७८९'[+d]);
    const translateOne = async (text) => {
        if (!apiKey || !clean(text)) return '';
        try {
            const out = await translateToHindi(clean(text), apiKey);
            return clean(out && out.translated);
        } catch (e) {
            console.error('[profile/hindi-names] translate failed:', e.message);
            return '';
        }
    };

    const out = {
        firmName_hi: clean(row.firmName_hi) || clean(body.firmName_hi),
        ownerName_hi: clean(row.ownerName_hi) || clean(body.ownerName_hi),
        address_hi: clean(row.address_hi) || clean(body.address_hi),
        phone_hi: clean(row.phone_hi) || clean(body.phone_hi)
    };
    if (!out.firmName_hi) out.firmName_hi = await translateOne(row.firmName);
    if (!out.ownerName_hi) out.ownerName_hi = await translateOne(row.ownerName);
    if (!out.address_hi) out.address_hi = await translateOne(row.address);
    if (!out.phone_hi && clean(row.phone)) out.phone_hi = devaDigits(clean(row.phone).replace(/\D/g, '').slice(0, 10));

    const changed = out.firmName_hi !== clean(row.firmName_hi)
        || out.ownerName_hi !== clean(row.ownerName_hi)
        || out.address_hi !== clean(row.address_hi)
        || out.phone_hi !== clean(row.phone_hi);
    if (changed) {
        await db.run(
            `UPDATE businesses SET "firmName_hi"=$1, "ownerName_hi"=$2, "address_hi"=$3, "phone_hi"=$4 WHERE id=$5`,
            [out.firmName_hi, out.ownerName_hi, out.address_hi, out.phone_hi, bid]
        );
    }
    res.json(Object.assign({ id: bid, saved: changed }, out));
}));

// CHANGE (2026-10-29 13:45): Deewanji (munshi) ka Hindi naam bhi GET me bhejo.
// Reason: Profile / Info Business / Hindi bill ko Deewanji ka chuna hua Hindi naam
// chahiye (Admin ke firmName_hi / ownerName_hi jaisa).
app.get('/api/profile/munshi', handle(async (req, res) => {
    const u = req.session.user;
    let rows;
    if (u.role === 'superadmin') {
        rows = await db.all(`SELECT id, "fullName", "fullName_hi", email, phone, role, username, avatar, "businessId" FROM munshi_profile ORDER BY id ASC`);
    } else if (u.role === 'munshi') {
        rows = await db.all(`SELECT id, "fullName", "fullName_hi", email, phone, role, username, avatar, "businessId" FROM munshi_profile WHERE id = $1`, [u.id]);
    } else {
        rows = await db.all(`SELECT id, "fullName", "fullName_hi", email, phone, role, username, avatar, "businessId" FROM munshi_profile WHERE "businessId" = $1 ORDER BY id ASC`, [u.businessId]);
    }
    // CHANGE (2026-10-29 13:45): Deewanji khud login ho aur uska Hindi naam khaali ho,
    // to yahin auto-fill + save. Reason: Hindi bill ka header Deewanji ka naam dikhata
    // hai; Deewanji ke paas admin-only save endpoint nahi hai, isliye server khud bharta
    // hai (ek hi baar — save hone ke baad dobara translate nahi hota).
    if (u.role === 'munshi' && rows && rows[0] && !String(rows[0].fullName_hi || '').trim()) {
        const hiName = await translateMunshiHindiName(rows[0].fullName);
        if (hiName) {
            await db.run(`UPDATE munshi_profile SET "fullName_hi"=$1 WHERE id=$2`, [hiName, rows[0].id]);
            rows[0].fullName_hi = hiName;
        }
    }
    res.json((rows || []).map((r) => ({ ...r, avatar: avatars.toUrl(r.avatar) })));
}));

// CHANGE (2026-10-29 13:45): Deewanji ke English naam se Hindi naam (Google).
// Reason: Admin ke Hindi naam jaisa hi behaviour — jo translation Auto-fill chips
// me dikhta hai wahi server par save ho. API se seedha Deewanji bane to bhi Hindi
// naam khaali na rahe. Translation fail ho to bas khaali (English naam chalta rahega).
async function translateMunshiHindiName(text) {
    const clean = String(text || '').trim();
    const apiKey = process.env.GOOGLE_TRANSLATE_API_KEY;
    if (!clean || !apiKey) return '';
    try {
        const out = await translateToHindi(clean, apiKey);
        return String((out && out.translated) || '').trim();
    } catch (e) {
        console.error('[munshi/hindi-name] translate failed:', e.message);
        return '';
    }
}

app.post('/api/profile/munshi', auth.requireRole(['superadmin', 'admin']), handle(async (req, res) => {
    const { fullName, email, phone, username, password, avatar, fullName_hi } = req.body;
    const bizId = tenantIdFor(req);
    const hsh = bcrypt.hashSync(password || '', 10);
    const storedAvatar = await avatars.resolveAvatar('', avatar);
    // CHANGE (2026-10-29 13:45): Hindi naam — client ne diya ho to wahi, warna auto-translate.
    const hiName = String(fullName_hi || '').trim() || await translateMunshiHindiName(fullName);
    const r = await db.run(
        `INSERT INTO munshi_profile ("fullName", "fullName_hi", email, phone, role, username, password, avatar, "businessId") VALUES ($1, $2, $3, $4, $5, $6, $7, $8, $9) RETURNING id`,
        [fullName, hiName, email, phone, "Munshi", username, hsh, storedAvatar, bizId]
    );
    res.json({ message: "Munshi added successfully", id: r.rows[0].id, fullName_hi: hiName });
}));

app.put('/api/profile/munshi/:id', auth.requireRole(['superadmin', 'admin']), handle(async (req, res) => {
    const { fullName, email, phone, username, password, avatar, fullName_hi } = req.body;
    const scope = tenantScope(req.session.user);

    const mRow = scope == null
        ? await db.get(`SELECT avatar, "fullName_hi" FROM munshi_profile WHERE id = $1`, [req.params.id])
        : await db.get(`SELECT avatar, "fullName_hi" FROM munshi_profile WHERE id = $1 AND "businessId" = $2`, [req.params.id, scope]);
    const storedAvatar = await avatars.resolveAvatar(mRow ? mRow.avatar : '', avatar);

    // CHANGE (2026-10-29 13:45): Hindi naam kabhi galti se na mite.
    // - Client ne fullName_hi bheja  -> wahi save (khaali bheja to translate se bharo).
    // - Nahi bheja (jaise sirf avatar save) -> purana Hindi naam jaisa hai waisa rakho;
    //   khaali ho to ek baar auto-translate karke bhar do.
    let hiName = mRow ? String(mRow.fullName_hi || '').trim() : '';
    if (Object.prototype.hasOwnProperty.call(req.body || {}, 'fullName_hi')) {
        hiName = String(fullName_hi || '').trim() || await translateMunshiHindiName(fullName);
    } else if (!hiName) {
        hiName = await translateMunshiHindiName(fullName);
    }

    if (password && password.trim() !== "") {
        const hsh = bcrypt.hashSync(password, 10);
        if (scope == null) {
            await db.run(
                `UPDATE munshi_profile SET "fullName"=$1, email=$2, phone=$3, username=$4, password=$5, avatar=$6, "fullName_hi"=$8 WHERE id=$7`,
                [fullName, email, phone, username, hsh, storedAvatar, req.params.id, hiName]
            );
        } else {
            await db.run(
                `UPDATE munshi_profile SET "fullName"=$1, email=$2, phone=$3, username=$4, password=$5, avatar=$6, "fullName_hi"=$9 WHERE id=$7 AND "businessId"=$8`,
                [fullName, email, phone, username, hsh, storedAvatar, req.params.id, scope, hiName]
            );
        }
        res.json({ message: "Munshi profile and password updated", fullName_hi: hiName });
    } else {
        if (scope == null) {
            await db.run(
                `UPDATE munshi_profile SET "fullName"=$1, email=$2, phone=$3, username=$4, avatar=$5, "fullName_hi"=$7 WHERE id=$6`,
                [fullName, email, phone, username, storedAvatar, req.params.id, hiName]
            );
        } else {
            await db.run(
                `UPDATE munshi_profile SET "fullName"=$1, email=$2, phone=$3, username=$4, avatar=$5, "fullName_hi"=$8 WHERE id=$6 AND "businessId"=$7`,
                [fullName, email, phone, username, storedAvatar, req.params.id, scope, hiName]
            );
        }
        res.json({ message: "Munshi profile updated", fullName_hi: hiName });
    }
}));

// CHANGE (2026-10-29 13:45): Deewanji ka Hindi naam khud bharo (agar khaali hai).
// Reason: purane Deewanji records me Hindi naam nahi hai. Profile / Info Business
// page isse ek baar call karta hai — jo Hindi page par auto-fill dikhta hai wahi
// DB me save ho jata hai, taaki Hindi bill me sahi naam aaye. Saved naam kabhi
// overwrite nahi hota (idempotent).
app.post('/api/profile/munshi/:id/hindi-name', auth.requireRole(['superadmin', 'admin']), handle(async (req, res) => {
    const scope = tenantScope(req.session.user);
    const mRow = scope == null
        ? await db.get(`SELECT id, "fullName", "fullName_hi" FROM munshi_profile WHERE id = $1`, [req.params.id])
        : await db.get(`SELECT id, "fullName", "fullName_hi" FROM munshi_profile WHERE id = $1 AND "businessId" = $2`, [req.params.id, scope]);
    if (!mRow) return res.status(404).json({ error: 'Deewanji not found' });

    const clean = (v) => String(v || '').trim();
    let hiName = clean(mRow.fullName_hi) || clean((req.body || {}).fullName_hi);
    if (!hiName) hiName = await translateMunshiHindiName(mRow.fullName);

    const changed = hiName !== clean(mRow.fullName_hi);
    if (changed && hiName) {
        await db.run(`UPDATE munshi_profile SET "fullName_hi"=$1 WHERE id=$2`, [hiName, mRow.id]);
    }
    res.json({ id: mRow.id, saved: changed && !!hiName, fullName_hi: hiName });
}));

app.delete('/api/profile/munshi/:id', auth.requireRole(['superadmin', 'admin']), handle(async (req, res) => {
    const scope = tenantScope(req.session.user);
    const mRow = scope == null
        ? await db.get(`SELECT avatar FROM munshi_profile WHERE id = $1`, [req.params.id])
        : await db.get(`SELECT avatar FROM munshi_profile WHERE id = $1 AND "businessId" = $2`, [req.params.id, scope]);
    if (mRow && mRow.avatar) await avatars.unlinkAvatar(mRow.avatar);
    const query = scope == null
        ? `DELETE FROM munshi_profile WHERE id = $1`
        : `DELETE FROM munshi_profile WHERE id = $1 AND "businessId" = $2`;
    const params = scope == null ? [req.params.id] : [req.params.id, scope];
    await db.run(query, params);
    res.json({ message: "Munshi deleted successfully" });
}));

// Stream a Large-Object avatar to <img> tags. Auth-guarded by the /api middleware.
app.get('/api/avatar/:oid', handle(async (req, res) => {
    const oid = Number(req.params.oid);
    if (!Number.isInteger(oid) || oid <= 0) return res.status(400).json({ error: 'Invalid avatar id' });
    const mime = req.query.mime ? decodeURIComponent(req.query.mime) : 'image/png';
    await avatars.streamAvatarToRes(res, oid, mime);
}));

// ==========================================
// 9.5 SUPER ADMIN CONSOLE (tabbed sections)
// ==========================================

// ---- CUSTOMERS: segmented tenant list (All/Active/Trial/Expiring/Expired/Suspended/Deleted=dead) ----
app.get('/api/customers', auth.requireRole(['superadmin']), handle(async (req, res) => {
    await trial.flipExpiredTrials();
    const segment = String(req.query.segment || 'all').toLowerCase();
    const today = todayIST();
    const future30 = istDate(new Date(Date.now() + 30 * 86400000));

    const whereMap = {
        all: 'TRUE',
        active: `b.status = 'active'`,
        trial: `b.status = 'active' AND COALESCE(b.plan, 'Free') <> 'Paid'`,
        expiring: `b.status <> 'dead' AND b.trial_ends_on IS NOT NULL AND b.trial_ends_on >= $1 AND b.trial_ends_on <= $2`,
        expired: `b.status = 'expired'`,
        suspended: `b.status = 'suspended'`,
        deleted: `b.status = 'dead'`
    };
    const bin = segment === 'recycle';
    const where = bin ? 'b.trashed_at IS NOT NULL' : 'b.trashed_at IS NULL AND (' + (whereMap[segment] || whereMap.all) + ')';
    const params = segment === 'expiring' ? [today, future30] : [];
    const q = String(req.query.q || '').trim();
    let searchClause = '';
    if (q) {
        const like = '%' + q + '%';
        const n = params.length; // 0-based... first placeholder for q = n + 1
        searchClause = ` AND (
            b."firmName" ILIKE $${n + 1} OR b."ownerName" ILIKE $${n + 2} OR
            b."firmName_hi" ILIKE $${n + 3} OR b."ownerName_hi" ILIKE $${n + 4} OR
            COALESCE(u.username, '') ILIKE $${n + 5} OR
            COALESCE(b.phone, '') ILIKE $${n + 6} OR COALESCE(b."phone_hi", '') ILIKE $${n + 7} OR
            COALESCE(b.email, '') ILIKE $${n + 8} OR COALESCE(b.gstin, '') ILIKE $${n + 9}
        )`;
        params.push(like, like, like, like, like, like, like, like, like);
    }

    const rows = await db.all(
        `SELECT b.id, b."userId", b.slug, b."firmName", b."ownerName", b.email, b.phone, b.address,
                b."address_hi", b."ownerName_hi", b."firmName_hi", b."phone_hi", b.city, b.state,
                b.gstin, b.pan, b.plan, b.plan_amount, b.status, b.trial_days,
                -- FIX (2026-09-24): DATE column cast to 'YYYY-MM-DD' — previously returned as an
                -- ISO instant (…T18:30:00.000Z) that displayed the previous day on the Customers page
                -- and in the CSV exports.
                to_char(b.trial_ends_on, 'YYYY-MM-DD') AS trial_ends_on,
                to_char(b.plan_started_on, 'YYYY-MM-DD') AS plan_started_on,
                b.avatar, b.modules, b."createdAt",
                u.username, u.role AS "ownerRole", b.trashed_at AS "trashedAt",
                (SELECT COUNT(*) FROM munshi_profile m WHERE m."businessId" = b.id)::int AS "userCount",
                (SELECT COUNT(*)::int FROM login_log ll WHERE ll.business_id = b.id) AS "loginCount",
                (SELECT MAX(ll2.created_at)::text FROM login_log ll2 WHERE ll2.business_id = b.id) AS "lastLogin"
         FROM businesses b
         LEFT JOIN users u ON u.id = b."userId"
         WHERE ${where}${searchClause}
         ORDER BY ${bin ? 'b.trashed_at DESC, ' : ''}b.id DESC`,
        params
    );
    res.json(rows || []);
}));

// Recycle Bin actions are separate from the existing active/suspended/dead controls.
function recycleAction(operation, message) {
    return handle(async (req, res) => {
        if (!req.is('application/json')) return res.status(415).json({ error: 'Send JSON confirmation for this action.' });
        if (req.get('Sec-Fetch-Site') === 'cross-site') return res.status(403).json({ error: 'Open the Super Admin console to confirm this action.' });
        await businessRecycle.change(operation, req.params.id, req.body?.confirmation, req.session.user);
        res.json({ message });
    });
}

app.post('/api/recycle-bin/:id', auth.requireRole(['superadmin']),
    recycleAction('trash', 'Firm moved to the Recycle Bin.'));
app.post('/api/recycle-bin/:id/restore', auth.requireRole(['superadmin']),
    recycleAction('restore', 'Firm restored.'));
app.delete('/api/recycle-bin/:id', auth.requireRole(['superadmin']),
    recycleAction('purge', 'Firm and its live records permanently deleted.'));

// ---- SUBSCRIPTIONS: overview counts + renewal history ----
app.get('/api/subscriptions/overview', auth.requireRole(['superadmin']), handle(async (req, res) => {
    await trial.flipExpiredTrials();
    const today = todayIST();
    const future30 = istDate(new Date(Date.now() + 30 * 86400000));
    const row = await db.get(
        `SELECT
            COUNT(*)::int AS total,
            COUNT(*) FILTER (WHERE b.status = 'active')::int AS active,
            COUNT(*) FILTER (WHERE b.status = 'active' AND COALESCE(b.plan, 'Free') = 'Paid')::int AS paid,
            COUNT(*) FILTER (WHERE b.status = 'active' AND COALESCE(b.plan, 'Free') <> 'Paid')::int AS trial,
            COUNT(*) FILTER (WHERE b.status <> 'dead' AND b.trial_ends_on IS NOT NULL AND b.trial_ends_on >= $1 AND b.trial_ends_on <= $2)::int AS expiring,
            COUNT(*) FILTER (WHERE b.status = 'expired')::int AS expired,
            COUNT(*) FILTER (WHERE b.status = 'suspended')::int AS suspended,
            COUNT(*) FILTER (WHERE b.status = 'dead')::int AS deleted
         FROM businesses b
         WHERE b.trashed_at IS NULL`,
        [today, future30]
    );
    res.json(row || { total: 0, active: 0, paid: 0, trial: 0, expiring: 0, expired: 0, suspended: 0, deleted: 0 });
}));

app.get('/api/renewals', auth.requireRole(['superadmin']), handle(async (req, res) => {
    const limit = Math.min(Math.max(parseInt(req.query.limit, 10) || 100, 1), 500);
    const rows = await db.all(
        `SELECT p.id, p.business_id, p.plan,
                -- FIX (2026-09-24): DATE casts so renewal start/end never shift a day.
                to_char(p.plan_started_on, 'YYYY-MM-DD') AS plan_started_on,
                to_char(p.trial_ends_on, 'YYYY-MM-DD') AS trial_ends_on,
                p.plan_amount,
                p.action, p.changed_by, p.changed_at, b."firmName"
         FROM plan_log p
         LEFT JOIN businesses b ON b.id = p.business_id
         ORDER BY p.changed_at DESC, p.id DESC
         LIMIT $1`,
        [limit]
    );
    res.json(rows || []);
}));

// ---- BILLING: revenue breakdowns + payment methods ----
app.get('/api/revenue', auth.requireRole(['superadmin']), handle(async (req, res) => {
    const groupBy = String(req.query.groupBy || '').toLowerCase();
    if (groupBy === 'month') {
        const rows = await db.all(
            `SELECT to_char(paid_on, 'YYYY-MM') AS ym, SUM(amount)::float8 AS amount
             FROM payments GROUP BY ym ORDER BY ym`
        );
        return res.json(rows || []);
    }
    if (groupBy === 'business') {
        const rows = await db.all(
            `SELECT p.business_id, b."firmName", SUM(p.amount)::float8 AS amount
             FROM payments p LEFT JOIN businesses b ON b.id = p.business_id
             GROUP BY p.business_id, b."firmName" ORDER BY amount DESC`
        );
        return res.json(rows || []);
    }
    if (groupBy === 'mode') {
        const rows = await db.all(
            `SELECT p.mode, SUM(p.amount)::float8 AS amount, COUNT(*)::int AS "paymentCount"
             FROM payments p GROUP BY p.mode ORDER BY amount DESC`
        );
        return res.json(rows || []);
    }
    const now = new Date();
    const fyStartYear = now.getMonth() >= 3 ? now.getFullYear() : now.getFullYear() - 1;
    const toYMD = (d) => istDate(d);
    const fyStart = toYMD(new Date(Date.UTC(fyStartYear, 3, 1)));
    const monthStart = todayIST().slice(0, 7) + '-01';
    const rev = await db.get(
        `SELECT COALESCE(SUM(CASE WHEN paid_on >= $1 THEN amount END)::float8, 0) AS month,
                COALESCE(SUM(CASE WHEN paid_on >= $2 THEN amount END)::float8, 0) AS fy,
                COALESCE(SUM(amount)::float8, 0) AS lifetime,
                MAX(paid_on) AS lastPaymentDate
         FROM payments`,
        [monthStart, fyStart]
    );
    res.json({
        month: rev ? rev.month : 0,
        fy: rev ? rev.fy : 0,
        lifetime: rev ? rev.lifetime : 0,
        fyPeriod: `${fyStartYear}-${String((fyStartYear + 1) % 100).padStart(2, '0')}`,
        lastPaymentDate: rev && rev.lastPaymentDate ? toYMD(new Date(rev.lastPaymentDate)) : null
    });
}));

app.get('/api/payment-methods', auth.requireRole(['superadmin']), handle(async (req, res) => {
    res.json({ modes: PAYMENT_MODES });
}));

app.post('/api/reminders', auth.requireRole(['superadmin']), handle(async (req, res) => {
    const businessId = Number(req.body && req.body.businessId);
    const type = ['login', 'bills'].indexOf(req.body && req.body.type) > -1 ? req.body.type : 'other';
    const rawReason = req.body && req.body.reasonText ? String(req.body.reasonText).trim() : '';
    if (!businessId || Number.isNaN(businessId)) return res.status(400).json({ error: 'Select a business' });
    const biz = await db.get('SELECT id, "firmName" FROM businesses WHERE id = $1', [businessId]);
    if (!biz) return res.status(404).json({ error: 'Business not found' });

    const kind = 'reminder:' + type;
    const typeLabel = type === 'login' ? 'Login' : type === 'bills' ? 'Bill' : 'Reminder';
    const dup = await db.get(
        `SELECT a.id FROM announcements a
         JOIN announcement_recipients r ON r.announcement_id = a.id
         WHERE r.business_id = $1
           AND (a.kind = $2 OR (a.kind IS NULL AND a.audience = 'reminder'))
           AND a.created_at > now() - interval '7 days'
           AND (a.expires_at IS NULL OR a.expires_at > now())
         LIMIT 1`,
        [businessId, kind]
    );
    if (dup) return res.status(409).json({ error: typeLabel + ' reminder already sent to this firm within the last 7 days' });

    const msg = '📩 Super Admin Reminder: ' + (biz.firmName || 'Firm #' + businessId) + (rawReason ? ' — ' + rawReason.slice(0, 180) : '');
    const expiresAt = new Date(Date.now() + 7 * 86400000);

    const annId = await db.withTransaction(async (client) => {
        const a = await client.query(
            `INSERT INTO announcements (message, audience, kind, expires_at) VALUES ($1, 'reminder', $2, $3) RETURNING id`,
            [msg, kind, expiresAt]
        );
        await client.query(
            `INSERT INTO announcement_recipients (announcement_id, business_id) VALUES ($1, $2) ON CONFLICT DO NOTHING`,
            [a.rows[0].id, businessId]
        );
        return a.rows[0].id;
    });
    let pushStats = { sent: 0, failed: 0, pruned: 0 };
    try {
        const body = msg.length > 180 ? msg.slice(0, 177) + '...' : msg;
        pushStats = await push.pushToBusiness(db, businessId, {
            title: 'Reminder',
            body,
            data: { type: 'reminder', announcementId: String(annId), businessId: String(businessId) }
        });
    } catch (e) { console.warn('[push] reminder hook failed:', e.message); }
    res.status(201).json({ message: 'Reminder sent to ' + (biz.firmName || 'Firm #' + businessId), announcementId: annId, push: pushStats });
}));

// ---- USERS: admins + munshis ----
app.get('/api/users', auth.requireRole(['superadmin']), handle(async (req, res) => {
    const type = String(req.query.type || 'all').toLowerCase();
    const out = [];
    if (type === 'all' || type === 'admins') {
        const admins = await db.all(
            `SELECT u.id, u.username, u.role, u.status, u.created_at,
                    b.id AS "businessId", b."firmName", b.status AS "businessStatus", b.plan
             FROM users u LEFT JOIN businesses b ON b."userId" = u.id
             WHERE u.role = 'admin'
             ORDER BY u.id`
        );
        out.push(...(admins || []).map((r) => ({ ...r, kind: 'admin' })));
    }
    if (type === 'all' || type === 'munshis') {
        const munshis = await db.all(
            `SELECT m.id, m.username, m."fullName", m.role, m."businessId",
                    b."firmName", b.status AS "businessStatus", b.plan
             FROM munshi_profile m LEFT JOIN businesses b ON b.id = m."businessId"
             ORDER BY m.id`
        );
        out.push(...(munshis || []).map((r) => ({ ...r, kind: 'munshi' })));
    }
    res.json(out);
}));

// ---- ANALYTICS ----
app.get('/api/analytics/growth', auth.requireRole(['superadmin']), handle(async (req, res) => {
    const rows = await db.all(
        `SELECT to_char(CAST("createdAt" AS DATE), 'YYYY-MM') AS ym, COUNT(*)::int AS "newCount"
         FROM businesses GROUP BY ym ORDER BY ym`
    );
    res.json(rows || []);
}));

app.get('/api/analytics/conversion', auth.requireRole(['superadmin']), handle(async (req, res) => {
    const [total, paid] = await Promise.all([
        db.get('SELECT COUNT(*)::int AS count FROM businesses'),
        db.get(`SELECT COUNT(DISTINCT business_id)::int AS count FROM plan_log WHERE plan = 'Paid'`)
    ]);
    const t = total ? total.count : 0;
    const p = paid ? paid.count : 0;
    res.json({ total: t, convertedToPaid: p, rate: t > 0 ? Math.round((p / t) * 1000) / 10 : 0 });
}));

app.get('/api/analytics/retention', auth.requireRole(['superadmin']), handle(async (req, res) => {
    const byMonth = await db.all(
        `SELECT to_char(changed_at, 'YYYY-MM') AS ym, COUNT(*)::int AS renewals
         FROM plan_log WHERE action = 'renew' GROUP BY ym ORDER BY ym`
    );
    const expired = await db.get(
        `SELECT COUNT(*)::int AS count FROM businesses WHERE status = 'expired'`
    );
    const total = await db.get('SELECT COUNT(*)::int AS count FROM businesses');
    res.json({
        renewalsByMonth: byMonth || [],
        expired: expired ? expired.count : 0,
        total: total ? total.count : 0,
        churnRate: total && total.count > 0 ? Math.round(((expired ? expired.count : 0) / total.count) * 1000) / 10 : 0
    });
}));

app.get('/api/analytics/usage', auth.requireRole(['superadmin']), handle(async (req, res) => {
    const row = await db.get(
        `SELECT
            (SELECT COUNT(*)::int FROM parties) AS parties,
            (SELECT COUNT(*)::int FROM items) AS items,
            (SELECT COUNT(*)::int FROM purchases) AS purchases,
            (SELECT COUNT(*)::int FROM sales) AS sales,
            (SELECT COUNT(*)::int FROM kisan_patti) AS kisanPatti,
            (SELECT COUNT(*)::int FROM businesses) AS businesses`
    );
    res.json(row || { parties: 0, items: 0, purchases: 0, sales: 0, kisanPatti: 0, businesses: 0 });
}));

// ==========================================
// FIX (2026-09-18): CUSTOMER HEALTH / RETENTION score — Customer Health page.
// Realtime compute from existing tables (login_log, sales, purchases, receipts,
// businesses). No new tables. Default weights below; tune later via app_settings.
// ==========================================
const HEALTH_RULES = {
    login3: 40, login7: 20, login14: 10, // login recency (days)
    activity7: 30, activity14: 15,       // last bill recency (days)
    mobile: 10,                          // android/mobile check-in bonus
    subOk: 20, sub15: 10, sub7: 5        // subscription days remaining
};

app.get('/api/customer-health', auth.requireRole(['superadmin']), handle(async (req, res) => {
    await trial.flipExpiredTrials();
    const [firms, saleAct, buyAct, rcAct] = await Promise.all([
        db.all(
            `SELECT b.id, b."firmName", b."ownerName", b.email, b.phone, b.status, b.plan, b.plan_amount,
                    b.trial_ends_on, u.username,
                    (SELECT COUNT(*)::int FROM login_log ll WHERE ll.business_id = b.id) AS "loginCount",
                    (SELECT MAX(ll2.created_at)::text FROM login_log ll2 WHERE ll2.business_id = b.id) AS "lastLogin",
                    (SELECT MAX(ll3.created_at)::text FROM login_log ll3
                     WHERE ll3.business_id = b.id AND (ll3.user_agent ILIKE '%android%' OR ll3.user_agent ILIKE '%mobile%')) AS "lastMobileLogin"
             FROM businesses b
             LEFT JOIN users u ON u.id = b."userId"
             WHERE b.trashed_at IS NULL
             ORDER BY b.id DESC`
        ),
        db.all('SELECT "tenantId", MAX(date) AS d FROM sales GROUP BY "tenantId"'),
        db.all('SELECT "tenantId", MAX(date) AS d FROM purchases GROUP BY "tenantId"'),
        db.all('SELECT "tenantId", MAX("createdAt") AS c, MAX(date) AS d FROM receipts GROUP BY "tenantId"')
    ]);

    // Latest activity date per firm across sales/purchases/receipts (TEXT date -> string compare works for ISO).
    const actMap = new Map();
    const upd = (bizId, val) => {
        if (!val) return;
        const cur = actMap.get(bizId) || '';
        if (String(val).slice(0, 10) > String(cur).slice(0, 10)) actMap.set(bizId, String(val).slice(0, 10));
    };
    (saleAct || []).forEach(r => upd(r.tenantId, r.d));
    (buyAct || []).forEach(r => upd(r.tenantId, r.d));
    (rcAct || []).forEach(r => { upd(r.tenantId, r.d); upd(r.tenantId, r.c); });

    const NOW = new Date();
    const toDate = (v) => {
        if (!v) return null;
        if (v instanceof Date) return v;
        const m = String(v).slice(0, 10).split('-').map(Number);
        return new Date(Date.UTC(m[0], (m[1] || 1) - 1, m[2] || 1));
    };
    const ageDays = (d) => d == null ? Infinity : (NOW.getTime() - d.getTime()) / 86400000;

    const summary = { total: 0, green: 0, yellow: 0, red: 0, neverLoggedIn: 0, expiring: 0, expired: 0 };
    const out = (firms || []).map((b) => {
        const status = (b.status || 'pending').toLowerCase();
        const loginCount = Number(b.loginCount || 0);
        const loginDays = ageDays(toDate(b.lastLogin));
        const actDays = ageDays(toDate(actMap.get(b.id)));
        const mobDays = ageDays(toDate(b.lastMobileLogin));
        const endDate = toDate(b.trial_ends_on);
        const endDays = endDate ? ageDays(endDate) : Infinity;

        let score = 0;
        // FIX (2026-09-18): reasons with signal name + points + colour tier.
        // breakdown: [{sign, pts, note, tier}] — tier used for chip colouring.
        // reasons: joined display strings (kept for tooltip; derived here).
        const breakdown = [];
        // FIX (2026-09-18): tier is now signal-aware — every 0-points problem case is 'bad' (guaranteed chip).
        // 'good' = points earned; 'warn' = Mobile 0 (optional signal); any other signal at 0 = 'bad'.
        const tierOf = (pts, sign) => pts > 0 ? 'good' : (sign === 'Mobile' ? 'warn' : 'bad');
        const addR = (sign, pts, max, note) => {
            breakdown.push({ sign, pts, max, note: note || '', tier: tierOf(pts, sign) });
            return sign + ': ' + (pts > 0 ? '+' + pts : '0') + (note ? ' — ' + note : '');
        };
        const reasons = [];
        if (loginCount === 0) reasons.push(addR('Login', 0, HEALTH_RULES.login3, 'never logged in'));
        else if (loginDays <= 3) { score += HEALTH_RULES.login3; reasons.push(addR('Login', HEALTH_RULES.login3, HEALTH_RULES.login3, 'active')); }
        else if (loginDays <= 7) { score += HEALTH_RULES.login7; reasons.push(addR('Login', HEALTH_RULES.login7, HEALTH_RULES.login3, Math.round(loginDays) + 'd ago')); }
        else if (loginDays <= 14) { score += HEALTH_RULES.login14; reasons.push(addR('Login', HEALTH_RULES.login14, HEALTH_RULES.login3, Math.round(loginDays) + 'd ago')); }
        else reasons.push(addR('Login', 0, HEALTH_RULES.login3, 'no login in ' + Math.round(loginDays) + 'd'));

        if (actDays <= 7) { score += HEALTH_RULES.activity7; reasons.push(addR('Bills', HEALTH_RULES.activity7, HEALTH_RULES.activity7, 'recent bill')); }
        else if (actDays <= 14) { score += HEALTH_RULES.activity14; reasons.push(addR('Bills', HEALTH_RULES.activity14, HEALTH_RULES.activity7, Math.round(actDays) + 'd ago')); }
        else if (actDays < Infinity) reasons.push(addR('Bills', 0, HEALTH_RULES.activity7, 'last bill ' + Math.round(actDays) + 'd ago'));
        else reasons.push(addR('Bills', 0, HEALTH_RULES.activity7, 'no bills yet'));

        if (mobDays <= 14) { score += HEALTH_RULES.mobile; reasons.push(addR('Mobile', HEALTH_RULES.mobile, HEALTH_RULES.mobile, 'app / mobile check-in')); }
        else reasons.push(addR('Mobile', 0, HEALTH_RULES.mobile, 'no mobile check-in'));

        const expiring = status === 'active' && endDays !== Infinity && endDays >= 0 && endDays <= 30;
        if (status === 'active') {
            if (endDays === Infinity || endDays >= 30) { score += HEALTH_RULES.subOk; reasons.push(addR('Subscription', HEALTH_RULES.subOk, HEALTH_RULES.subOk, 'OK')); }
            else if (endDays >= 15) { score += HEALTH_RULES.sub15; reasons.push(addR('Subscription', HEALTH_RULES.sub15, HEALTH_RULES.subOk, 'ends in ' + Math.round(endDays) + 'd')); }
            else { score += HEALTH_RULES.sub7; reasons.push(addR('Subscription', HEALTH_RULES.sub7, HEALTH_RULES.subOk, 'ends in ' + Math.round(endDays) + 'd')); }
        } else if (status === 'expired') {
            reasons.push(addR('Subscription', 0, HEALTH_RULES.subOk, 'expired, not renewed'));
        } else {
            reasons.push(addR('Subscription', 0, HEALTH_RULES.subOk, 'status: ' + status));
        }

        // Level with hard overrides: expired => Red; idle login >7d => Red; never-logged-in => Yellow (attention).
        let level, label;
        if (status === 'expired') { level = 'red'; label = 'Churn Risk'; }
        else if (loginCount > 0 && loginDays > 7) { level = 'red'; label = 'Churn Risk'; }
        else if (loginCount === 0) { level = 'yellow'; label = 'Needs Attention'; }
        else if (score >= 70) {
            if (expiring) { level = 'yellow'; label = 'Needs Attention'; }
            else { level = 'green'; label = 'Healthy'; }
        } else if (score >= 40) { level = 'yellow'; label = 'Needs Attention'; }
        else { level = 'red'; label = 'Churn Risk'; }

        summary.total++;
        if (level === 'green') summary.green++;
        else if (level === 'yellow') summary.yellow++;
        else summary.red++;
        if (!loginCount) summary.neverLoggedIn++;
        if (expiring) summary.expiring++;
        if (status === 'expired') summary.expired++;

        return {
            id: b.id,
            firmName: b.firmName,
            ownerName: b.ownerName,
            username: b.username,
            email: b.email,
            phone: b.phone,
            status,
            plan: b.plan,
            plan_amount: b.plan_amount,
            trial_ends_on: b.trial_ends_on ? istDate(toDate(b.trial_ends_on)) : null,
            lastLogin: b.lastLogin,
            lastActivity: actMap.get(b.id) || null,
            lastMobileLogin: b.lastMobileLogin,
            loginCount,
            expiring,
            score,
            level,
            label,
            reasons,
            breakdown // FIX (2026-09-18): [{sign, pts, note, tier}] for coloured chips
        };
    });

    res.json({ summary, firms: out });
}));

// ---- ANALYTICS: real sales/purchases volume across firms ----
// sales.amount etc. are TEXT columns; only trust rows whose values are pure numbers.
const NUM_CAST = (c) => `(CASE WHEN ${c} ~ '^[0-9]+(\\.[0-9]+)?$' THEN ${c}::float8 ELSE 0 END)`;
const VALID_DATE = `date ~ '^[0-9]{4}-[0-9]{2}-[0-9]{2}'`;

app.get('/api/analytics/volumes', auth.requireRole(['superadmin']), handle(async (req, res) => {
    const now = new Date();
    const fyStartYear = now.getMonth() >= 3 ? now.getFullYear() : now.getFullYear() - 1;
    const isoS = (d) => istDate(d);
    const fyStart = isoS(new Date(Date.UTC(fyStartYear, 3, 1)));
    const monthStart = todayIST().slice(0, 7) + '-01';

    const [salesTot, purchaseTot] = await Promise.all([
        db.get(
            `SELECT COUNT(*)::int AS count,
                    SUM(${NUM_CAST('amount')}) AS billed,
                    SUM(${NUM_CAST('received')}) AS received,
                    SUM(${NUM_CAST('expenses')}) AS expenses,
                    SUM(CASE WHEN id >= ${NEW_CONVENTION_FROM_ID} THEN 0
                             ELSE ${NUM_CAST('expenses')} END) AS legacyExpenses,
                    SUM(CASE WHEN date >= $1 THEN ${NUM_CAST('amount')} END) AS monthBilled,
                    SUM(CASE WHEN date >= $1 THEN ${NUM_CAST('received')} END) AS monthReceived,
                    SUM(CASE WHEN date >= $2 THEN ${NUM_CAST('amount')} END) AS fyBilled
             FROM sales WHERE ${VALID_DATE}`,
            [monthStart, fyStart]
        ),
        db.get(
            `SELECT COUNT(*)::int AS count,
                    SUM(${NUM_CAST('amount')}) AS amount,
                    SUM(${NUM_CAST('paid')}) AS paid,
                    SUM(${NUM_CAST('balance')}) AS balance,
                    SUM(${NUM_CAST('credit')}) AS credit
             FROM purchases WHERE ${VALID_DATE}`
        )
    ]);

    const [byTenant, monthly, topParties, topItems] = await Promise.all([
        db.all(
            `SELECT s."tenantId", b."firmName",
                    COUNT(*)::int AS "saleCount",
                    SUM(${NUM_CAST('s.amount')}) AS billed,
                    SUM(${NUM_CAST('s.received')}) AS received,
                    SUM(${NUM_CAST('s.expenses')}) AS expenses
             FROM sales s LEFT JOIN businesses b ON b.id = s."tenantId"
             WHERE ${VALID_DATE.replace('date', 's.date')}
             GROUP BY s."tenantId", b."firmName" ORDER BY billed DESC`
        ),
        db.all(
            `SELECT substr(date, 1, 7) AS ym,
                    SUM(${NUM_CAST('amount')}) AS billed,
                    SUM(${NUM_CAST('received')}) AS received,
                    COUNT(*)::int AS "billCount"
             FROM sales WHERE ${VALID_DATE}
             GROUP BY ym ORDER BY ym DESC LIMIT 12`
        ),
        db.all(
            `SELECT party, COUNT(*)::int AS "billCount", SUM(${NUM_CAST('amount')}) AS amount
             FROM sales WHERE ${VALID_DATE} AND NULLIF(party, '') IS NOT NULL
             GROUP BY party ORDER BY amount DESC LIMIT 10`
        ),
        db.all(
            `SELECT item, COUNT(*)::int AS "billCount", SUM(${NUM_CAST('amount')}) AS amount
             FROM sales WHERE ${VALID_DATE} AND NULLIF(item, '') IS NOT NULL
             GROUP BY item ORDER BY amount DESC LIMIT 10`
        )
    ]);

    const num = (v) => (v == null ? 0 : Number(v));
    res.json({
        month: { billed: num(salesTot && salesTot.monthBilled), received: num(salesTot && salesTot.monthReceived) },
        fy: { billed: num(salesTot && salesTot.fyBilled), fyPeriod: `${fyStartYear}-${String((fyStartYear + 1) % 100).padStart(2, '0')}` },
        lifetime: {
            soldBills: salesTot ? salesTot.count : 0,
            billed: num(salesTot && salesTot.billed),
            received: num(salesTot && salesTot.received),
            expenses: num(salesTot && salesTot.expenses),
            // Convention (ii): a new row's `amount` ALREADY contains its expenses,
            // so subtracting them again would understate net. Legacy rows are
            // frozen and keep the original meaning, so only theirs are subtracted.
            net: num(salesTot && salesTot.billed) - num(salesTot && salesTot.legacyExpenses)
        },
        purchases: {
            count: purchaseTot ? purchaseTot.count : 0,
            amount: num(purchaseTot && purchaseTot.amount),
            paid: num(purchaseTot && purchaseTot.paid),
            balance: num(purchaseTot && purchaseTot.balance),
            credit: num(purchaseTot && purchaseTot.credit)
        },
        byTenant: byTenant || [],
        monthly: (monthly || []).reverse(),
        topParties: topParties || [],
        topItems: topItems || []
    });
}));

// ---- NOTIFICATIONS: expiry candidates (drives Expiry Notifications tab) ----
app.get('/api/notifications/expiring', auth.requireRole(['superadmin']), handle(async (req, res) => {
    const days = Math.min(Math.max(parseInt(req.query.days, 10) || 30, 1), 90);
    const future = istDate(new Date(Date.now() + days * 86400000));
    const rows = await db.all(
        `SELECT b.id, b."firmName", b.status, b.plan,
                -- FIX (2026-09-24): cast DATE to 'YYYY-MM-DD' so expiry shows a plain date.
                to_char(b.trial_ends_on, 'YYYY-MM-DD') AS trial_ends_on,
                b."ownerName", b.email, b.phone
         FROM businesses b
         WHERE b.trashed_at IS NULL AND b.status <> 'dead' AND b.trial_ends_on IS NOT NULL AND b.trial_ends_on <= $1
         ORDER BY b.trial_ends_on ASC`,
        [future]
    );
    res.json(rows || []);
}));

// ---- SUPPORT: tickets + impersonation ----
app.post('/api/support/tickets', auth.requireRole(['superadmin']), handle(async (req, res) => {
    const { businessId, subject, body } = req.body || {};
    if (!subject || !String(subject).trim()) return res.status(400).json({ error: 'Subject is required' });
    const r = await db.run(
        `INSERT INTO support_tickets (business_id, subject, body, status, created_by)
         VALUES ($1, $2, $3, 'open', $4) RETURNING id`,
        [businessId ? Number(businessId) : null, String(subject).trim(), body ? String(body).trim() : null,
         req.session.user.username || 'superadmin']
    );
    res.status(201).json({ message: 'Ticket created', id: r.rows[0].id });
}));

app.get('/api/support/tickets', auth.requireRole(['superadmin']), handle(async (req, res) => {
    const rows = await db.all(
        `SELECT t.*, b."firmName"
         FROM support_tickets t
         LEFT JOIN businesses b ON b.id = t.business_id
         ORDER BY t.created_at DESC, t.id DESC`
    );
    res.json(rows || []);
}));

app.patch('/api/support/tickets/:id', auth.requireRole(['superadmin']), handle(async (req, res) => {
    const { status } = req.body || {};
    if (!['open', 'in_progress', 'resolved'].includes(status)) {
        return res.status(400).json({ error: "status must be 'open', 'in_progress' or 'resolved'" });
    }
    await db.run(`UPDATE support_tickets SET status = $1, updated_at = now() WHERE id = $2`, [status, req.params.id]);
    res.json({ message: 'Ticket updated' });
}));

// Login as Customer — swap the superadmin session to the target firm's admin
// login. The original superadmin identity is preserved on the session so /stop
// can restore it; every swap is audited to impersonation_log.
app.post('/api/impersonate/start', auth.requireRole(['superadmin']), handle(async (req, res) => {
    const { businessId } = req.body || {};
    const bid = Number(businessId);
    if (!bid || Number.isNaN(bid)) return res.status(400).json({ error: 'Select a business' });
    const biz = await db.get(`SELECT id, "firmName", "userId", status FROM businesses WHERE id = $1`, [bid]);
    if (!biz) return res.status(404).json({ error: 'Business not found' });
    if (['dead', 'pending'].includes(biz.status)) {
        return res.status(400).json({ error: `Cannot impersonate a '${biz.status}' business` });
    }
    if (!biz.userId) return res.status(400).json({ error: 'This business has no admin login attached' });
    const target = await db.get(`SELECT id, username, role, status FROM users WHERE id = $1 AND role = 'admin'`, [biz.userId]);
    if (!target) return res.status(400).json({ error: 'This business has no admin login attached' });

    const superadmin = req.session.user;
    req.session.impersonation = {
        superadmin: { id: superadmin.id, username: superadmin.username, role: superadmin.role, fullName: superadmin.fullName, businessId: superadmin.businessId },
        businessId: bid,
        firmName: biz.firmName,
        start: new Date().toISOString()
    };
    req.session.user = { id: target.id, username: target.username, role: 'admin', fullName: 'Administrator', businessId: bid };
    await db.run(
        `INSERT INTO impersonation_log (superadmin_username, target_username, business_id, target_business, event) VALUES ($1, $2, $3, $4, 'start')`,
        [superadmin.username, target.username, bid, biz.firmName]
    ).catch(() => {});
    res.json({ message: `Now logged in as ${biz.firmName}`, user: req.session.user });
}));

app.post('/api/impersonate/stop', handle(async (req, res) => {
    const imp = req.session && req.session.impersonation;
    if (!imp) return res.status(400).json({ error: 'Not currently impersonating' });
    const target = req.session.user;
    req.session.user = imp.superadmin;
    delete req.session.impersonation;
    await db.run(
        `INSERT INTO impersonation_log (superadmin_username, target_username, business_id, target_business, event) VALUES ($1, $2, $3, $4, 'stop')`,
        [imp.superadmin.username, target.username, imp.businessId, imp.firmName]
    ).catch(() => {});
    res.json({ message: 'Restored to superadmin', user: req.session.user });
}));

app.get('/api/impersonate/log', auth.requireRole(['superadmin']), handle(async (req, res) => {
    const limit = Math.min(Math.max(parseInt(req.query.limit, 10) || 100, 1), 500);
    const rows = await db.all(
        `SELECT * FROM impersonation_log ORDER BY created_at DESC, id DESC LIMIT $1`,
        [limit]
    );
    res.json(rows || []);
}));

// ---- SYSTEM: health / errors / status ----
app.get('/api/system/health', auth.requireRole(['superadmin']), handle(async (req, res) => {
    let dbOk = true;
    try { await db.get('SELECT 1 AS ok'); } catch (_) { dbOk = false; }
    res.json({
        status: dbOk ? 'ok' : 'degraded',
        db: dbOk,
        uptimeSec: Math.round(process.uptime()),
        startedAt: new Date(Date.now() - process.uptime() * 1000).toISOString(),
        memoryMB: Math.round(process.memoryUsage().rss / 1048576),
        node: process.version,
        time: new Date().toISOString()
    });
}));

app.get('/api/system/errors', auth.requireRole(['superadmin']), handle(async (req, res) => {
    const limit = Math.min(Math.max(parseInt(req.query.limit, 10) || 100, 1), 500);
    const rows = await db.all(
        `SELECT id, method, path, code, message, stack, created_at
         FROM error_log ORDER BY id DESC LIMIT $1`,
        [limit]
    );
    res.json(rows || []);
}));

app.get('/api/system/status', auth.requireRole(['superadmin']), handle(async (req, res) => {
    let dbOk = true;
    try { await db.get('SELECT 1 AS ok'); } catch (_) { dbOk = false; }
    const counts = await db.get(
        `SELECT (SELECT COUNT(*)::int FROM businesses) AS businesses,
                (SELECT COUNT(*)::int FROM users) AS users,
                (SELECT COUNT(*)::int FROM payments) AS payments,
                (SELECT COUNT(*)::int FROM sales) AS sales,
                (SELECT COUNT(*)::int FROM error_log) AS errors,
                (SELECT COUNT(*)::int FROM impersonation_log) AS impersonations`
    );
    res.json({ db: dbOk, uptimeSec: Math.round(process.uptime()), counts: counts || {} });
}));

// ---- B5: scheduled jobs / automation status ----
app.get('/api/system/jobs', auth.requireRole(['superadmin']), handle(async (req, res) => {
    const [trialInfo, settingsRow] = await Promise.all([
        trial.getSweepInfo(),
        db.get(`SELECT value FROM app_settings WHERE key = 'maintenanceMode'`).catch(() => null)
    ]);
    const maintenance = settingsRow ? String(settingsRow.value) === '1' : false;
    const fmt = (iso) => (iso ? String(iso).replace('T', ' ').slice(0, 19) + ' UTC' : '—');
    res.json({
        maintenance,
        jobs: [
            {
                key: 'trial_sweep',
                name: 'Trial expiry sweep',
                description: 'Flips lapsed non-Paid active trials to expired (view-only) for businesses and their owner users.',
                schedule: 'Server startup + every 24 hours',
                lastRun: trialInfo.lastRun,
                lastRunLabel: trialInfo.lastRun ? fmt(trialInfo.lastRun) : 'never ran in this process',
                lastResult: trialInfo.lastFlipped > 0 ? trialInfo.lastFlipped + ' businesses flipped to expired' : 'Nothing overdue',
                nextRun: trialInfo.nextSweepAt,
                nextRunLabel: trialInfo.nextSweepAt ? fmt(trialInfo.nextSweepAt) : '—',
                scheduledRuns: trialInfo.scheduledSweeps,
                lazyRuns: trialInfo.lazyRuns
            },
            {
                key: 'maintenance_mode',
                name: 'Maintenance mode gate',
                description: 'When System > Maintenance Mode is On, blocks non-superadmin access to pages and the API.',
                schedule: 'Instant — evaluated on every request (5s cache)',
                lastRun: null,
                lastRunLabel: maintenance ? 'Just now — flag set' : 'Idle',
                lastResult: maintenance ? 'ENFORCED — business access blocked' : 'Off — normal operation',
                nextRun: null,
                nextRunLabel: maintenance ? 'Off switch: System settings' : 'Toggle: System settings'
            }
        ]
    });
}));

// ---- SECURITY: login history + combined audit trail ----
app.get('/api/security/logins', auth.requireRole(['superadmin']), handle(async (req, res) => {
    const limit = Math.min(Math.max(parseInt(req.query.limit, 10) || 200, 1), 500);
    const event = String(req.query.event || '').toLowerCase();
    const sql = event
        ? `SELECT l.id, l.business_id, b."firmName", l.username, l.role, l.event, l.ip, l.user_agent, l.created_at
           FROM login_log l LEFT JOIN businesses b ON b.id = l.business_id
           WHERE l.event = $1 ORDER BY l.id DESC LIMIT $2`
        : `SELECT l.id, l.business_id, b."firmName", l.username, l.role, l.event, l.ip, l.user_agent, l.created_at
           FROM login_log l LEFT JOIN businesses b ON b.id = l.business_id
           ORDER BY l.id DESC LIMIT $1`;
    const rows = await db.all(sql, event ? [event, limit] : [limit]);
    res.json(rows || []);
}));

app.get('/api/security/audit', auth.requireRole(['superadmin']), handle(async (req, res) => {
    const limit = Math.min(Math.max(parseInt(req.query.limit, 10) || 100, 1), 300);
    const rows = await db.all(
        `SELECT * FROM (
            SELECT 'login' AS area, ll.username AS actor, ll.event AS action,
                   b."firmName" AS target, ll.created_at AS created_at,
                   ll.ip AS detail
            FROM login_log ll LEFT JOIN businesses b ON b.id = ll.business_id
            UNION ALL
            SELECT 'subscription', p.changed_by, p.action, b."firmName",
                   p.changed_at, p.plan
            FROM plan_log p LEFT JOIN businesses b ON b.id = p.business_id
            UNION ALL
            SELECT 'impersonation', i.superadmin_username,
                   CASE WHEN i.event = 'start' THEN 'login-as' ELSE 'restore' END,
                   i.target_business, i.created_at, i.target_username
            FROM impersonation_log i
            UNION ALL
            SELECT 'error', NULL, 'error', NULL, e.created_at,
                   LEFT(e.message, 120)
            FROM error_log e
        ) t ORDER BY created_at DESC NULLS LAST LIMIT $1`,
        [limit]
    );
    res.json(rows || []);
}));

// ---- DEVICE BINDING (Super Admin console): list / revoke bound devices ----
app.get('/api/devices', auth.requireRole(['superadmin']), handle(async (req, res) => {
    const { username, businessId } = req.query;
    let sql = `SELECT d.id, d.username, d.business_id, b."firmName", d.device_id, d.device_label, d.user_agent, d.ip, d.last_seen, d.created_at
               FROM device_bindings d LEFT JOIN businesses b ON b.id = d.business_id
               WHERE d.status = 'active'`;
    const params = [];
    if (username) { params.push(String(username)); sql += ` AND d.username = $${params.length}`; }
    if (businessId) { params.push(Number(businessId)); sql += ` AND d.business_id = $${params.length}`; }
    sql += ` ORDER BY d.last_seen DESC NULLS LAST`;
    const rows = await db.all(sql, params);
    if (rows) rows.forEach(r => { r.ip = auth.cleanIp(r.ip); });
    res.json(rows || []);
}));

app.delete('/api/devices/:id', auth.requireRole(['superadmin']), handle(async (req, res) => {
    const removed = await db.withTransaction(async client => {
        const { rows: [device] } = await client.query(
            "DELETE FROM device_bindings WHERE id = $1 AND status = 'active' RETURNING id",
            [Number(req.params.id)]
        );
        if (!device) return false;
        await killDeviceSessions(device.id, client);
        return true;
    });
    if (!removed) return res.status(404).json({ error: 'Device not found' });
    res.json({ message: 'Device binding removed' });
}));

// A newly bound device replaces one that is removed on approval when the device
// pool is full. Must match auth.js MAX_DEVICES (3).
const MAX_BOUND_DEVICES = 3;

// ---- DEVICE APPROVALS (Super Admin console): pending requests ----
app.get('/api/device-approvals', auth.requireRole(['superadmin']), handle(async (req, res) => {
    const status = String(req.query.status || 'pending');
    const rows = await db.all(
        `SELECT r.id, r.username, r.business_id, b."firmName", r.device_id, r.device_label, r.user_agent, r.ip,
                r.requested_at, r.status, r.decided_by, r.decided_at
         FROM device_approval_requests r LEFT JOIN businesses b ON b.id = r.business_id
         WHERE r.status = $1
         ORDER BY r.requested_at DESC`,
        [status]
    );
    if (rows) rows.forEach(r => { r.ip = auth.cleanIp(r.ip); });
    res.json(rows || []);
}));

app.post('/api/device-approvals/:id/approve', auth.requireRole(['superadmin']), handle(async (req, res) => {
    const reqId = Number(req.params.id);
    const { removeDeviceId } = req.body || {};
    const problem = await db.withTransaction(async client => {
        const { rows: [reqRow] } = await client.query(
            `SELECT id, username, business_id, device_id, fingerprint, device_label, user_agent, ip, status
             FROM device_approval_requests WHERE id = $1 FOR UPDATE`,
            [reqId]
        );
        if (!reqRow) return { status: 404, error: 'Approval request not found' };
        if (reqRow.status !== 'pending') return { status: 400, error: 'Request already decided' };

        const scope = reqRow.business_id;
        await client.query("SELECT pg_advisory_xact_lock(hashtextextended('bazaardiary.device:' || $1, 0))",
            [JSON.stringify([scope, reqRow.username])]);
        const { rows: [cntRow] } = await client.query(
            `SELECT COUNT(*)::int AS cnt FROM device_bindings
             WHERE username = $1 AND ($2::bigint IS NULL OR business_id = $2) AND status = 'active'`,
            [reqRow.username, scope]
        );
        const cnt = cntRow ? cntRow.cnt : 0;

        // If the pool is full, a removal is mandatory — the client passes the existing
        // device id to drop (never validate it beyond ownership + existence).
        if (cnt >= MAX_BOUND_DEVICES) {
            if (!removeDeviceId) {
                return { status: 400, error: 'Device limit reached. Select an existing device to remove before approving.' };
            }
            const { rows: [removed] } = await client.query(
                `DELETE FROM device_bindings
                 WHERE id = $1 AND username = $2 AND ($3::bigint IS NULL OR business_id = $3) AND status = 'active' RETURNING id`,
                [Number(removeDeviceId), reqRow.username, scope]
            );
            if (!removed) return { status: 400, error: 'Selected device to remove was not found' };
            await killDeviceSessions(removed.id, client);
        }

        await client.query(
            `INSERT INTO device_bindings (username, business_id, device_id, fingerprint, device_label, user_agent, ip, status)
             SELECT $1, $2, $3, $4, $5, $6, $7, 'active'
             WHERE NOT EXISTS (
                 SELECT 1 FROM device_bindings
                 WHERE username = $1 AND ($2::bigint IS NULL OR business_id = $2)
                   AND (fingerprint = $4 OR device_id = $3)
             )`,
            [reqRow.username, reqRow.business_id, reqRow.device_id, reqRow.fingerprint, reqRow.device_label, reqRow.user_agent, auth.cleanIp(reqRow.ip)]
        );
        await client.query(
            `UPDATE device_approval_requests SET status = 'approved', decided_by = $1, decided_at = now(), approved_fingerprint = $2 WHERE id = $3`,
            [req.session.user.username || 'superadmin', reqRow.fingerprint, reqId]
        );
        return null;
    });
    if (problem) return res.status(problem.status).json({ error: problem.error });
    res.json({ message: 'Device approved. The user can now log in from this device.' });
}));

app.post('/api/device-approvals/:id/reject', auth.requireRole(['superadmin']), handle(async (req, res) => {
    const reqId = Number(req.params.id);
    const reqRow = await db.get(`SELECT id, status FROM device_approval_requests WHERE id = $1`, [reqId]);
    if (!reqRow) return res.status(404).json({ error: 'Approval request not found' });
    if (reqRow.status !== 'pending') return res.status(400).json({ error: 'Request already decided' });
    await db.run(
        `UPDATE device_approval_requests SET status = 'rejected', decided_by = $1, decided_at = now() WHERE id = $2`,
        [req.session.user.username || 'superadmin', reqId]
    );
    res.json({ message: 'Device request rejected. The user cannot log in from this device.' });
}));

// ---- PUSH: device token registration (Android FCM) ----
app.post('/api/devices/register', auth.requireAuth, handle(async (req, res) => {
    const user = req.session && req.session.user;
    if (!user) return res.status(401).json({ error: 'Not authenticated' });
    const fcmToken = req.body && String(req.body.fcmToken || '').trim();
    if (!fcmToken) return res.status(400).json({ error: 'fcmToken is required' });
    const device = (req.body && req.body.device) || {};
    const deviceId = device.deviceId || device.id || null;
    const fingerprint = device.fingerprint || null;
    const label = device.label || null;
    const platform = (device.platform || 'android');
    const businessId = (user.businessId != null) ? Number(user.businessId) : null;
    const username = String(user.username || '');

    await db.run(
        `INSERT INTO device_tokens (username, business_id, fcm_token, device_id, fingerprint, label, platform, last_seen)
         VALUES ($1, $2, $3, $4, $5, $6, $7, now())
         ON CONFLICT (fcm_token) DO UPDATE SET
           username = EXCLUDED.username,
           business_id = EXCLUDED.business_id,
           device_id = EXCLUDED.device_id,
           fingerprint = EXCLUDED.fingerprint,
           label = EXCLUDED.label,
           platform = EXCLUDED.platform,
           last_seen = now()`,
        [username, businessId, fcmToken, deviceId, fingerprint, label, platform]
    );
    res.json({ ok: true });
}));

app.post('/api/devices/unregister', auth.requireAuth, handle(async (req, res) => {
    const fcmToken = req.body && String(req.body.fcmToken || '').trim();
    if (!fcmToken) return res.status(400).json({ error: 'fcmToken is required' });
    await db.run(`DELETE FROM device_tokens WHERE fcm_token = $1`, [fcmToken]);
    res.json({ ok: true });
}));

// ---- SETTINGS: key/value JSON store ----
app.get('/api/settings', auth.requireRole(['superadmin']), handle(async (req, res) => {
    const rows = await db.all(`SELECT key, value, updated_by, updated_at FROM app_settings ORDER BY key`);
    const flat = {};
    for (const r of rows || []) flat[r.key] = r.value;
    res.json({ settings: flat });
}));

// App feature flags
app.get('/appMic', (req, res) => {
  res.json({ micEnabled: true });
});

app.put('/api/settings', auth.requireRole(['superadmin']), handle(async (req, res) => {
    const { values } = req.body || {};
    if (!values || typeof values !== 'object') return res.status(400).json({ error: 'values object is required' });
    const entries = Object.entries(values).filter(([, v]) => v !== undefined);
    for (const [k, v] of entries) {
        await db.run(
            `INSERT INTO app_settings (key, value, updated_by, updated_at) VALUES ($1, $2, $3, now())
             ON CONFLICT (key) DO UPDATE SET value = EXCLUDED.value, updated_by = EXCLUDED.updated_by, updated_at = now()`,
            [k, JSON.stringify(v), req.session.user.username || 'superadmin']
        );
    }
    res.json({ message: 'Settings saved', saved: entries.length });
}));

// ==========================================
// 10. (server boot happens in the schema bootstrap above)
// ==========================================
// ==========================================
// FINAL JSON ERROR FALLBACK (2026-09-24)
// Anything not already wrapped by handle() - multer upload errors,
// express.json body limits, etc. - must return JSON { error }, never an
// HTML error page (the createBusiness form turns non-JSON into the generic
// "Failed to create business. Server returned an error." alert).
// ==========================================
app.use((err, req, res, next) => {
    if (res.headersSent) return next(err);
    const status = (err && err.status) || 500;
    const msg = String((err && err.message) || 'Server error').slice(0, 500);
    if (err && (err.code === 'LIMIT_FILE_SIZE' || err.type === 'entity.too.large')) {
        return res.status(413).json({ error: 'Upload too large. Max 1 GB per legacy data archive.' });
    }
    if (err && (err.type === 'entity.parse.failed' || status === 400)) {
        return res.status(400).json({ error: msg });
    }
    if (status >= 500) console.error('[api-error-fallback]', err.stack || err.message || err);
    res.status(status).json({ error: msg });
});


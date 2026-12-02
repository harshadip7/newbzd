'use strict';

const fs = require('fs');
const fsp = fs.promises;
const path = require('path');
const zlib = require('zlib');
const crypto = require('crypto');
const { promisify } = require('util');
const db = require('./db');

const gzip = promisify(zlib.gzip);
const CACHE_ROOT = process.env.MOBILE_CACHE_DIR || path.join(__dirname, 'mobile-cache');
const SCHEMA_VERSION = 1;
const DEFAULT_MAX_AGE_MS = 60 * 60 * 1000;
const WORKER_MAX_AGE_MS = 55 * 60 * 1000;
const inflight = new Map();

function tenantDir(tenantId) {
    return path.join(CACHE_ROOT, String(tenantId));
}

function snapshotPath(tenantId) {
    return path.join(tenantDir(tenantId), 'snapshot.json.gz');
}

function previousSnapshotPath(tenantId) {
    return path.join(tenantDir(tenantId), 'snapshot.prev.json.gz');
}

function metaPath(tenantId) {
    return path.join(tenantDir(tenantId), 'meta.json');
}

async function pathExists(p) {
    try {
        await fsp.access(p);
        return true;
    } catch {
        return false;
    }
}

async function readMeta(tenantId) {
    try {
        return JSON.parse(await fsp.readFile(metaPath(tenantId), 'utf8'));
    } catch {
        return null;
    }
}

async function writeAtomic(file, data) {
    const tmp = `${file}.tmp-${process.pid}-${Date.now()}`;
    await fsp.writeFile(tmp, data, { mode: 0o644 });
    await fsp.rename(tmp, file);
}

async function buildSnapshot(tenantId) {
    const client = await db.pool.connect();
    try {
        await client.query('BEGIN ISOLATION LEVEL REPEATABLE READ READ ONLY');
        const q = (sql, params) => client.query(sql, params).then((r) => r.rows);
        const bizRows = await q(`SELECT id, "firmName", "firmName_hi", "ownerName", phone, address, city, state, gstin, plan, status, modules FROM businesses WHERE id = $1`, [tenantId]);
        const purchases = await q(`SELECT id, date, party, item, container, bags, "initialBags", weight, "initialWeight", rate, amount, balance, paid, credit, "containerData", "billNo", fy FROM purchases WHERE "tenantId" = $1 ORDER BY date, id`, [tenantId]);
        const sales = await q(`SELECT id, date, party, item, bags, weight, rate, amount, received, expenses, cess, "containerData", "purchaseId", "billNo" FROM sales WHERE "tenantId" = $1 ORDER BY date, id`, [tenantId]);
        const containers = await q(`SELECT id, date, "refNo", party, brand, size, "typeName", movement, issued, received, balance FROM containers WHERE "tenantId" = $1 ORDER BY date, id`, [tenantId]);
        const receipts = await q(`SELECT id, date, party, amount, "saleId", type, mode, "createdAt" FROM receipts WHERE "tenantId" = $1 ORDER BY date, id`, [tenantId]);
        const parties = await q(`SELECT id, name, mobile, address, description, email, gstin, "hindiName" FROM parties WHERE "tenantId" = $1 ORDER BY id`, [tenantId]);
        const brands = await q(`SELECT id, "brandName", description FROM container_masters WHERE "tenantId" = $1 ORDER BY id`, [tenantId]);
        const kisan = await q(`SELECT id, "entryNo", date, "partyCode", "kisanName", "itemsData", "adatAmount", "hamaliAmount", "otherCharges", "grandTotal", "amountGiven", "creditBalance", "postageAmount", "freightAmount", "railFreightAmount", "cashAmount" FROM kisan_patti WHERE "tenantId" = $1 ORDER BY id DESC`, [tenantId]);
        // Party ledger adjustments (openings, migration debits, CASH_OUT credits).
        // Same rule set /api/ledger/balance applies (server.js: openingAdjustments +
        // windowDebitAdjustments, mode 'ALL'). Optional snapshot key: apps that do
        // not know it skip it silently, so old builds stay on schemaVersion 1.
        const adjustments = await q(`SELECT id, party, amount, to_char(as_of, 'YYYY-MM-DD') AS as_of, kind, scope, approved FROM party_ledger_adjustments WHERE "tenantId" = $1 ORDER BY as_of, id`, [tenantId]);
        await client.query('COMMIT');

        if (!bizRows.length) {
            const err = new Error(`Unknown tenant ${tenantId}`);
            err.status = 404;
            throw err;
        }

        const biz = bizRows[0];
        return {
            schemaVersion: SCHEMA_VERSION,
            business: {
                id: Number(biz.id),
                firmName: biz.firmName || '',
                firmNameHi: biz.firmName_hi || '',
                ownerName: biz.ownerName || '',
                phone: biz.phone || '',
                address: biz.address || '',
                city: biz.city || '',
                state: biz.state || '',
                gstin: biz.gstin || '',
                plan: biz.plan || '',
                status: biz.status || '',
                modules: Array.isArray(biz.modules) ? biz.modules : []
            },
            purchases,
            sales,
            containers,
            receipts,
            parties,
            brands,
            kisan,
            adjustments
        };
    } catch (err) {
        try {
            await client.query('ROLLBACK');
        } catch {
            /* already committed or closed */
        }
        throw err;
    } finally {
        client.release();
    }
}

async function generateSnapshot(tenantId) {
    const body = await buildSnapshot(tenantId);
    const json = Buffer.from(JSON.stringify(body), 'utf8');
    const packed = await gzip(json, { level: 6 });
    const etag = `"${crypto.createHash('sha256').update(json).digest('hex')}"`;
    const meta = {
        schemaVersion: SCHEMA_VERSION,
        tenantId: Number(tenantId),
        generatedAt: new Date().toISOString(),
        etag,
        bytes: packed.length,
        jsonBytes: json.length,
        rows: {
            purchases: body.purchases.length,
            sales: body.sales.length,
            containers: body.containers.length,
            receipts: body.receipts.length,
            parties: body.parties.length,
            brands: body.brands.length,
            kisan: body.kisan.length,
            adjustments: body.adjustments.length
        }
    };

    await fsp.mkdir(tenantDir(tenantId), { recursive: true });
    try {
        await fsp.copyFile(snapshotPath(tenantId), previousSnapshotPath(tenantId));
    } catch {
        /* first run */
    }
    await writeAtomic(snapshotPath(tenantId), packed);
    await writeAtomic(metaPath(tenantId), Buffer.from(JSON.stringify(meta, null, 2), 'utf8'));
    return meta;
}

async function ensureSnapshot(tenantId, opts = {}) {
    const key = String(tenantId);
    const pending = inflight.get(key);
    if (pending) return pending;

    const work = (async () => {
        const meta = await readMeta(tenantId);
        const hasFile = await pathExists(snapshotPath(tenantId));
        const generatedAt = meta ? Date.parse(meta.generatedAt) : NaN;
        const fresh = meta && meta.etag && hasFile && Number.isFinite(generatedAt)
            && (Date.now() - generatedAt) < (opts.maxAgeMs || DEFAULT_MAX_AGE_MS);
        if (fresh) return meta;
        return generateSnapshot(tenantId);
    })();

    inflight.set(key, work);
    try {
        return await work;
    } finally {
        inflight.delete(key);
    }
}

async function getSnapshotFile(tenantId) {
    const current = snapshotPath(tenantId);
    if (await pathExists(current)) return current;
    const previous = previousSnapshotPath(tenantId);
    if (await pathExists(previous)) return previous;
    const err = new Error('Snapshot not generated');
    err.status = 503;
    throw err;
}

async function activeTenantIds() {
    const { rows } = await db.pool.query(
        `SELECT id FROM businesses WHERE status = 'active' ORDER BY id`
    );
    return rows.map((r) => r.id);
}

async function dueTenantIds(maxAgeMs = WORKER_MAX_AGE_MS) {
    const ids = await activeTenantIds();
    const due = [];
    for (const id of ids) {
        const meta = await readMeta(id);
        const generatedAt = meta ? Date.parse(meta.generatedAt) : NaN;
        if (!meta || !meta.etag || !Number.isFinite(generatedAt) || (Date.now() - generatedAt) >= maxAgeMs) {
            due.push(id);
        }
    }
    return due;
}

module.exports = {
    CACHE_ROOT,
    SCHEMA_VERSION,
    DEFAULT_MAX_AGE_MS,
    WORKER_MAX_AGE_MS,
    buildSnapshot,
    generateSnapshot,
    ensureSnapshot,
    getSnapshotFile,
    activeTenantIds,
    dueTenantIds,
    readMeta
};

const { Pool } = require('pg');
const fs = require('fs');
const path = require('path');
const { assertAuditSchema: assertAuditSchemaWithPool } = require('./db/audit-schema');
require('dotenv').config();

if (!process.env.DATABASE_URL) {
    console.error('ERROR: DATABASE_URL is not set. Create a .env file with DATABASE_URL and SESSION_SECRET.');
    process.exit(1);
}

const pool = new Pool({ connectionString: process.env.DATABASE_URL, max: 10, options: '-c timezone=Asia/Kolkata' });

async function query(text, params) {
    return pool.query(text, params);
}
async function all(text, params) {
    const r = await pool.query(text, params);
    return r.rows;
}
async function get(text, params) {
    const r = await pool.query(text, params);
    return r.rows[0];
}
async function run(text, params) {
    return pool.query(text, params);
}

async function withTransaction(fn) {
    const client = await pool.connect();
    try {
        await client.query('BEGIN');
        const out = await fn(client);
        await client.query('COMMIT');
        return out;
    } catch (err) {
        try { await client.query('ROLLBACK'); } catch (_) { /* ignore */ }
        throw err;
    } finally {
        client.release();
    }
}

async function ensureSchema() {
    const ddl = fs.readFileSync(path.join(__dirname, 'db', 'schema.sql'), 'utf8');
    await pool.query(ddl);
    await ensureBusinessRecycleSchema();
    await pool.query(`ALTER TABLE kisan_patti
        ADD COLUMN IF NOT EXISTS "paymentMode" text,
        ADD COLUMN IF NOT EXISTS remarks text,
        ADD COLUMN IF NOT EXISTS android_save_key text,
        ADD COLUMN IF NOT EXISTS android_payload_hash text`);
    await pool.query(`CREATE UNIQUE INDEX IF NOT EXISTS kisan_android_save_key ON kisan_patti ("tenantId", android_save_key) WHERE android_save_key IS NOT NULL`);
    await ensureBusinessBackfill();
    // DISABLED (2026-09-26): ensureReceiptsBackfill() re-inserted purchase/cash-side
    // monies into the customer receipts journal (tenant 20: 234 type='backfill' rows,
    // ₹57,848,351), inflating Balance Ledger/Sheet received totals. Rows deleted —
    // restore from backups/tenant20_backfill_2026-09-26.{json,sql} if ever needed.
    // Live Option-B inserts (server.js insertSaleReceipt) remain the SSOT.
    await ensureInvoiceBackfill();
}

async function ensureBusinessRecycleSchema() {
    await pool.query('ALTER TABLE businesses ADD COLUMN IF NOT EXISTS trashed_at TIMESTAMPTZ');
    await pool.query(`CREATE TABLE IF NOT EXISTS sale_save_attempts (
        "tenantId" bigint NOT NULL,
        save_key text NOT NULL,
        payload_hash text NOT NULL,
        PRIMARY KEY ("tenantId", save_key)
    )`);
}

async function assertAuditSchema() {
    return assertAuditSchemaWithPool(pool);
}

// FIX (2026-09-17): Option B — receipts ab payments ka single source of truth.
// Migration: purane sales.received ko receipts mein lao.
//
// ZAROORI: simple "per-sale insert" DOUBLE COUNT karta — kyunki legacy receipts
// (saleId NULL) already addCash ki payments represent karte hain jo sales.received
// mein bhi included hain. Isliye party-wise RECONCILIATION karte hain:
//   shortfall = SUM(sales.received) - SUM(legacy receipts)  (sirf un sales ke liye
//   jinke paas abhi linked receipt nahi hai)  -> positive shortfall hi insert hota hai.
// Idempotent: baad ke run mein wahi imputation legacy_recv mein count ho jata hai,
// isliye shortfall 0 ho jaata hai aur koi duplicate nahi banta.
async function ensureReceiptsBackfill() {
    await pool.query(`
        WITH sales_without_receipts AS (
            SELECT s.id, s.date, s.party, s.received, s."tenantId"
            FROM sales s
            WHERE COALESCE(s.received, '') ~ '^[0-9]+(\\.[0-9]+)?$'
              AND CAST(s.received AS NUMERIC) > 0
              AND NOT EXISTS (SELECT 1 FROM receipts r WHERE r."saleId" = s.id)
        ),
        party_totals AS (
            SELECT s.party AS name,
                   SUM(CAST(s.received AS NUMERIC)) AS sale_recv,
                   COALESCE((SELECT SUM(CAST(r.amount AS NUMERIC))
                             FROM receipts r
                             WHERE r."saleId" IS NULL
                               AND LOWER(TRIM(r.party)) = LOWER(TRIM(s.party))), 0) AS legacy_recv
            FROM sales_without_receipts s
            GROUP BY s.party
        )
        INSERT INTO receipts (date, party, amount, "saleId", type, "tenantId")
        SELECT MAX(s.date), pt.name, (pt.sale_recv - pt.legacy_recv)::numeric::text,
               NULL, 'backfill', COALESCE(MAX(s."tenantId"), 1)
        FROM party_totals pt
        JOIN sales_without_receipts s
          ON LOWER(TRIM(s.party)) = LOWER(TRIM(pt.name))
        WHERE (pt.sale_recv - pt.legacy_recv) > 0
        GROUP BY pt.name, pt.sale_recv, pt.legacy_recv
    `);
}

// SaaS bootstrap: pre-SaaS single-firm data maps to Business #1 (the seeded admin).
// If no business exists yet but an admin account does, create Business #1 from the
// legacy admin_profile row, then bind every orphaned munshi and data row to it.
async function ensureBusinessBackfill() {
    const existing = await get('SELECT id FROM businesses ORDER BY id ASC LIMIT 1');
    if (existing) {
        await run(`UPDATE munshi_profile SET "businessId" = $1 WHERE "businessId" IS NULL`, [existing.id]);
        return;
    }
    const admin = await get(
        `SELECT id, username FROM users WHERE role = 'admin' ORDER BY (username = 'admin') DESC, id ASC LIMIT 1`
    );
    if (!admin) return;

    const prof = await get(`SELECT "fullName", email, phone, "firmName", address, avatar FROM admin_profile WHERE id = 1`);
    const fields = prof || {};
    const firm = (fields.firmName || 'AgriTrade Management System').trim();
    const slug = firm.toLowerCase().replace(/[^a-z0-9]+/g, '-').replace(/^-+|-+$/g, '') || 'agritrade';

    const r = await run(
        `INSERT INTO businesses ("userId", slug, "firmName", "ownerName", email, phone, address, city, state, gstin, pan, plan, status, avatar)
         VALUES ($1, $2, $3, $4, $5, $6, $7, '', '', '', '', 'Free', 'active', $8) RETURNING id`,
        [
            admin.id, slug, firm, fields.fullName || 'Administrator',
            fields.email || '', fields.phone || '', fields.address || '', fields.avatar || ''
        ]
    );
    const bizId = r.rows[0].id;
    console.log('[db] Business #' + bizId + ' created for admin "' + admin.username + '" (' + firm + ').');

    await run(`UPDATE munshi_profile SET "businessId" = $1 WHERE "businessId" IS NULL`, [bizId]);
    for (const t of ['items', 'parties', 'containers', 'container_masters', 'purchases', 'sales', 'kisan_patti']) {
        await run(`UPDATE ${t} SET "tenantId" = $1 WHERE "tenantId" IS NULL`, [bizId]);
    }
}

// Seed inserts always stored the "empty" container body as {}; keep that contract.
function toJsonb(v) {
    if (v == null) return JSON.stringify({});
    if (typeof v === 'string') {
        if (v === '' || v === 'null') return JSON.stringify({});
        return v;
    }
    return JSON.stringify(v);
}

// ---- Invoice / receipt numbering (HSK series) ----
// FIX (2026-09-22 12:36): A payment's invoice number follows
//   HSK<FY>-<letter>-<serial>
//   HSK2627-A-0001 → A-9999 → B-0001 → … → Z-9999, restarting at HSK2728-A-0001.
// FY suffix = 2-digit start + 2-digit end of the Indian FY (Apr–Mar), e.g. 2627.
// Shared by the live handler (server.js) and the startup backfill below.

// FY suffix for a YYYY-MM-DD date (uses the Indian financial year).
function invoiceFySuffix(dateStr) {
    let d = new Date(String(dateStr).slice(0, 10) + 'T00:00:00');
    if (isNaN(d.getTime())) d = new Date();
    const fyStart = d.getMonth() >= 3 ? d.getFullYear() : d.getFullYear() - 1;
    return String(fyStart % 100).padStart(2, '0') + String((fyStart + 1) % 100).padStart(2, '0');
}

// Series-homogeneous prefix for a FY suffix ("HSK2627").
function invoicePrefix(fySuffix) {
    return 'HSK' + fySuffix;
}

// Next number in the series after lastInvoiceNo (which may be null when the series
// is empty). Returns HSK<FY>-A-0001 on first use; 0001→9999 then the next letter.
function invoiceNext(lastInvoiceNo, fySuffix) {
    const prefix = invoicePrefix(fySuffix);
    if (!lastInvoiceNo) return prefix + '-A-0001';
    const m = /^HSK\d{4}-([A-Z])-(\d{4})$/.exec(String(lastInvoiceNo));
    if (!m || !String(lastInvoiceNo).startsWith(prefix + '-')) return prefix + '-A-0001';
    let letter = m[1];
    let num = parseInt(m[2], 10);
    if (num < 9999) return prefix + '-' + letter + '-' + String(num + 1).padStart(4, '0');
    if (letter < 'Z') return prefix + '-' + String.fromCharCode(letter.charCodeAt(0) + 1) + '-0001';
    return prefix + '-Z-9999'; // whole series used — stay on the last number
}

// FIX (2026-09-22 12:36): Idempotent startup backfill — number every payment recorded
// before the invoice_no column existed (oldest first, per FY series). Rows that
// already carry a number are never touched, so repeat runs are no-ops.
async function ensureInvoiceBackfill() {
    const rows = await all(
        `SELECT id, to_char(paid_on, 'YYYY-MM-DD') AS paid_on
         FROM payments
         WHERE invoice_no IS NULL OR TRIM(COALESCE(invoice_no, '')) = ''
         ORDER BY paid_on ASC, id ASC`
    );
    if (!rows.length) return;
    // Seed each series with its current max invoice so backfill never replays
    // numbers already handed out by the live handler (unique uq_payments_invoice_no).
    const seeded = await all(
        `SELECT DISTINCT ON (split_part(invoice_no, '-', 1)) split_part(invoice_no, '-', 1) AS prefix, invoice_no
         FROM payments
         WHERE invoice_no ~ '^HSK[0-9]{4}-[A-Z]-[0-9]{4}$'
         ORDER BY split_part(invoice_no, '-', 1) ASC, invoice_no DESC`
    );
    const lastByPrefix = {};
    for (const s of seeded) lastByPrefix[s.prefix] = s.invoice_no;
    for (const r of rows) {
        const suffix = invoiceFySuffix(r.paid_on);
        const prefix = invoicePrefix(suffix);
        const prev = lastByPrefix[prefix] || null;
        const nextNo = invoiceNext(prev, suffix);
        await run(
            `UPDATE payments SET invoice_no = $1
             WHERE id = $2 AND (invoice_no IS NULL OR TRIM(invoice_no) = '')`,
            [nextNo, r.id]
        );
        lastByPrefix[prefix] = nextNo;
    }
    console.log('[db] Invoice backfill: ' + rows.length + ' payment(s) numbered (' + Object.keys(lastByPrefix).join(', ') + ').');
}

// pg returns JSONB columns already parsed; tolerate both strings and objects.
function parseJson(v) {
    if (v == null) return null;
    if (typeof v === 'object') return v;
    try { return JSON.parse(v); } catch (e) { return null; }
}

module.exports = { pool, query, all, get, run, withTransaction, ensureSchema, ensureBusinessRecycleSchema, assertAuditSchema, ensureBusinessBackfill, ensureReceiptsBackfill, ensureInvoiceBackfill, invoiceFySuffix, invoicePrefix, invoiceNext, toJsonb, parseJson };

'use strict';

const { randomUUID } = require('node:crypto');
const { Pool } = require('pg');
const db = require('./db');

// Locks live on separate connections so a locked request can still use db.pool.
const activityPool = new Pool({
    connectionString: process.env.DATABASE_URL,
    max: 4,
    connectionTimeoutMillis: 5000
});
activityPool.on('error', error => console.error('[business activity]', error.message));
const lockKey = "hashtextextended('bazaardiary.business.' || $1::text, 0)";

const tenantTables = [
    'receipts', 'sale_save_attempts', 'deleted_sale_bill_numbers', 'sales', 'containers', 'purchase_invoices', 'purchases', 'kisan_patti',
    'party_ledger_adjustments', 'party_code_aliases', 'party_aliases', 'parties',
    'items', 'container_masters'
];
const businessTables = [
    'voice_logs', 'payments', 'plan_log', 'login_log', 'impersonation_log',
    'device_bindings', 'device_approval_requests', 'device_tokens', 'push_log',
    'migration_jobs', 'announcement_recipients'
];

function failure(status, message) {
    return Object.assign(new Error(message), { status });
}

function businessId(value) {
    const text = String(value ?? '').trim();
    if (!/^\d{1,19}$/.test(text)) return '';
    const id = BigInt(text);
    return id > 0n && id <= 9223372036854775807n ? id.toString() : '';
}

async function withActiveBusiness(value, work) {
    const id = businessId(value);
    if (!id) return work();
    const client = await activityPool.connect();
    let locked = false;
    let destroy = false;
    try {
        const lock = await client.query('SELECT pg_try_advisory_lock_shared(' + lockKey + ') AS locked', [id]);
        locked = lock.rows[0].locked;
        if (!locked) throw failure(409, 'The firm is being moved, restored, or permanently deleted. Try again shortly.');
        const result = await client.query('SELECT trashed_at FROM businesses WHERE id = $1', [id]);
        if (!result.rows.length) throw failure(404, 'Business not found.');
        if (result.rows[0].trashed_at) throw failure(409, 'This firm is in the Recycle Bin. Restore it first.');
        return await work();
    } finally {
        if (locked) {
            try {
                await client.query('SELECT pg_advisory_unlock_shared(' + lockKey + ')', [id]);
            } catch (_) {
                destroy = true;
            }
        }
        client.release(destroy);
    }
}

function protectedReason(id, ownerRole) {
    if (String(id) === '1') return 'The default business is used by legacy data and cannot be removed here.';
    if (ownerRole === 'superadmin') return 'A business tied to a Super Admin login cannot be removed.';
    return '';
}

async function writeAudit(client, operation, id, actor) {
    const event = {
        event_id: randomUUID(), operation_id: randomUUID(),
        source: 'http', event_type: 'business.' + operation, outcome: 'success',
        actor_type: 'user', actor_id: actor.id, actor_role: actor.role,
        actor_username: String(actor.username || '').slice(0, 128),
        business_id: id, target_type: 'business', target_id: String(id)
    };
    await client.query('SELECT audit.append_event($1::jsonb)', [JSON.stringify(event)]);
}

async function revokeSessions(client, id) {
    // Older sessions store a numeric ID and newer sessions may store a PG bigint string.
    await client.query("DELETE FROM session WHERE sess::jsonb #>> '{user,businessId}' = $1::text", [id]);
}

async function removeOperationalData(client, firm) {
    const id = firm.id;
    const munshis = await client.query('SELECT avatar FROM munshi_profile WHERE "businessId" = $1', [id]);
    const avatarRefs = [firm.avatar, ...munshis.rows.map(row => row.avatar)];
    const oids = new Set(avatarRefs.map(value => /^lo:(\d+):/.exec(value || '')?.[1]).filter(Boolean));

    for (const table of tenantTables) {
        await client.query('DELETE FROM public."' + table + '" WHERE "tenantId" = $1', [id]);
    }
    for (const table of businessTables) {
        // Some older installs never created the voice log.
        if (table === 'voice_logs') {
            const exists = await client.query("SELECT to_regclass('public.voice_logs') AS table_name");
            if (!exists.rows[0].table_name) continue;
        }
        await client.query('DELETE FROM public."' + table + '" WHERE business_id = $1', [id]);
    }
    await client.query('DELETE FROM munshi_profile WHERE "businessId" = $1', [id]);
    await client.query('DELETE FROM businesses WHERE id = $1', [id]);
    if (firm.userId) await client.query('DELETE FROM users WHERE id = $1', [firm.userId]);

    // A migration or copied profile can share a large object with a surviving business.
    for (const oid of oids) {
        await client.query(
            "SELECT lo_unlink(oid) FROM pg_largeobject_metadata WHERE oid = $1::oid AND NOT EXISTS ("
            + "SELECT 1 FROM businesses WHERE avatar LIKE ('lo:' || $1::text || ':%') "
            + "UNION ALL SELECT 1 FROM munshi_profile WHERE avatar LIKE ('lo:' || $1::text || ':%') "
            + "UNION ALL SELECT 1 FROM admin_profile WHERE avatar LIKE ('lo:' || $1::text || ':%'))",
            [oid]
        );
    }
}

async function change(operation, value, confirmation, actor) {
    const id = businessId(value);
    if (!id) throw failure(400, 'Invalid business ID.');
    if (operation === 'purge' && confirmation !== 'DELETE ' + id) {
        throw failure(400, 'Type DELETE ' + id + ' to permanently delete this firm.');
    }
    if (operation !== 'purge' && confirmation !== true) throw failure(400, 'Confirm this action first.');

    return db.withTransaction(async client => {
        const lock = await client.query('SELECT pg_try_advisory_xact_lock(' + lockKey + ') AS locked', [id]);
        if (!lock.rows[0].locked) throw failure(409, 'The firm has activity in progress. Try again shortly.');

        const result = await client.query(
            'SELECT id, "userId", avatar, trashed_at, migration_status, hindi_status FROM businesses WHERE id = $1 FOR UPDATE',
            [id]
        );
        const firm = result.rows[0];
        if (!firm) throw failure(404, 'Business not found.');
        if (operation === 'trash' && firm.trashed_at) throw failure(409, 'This firm is already in the Recycle Bin.');
        if (operation !== 'trash' && !firm.trashed_at) throw failure(409, 'Move this firm to the Recycle Bin first.');

        if (operation === 'restore') {
            await client.query('UPDATE businesses SET trashed_at = NULL WHERE id = $1', [id]);
        } else {
            const owner = firm.userId
                ? (await client.query('SELECT role FROM users WHERE id = $1 FOR UPDATE', [firm.userId])).rows[0]
                : null;
            const reason = protectedReason(id, owner?.role);
            if (reason) throw failure(409, reason);
            if (firm.userId) {
                const shared = await client.query('SELECT 1 FROM businesses WHERE "userId" = $1 AND id <> $2 LIMIT 1', [firm.userId, id]);
                if (shared.rows.length) throw failure(409, 'This firm shares its admin login with another firm. Separate the accounts before deleting it.');
            }

            const jobs = await client.query(
                "SELECT 1 FROM migration_jobs WHERE business_id = $1 AND status IN ('queued', 'running') LIMIT 1", [id]
            );
            if (jobs.rows.length || ['queued', 'running'].includes(firm.migration_status) || firm.hindi_status === 'running') {
                throw failure(409, 'Wait for this firm’s migration or Hindi conversion to finish before deleting it.');
            }
            await revokeSessions(client, id);
            if (operation === 'purge') {
                await removeOperationalData(client, firm);
            } else {
                await client.query('UPDATE businesses SET trashed_at = now() WHERE id = $1', [id]);
            }
        }
        await writeAudit(client, operation, id, actor);
    });
}

module.exports = { change, withActiveBusiness };

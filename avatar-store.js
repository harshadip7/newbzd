/*
 * avatar-store.js — avatars as PostgreSQL Large Objects.
 *
 * The DB rows keep only a tiny address string, never image bytes:
 *   "lo:<oid>:<mime>"  e.g.  "lo:123456:image/png"
 * The public URL is  /api/avatar/:oid  and the MIME type is carried in the
 * stored value so the streaming route can return the right Content-Type.
 * Everything here must run inside an explicit BEGIN/COMMIT transaction
 * (the pg-large-object Fastpath API requires it).
 */
const { LargeObjectManager } = require('pg-large-object');
const db = require('./db');

const LO_BUF_SIZE = 16384; // divisible by 2048 (Postgres LOBLKSIZE)

// Only these content types may ever be stored or streamed as avatars. Anything
// else is downgraded to image/png — never echo attacker-chosen MIME types.
const AVATAR_MIME_ALLOWED = new Set(['image/png', 'image/jpeg', 'image/webp', 'image/gif']);
const AVATAR_MIME_FALLBACK = 'image/png';

function parseRef(v) {
    if (typeof v !== 'string') return null;
    const m = /^lo:(\d+):([^:]+)$/.exec(v);
    return m ? { oid: parseInt(m[1], 10), mime: m[2] } : null;
}

// Whatever is stored in the avatar column → what <img src> should receive.
function toUrl(v) {
    const ref = parseRef(v);
    if (!ref) return v || '';
    return '/api/avatar/' + ref.oid + '?mime=' + encodeURIComponent(ref.mime);
}

function parseDataUrl(dataUrl) {
    const m = /^data:([^;,]+)(;[^,]*)?,(.*)$/.exec(dataUrl || '');
    if (!m) return null;
    const mime = AVATAR_MIME_ALLOWED.has(m[1]) ? m[1] : AVATAR_MIME_FALLBACK;
    return { mime, buffer: Buffer.from(m[3], 'base64') };
}

// Decide what to persist when a profile PUT arrives.
//  - data: URL  → write a fresh large object (and free the previous one)
//  - empty      → clear avatar (and free the previous one)
//  - anything else (a URL or a stored ref echoed by the client) → keep existing
async function resolveAvatar(existing, incoming) {
    if (typeof incoming === 'string' && incoming.startsWith('data:')) {
        const fresh = await writeAvatar(incoming);
        if (fresh !== '') await unlinkAvatar(existing);
        return fresh;
    }
    if (!incoming) {
        await unlinkAvatar(existing);
        return '';
    }
    return existing || '';
}

// data:<mime>;base64,<...> → large object, returns "lo:<oid>:<mime>".
async function writeAvatar(dataUrl) {
    const parsed = parseDataUrl(dataUrl);
    if (!parsed || parsed.buffer.length === 0) return '';

    const client = await db.pool.connect();
    try {
        await client.query('BEGIN');
        const man = new LargeObjectManager({ pg: client });
        const oid = await man.createAsync();
        const lo = await man.openAsync(oid, LargeObjectManager.WRITE);
        await lo.writeAsync(parsed.buffer);
        await lo.closeAsync();
        await client.query('COMMIT');
        return 'lo:' + oid + ':' + parsed.mime;
    } catch (err) {
        try { await client.query('ROLLBACK'); } catch (_) { /* ignore */ }
        throw err;
    } finally {
        client.release();
    }
}

// stream the LO bytes to the HTTP response; Content-Type from stored mime.
async function streamAvatarToRes(res, oid, mime) {
    const client = await db.pool.connect();
    try { res.setHeader('Content-Type', AVATAR_MIME_ALLOWED.has(mime) ? mime : AVATAR_MIME_FALLBACK); } catch (_) { /* shim */ }
    try { res.setHeader('X-Content-Type-Options', 'nosniff'); } catch (_) { /* shim */ }
    try {
        try { res.setHeader('Cache-Control', 'private, max-age=31536000, immutable'); } catch (_) { /* shim */ }
        await client.query('BEGIN');
        const man = new LargeObjectManager({ pg: client });
        const [, stream] = await man.openAndReadableStreamAsync(oid, LO_BUF_SIZE);
        stream.on('end', async () => {
            try { await client.query('COMMIT'); } catch (_) { /* ignore */ }
            client.release();
        });
        stream.on('error', async (err) => {
            try { await client.query('ROLLBACK'); } catch (_) { /* ignore */ }
            client.release();
            if (!res.headersSent) res.status(404).json({ error: 'Avatar not found' });
            else res.end();
        });
        stream.pipe(res);
    } catch (err) {
        try { await client.query('ROLLBACK'); } catch (_) { /* ignore */ }
        client.release();
        throw err;
    }
}

// liberate the bytes for "lo:<oid>:<mime>" (or pass-through for legacy values).
async function unlinkAvatar(v) {
    const ref = parseRef(v);
    if (!ref) return;
    const client = await db.pool.connect();
    try {
        await client.query('BEGIN');
        const man = new LargeObjectManager({ pg: client });
        await man.unlinkAsync(ref.oid);
        await client.query('COMMIT');
    } catch (err) {
        try { await client.query('ROLLBACK'); } catch (_) { /* ignore */ }
        throw err;
    } finally {
        client.release();
    }
}

module.exports = { parseRef, toUrl, writeAvatar, streamAvatarToRes, unlinkAvatar, resolveAvatar };
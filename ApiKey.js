require('dotenv').config();
const express = require('express');
const cors = require('cors');
const { initializeApp, cert, getApps } = require('firebase-admin/app');
const { getFirestore, FieldValue } = require('firebase-admin/firestore');
const { getDatabase } = require('firebase-admin/database');
const { getAuth } = require('firebase-admin/auth');
const crypto = require('crypto');
const fs = require('fs');
const path = require('path');
const { WINDOW_MS, countDevices } = require('./presence');
// The browser heartbeats every 60s. Keep only a small drift allowance so a
// closed/crashed tab cannot inflate the dashboard for several extra minutes.
const ONLINE_WINDOW_MS = Math.max(WINDOW_MS || 0, 90 * 1000);
const { saveDailySubmission, latestSubmissions, removableOldSubmissionIds } = require('./support-store');
const { isLinkedToGoogleAccount, findActiveGoogleKeys, findUsableGoogleKeys, accountKeySlot, effectiveAccessExpiry } = require('./google-key-lookup');
const { mayDisconnectKeySession, mayDisconnectGuestSession } = require('./logout-authorization');
const { installActiveApiRouting } = require('./active-api-routing');

let dashboardRevision = 1;
function bumpDashboardRevision() {
    dashboardRevision++;
}

// Local in-memory caches for lightning-fast lookups & 0-read operations
const memoryKeys = new Map();
const memoryUsedHashes = new Map();
const memoryLootlabsPending = new Map(); // postbackValue -> { userId, time, redeemed, ip, country }
const memoryWorkinkPending = new Map();  // postbackValue -> { userId, time, redeemed, ip, country }
const memoryBans = new Map();           // ip -> { ip, reason, banUntil, bannedAt, active }
const memoryAnnouncements = new Map();  // id -> announcementDoc
const memoryInvalidKeys = new Map();     // key -> timestamp (negative cache to prevent 404 DB spam)
const NEGATIVE_CACHE_TTL_MS = 30 * 1000;  // 30-second TTL: prevents DB spam without locking out new/corrected keys
const onlineUsers = new Map();          // userId -> lastSeen (ms)
const presenceSessions = new Map();     // session/node id -> canonical live visitor record
const authHandoffs = new Map();         // one-time token -> verified Google/key session
const keyEventClients = new Map();       // hashed key channel -> Set<SSE response>
const googleUserWriteCache = new Map();  // uid -> { signature, writtenAt }
const GOOGLE_USER_WRITE_INTERVAL_MS = 10 * 60 * 1000;

let announcementsLastLoaded = 0;
let announcementsRevision = Date.now();
const ANNOUNCEMENTS_CACHE_TTL = 30 * 1000; // 30s cache TTL (allows fast propagation of disable/delete)
let keysLastLoaded = 0;
let keysFirestoreFallbackAt = 0;
const KEYS_FIRESTORE_FALLBACK_TTL = 15 * 60 * 1000; // full Firestore key scans are expensive on the free tier
// Keys are actively stored in RTDB. The old full-collection Firestore fallback
// consumed roughly one read per historical key whenever RTDB was unavailable.
// Keep it as an explicit disaster-recovery switch only, never a default path.
const ENABLE_FIRESTORE_KEYS_FALLBACK = process.env.ENABLE_FIRESTORE_KEYS_FALLBACK === 'true';
let bansLastLoaded = 0;
let usedHashesLastLoaded = 0;
const STARTUP_CACHE_TTL = 15 * 60 * 1000; // 15 min guard: skip full reload if recently loaded

const FIREBASE_DATABASE_URL = process.env.FIREBASE_DATABASE_URL || 'https://buy-r-bl0x-default-rtdb.asia-southeast1.firebasedatabase.app/';

// Provider key-duration & status config (admin-managed).
const DEFAULT_PROVIDER_DURATIONS = {
    linkvertise: 6,
    lootlabs: 2,
    workink: 12
};
const DEFAULT_PROVIDER_SETTINGS = {
    linkvertise: {
        duration: 6,
        locked: false,
        status: 'working', // 'working' | 'under_review' | 'not_working'
        tag: 'Instant'
    },
    lootlabs: {
        duration: 2,
        locked: false,
        status: 'working',
        tag: 'Fast'
    },
    workink: {
        duration: 12,
        locked: false,
        status: 'working',
        tag: 'Best Value'
    }
};
const DEFAULT_STORE_DOMAINS = {
    primaryStoreUrl: 'https://buyrobux-store.pages.dev',
    keyGatewayUrl: 'https://nmc-pass.vercel.app',
    allowedDomains: ['https://buyrobux-store.pages.dev', 'https://pathan-sand.vercel.app'],
    searchBackendUrl: 'https://roblox-backend-1jck.onrender.com'
};
const memorySettings = {
    providerDurations: { ...DEFAULT_PROVIDER_DURATIONS },
    providerSettings: JSON.parse(JSON.stringify(DEFAULT_PROVIDER_SETTINGS)),
    storeConfig: null,
    storeConfigUpdatedAt: Date.now(),
    storeConfigStorageSource: 'rtdb',
    storeDomains: { ...DEFAULT_STORE_DOMAINS }
};
const PROVIDER_KEYS = ['linkvertise', 'lootlabs', 'workink'];
const MIN_PROVIDER_HOURS = 1;
const MAX_PROVIDER_HOURS = 24 * 365; // 1 year cap

// Resolves once the first settings/store-config hydration finishes. Request
// handlers (e.g. /api/store-config) await it so a cold start can never answer
// with the built-in defaults while RTDB still holds the published UI.
let settingsLoadPromise = Promise.resolve();

function getProviderDurationMs(provider) {
    const hours = (memorySettings.providerSettings[provider] && memorySettings.providerSettings[provider].duration) || memorySettings.providerDurations[provider];
    const safeHours = (typeof hours === 'number' && hours > 0) ? hours : (DEFAULT_PROVIDER_DURATIONS[provider] || 12);
    return safeHours * 60 * 60 * 1000;
}

function getProviderDurationHours(provider) {
    const hours = (memorySettings.providerSettings[provider] && memorySettings.providerSettings[provider].duration) || memorySettings.providerDurations[provider];
    return (typeof hours === 'number' && hours > 0) ? hours : (DEFAULT_PROVIDER_DURATIONS[provider] || 12);
}

function ipToRtdbKey(ip) {
    return String(ip || '').replace(/\./g, '_').replace(/:/g, '-');
}

// Remote clear-cache timestamps pushed to users via /api/heartbeat
let globalClearCacheAt = 0;
const ipClearCacheMap = new Map();
const keyClearCacheMap = new Map();

function getEffectiveClearCacheAt(ip, cleanKey) {
    const normIp = ip && typeof normalizeIp === 'function' ? normalizeIp(ip) : String(ip || '').trim();
    const byIp = normIp ? (ipClearCacheMap.get(normIp) || 0) : 0;
    const byKey = cleanKey ? (keyClearCacheMap.get(String(cleanKey).trim().toUpperCase()) || 0) : 0;
    return Math.max(globalClearCacheAt || 0, byIp, byKey);
}

async function loadSettingsFromStorage() {
    // 1. Load provider durations & settings
    if (rtdb) {
        try {
            const [durSnap, setSnap] = await Promise.all([
                rtdb.ref('settings/providerDurations').once('value'),
                rtdb.ref('settings/providerSettings').once('value')
            ]);
            if (durSnap.exists()) {
                const data = durSnap.val() || {};
                PROVIDER_KEYS.forEach(p => {
                    const h = parseInt(data[p], 10);
                    if (!isNaN(h) && h > 0) {
                        memorySettings.providerDurations[p] = h;
                        if (memorySettings.providerSettings[p]) memorySettings.providerSettings[p].duration = h;
                    }
                });
            }
            if (setSnap.exists()) {
                const setVal = setSnap.val() || {};
                PROVIDER_KEYS.forEach(p => {
                    if (setVal[p] && typeof setVal[p] === 'object') {
                        memorySettings.providerSettings[p] = {
                            ...DEFAULT_PROVIDER_SETTINGS[p],
                            ...setVal[p]
                        };
                        const h = parseInt(setVal[p].duration, 10);
                        if (!isNaN(h) && h > 0) {
                            memorySettings.providerDurations[p] = h;
                        }
                    }
                });
                console.log('✅ Loaded provider settings from RTDB:', memorySettings.providerSettings);
            } else {
                console.log('✅ Loaded provider durations from RTDB:', memorySettings.providerDurations);
            }
        } catch (e) {
            console.warn('RTDB provider settings warning:', e.message);
        }
    }

    // 2. Load active storage source (RTDB vs Firestore) and store catalog config
    try {
        let activeSource = 'rtdb';
        if (rtdb) {
            try {
                const snapSource = await rtdb.ref('settings/activeStorageSource').once('value');
                if (snapSource.exists() && snapSource.val() && snapSource.val().source) {
                    activeSource = snapSource.val().source;
                }
            } catch (e) {}
        }
        if (db && activeSource === 'rtdb') {
            try {
                const fsDoc = await db.collection('settings').doc('activeStorageSource').get();
                if (fsDoc.exists && fsDoc.data() && fsDoc.data().source) {
                    activeSource = fsDoc.data().source;
                }
            } catch (e) {}
        }
        memorySettings.storeConfigStorageSource = activeSource;

        // 3. Load catalog from active source
        if (activeSource === 'firestore' && db) {
            const fsConfig = await db.collection('settings').doc('storeConfig').get();
            if (fsConfig.exists && fsConfig.data()) {
                memorySettings.storeConfig = fsConfig.data();
                memorySettings.storeConfigUpdatedAt = memorySettings.storeConfig.updatedAt || Date.now();
                console.log('✅ Loaded Store Catalog Config from Firestore');
            }
        } else if (rtdb) {
            const snapConfig = await rtdb.ref('settings/storeConfig').once('value');
            if (snapConfig.exists() && snapConfig.val()) {
                memorySettings.storeConfig = snapConfig.val();
                memorySettings.storeConfigUpdatedAt = memorySettings.storeConfig.updatedAt || Date.now();
                console.log('✅ Loaded Store Catalog Config from RTDB');
            }
        }
        // 4. Load store domains & attach live listener
        if (rtdb) {
            try {
                const snapDomains = await rtdb.ref('settings/storeDomains').once('value');
                if (snapDomains.exists() && snapDomains.val()) {
                    memorySettings.storeDomains = snapDomains.val();
                    console.log('✅ Loaded Store Domains from RTDB:', memorySettings.storeDomains.primaryStoreUrl);
                }
                rtdb.ref('settings/storeDomains').on('value', (snap) => {
                    if (snap.exists() && snap.val()) {
                        memorySettings.storeDomains = snap.val();
                    }
                });
            } catch (e) {}
        }
    } catch (e) {
        console.warn('Store config loading error:', e.message);
    }
}

// Initialize Firebase Admin (Firestore + Realtime Database)
let db = null;
let rtdb = null;
let firestoreAvailable = false;
let rtdbAvailable = false;

// ============================================================
// PERSISTENT DAILY ACTIVITY TRACKER (12:00 AM - 12:00 AM)
// Preserves daily key generation & Google login counts even when keys are deleted!
// ============================================================
const memoryDailyActivity = new Map();

function getDailyDateKey(timestamp = Date.now()) {
    const d = new Date(timestamp);
    const year = d.getFullYear();
    const month = String(d.getMonth() + 1).padStart(2, '0');
    const day = String(d.getDate()).padStart(2, '0');
    return `${year}-${month}-${day}`;
}

function getDailyBounds(timestamp = Date.now()) {
    const d = new Date(timestamp);
    d.setHours(0, 0, 0, 0);
    const startOfDay = d.getTime();
    const endOfDay = startOfDay + (24 * 60 * 60 * 1000);
    return { startOfDay, endOfDay };
}

async function getDailyActivityRecord(dateKey = getDailyDateKey()) {
    let rec = memoryDailyActivity.get(dateKey);
    if (!rec) {
        if (rtdb) {
            try {
                const snap = await rtdb.ref(`daily_activity/${dateKey}`).once('value');
                if (snap.exists()) {
                    rec = snap.val();
                }
            } catch (e) {
                console.warn('[DailyActivity] RTDB read error:', e.message);
            }
        }
    }
    if (!rec) {
        const bounds = getDailyBounds();
        rec = {
            date: dateKey,
            startOfDay: bounds.startOfDay,
            endOfDay: bounds.endOfDay,
            totalKeysGenerated: 0,
            lootlabsCount: 0,
            linkvertiseCount: 0,
            workinkCount: 0,
            adminCount: 0,
            otherCount: 0,
            keysLog: {},
            googleLogins: {},
            visitors: {},
            lastUpdated: Date.now()
        };
    }
    if (!rec.keysLog) rec.keysLog = {};
    if (!rec.googleLogins) rec.googleLogins = {};
    if (!rec.visitors) rec.visitors = {};
    memoryDailyActivity.set(dateKey, rec);
    return rec;
}

async function recordDailyKeyGeneration(key, keyData) {
    try {
        const cleanKey = String(key || '').toUpperCase();
        if (!cleanKey) return;
        const createdAt = keyData?.createdAt || Date.now();
        const dateKey = getDailyDateKey(createdAt);
        const rec = await getDailyActivityRecord(dateKey);

        if (rec.keysLog && rec.keysLog[cleanKey]) {
            return;
        }

        const provider = (keyData?.provider || (keyData?.adminCreated ? 'admin' : (keyData?.lootlabsPostback || keyData?.lootlabsLocal ? 'lootlabs' : (keyData?.linkvertiseHash ? 'linkvertise' : (keyData?.workinkPostback ? 'workink' : 'other'))))).toLowerCase();

        rec.totalKeysGenerated = (rec.totalKeysGenerated || 0) + 1;
        if (provider === 'lootlabs') rec.lootlabsCount = (rec.lootlabsCount || 0) + 1;
        else if (provider === 'linkvertise') rec.linkvertiseCount = (rec.linkvertiseCount || 0) + 1;
        else if (provider === 'workink' || provider === 'nmc_ads') rec.workinkCount = (rec.workinkCount || 0) + 1;
        else if (provider === 'admin') rec.adminCount = (rec.adminCount || 0) + 1;
        else rec.otherCount = (rec.otherCount || 0) + 1;

        rec.keysLog[cleanKey] = {
            key: cleanKey,
            provider,
            tier: keyData?.tier || 'basic',
            createdAt,
            expiresAt: keyData?.expiresAt || 0,
            googleEmail: keyData?.googleEmail || keyData?.boundEmail || '',
            googleUid: keyData?.googleUid || '',
            ip: keyData?.ip || ''
        };
        rec.lastUpdated = Date.now();
        memoryDailyActivity.set(dateKey, rec);

        if (rtdb) {
            rtdb.ref(`daily_activity/${dateKey}`).update({
                date: rec.date,
                startOfDay: rec.startOfDay,
                endOfDay: rec.endOfDay,
                totalKeysGenerated: rec.totalKeysGenerated,
                lootlabsCount: rec.lootlabsCount,
                linkvertiseCount: rec.linkvertiseCount,
                workinkCount: rec.workinkCount,
                adminCount: rec.adminCount,
                otherCount: rec.otherCount,
                lastUpdated: rec.lastUpdated,
                [`keysLog/${cleanKey}`]: rec.keysLog[cleanKey]
            }).catch(e => console.warn('[DailyActivity] Key save error:', e.message));
        }
    } catch (err) {
        console.warn('[DailyActivity] recordDailyKeyGeneration error:', err.message);
    }
}

async function recordDailyGoogleLogin({ email, displayName, photoURL, googleUid, ip, keyUsed }) {
    try {
        if (!email && !googleUid) return;
        const now = Date.now();
        const dateKey = getDailyDateKey(now);
        const rec = await getDailyActivityRecord(dateKey);

        const cleanEmail = (email || '').toLowerCase().trim();
        const cleanUid = (googleUid || '').trim();
        const idKey = cleanUid || cleanEmail.replace(/[^a-zA-Z0-9]/g, '_');

        const existing = rec.googleLogins[idKey] || {};
        const entry = {
            uid: cleanUid || existing.uid || '',
            email: cleanEmail || existing.email || '',
            displayName: displayName || existing.displayName || (cleanEmail ? cleanEmail.split('@')[0] : 'Google User'),
            photoURL: photoURL || existing.photoURL || '',
            firstSeen: existing.firstSeen || now,
            lastSeen: now,
            ip: ip || existing.ip || '',
            keyUsed: keyUsed || existing.keyUsed || ''
        };

        rec.googleLogins[idKey] = entry;
        rec.lastUpdated = now;
        memoryDailyActivity.set(dateKey, rec);

        if (rtdb) {
            rtdb.ref(`daily_activity/${dateKey}/googleLogins/${idKey}`).set(entry)
                .catch(e => console.warn('[DailyActivity] Google login save error:', e.message));
        }
    } catch (err) {
        console.warn('[DailyActivity] recordDailyGoogleLogin error:', err.message);
    }
}

// ============================================================
// STORAGE HELPERS (RAM + RTDB + FIRESTORE DUAL-STORE)
// ============================================================
function keyActionChannel(key) {
    const cleanKey = String(key || '').trim().toUpperCase();
    return cleanKey ? crypto.createHash('sha256').update(`key-action:${cleanKey}`).digest('hex') : '';
}

function keyActionPayload(action, reason = '', banUntil = 0) {
    return {
        action,
        reason: String(reason || '').slice(0, 300),
        banUntil: Number(banUntil || 0),
        issuedAt: Date.now()
    };
}

function broadcastKeyAction(key, payload) {
    const channel = keyActionChannel(key);
    const clients = keyEventClients.get(channel);
    if (!clients || !clients.size) return;
    const frame = `event: key-action\ndata: ${JSON.stringify(payload)}\n\n`;
    for (const response of [...clients]) {
        try { response.write(frame); } catch (e) { clients.delete(response); }
    }
    if (!clients.size) keyEventClients.delete(channel);
}

function collectPresenceRemovalUpdates(keys) {
    const targets = new Set((Array.isArray(keys) ? keys : [keys]).map(key => String(key || '').trim().toUpperCase()).filter(Boolean));
    const updates = {};
    for (const [nodeId, record] of presenceSessions.entries()) {
        if (!targets.has(String(record?.key || '').trim().toUpperCase())) continue;
        if (nodeId.startsWith('rtdb:')) updates[`presence/${nodeId.slice(5)}`] = null;
        if (nodeId.startsWith('server:')) updates[`serverPresence/${nodeId.slice(7)}`] = null;
        if (nodeId.startsWith('api:')) updates[`serverPresence/${crypto.createHash('sha256').update(nodeId.slice(4)).digest('hex')}`] = null;
    }
    return updates;
}

function forgetKeyPresence(keys) {
    const targets = new Set((Array.isArray(keys) ? keys : [keys]).map(key => String(key || '').trim().toUpperCase()).filter(Boolean));
    for (const [nodeId, record] of presenceSessions.entries()) {
        if (targets.has(String(record?.key || '').trim().toUpperCase())) presenceSessions.delete(nodeId);
    }
    for (const target of targets) onlineUsers.delete(`key:${target}`);
}

async function publishKeyAction(key, action, reason = '', banUntil = 0) {
    const channel = keyActionChannel(key);
    if (!channel) return;
    const payload = keyActionPayload(action, reason, banUntil);
    // SSE is the immediate path and performs zero Firebase reads. RTDB below is
    // only a tiny persistent fallback record for older clients.
    broadcastKeyAction(key, payload);
    if (!rtdb) {
        forgetKeyPresence(key);
        return;
    }
    try {
        const updates = {
            [`key_actions/${channel}`]: payload,
            ...collectPresenceRemovalUpdates(key)
        };
        await rtdb.ref().update(updates);
        forgetKeyPresence(key);
    } catch (e) {
        console.warn(`[RTDB] Failed to publish ${action} action for key:`, e.message);
    }
}

async function clearKeyAction(key) {
    const channel = keyActionChannel(key);
    if (!rtdb || !channel) return;
    await rtdb.ref(`key_actions/${channel}`).remove().catch(() => {});
}

async function saveKeyToStorage(key, keyData) {
    const cleanKey = (key || '').toUpperCase();
    if (!cleanKey) return;
    
    // Invalidate negative cache immediately so newly minted/saved keys are instantly valid
    memoryInvalidKeys.delete(cleanKey);

    // 1. RAM Cache (Instant 0ms access)
    memoryKeys.set(cleanKey, keyData);

    // 2. Realtime Database (Primary persistent store, unlimited reads)
    if (rtdb) {
        try {
            await rtdb.ref().update({
                [`keys/${cleanKey}`]: keyData,
                [`key_actions/${keyActionChannel(cleanKey)}`]: null
            });
        } catch (rtdbErr) {
            console.warn(`[RTDB] Failed to save key ${cleanKey}:`, rtdbErr.message);
        }
    }

    // 3. Record in Persistent Daily Activity
    void recordDailyKeyGeneration(cleanKey, keyData);
    bumpDashboardRevision();
}

async function updateKeyInStorage(key, updates, options = {}) {
    const cleanKey = (key || '').toUpperCase();
    if (!cleanKey) return;
    memoryInvalidKeys.delete(cleanKey);
    bumpDashboardRevision();

    if (updates.googleEmail || updates.googleUid) {
        void recordDailyGoogleLogin({
            email: updates.googleEmail,
            googleUid: updates.googleUid,
            displayName: updates.googleName,
            photoURL: updates.googlePhoto,
            ip: updates.ip,
            keyUsed: cleanKey
        });
    }

    // Account-access changes must not report success when persistent key
    // storage was unavailable. Ordinary heartbeat/verification updates retain
    // their existing best-effort behavior.
    if (options.strict) {
        if (!rtdb) throw new Error('Persistent key storage is unavailable.');
        await rtdb.ref(`keys/${cleanKey}`).update(updates);
        const saved = await rtdb.ref(`keys/${cleanKey}`).once('value');
        memoryKeys.set(cleanKey, { key: cleanKey, ...(saved.val() || {}) });
        return;
    }

    // 1. RAM Cache
    let existing = memoryKeys.get(cleanKey);
    if (!existing) {
        existing = (await getKeyFromStorage(cleanKey)) || {};
    }
    const merged = { ...existing, ...updates };
    memoryKeys.set(cleanKey, merged);

    // 2. RTDB
    if (rtdb) {
        try {
            await rtdb.ref(`keys/${cleanKey}`).update(updates);
        } catch (rtdbErr) {
            console.warn(`[RTDB] Failed to update key ${cleanKey}:`, rtdbErr.message);
        }
    }

}

async function deleteKeyFromStorage(key, reason = 'This access key was deleted by an administrator.') {
    const cleanKey = (key || '').toUpperCase();
    if (!cleanKey) return;
    bumpDashboardRevision();

    // Notify every browser using this key and remove its online presence before
    // deleting the key record itself.
    await publishKeyAction(cleanKey, 'deleted', reason, 0);

    // 1. RAM Cache
    memoryKeys.delete(cleanKey);

    // 2. RTDB
    if (rtdb) {
        try {
            await rtdb.ref(`keys/${cleanKey}`).remove();
        } catch (rtdbErr) {
            console.warn(`[RTDB] Failed to delete key ${cleanKey}:`, rtdbErr.message);
        }
    }

}

async function getKeyFromStorage(key) {
    const cleanKey = (key || '').toUpperCase();
    if (!cleanKey) return null;
    let data = memoryKeys.get(cleanKey);
    if (data) return data;
    if (rtdb) {
        try {
            const snap = await rtdb.ref(`keys/${cleanKey}`).once('value');
            if (snap.exists()) {
                data = snap.val();
                if (data) {
                    memoryKeys.set(cleanKey, data);
                    return data;
                }
            }
        } catch (e) {}
    }
    return null;
}

// Helpers to pre-warm cache on startup / wake from sleep
async function loadKeysFromStorage(force = false) {
    const now = Date.now();
    if (!force && keysLastLoaded && (now - keysLastLoaded) < STARTUP_CACHE_TTL && memoryKeys.size > 0) return;

    let loadedRtdb = 0;
    let loadedFirestore = 0;
    let rtdbReadSucceeded = false;
    const snapshot = new Map();

    // 1. Load from Realtime Database
    if (rtdb) {
        try {
            const snap = await rtdb.ref('keys').once('value');
            const val = snap.val();
            if (val && typeof val === 'object') {
                Object.keys(val).forEach(k => {
                    const data = val[k];
                    if (data && (data.key || k)) {
                        const keyName = (data.key || k).toUpperCase();
                        snapshot.set(keyName, { key: keyName, ...data });
                        loadedRtdb++;
                    }
                });
            }
            rtdbReadSucceeded = true;
        } catch (e) {
            console.warn("Could not load keys from RTDB:", e.message);
        }
    }

    if (rtdbReadSucceeded) {
        // A forced refresh must be an exact snapshot. Keeping deleted entries in
        // this map was the reason the Admin "Total Keys" card slowly became
        // inaccurate. The map is only rebuilt after RTDB actually answered, so a
        // failed read can no longer wipe a good cache (and then re-scan
        // Firestore for every admin refresh — that scan burned the free tier).
        if (force) memoryKeys.clear();
        for (const [keyName, data] of snapshot) memoryKeys.set(keyName, data);
    } else if (ENABLE_FIRESTORE_KEYS_FALLBACK && db && (!memoryKeys.size || now - keysFirestoreFallbackAt >= KEYS_FIRESTORE_FALLBACK_TTL)) {
        // 2. Firestore is legacy/fallback storage. Do not union it with RTDB: old
        // Firestore documents would otherwise resurrect deleted keys in the totals.
        try {
            const snap = await db.collection('keys').get();
            snap.forEach(docSnap => {
                const data = docSnap.data();
                const keyName = (data && data.key ? data.key : docSnap.id).toUpperCase();
                if (!memoryKeys.has(keyName)) {
                    memoryKeys.set(keyName, { key: keyName, ...data });
                    loadedFirestore++;
                }
            });
            keysFirestoreFallbackAt = Date.now();
        } catch (e) {
            console.warn("Could not load keys from Firestore:", e.message);
        }
    } else {
        console.warn("Could not load keys from RTDB: keeping the in-memory snapshot instead of re-scanning Firestore.");
    }

    keysLastLoaded = Date.now();
    console.log(`✅ Loaded keys into memory: ${loadedRtdb} from RTDB, ${loadedFirestore} from Firestore. Total in memory: ${memoryKeys.size}`);
    // Never leave a user auto-suspended just because a longer key replaced
    // theirs. Runs after every (re)load, including backend cold starts.
    await releaseSupersededKeys();
}

function setupRTDBListeners() {
    if (!rtdb) return;
    try {
        rtdb.ref('keys').on('child_added', (snap) => {
            const data = snap.val();
            if (data && data.key) {
                memoryKeys.set(data.key.toUpperCase(), data);
                bumpDashboardRevision();
            }
        });
        rtdb.ref('keys').on('child_changed', (snap) => {
            const data = snap.val();
            if (data && data.key) {
                memoryKeys.set(data.key.toUpperCase(), data);
                bumpDashboardRevision();
            }
        });
        rtdb.ref('keys').on('child_removed', (snap) => {
            const data = snap.val();
            const keyName = (data && data.key) ? data.key.toUpperCase() : (snap.key || '').toUpperCase();
            if (keyName) {
                memoryKeys.delete(keyName);
                bumpDashboardRevision();
            }
        });

        // Real-time synchronization of online presence from RTDB.
        // Bandwidth guard: child listeners only download the one changed record.
        const handlePresenceNode = (snap) => {
            const vid = snap.key;
            const p = snap.val();
            if (!vid || !p || typeof p !== 'object') return;
            const now = Date.now();
            const cutoff = now - ONLINE_WINDOW_MS;
            const nodeId = `rtdb:${vid}`;
            if ((p.lastSeen || 0) > cutoff) {
                const ts = p.lastSeen || now;
                const canonicalVisitorId = String(p.visitorId || vid);
                presenceSessions.set(nodeId, { ...p, visitorId: canonicalVisitorId, lastSeen: ts });
                onlineUsers.set(canonicalVisitorId, ts);
                if (p.uid) {
                    onlineUsers.set(p.uid, ts);
                    onlineUsers.set(`guid:${p.uid}`, ts);
                }
                if (p.key) {
                    const cleanK = String(p.key).trim().toUpperCase();
                    onlineUsers.set(`key:${cleanK}`, ts);

                    const keyObj = memoryKeys.get(cleanK);
                    if (keyObj && p.email && !keyObj.googleEmail) {
                        keyObj.googleEmail = p.email;
                        if (p.displayName) keyObj.displayName = p.displayName;
                        keyObj.authProvider = 'google';
                    }
                }
                if (p.email) {
                    onlineUsers.set(`email:${String(p.email).toLowerCase()}`, ts);
                }
            } else {
                presenceSessions.delete(nodeId);
                onlineUsers.delete(vid);
                if (p.uid) {
                    onlineUsers.delete(p.uid);
                    onlineUsers.delete(`guid:${p.uid}`);
                }
                if (p.key) {
                    onlineUsers.delete(`key:${String(p.key).trim().toUpperCase()}`);
                }
            }
        };
        rtdb.ref('presence').on('child_added', handlePresenceNode);
        rtdb.ref('presence').on('child_changed', handlePresenceNode);
        rtdb.ref('presence').on('child_removed', (snap) => {
            const vid = snap.key;
            const p = snap.val() || {};
            presenceSessions.delete(`rtdb:${vid}`);
            onlineUsers.delete(vid);
            if (p.uid) {
                onlineUsers.delete(p.uid);
                onlineUsers.delete(`guid:${p.uid}`);
            }
            if (p.key) {
                onlineUsers.delete(`key:${String(p.key).trim().toUpperCase()}`);
            }
        });

        // Mirror serverPresence child events in-memory to prevent full node reads
        const handleServerPresenceNode = (snap) => {
            const hash = snap.key;
            const p = snap.val();
            if (!hash || !p || typeof p !== 'object') return;
            const now = Date.now();
            const cutoff = now - ONLINE_WINDOW_MS;
            const nodeId = `server:${hash}`;
            if ((p.lastSeen || 0) > cutoff) {
                const ts = p.lastSeen || now;
                const vid = String(p.visitorId || p.uid || hash);
                presenceSessions.set(nodeId, { ...p, visitorId: vid, lastSeen: ts });
                onlineUsers.set(vid, ts);
                if (p.uid) {
                    onlineUsers.set(p.uid, ts);
                    onlineUsers.set(`guid:${p.uid}`, ts);
                }
                if (p.key) {
                    const cleanK = String(p.key).trim().toUpperCase();
                    onlineUsers.set(`key:${cleanK}`, ts);
                }
                if (p.email) {
                    onlineUsers.set(`email:${String(p.email).toLowerCase()}`, ts);
                }
            } else {
                presenceSessions.delete(nodeId);
            }
        };
        rtdb.ref('serverPresence').on('child_added', handleServerPresenceNode);
        rtdb.ref('serverPresence').on('child_changed', handleServerPresenceNode);
        rtdb.ref('serverPresence').on('child_removed', (snap) => {
            const hash = snap.key;
            presenceSessions.delete(`server:${hash}`);
        });

        // Keep the served Store UI in lockstep with RTDB. The boot-time
        // "once" read can fail silently on a cold start, which left the API
        // answering with the built-in defaults until someone re-published.
        // Only while RTDB is the active source, so a Firestore-saved catalog
        // can never be clobbered by an older RTDB copy.
        rtdb.ref('settings/storeConfig').on('value', (snap) => {
            try {
                if ((memorySettings.storeConfigStorageSource || 'rtdb') !== 'rtdb') return;
                const val = snap.val();
                if (!val || typeof val !== 'object' || Array.isArray(val)) return;
                memorySettings.storeConfig = val;
                const stamp = Number(val.updatedAt);
                if (Number.isFinite(stamp) && stamp > 0) memorySettings.storeConfigUpdatedAt = stamp;
            } catch (e) {}
        });

        rtdb.ref('adminClearCache').on('value', (snap) => {
            try {
                const val = snap.val();
                if (!val || typeof val !== 'object') return;
                if (Number(val.globalAt) > globalClearCacheAt) {
                    globalClearCacheAt = Number(val.globalAt);
                }
                if (val.ips && typeof val.ips === 'object') {
                    for (const entry of Object.values(val.ips)) {
                        if (entry && entry.ip && Number(entry.at) > 0) {
                            const norm = normalizeIp(entry.ip);
                            if (norm && Number(entry.at) > (ipClearCacheMap.get(norm) || 0)) {
                                ipClearCacheMap.set(norm, Number(entry.at));
                            }
                        }
                    }
                }
                if (val.keys && typeof val.keys === 'object') {
                    for (const entry of Object.values(val.keys)) {
                        if (entry && entry.key && Number(entry.at) > 0) {
                            const cleanK = String(entry.key).trim().toUpperCase();
                            if (cleanK && Number(entry.at) > (keyClearCacheMap.get(cleanK) || 0)) {
                                keyClearCacheMap.set(cleanK, Number(entry.at));
                            }
                        }
                    }
                }
            } catch (e) {}
        });

        // Prune stale serverPresence from memory and RTDB every 15 minutes
        setInterval(() => {
            const now = Date.now();
            const staleCutoff = now - (15 * 60 * 1000);
            for (const [nodeId, p] of presenceSessions.entries()) {
                if (!p || (p.lastSeen || 0) < staleCutoff) {
                    presenceSessions.delete(nodeId);
                    if (nodeId.startsWith('api:')) {
                        const sessionKey = nodeId.slice(4);
                        rtdb.ref('serverPresence/' + crypto.createHash('sha256').update(sessionKey).digest('hex')).remove().catch(() => {});
                    }
                }
            }
        }, 15 * 60 * 1000);

        console.log("✅ Realtime Database (RTDB) live sync & presence listeners active.");
    } catch (e) {
        console.warn("RTDB listener setup warning:", e.message);
    }
}

async function loadBansFromFirestore(force = false) {
    const now = Date.now();
    if (!force && bansLastLoaded && (now - bansLastLoaded) < STARTUP_CACHE_TTL && memoryBans.size > 0) return;

    if (rtdb) {
        try {
            const snap = await rtdb.ref('bans').once('value');
            if (snap.exists()) {
                const dataObj = snap.val() || {};
                let loaded = 0;
                Object.values(dataObj).forEach(data => {
                    if (data && data.active && (!data.banUntil || data.banUntil > now)) {
                        memoryBans.set(data.ip, data);
                        loaded++;
                    }
                });
                bansLastLoaded = Date.now();
                console.log(`✅ Loaded ${loaded} active bans from RTDB into memory cache.`);
                return;
            }
        } catch (e) {
            console.warn("RTDB load bans warning:", e.message);
        }
    }
}

async function loadAnnouncementsFromFirestore(force = false) {
    const now = Date.now();
    // An empty announcement list is also a valid cached result. Requiring a
    // non-empty map made every fallback request download the empty RTDB node.
    if (!force && announcementsLastLoaded > 0 && (now - announcementsLastLoaded) < ANNOUNCEMENTS_CACHE_TTL) {
        return Array.from(memoryAnnouncements.values());
    }

    if (rtdb) {
        try {
            const snap = await rtdb.ref('announcements').once('value');
            memoryAnnouncements.clear();
            if (snap.exists()) {
                const dataObj = snap.val() || {};
                Object.keys(dataObj).forEach(id => {
                    const item = dataObj[id];
                    if (item) memoryAnnouncements.set(id, { id, ...item });
                });
                console.log(`✅ Loaded ${memoryAnnouncements.size} announcements from RTDB into memory cache.`);
            } else {
                console.log(`✅ RTDB announcements node is empty/deleted (cleared memory cache).`);
            }
            announcementsLastLoaded = now;
            announcementsRevision = now;
            return Array.from(memoryAnnouncements.values());
        } catch (e) {
            console.warn("RTDB load announcements warning:", e.message);
        }
    }
    return Array.from(memoryAnnouncements.values());
}

const DEFAULT_FEATURES_NOTICE = {
    active: true,
    displayMode: "features", // "features" or "poll"
    title: "What's New in Update",
    badge: "v2.5 UPDATE",
    subtitle: "Explore our latest features, realistic store upgrades, and simulation tools!",
    items: [
        {
            id: "feat-1",
            title: "Verified Creator Badges",
            desc: "Search now displays authentic <strong>Roblox Verified Badges</strong> dynamically beside verified player usernames.",
            icon: "fas fa-badge-check",
            badge: "NEW",
            highlight: false,
            color: "blue"
        },
        {
            id: "feat-2",
            title: "Ultra-Realistic Storefront & UI",
            desc: "Redesigned <strong>'For You'</strong> cards, high-res bonus graphics, and calibrated Robux icons, font weights, and colors.",
            icon: "fas fa-palette",
            badge: "IMPROVED",
            highlight: false,
            color: "purple"
        },
        {
            id: "feat-3",
            title: "Authentic Quick Pay Purchase",
            desc: "Experience realistic <strong>Quick Pay checkout</strong> modal with true-to-life progress spinners and real-time breakdowns.",
            icon: "fas fa-credit-card",
            badge: "NEW",
            highlight: false,
            color: "emerald"
        },
        {
            id: "feat-4",
            title: "⚡ Automated Human Auto-Gift Mode",
            desc: "Built for streamers! Full <strong>human typing simulation</strong>, custom WPM speeds, natural delays, and realistic 0-ending amounts in <strong>Edit Profile → Auto Gift tab</strong>.",
            icon: "fas fa-robot",
            badge: "⭐ STREAMERS FAVORITE",
            highlight: true,
            color: "amber"
        },
        {
            id: "feat-5",
            title: "Google Cloud Login & Sync",
            desc: "Integrated <strong>Google Sign-In</strong> allowing instant cross-device profile, balance, and simulation preferences synchronization.",
            icon: "fab fa-google",
            badge: "CLOUD",
            highlight: false,
            color: "rose"
        }
    ],
    poll: {
        enabled: false,
        id: "poll_v1",
        question: "What update would you like to see next?",
        options: [
            { id: "opt_1", text: "Instant 1-Click Checkout", votes: 0 },
            { id: "opt_2", text: "More Avatar Items & Bundles", votes: 0 },
            { id: "opt_3", text: "VIP Discord Community Access", votes: 0 }
        ],
        totalVotes: 0
    },
    version: 1,
    updatedAt: new Date().toISOString()
};

let cachedFeaturesNotice = null;
let featuresNoticeLastLoaded = 0;
const pollVotersCache = new Map();

async function loadFeaturesNoticeFromFirestore(force = false) {
    const now = Date.now();
    if (!force && (now - featuresNoticeLastLoaded) < ANNOUNCEMENTS_CACHE_TTL && cachedFeaturesNotice) {
        return cachedFeaturesNotice;
    }

    if (rtdb) {
        try {
            const snap = await rtdb.ref('featuresNotice').once('value');
            if (snap.exists()) {
                const data = snap.val() || {};
                cachedFeaturesNotice = { ...DEFAULT_FEATURES_NOTICE, ...data };
                if (Array.isArray(data.items)) {
                    cachedFeaturesNotice.items = data.items;
                }
                if (data.poll) {
                    cachedFeaturesNotice.poll = {
                        ...DEFAULT_FEATURES_NOTICE.poll,
                        ...data.poll,
                        options: Array.isArray(data.poll.options) ? data.poll.options : DEFAULT_FEATURES_NOTICE.poll.options
                    };
                }
                // Determine displayMode if missing
                if (!cachedFeaturesNotice.displayMode) {
                    cachedFeaturesNotice.displayMode = cachedFeaturesNotice.poll?.enabled ? 'poll' : 'features';
                }
                featuresNoticeLastLoaded = now;
                return cachedFeaturesNotice;
            }
        } catch (e) {
            console.warn("RTDB load features notice warning:", e.message);
        }
    }
    if (!cachedFeaturesNotice) {
        cachedFeaturesNotice = { ...DEFAULT_FEATURES_NOTICE };
    }
    return cachedFeaturesNotice;
}

async function loadUsedHashesFromFirestore(force = false) {
    const now = Date.now();
    if (!force && usedHashesLastLoaded && (now - usedHashesLastLoaded) < STARTUP_CACHE_TTL && memoryUsedHashes.size > 0) return;

    if (rtdb) {
        try {
            const snap = await rtdb.ref('usedHashes').once('value');
            if (snap.exists()) {
                const dataObj = snap.val() || {};
                let loaded = 0;
                Object.keys(dataObj).forEach(h => {
                    memoryUsedHashes.set(h, dataObj[h] || { time: Date.now() });
                    loaded++;
                });
                usedHashesLastLoaded = Date.now();
                console.log(`✅ Loaded ${loaded} used hashes from RTDB into memory cache.`);
                return;
            }
        } catch (e) {
            console.warn("RTDB load used hashes warning:", e.message);
        }
    }
}

try {
    let credential = null;
    
    // 1. Check FIREBASE_SERVICE_ACCOUNT environment variable (Recommended for Render / Cloud Hosting)
    if (process.env.FIREBASE_SERVICE_ACCOUNT) {
        try {
            const parsed = typeof process.env.FIREBASE_SERVICE_ACCOUNT === 'string' 
                ? JSON.parse(process.env.FIREBASE_SERVICE_ACCOUNT) 
                : process.env.FIREBASE_SERVICE_ACCOUNT;
            if (parsed.private_key) {
                parsed.private_key = parsed.private_key.replace(/\\n/g, '\n');
            }
            credential = cert(parsed);
            console.log("✅ Using FIREBASE_SERVICE_ACCOUNT from env.");
        } catch (e) {
            console.warn("Could not parse FIREBASE_SERVICE_ACCOUNT env:", e.message);
        }
    }

    // 2. Check individual FIREBASE_PRIVATE_KEY and FIREBASE_CLIENT_EMAIL env variables
    if (!credential && process.env.FIREBASE_PRIVATE_KEY && process.env.FIREBASE_CLIENT_EMAIL) {
        try {
            credential = cert({
                projectId: process.env.FIREBASE_PROJECT_ID || 'buy-r-bl0x',
                clientEmail: process.env.FIREBASE_CLIENT_EMAIL,
                privateKey: process.env.FIREBASE_PRIVATE_KEY.replace(/\\n/g, '\n')
            });
            console.log("✅ Using FIREBASE_PRIVATE_KEY & FIREBASE_CLIENT_EMAIL env variables.");
        } catch (e) {
            console.warn("Could not create credential from individual env variables:", e.message);
        }
    }
    
    // 3. Check local serviceAccountKey.json file (Local development)
    if (!credential) {
        const configuredKeyPath = process.env.FIREBASE_SERVICE_ACCOUNT_KEY_PATH;
        const keyPath = configuredKeyPath
            ? (path.isAbsolute(configuredKeyPath) ? configuredKeyPath : path.resolve(__dirname, configuredKeyPath))
            : path.join(__dirname, 'serviceAccountKey.json');
        if (fs.existsSync(keyPath)) {
            try {
                const serviceAccount = JSON.parse(fs.readFileSync(keyPath, 'utf8'));
                if (Object.keys(serviceAccount).length > 0) {
                    if (serviceAccount.private_key) {
                        serviceAccount.private_key = serviceAccount.private_key.replace(/\\n/g, '\n');
                    }
                    credential = cert(serviceAccount);
                    console.log("✅ Using local serviceAccountKey.json file.");
                }
            } catch(e) {
                console.warn("Ignored invalid serviceAccountKey.json:", e.message);
            }
        }
    }

    if (credential) {
        if (getApps().length === 0) {
            initializeApp({ 
                credential,
                databaseURL: FIREBASE_DATABASE_URL
            });
        }
        db = getFirestore();
        rtdb = getDatabase();
        rtdbAvailable = true;
        console.log("✅ Firebase Admin (Firestore + Realtime Database) initialized.");

        // Start loading data
        loadKeysFromStorage();
        setupRTDBListeners();
        settingsLoadPromise = loadSettingsFromStorage();
        loadBansFromFirestore();
        loadAnnouncementsFromFirestore(true);
        loadUsedHashesFromFirestore();
    } else {
        console.warn("❌ CREDENTIAL IS NULL. Please set FIREBASE_SERVICE_ACCOUNT env var or add serviceAccountKey.json.");
        console.log("⚡ Running with internal key management engine.");
    }
} catch (error) {
    console.warn("ℹ️ Running in resilient mode with internal key management:", error.message);
    console.warn("Detailed error stack:", error.stack);
}

const app = express();
const PORT = process.env.PORT || 3000;
const API_BUILD_VERSION = '2026.10.22-active-api-routing-v21';

// Provider credentials are server-only. Never add fallback credentials here:
// this file is source-controlled and deployed with the application bundle.
const LINKVERTISE_TOKEN = String(process.env.LINKVERTISE_TOKEN || '').trim();
const LINKVERTISE_TARGET_LINK = process.env.LINKVERTISE_TARGET_LINK || 'https://direct-link.net/1276098/1A4zh2pEaHCB';
const LINKVERTISE_EXTEND_LINK = process.env.LINKVERTISE_EXTEND_LINK || 'https://link-target.net/1276098/0mXZLsuM8nZp';

// LootLabs Configuration
const LOOTLABS_API_TOKEN = String(process.env.LOOTLABS_API_TOKEN || '162b3c3519ec02bfbd0fc20ff5d6cd1fb10954357e0be1eeee7f00929c2d17e9').trim();
// Legacy LootLabs env vars (LOOTLABS_TIER_ID, LOOTLABS_NUM_TASKS, LOOTLABS_THEME,
// LOOTLABS_POSTBACK_SECRET, LOOTLABS_TARGET_LINK) are intentionally ignored/expired.
// Only the APK-style AES-256 URL Encryptor API flow (LOOTLABS_API_TOKEN + LOOTLABS_BASE_URL) is active.

// NMC Ads Configuration (replaces Work.ink with self-hosted 3-step Adsterra flow)
const NMC_ADS_LIVE_URL = process.env.NMC_ADS_LIVE_URL || 'https://nmc-ads.pages.dev';
const NMC_ADS_LOCAL_URL = process.env.NMC_ADS_LOCAL_URL || 'http://localhost:5050';
const NMC_ADS_HMAC_SECRET = String(process.env.NMC_ADS_HMAC_SECRET || process.env.WORKINK_POSTBACK_SECRET || 'nmc_ads_hmac_secret_2026_buyrblx_9f4c2a7e1b8d3056').trim();
const NMC_ADS_STEP1_SECS = Math.max(5, parseInt(process.env.NMC_ADS_STEP1_SECS || '15', 10));
const NMC_ADS_STEP2_SECS = Math.max(5, parseInt(process.env.NMC_ADS_STEP2_SECS || '15', 10));
const NMC_ADS_STEP3_SECS = Math.max(5, parseInt(process.env.NMC_ADS_STEP3_SECS || '15', 10));
const NMC_ADS_SESSION_TTL_MS = Math.max(300, parseInt(process.env.NMC_ADS_SESSION_TTL_SECS || '3600', 10)) * 1000;
const NMC_ADS_CLAIM_TTL_MS = Math.max(30, parseInt(process.env.NMC_ADS_CLAIM_TTL_SECS || '300', 10)) * 1000;

// Frontend base URL (for postback redirects)
const FRONTEND_BASE_URL = process.env.FRONTEND_BASE_URL || 'https://nmc-pass.vercel.app';
// Server-side CSS unlock secret issued ONLY to Admin-approved Store Domains via /api/store-domains
const STORE_STYLE_SECRET = String(process.env.STORE_STYLE_SECRET || 'nmc_st_7119e330a9183bb7c6460d365f479d5e6928e85f3990b164').trim();

function envOriginSet(name, defaults) {
    return new Set([
        ...defaults,
        ...String(process.env[name] || '').split(',')
    ].map(value => {
        try { return new URL(String(value).trim()).origin.toLowerCase(); } catch (e) { return ''; }
    }).filter(Boolean));
}

const TRUSTED_WEB_ORIGINS = envOriginSet('NMC_ADS_ALLOWED_ORIGINS', [
    ...String(process.env.CORS_ALLOWED_ORIGINS || '').split(','),
    'https://buyrobux-store.pages.dev',
    'https://pathan-sand.vercel.app',
    'https://nmc-pass.vercel.app',
    'https://nmc-key.vercel.app',
    'https://nmc-ads.pages.dev',
    'https://robox-6nc.pages.dev',
    'https://pathan-keys.pages.dev',
    'https://admin-pathan.vercel.app',
    'https://buy-roblox-admin.onrender.com'
]);
const TRUSTED_API_ORIGINS = envOriginSet('TRUSTED_API_ORIGINS', [
    'https://api-keysystem-bbbf.onrender.com',
    'https://api-keysystem.onrender.com'
]);
const TRUSTED_SEARCH_ORIGINS = envOriginSet('TRUSTED_SEARCH_ORIGINS', [
    'https://roblox-backend-1jck.onrender.com',
    'https://roblox-backend-1-5fju.onrender.com',
    'https://roblox-backend-s25h.onrender.com'
]);
const TRUSTED_STORE_ORIGINS = envOriginSet('TRUSTED_STORE_ORIGINS', [
    'https://buyrobux-store.pages.dev',
    'https://pathan-sand.vercel.app',
    'https://nmc-pass.vercel.app',
    'https://nmc-key.vercel.app',
    'https://nmc-ads.pages.dev',
    'https://robox-6nc.pages.dev',
    'https://pathan-keys.pages.dev'
]);
const IS_PRODUCTION = process.env.NODE_ENV === 'production' || !!process.env.RENDER;

function isLoopbackOrigin(origin) {
    try {
        const parsed = new URL(origin);
        return (parsed.protocol === 'http:' || parsed.protocol === 'https:') && (
            parsed.hostname === 'localhost' || parsed.hostname === '127.0.0.1' || parsed.hostname === '[::1]'
        );
    } catch (e) { return false; }
}

function isPrivateDevelopmentOrigin(origin) {
    if (IS_PRODUCTION) return false;
    try {
        const parsed = new URL(origin);
        return parsed.protocol === 'http:' && (
            parsed.hostname === 'localhost' || parsed.hostname === '127.0.0.1' ||
            parsed.hostname.startsWith('192.168.') || parsed.hostname.startsWith('10.') ||
            /^172\.(1[6-9]|2\d|3[01])\./.test(parsed.hostname)
        );
    } catch (e) { return false; }
}

function normalizeAdminHttpsUrl(value, fallback = '') {
    try {
        const parsed = new URL(String(value || '').trim());
        if (parsed.username || parsed.password) return fallback;
        const origin = parsed.origin.toLowerCase();
        if (parsed.protocol === 'https:') return origin;
        if (isLoopbackOrigin(origin) || isPrivateDevelopmentOrigin(origin)) return origin;
        return fallback;
    } catch (e) { return fallback; }
}

function getDynamicStoreOrigins() {
    const out = new Set();
    const sd = memorySettings.storeDomains || DEFAULT_STORE_DOMAINS;
    const candidates = [
        sd.primaryStoreUrl,
        sd.keyGatewayUrl,
        ...(Array.isArray(sd.allowedDomains) ? sd.allowedDomains : [])
    ];
    for (const c of candidates) {
        const norm = normalizeAdminHttpsUrl(c, '');
        if (norm) out.add(norm);
    }
    return out;
}

function normalizeTrustedUrl(value, trustedOrigins, fallback = '') {
    try {
        const parsed = new URL(String(value || '').trim());
        const origin = parsed.origin.toLowerCase();
        if (parsed.username || parsed.password) return fallback;
        if (!trustedOrigins.has(origin) && !isPrivateDevelopmentOrigin(origin)) return fallback;
        parsed.hash = '';
        return parsed.toString().replace(/\/+$/, '');
    } catch (e) { return fallback; }
}

function safeSecretEqual(actual, expected) {
    const a = Buffer.from(String(actual || ''), 'utf8');
    const b = Buffer.from(String(expected || ''), 'utf8');
    return a.length > 0 && a.length === b.length && crypto.timingSafeEqual(a, b);
}

function isAllowedBrowserOrigin(origin) {
    if (!origin) return true; // server-to-server calls and same-origin clients
    try {
        const normalized = new URL(origin).origin.toLowerCase();
        // Dynamic Store Domains saved by the verified Admin are automatically
        // trusted for CORS without needing Render ENV edits or redeploys.
        return TRUSTED_WEB_ORIGINS.has(normalized) ||
            getDynamicStoreOrigins().has(normalized) ||
            isLoopbackOrigin(normalized) ||
            isPrivateDevelopmentOrigin(normalized);
    } catch (e) { return false; }
}

// CORS is a browser boundary, not authentication. Reject unknown browser
// origins explicitly and keep Firebase ID-token verification on privileged APIs.
app.use((req, res, next) => {
    const origin = req.get('Origin');
    if (origin && !isAllowedBrowserOrigin(origin)) {
        return res.status(403).json({ success: false, error: 'Origin is not allowed.' });
    }
    next();
});
app.use(cors({
    origin(origin, callback) { callback(null, isAllowedBrowserOrigin(origin)); },
    methods: ['GET', 'POST', 'PUT', 'DELETE', 'OPTIONS'],
    allowedHeaders: ['Content-Type', 'Authorization', 'X-Firebase-AppCheck', 'If-None-Match', 'X-Access-Key'],
    maxAge: 3600
}));
// Store backups can legitimately contain 100+ banner definitions. Keep every
// other endpoint on the strict 10 KB ceiling and raise only the authenticated
// store-config publish request.
const standardJsonParser = express.json({ limit: '10kb' });
const storeConfigJsonParser = express.json({ limit: '512kb' });
app.use((req, res, next) => {
    const requestPath = String(req.originalUrl || req.url || '').split('?')[0];
    if (req.method === 'POST' && requestPath === '/api/store-config') {
        return storeConfigJsonParser(req, res, next);
    }
    return standardJsonParser(req, res, next);
});
app.use(express.urlencoded({ extended: false, limit: '10kb' }));

// 🔒 Security headers
app.use((req, res, next) => {
    res.setHeader('X-Content-Type-Options', 'nosniff');
    res.setHeader('X-Frame-Options', 'DENY');
    res.setHeader('Referrer-Policy', 'strict-origin-when-cross-origin');
    res.setHeader('Permissions-Policy', 'camera=(), microphone=(), geolocation=()');
    res.setHeader('X-XSS-Protection', '1; mode=block');
    next();
});

// Only the API server selected in Admin is allowed to process API work.
// This also catches third-party postbacks that still arrive at the old Render
// URL and transparently forwards them before any key can be issued there.
if (IS_PRODUCTION) {
    installActiveApiRouting({
        app,
        getActiveApiUrl: async () => (await getLiveServerConfig()).activeApiKeyUrl,
        normalizeActiveUrl: value => normalizeTrustedUrl(value, TRUSTED_API_ORIGINS, ''),
        serviceOrigin: process.env.RENDER_EXTERNAL_URL || ''
    });
}

// ============================================================
// RATE LIMITING (in-memory, per IP)
// ============================================================
const rateLimitMap = new Map();
const RATE_LIMITS = {
    claim:        { windowMs: 60 * 1000,     max: 5  }, // 5 claims per minute per IP
    extend:       { windowMs: 60 * 1000,     max: 15 }, // allows short postback confirmation polling without weakening claim limits
    verify:       { windowMs: 60 * 1000,     max: 30 }, // 30 verifies per minute per IP
    logoutState:  { windowMs: 60 * 1000,     max: 90 }, // separate budget for background cross-domain logout checks
    admin:        { windowMs: 60 * 1000,     max: 60 }, // 60 admin calls per minute
    lootlabsPost: { windowMs: 60 * 1000,     max: 60 }  // 60 postback/poll requests/min for fast polling
};

function rateLimit(category) {
    return (req, res, next) => {
        const cfg = RATE_LIMITS[category];
        if (!cfg) return next();

        const ip = (req.headers['x-forwarded-for']?.split(',')[0].trim()) || req.socket.remoteAddress || 'unknown';
        const key = `${category}:${ip}`;
        const now = Date.now();

        let entry = rateLimitMap.get(key);
        if (!entry || (now - entry.start) > cfg.windowMs) {
            entry = { start: now, count: 0 };
        }
        entry.count++;
        rateLimitMap.set(key, entry);

        if (entry.count > cfg.max) {
            return res.status(429).json({
                error: 'Too many requests. Please slow down.',
                retryAfter: Math.ceil((cfg.windowMs - (now - entry.start)) / 1000)
            });
        }
        next();
    };
}

// Periodically clean up old rate limit entries
setInterval(() => {
    const now = Date.now();
    for (const [key, entry] of rateLimitMap.entries()) {
        const cat = key.split(':')[0];
        const cfg = RATE_LIMITS[cat];
        if (cfg && (now - entry.start) > cfg.windowMs * 2) {
            rateLimitMap.delete(key);
        }
    }
}, 5 * 60 * 1000);

// Helper: get client IP
function getClientIp(req) {
    return req.headers['x-forwarded-for']?.split(',')[0].trim() || req.socket.remoteAddress || 'unknown';
}

// Helper: get country from IP (async)
async function getCountry(ip) {
    if (!ip || ip === 'unknown' || ip === '127.0.0.1' || ip === '::1') return 'Local';
    try {
        const res = await fetch(`http://ip-api.com/json/${ip}?fields=country,countryCode`);
        if (!res.ok) return 'Unknown';
        const data = await res.json();
        return data.country || 'Unknown';
    } catch (e) {
        return 'Unknown';
    }
}

// ---------------- BAN HELPERS ----------------
function normalizeIp(ip) {
    if (!ip) return '';
    // x-forwarded-for may contain a list
    return String(ip).split(',')[0].trim();
}

// Returns ban record if this IP is currently banned, else null
async function isIpBanned(rawIp) {
    const ip = normalizeIp(rawIp);
    if (!ip || ip === 'unknown' || ip === '127.0.0.1' || ip === '::1') return null;

    const checkExpiry = (ban) => {
        if (!ban || !ban.active) return null;
        if (ban.banUntil && ban.banUntil > 0 && ban.banUntil <= Date.now()) return null; // expired
        return ban;
    };

    // 1. Memory
    const memBan = checkExpiry(memoryBans.get(ip));
    if (memBan) return memBan;

    // 2. RTDB
    if (rtdb) {
        try {
            const snap = await rtdb.ref(`bans/${ipToRtdbKey(ip)}`).once('value');
            if (snap.exists()) {
                const ban = snap.val();
                memoryBans.set(ip, ban);
                return checkExpiry(ban);
            }
        } catch (e) {}
    }
    return null;
}

async function saveBan(ip, durationMs, reason, bannedBy) {
    const cleanIp = normalizeIp(ip);
    const now = Date.now();
    const banUntil = durationMs && durationMs > 0 ? now + durationMs : 0; // 0 = permanent
    const ban = {
        ip: cleanIp,
        reason: reason || '',
        bannedAt: now,
        banUntil,
        active: true,
        bannedBy: bannedBy || 'admin'
    };
    memoryBans.set(cleanIp, ban);
    if (rtdb) {
        try {
            await rtdb.ref(`bans/${ipToRtdbKey(cleanIp)}`).set(ban);
        } catch (e) {
            console.warn("RTDB ban save failed:", e.message);
        }
    }
    return ban;
}

async function clearBan(ip) {
    const cleanIp = normalizeIp(ip);
    memoryBans.delete(cleanIp);
    if (rtdb) {
        try {
            await rtdb.ref(`bans/${ipToRtdbKey(cleanIp)}`).remove();
        } catch (e) {}
    }
}

// All keys that were created from a given IP (bans are stored per IP, so one
// ban can silently affect several keys).
function keysOnIp(ip) {
    const clean = normalizeIp(ip);
    if (!clean) return [];
    return Array.from(memoryKeys.values()).filter(k => k.ip && normalizeIp(k.ip) === clean);
}

function isAutomaticLongerKeyReplacement(k) {
    if (!k) return false;
    if (k.supersededReason) return true;
    const reason = String(k.banReason || k.reason || '').trim().toLowerCase();
    const actor = String(k.bannedBy || '').trim().toLowerCase();
    const automaticActor = !actor || actor === 'system' || actor === 'auto' || actor === 'automatic' || actor.startsWith('auto-');
    const longerAccountKeyReason = reason.includes('longer') &&
        reason.includes('key') &&
        (reason.includes('google') || reason.includes('account') || reason.includes('duration') || reason.includes('expiration'));
    return automaticActor && longerAccountKeyReason;
}

// Human readable ban reason + whether this looks like an automatic (system)
// suspension instead of an explicit admin action. A longer-key replacement is
// bookkeeping, not a ban, including records written by older deployments.
function describeKeyBan(k) {
    if (isAutomaticLongerKeyReplacement(k)) return { reason: '', auto: false, superseded: true };
    if (k.banReason) return { reason: k.banReason, auto: false };
    return { reason: 'Auto ban (no ban record found)', auto: true };
}

// A key that was only superseded by a longer key for the same account stays
// usable. Only an explicit admin ban/revoke (or an IP ban) blocks a user.
function isKeyBlocked(k) {
    if (!k) return false;
    return !!k.revoked && !isAutomaticLongerKeyReplacement(k);
}

// Active ban record for an IP as the Admin tooling sees it (no localhost
// exemption, unlike isIpBanned which only guards player traffic).
function activeIpBan(rawIp) {
    const ip = normalizeIp(rawIp);
    if (!ip) return null;
    const ban = memoryBans.get(ip);
    if (!ban || !ban.active) return null;
    if (ban.banUntil && ban.banUntil > 0 && ban.banUntil <= Date.now()) return null;
    return ban;
}

// Restore a suspended key: clears revoked + ban bookkeeping.
async function restoreKey(key) {
    await updateKeyInStorage(key, {
        revoked: false,
        revokedAt: null,
        supersededBy: null,
        supersededReason: null,
        banReason: null,
        bannedBy: null,
        bannedAt: null,
        banUntil: null
    });
    await clearKeyAction(key);
}

// Release every key that an older build auto-suspended simply because a longer
// key replaced it for the same Google account. Superseding is bookkeeping, not
// a ban, so those keys must become usable again without an admin action.
// Admin bans/revokes have a banReason and are left untouched. Safe to call
// repeatedly; only writes the fields that are actually stale.
async function releaseSupersededKeys() {
    let released = 0;
    for (const k of Array.from(memoryKeys.values())) {
        if (!isAutomaticLongerKeyReplacement(k)) continue;
        const legacyReason = !k.supersededReason;
        if (k.revoked || k.revokedAt || legacyReason) {
            // Legacy builds saved the longer-duration replacement as a ban
            // reason. Normalize it once while preserving replacement history.
            await updateKeyInStorage(k.key, {
                revoked: false,
                revokedAt: null,
                supersededReason: k.supersededReason || 'longer_google_key_selected',
                banReason: legacyReason ? null : k.banReason,
                bannedBy: legacyReason ? null : k.bannedBy,
                bannedAt: legacyReason ? null : k.bannedAt
            });
            released++;
        }
    }
    if (released > 0) console.log(`♻️ Released ${released} key(s) previously auto-suspended by a longer-key replacement.`);
    return released;
}

// ---------------- ONLINE TRACKING ----------------
// ONLINE_WINDOW_MS is 90s (from presence.js), providing drift margin for the 60s frontend heartbeat.
function markOnline(userId, ip, key, googleInfo) {
    const now = Date.now();
    if (userId && typeof userId === 'string') {
        const cleanUid = userId.trim();
        if (cleanUid) onlineUsers.set(cleanUid, now);
    }
    if (googleInfo && googleInfo.email) {
        onlineUsers.set(`email:${String(googleInfo.email).trim().toLowerCase()}`, now);
    }
    if (googleInfo && googleInfo.uid) {
        onlineUsers.set(`guid:${String(googleInfo.uid).trim()}`, now);
    }
    if (key && typeof key === 'string') {
        const cleanKey = key.trim().toUpperCase();
        if (cleanKey) {
            onlineUsers.set(`key:${cleanKey}`, now);
            if (googleInfo) {
                const keyObj = memoryKeys.get(cleanKey);
                if (keyObj && (!keyObj.googleEmail || !keyObj.displayName)) {
                    const updates = {};
                    if (googleInfo.email && !keyObj.googleEmail) updates.googleEmail = googleInfo.email;
                    if (googleInfo.displayName && !keyObj.displayName) updates.displayName = googleInfo.displayName;
                    if (googleInfo.uid && (!keyObj.googleUid || keyObj.googleUid === 'anonymous')) updates.googleUid = googleInfo.uid;
                    if (!keyObj.authProvider || keyObj.authProvider === 'anonymous') updates.authProvider = 'google';
                    if (Object.keys(updates).length > 0) {
                        updateKeyInStorage(cleanKey, updates);
                    }
                }
            }
        }
    }
    if (ip) {
        const cleanIp = normalizeIp(ip);
        if (cleanIp && cleanIp !== 'unknown') {
            onlineUsers.set(`ip:${cleanIp}`, now);
        }
    }
}
function isKeyOnline(key) {
    if (!key) return false;
    const t = onlineUsers.get(`key:${String(key).trim().toUpperCase()}`);
    return !!t && (Date.now() - t) < ONLINE_WINDOW_MS;
}
function isUserOnline(userId) {
    if (!userId || userId === '-') return false;
    const raw = String(userId).trim();
    let t = onlineUsers.get(raw);
    if (!t && raw.includes('.')) {
        t = onlineUsers.get(`ip:${normalizeIp(raw)}`);
    }
    if (!t && raw.includes('@')) {
        t = onlineUsers.get(`email:${raw.toLowerCase()}`);
    }
    if (!t) {
        t = onlineUsers.get(`guid:${raw}`);
    }
    return !!t && (Date.now() - t) < ONLINE_WINDOW_MS;
}
function getOnlineUserIds() {
    const now = Date.now();
    const ids = new Set();
    const aliases = new Map();
    for (const keyObj of memoryKeys.values()) {
        const canonical = keyObj.googleUid || (keyObj.googleEmail ? `email:${String(keyObj.googleEmail).toLowerCase()}` : keyObj.userId) || `key:${keyObj.key}`;
        if (keyObj.key) aliases.set(`key:${String(keyObj.key).toUpperCase()}`, canonical);
        if (keyObj.googleUid) { aliases.set(String(keyObj.googleUid), canonical); aliases.set(`guid:${keyObj.googleUid}`, canonical); }
        if (keyObj.googleEmail) aliases.set(`email:${String(keyObj.googleEmail).toLowerCase()}`, canonical);
        if (keyObj.userId) aliases.set(String(keyObj.userId), canonical);
    }
    for (const [k, t] of onlineUsers.entries()) {
        if (now - t < ONLINE_WINDOW_MS) {
            if (k.startsWith('key:')) {
                const keyName = k.slice(4);
                const keyObj = memoryKeys.get(keyName);
                if (keyObj) {
                    const isLifetime = !keyObj.expiresAt || keyObj.expiresAt === 0;
                    const expired = !isLifetime && keyObj.expiresAt <= now;
                    if (!expired && !keyObj.revoked) {
                        ids.add(aliases.get(k) || `key:${keyName}`);
                    }
                }
            } else if (!k.startsWith('ip:')) {
                ids.add(aliases.get(k) || k);
            }
        }
    }
    return Array.from(ids);
}

function buildKeyPresenceIndex(sharedRecords = {}) {
    const now = Date.now();
    const cutoff = now - ONLINE_WINDOW_MS;
    const maxTs = now + 60000;
    const byKey = new Map();

    const mergeRecord = (sessionNode, p) => {
        if (!p || p.online === false || (p.lastSeen || 0) <= cutoff || (p.lastSeen || 0) > maxTs) return;
        const cleanKey = String(p.key || '').trim().toUpperCase();
        if (!cleanKey) return;
        let people = byKey.get(cleanKey);
        if (!people) {
            people = new Map();
            byKey.set(cleanKey, people);
        }
        const isGoogle = p.authProvider === 'google' || !!p.email;
        const identity = `device:${String(p.visitorId || sessionNode)}`;
        const prev = people.get(identity);
        if (!prev || Number(p.lastSeen) > prev.lastSeen) {
            people.set(identity, {
                type: isGoogle ? 'google' : 'guest',
                email: isGoogle ? String(p.email || '') : '',
                displayName: isGoogle ? String(p.displayName || '') : '',
                lastSeen: p.lastSeen || 0
            });
        }
    };

    if (sharedRecords && typeof sharedRecords === 'object') {
        for (const [sessionNode, p] of Object.entries(sharedRecords)) {
            mergeRecord(sessionNode, p);
        }
    }
    for (const [sessionNode, p] of presenceSessions.entries()) {
        mergeRecord(sessionNode, p);
    }

    const result = new Map();
    for (const [cleanKey, people] of byKey.entries()) {
        const onlinePeople = Array.from(people.values());
        result.set(cleanKey, {
            onlineUsers: onlinePeople.length,
            onlineGoogle: onlinePeople.filter(p => p.type === 'google').length,
            onlineGuests: onlinePeople.filter(p => p.type === 'guest').length,
            onlinePeople
        });
    }
    return result;
}

function getKeyOnlineBreakdown(key, sharedRecords = {}, presenceIndex = null) {
    const cleanKey = String(key || '').trim().toUpperCase();
    if (presenceIndex instanceof Map) {
        return presenceIndex.get(cleanKey) || {
            onlineUsers: 0,
            onlineGoogle: 0,
            onlineGuests: 0,
            onlinePeople: []
        };
    }
    const cutoff = Date.now() - ONLINE_WINDOW_MS;
    const people = new Map();
    for (const [sessionNode, p] of Object.entries({ ...sharedRecords, ...Object.fromEntries(presenceSessions) })) {
        if (!p || p.online === false || (p.lastSeen || 0) <= cutoff || (p.lastSeen || 0) > Date.now() + 60000 || String(p.key || '').trim().toUpperCase() !== cleanKey) continue;
        const isGoogle = p.authProvider === 'google' || !!p.email;
        // Count physical browser/device sessions, not unique email addresses.
        // One Google account may legitimately be active on several allowed devices.
        const identity = `device:${String(p.visitorId || sessionNode)}`;
        if (!people.has(identity) || Number(p.lastSeen) > people.get(identity).lastSeen) {
            people.set(identity, {
                type: isGoogle ? 'google' : 'guest',
                email: isGoogle ? String(p.email || '') : '',
                displayName: isGoogle ? String(p.displayName || '') : '',
                lastSeen: p.lastSeen || 0
            });
        }
    }
    const onlinePeople = Array.from(people.values());
    return {
        onlineUsers: onlinePeople.length,
        onlineGoogle: onlinePeople.filter(p => p.type === 'google').length,
        onlineGuests: onlinePeople.filter(p => p.type === 'guest').length,
        onlinePeople
    };
}

function getKeyAccountUsers(keyData) {
    const members = Array.isArray(keyData && keyData.accountUsers) ? [...keyData.accountUsers] : [];
    if (keyData && keyData.googleUid && !members.some(m => m && m.uid === keyData.googleUid)) {
        members.push({
            uid: keyData.googleUid,
            email: keyData.googleEmail || '',
            displayName: keyData.displayName || '',
            linkedAt: keyData.linkedAt || keyData.createdAt || 0
        });
    }
    return members.filter(m => m && m.uid);
}

function hasAccountMember(keyData, uid, email = '') {
    const cleanEmail = String(email || '').toLowerCase();
    return getKeyAccountUsers(keyData).some(m => m.uid === uid || (cleanEmail && String(m.email || '').toLowerCase() === cleanEmail));
}

// ---------------- BAN ENFORCEMENT MIDDLEWARE ----------------
// These routes are blocked when the caller's IP is banned.
const BAN_PROTECTED_PATHS = new Set([
    '/api/verify-key',
    '/api/claim-key',
    '/api/claim-lootlabs-key',
    '/api/create-lootlabs-locker',
    '/api/nmc-ads/start',
    '/api/nmc-ads/start-renew',
    '/api/nmc-ads/refresh',
    '/api/nmc-ads/step1',
    '/api/nmc-ads/step2',
    '/api/nmc-ads/finish',
    '/api/claim-nmc-key',
    '/api/claim-workink-key',
    '/api/create-workink-task',
    '/api/extend-key',
    '/api/get-link'
]);
app.use(async (req, res, next) => {
    if (req.method === 'POST' && BAN_PROTECTED_PATHS.has(req.path)) {
        const ban = await isIpBanned(getClientIp(req));
        if (ban) {
            return res.status(403).json({
                success: false,
                valid: false,
                banned: true,
                reason: ban.reason || 'Violation of terms',
                banUntil: ban.banUntil || 0,
                error: 'Your access has been banned.'
            });
        }
    }
    next();
});

// Public: check if the current visitor is banned
app.get('/api/check-ban', async (req, res) => {
    const ban = await isIpBanned(getClientIp(req));
    if (ban) {
        return res.json({ banned: true, reason: ban.reason || '', banUntil: ban.banUntil || 0 });
    }
    res.json({ banned: false });
});

// Lightweight real-time invalidation stream. The browser sends only a salted
// SHA-256 channel, never the raw access key. Connections live in RAM and cause
// no Firestore/RTDB reads.
app.get('/api/key-events', (req, res) => {
    const channel = String(req.query.channel || '').trim().toLowerCase();
    if (!/^[a-f0-9]{64}$/.test(channel)) return res.status(400).json({ error: 'Invalid key event channel.' });
    const clients = keyEventClients.get(channel) || new Set();
    while (clients.size >= 50) {
        const oldest = clients.values().next().value;
        if (!oldest) break;
        clients.delete(oldest);
        try { oldest.end(); } catch (e) {}
    }

    res.set({
        'Content-Type': 'text/event-stream',
        'Cache-Control': 'no-cache, no-transform',
        'Connection': 'keep-alive',
        'X-Accel-Buffering': 'no'
    });
    res.flushHeaders?.();
    res.write('retry: 5000\nevent: ready\ndata: {}\n\n');
    clients.add(res);
    keyEventClients.set(channel, clients);

    const keepAlive = setInterval(() => {
        try { res.write(': keepalive\n\n'); } catch (e) {}
    }, 25000);
    req.on('close', () => {
        clearInterval(keepAlive);
        clients.delete(res);
        if (!clients.size) keyEventClients.delete(channel);
    });
});

// Heartbeat: frontend pings this to appear "online" (real tracking for all visitors)
app.post('/api/heartbeat', rateLimit('verify'), async (req, res) => {
    let { userId, key, email, displayName, googleUid, authProvider, sessionId, visitorId, offline } = req.body || {};
    const ip = getClientIp(req);
    if (!userId || typeof userId !== 'string' || !/^[a-zA-Z0-9_.:-]+$/.test(userId)) {
        userId = `anon_${normalizeIp(ip).replace(/[^a-zA-Z0-9_]/g, '_')}`;
    }
    const sessionKey = String(sessionId || visitorId || userId || `ip:${normalizeIp(ip)}`).slice(0, 180);
    if (offline === true) {
        presenceSessions.delete(`api:${sessionKey}`);
        bumpDashboardRevision();
        if (rtdb) rtdb.ref('serverPresence/' + crypto.createHash('sha256').update(sessionKey).digest('hex')).remove().catch(() => {});
        return res.json({ success: true, offline: true });
    }
    if (key) {
        const cleanKey = String(key).trim().toUpperCase();
        const wasOnline = isKeyOnline(cleanKey);
        let keyData = memoryKeys.get(cleanKey) || await getKeyFromStorage(cleanKey);
        if (!keyData) {
            forgetKeyPresence(cleanKey);
            return res.status(403).json({ success: false, valid: false, deleted: true, error: 'This access key was deleted.' });
        }
        if (keyData.revoked && Number(keyData.banUntil || 0) > 0 && Number(keyData.banUntil) <= Date.now()) {
            await restoreKey(cleanKey);
            keyData = memoryKeys.get(cleanKey) || keyData;
        }
        if (isKeyBlocked(keyData) || keyData.banned) {
            const described = describeKeyBan(keyData);
            forgetKeyPresence(cleanKey);
            return res.status(403).json({
                success: false,
                valid: false,
                banned: true,
                reason: described.reason || keyData.banReason || 'Key banned by admin',
                banUntil: Number(keyData.banUntil || 0),
                error: 'This key has been banned.'
            });
        }
        if (keyData.expiresAt > 0 && keyData.expiresAt <= Date.now()) {
            forgetKeyPresence(cleanKey);
            return res.status(403).json({ success: false, valid: false, expired: true, error: 'This key has expired.' });
        }
        if (!wasOnline) bumpDashboardRevision();
    }
    const cleanHeartbeatKey = key ? String(key).trim().toUpperCase() : '';
    const googleInfo = (email || displayName || googleUid) ? {
        email: email || '',
        displayName: displayName || '',
        uid: googleUid || userId
    } : null;
    markOnline(userId, ip, key, googleInfo);
    presenceSessions.set(`api:${sessionKey}`, {
        uid: googleUid || userId,
        key: cleanHeartbeatKey,
        email: email || '',
        displayName: displayName || '',
        authProvider: authProvider || (email ? 'google' : 'anonymous'),
        lastSeen: Date.now(),
        // Use the stable visitor id so the API heartbeat and Firebase presence
        // entry for the same browser collapse into one person.
        visitorId: String(visitorId || userId || sessionKey)
    });
    if (rtdb) {
        const record = presenceSessions.get(`api:${sessionKey}`);
        rtdb.ref('serverPresence/' + crypto.createHash('sha256').update(sessionKey).digest('hex')).set(record).catch(e => console.warn('[Presence] Shared heartbeat unavailable:', e.message));
    }
    res.json({
        success: true,
        onlineCount: getOnlineUserIds().length,
        clearCacheAt: getEffectiveClearCacheAt(ip, cleanHeartbeatKey)
    });
});

async function verifyUserToken(req, required = true) {
    const token = extractBearer(req) || (req.body && req.body.idToken);
    const a = getAdminAuth();
    if (!token || !a) {
        if (required) throw new Error('A valid Firebase sign-in is required.');
        return null;
    }
    try {
        return await a.verifyIdToken(token);
    } catch (e) {
        if (required) throw new Error('Firebase sign-in expired or is invalid.');
        return null;
    }
}

function handoffStorageKey(token) {
    return crypto.createHash('sha256').update(String(token)).digest('hex');
}

// Create a short-lived, single-use bridge so Firebase login can safely cross
// from the Key domain to a separately hosted Store domain.
app.post('/api/auth/handoff', rateLimit('verify'), async (req, res) => {
    try {
        const decoded = await verifyUserToken(req, true);
        const key = String((req.body && req.body.key) || '').trim().toUpperCase();
        const sessionId = String((req.body && req.body.sessionId) || '').trim();
        if (!key) return res.status(400).json({ success: false, error: 'Missing key.' });
        const keyData = await getKeyFromStorage(key);
        if (!keyData || keyData.revoked || (keyData.expiresAt > 0 && keyData.expiresAt <= Date.now())) {
            return res.status(403).json({ success: false, error: 'Key is invalid or expired.' });
        }
        if ((keyData.excludedEmails || []).some(value => String(value).toLowerCase() === String(decoded.email || '').toLowerCase())) return res.status(403).json({ success: false, error: 'This account has been moved to a different key.' });
        if (keyData.boundEmail && (!decoded.email_verified || String(decoded.email || '').toLowerCase() !== keyData.boundEmail)) return res.status(403).json({ error: 'Sign in with the email assigned to this key.' });
        const maxUsers = Math.max(1, parseInt(keyData.maxUsers, 10) || 1);
        const multiUserKey = maxUsers > 1;
        if (keyData.googleUid && !multiUserKey && keyData.googleUid !== decoded.uid) {
            return res.status(403).json({ success: false, error: 'This key belongs to another Google account.' });
        }
        if (multiUserKey && decoded.email && !hasAccountMember(keyData, decoded.uid, decoded.email)) {
            if (!accountKeySlot(keyData, decoded.uid, getClientIp(req), '', decoded.email).allowed) return res.status(403).json({ success: false, error: `This key has reached its ${maxUsers}-person limit.` });
        }
        if (!multiUserKey && !keyData.googleUid && !keyData.adminCreated && keyData.userId && keyData.userId !== decoded.uid) {
            return res.status(403).json({ success: false, error: 'This guest key belongs to another device.' });
        }
        const firebaseProfile = await getAdminAuth()?.getUser(decoded.uid).catch(() => null);
        const googleProfile = firebaseProfile?.providerData?.find(profile => profile.providerId === 'google.com');
        const rawToken = crypto.randomBytes(32).toString('base64url');
        const storageKey = handoffStorageKey(rawToken);
        const record = {
            uid: decoded.uid,
            email: (decoded.email || '').toLowerCase(),
            name: decoded.name || googleProfile?.displayName || firebaseProfile?.displayName || decoded.email || 'Google User',
            picture: decoded.picture || googleProfile?.photoURL || firebaseProfile?.photoURL || getKeyAccountUsers(keyData).find(member => member.uid === decoded.uid)?.photoURL || (keyData.googleUid === decoded.uid ? keyData.photoURL : '') || '',
            key,
            expiresAt: keyData.expiresAt || 0,
            sessionId,
            createdAt: Date.now(),
            expiresAtToken: Date.now() + 90 * 1000
        };
        authHandoffs.set(storageKey, record);
        if (rtdb) await rtdb.ref(`authHandoffs/${storageKey}`).set(record);
        return res.json({ success: true, handoffToken: rawToken, expiresIn: 90 });
    } catch (e) {
        return res.status(401).json({ success: false, error: e.message });
    }
});

app.post('/api/auth/handoff/exchange', rateLimit('verify'), async (req, res) => {
    try {
        const rawToken = String((req.body && req.body.handoffToken) || '').trim();
        if (!rawToken) return res.status(400).json({ success: false, error: 'Missing handoff token.' });
        const storageKey = handoffStorageKey(rawToken);
        let record = authHandoffs.get(storageKey) || null;
        if (!record && rtdb) {
            const snap = await rtdb.ref(`authHandoffs/${storageKey}`).once('value');
            if (snap.exists()) record = snap.val();
        }
        authHandoffs.delete(storageKey);
        if (rtdb) await rtdb.ref(`authHandoffs/${storageKey}`).remove().catch(() => {});
        if (!record || record.expiresAtToken < Date.now()) {
            return res.status(410).json({ success: false, error: 'Login handoff expired. Please return to the key page.' });
        }
        const keyData = await getKeyFromStorage(record.key);
        if (!keyData || keyData.revoked || (keyData.expiresAt > 0 && keyData.expiresAt <= Date.now())) {
            return res.status(403).json({ success: false, error: 'Key is invalid or expired.' });
        }
        if ((keyData.excludedEmails || []).some(value => String(value).toLowerCase() === String(record.email || '').toLowerCase())) return res.status(403).json({ success: false, error: 'This account has been moved to a different key.' });
        const a = getAdminAuth();
        if (!a) return res.status(503).json({ success: false, error: 'Firebase Auth is unavailable.' });
        const customToken = await a.createCustomToken(record.uid, { email: record.email || '' });
        if (record.uid && keyData.adminCreated) {
            const usedBy = Array.isArray(keyData.usedBy) ? [...keyData.usedBy] : [];
            if (!usedBy.includes(record.uid)) {
                usedBy.push(record.uid);
                await updateKeyInStorage(record.key, { usedBy, usedUsers: usedBy.length });
            }
        }
        return res.json({ success: true, customToken, key: record.key, expiresAt: keyData.expiresAt || 0, tier: keyData.tier || 'basic', sessionId: record.sessionId || '', photoURL: record.picture || '', displayName: record.name || '', email: record.email || '' });
    } catch (e) {
        return res.status(500).json({ success: false, error: e.message });
    }
});

// Sync and bind Google account to access key / retrieve active key for cross-device login
async function persistGoogleUserState(uid, payload) {
    if (!rtdb || !uid) return;
    const stablePayload = { ...payload };
    delete stablePayload.lastSeen;
    const signature = JSON.stringify(stablePayload);
    const cached = googleUserWriteCache.get(uid);
    if (cached && cached.signature === signature && Date.now() - cached.writtenAt < GOOGLE_USER_WRITE_INTERVAL_MS) return;
    await rtdb.ref(`users/${uid}`).update(payload);
    googleUserWriteCache.set(uid, { signature, writtenAt: Date.now() });
}

app.post('/api/sync-google-key', rateLimit('verify'), async (req, res) => {
    try {
        const decoded = await verifyUserToken(req, true);
        const { displayName, photoURL, key, sessionId, previousIdToken } = req.body || {};
        const uid = decoded.uid;
        const email = decoded.email || '';

        const cleanUid = String(uid).trim();
        const cleanEmail = (email && typeof email === 'string') ? email.trim().toLowerCase() : '';
        const cleanName = (displayName && typeof displayName === 'string') ? displayName.trim() : (cleanEmail ? cleanEmail.split('@')[0] : 'Google User');
        const cleanPhoto = (photoURL && typeof photoURL === 'string') ? photoURL.trim() : '';
        const cleanKey = (key && typeof key === 'string') ? key.trim().toUpperCase() : '';
        const cleanSessionId = (sessionId && typeof sessionId === 'string') ? sessionId.trim() : null;
        const now = Date.now();
        const ip = getClientIp(req);
        let previousIdentity = null;
        if (previousIdToken && getAdminAuth()) {
            try { previousIdentity = await getAdminAuth().verifyIdToken(previousIdToken); } catch (e) {}
        }
        const previousGuestUid = previousIdentity?.firebase?.sign_in_provider === 'anonymous' ? previousIdentity.uid : '';

        // Check if user is banned
        const ban = await isIpBanned(ip);
        if (ban) {
            return res.status(403).json({
                success: false,
                banned: true,
                reason: ban.reason || 'Violation of terms',
                banUntil: ban.banUntil || 0,
                error: 'Your access has been banned.'
            });
        }

        const linkedActiveKeys = () => findActiveGoogleKeys(memoryKeys.values(), cleanUid, cleanEmail, decoded.email_verified, Date.now());
        const usableLinkedKeys = () => findUsableGoogleKeys(memoryKeys.values(), cleanUid, cleanEmail, decoded.email_verified, ip, previousGuestUid, Date.now());
        let existingActiveKeys = linkedActiveKeys();
        const assignedKeyName = decoded.email_verified && cleanEmail ? await membership.assignedKeyForEmail(cleanEmail) : '';
        const assignedKey = assignedKeyName ? await getKeyFromStorage(assignedKeyName) : null;
        const assignedExpiry = assignedKey ? Math.min(assignedKey.expiresAt || Infinity, assignedKey.subscriptionExpiresAt || Infinity) : 0;
        const usableAssignedKey = assignedKey && !assignedKey.revoked && assignedExpiry > now &&
            isLinkedToGoogleAccount(assignedKey, cleanUid, cleanEmail, decoded.email_verified) &&
            accountKeySlot(assignedKey, cleanUid, ip, previousGuestUid, cleanEmail).allowed;
        // An explicit Admin assignment replaces the account's former key,
        // even when the old key has a longer remaining duration.
        let targetKey = assignedKeyName ? (usableAssignedKey ? assignedKey : null) : usableLinkedKeys()[0] || null;

        // If client submitted a key (e.g. from guest mode / newly claimed)
        if (cleanKey && (!assignedKeyName || cleanKey === assignedKeyName)) {
            let keyObj = memoryKeys.get(cleanKey);
            if (!keyObj) {
                keyObj = await getKeyFromStorage(cleanKey);
            }

            // A saved key can have been superseded by an Admin assignment on
            // another device. Ignore that stale submitted key and continue
            // selecting the account's newly linked key below.
            if (keyObj && !keyObj.revoked && !(keyObj.excludedEmails || []).some(value => String(value).toLowerCase() === cleanEmail)) {
                if (keyObj.boundEmail && (!decoded.email_verified || keyObj.boundEmail !== cleanEmail)) return res.status(403).json({ error: 'Sign in with the email assigned to this key.' });
                const submittedExpiry = effectiveAccessExpiry(keyObj);
                const isLifetime = submittedExpiry === Infinity;
                const isExpired = Number.isNaN(submittedExpiry) || (!isLifetime && submittedExpiry <= now);

                if (!isExpired) {
                    const submittedMaxUsers = Math.max(1, parseInt(keyObj.maxUsers, 10) || 1);
                    const submittedIsMulti = submittedMaxUsers > 1;
                    // Check if this key was already bound to a DIFFERENT Google account
                    const boundToOther = !submittedIsMulti && ((keyObj.googleUid && keyObj.googleUid !== cleanUid) ||
                                         (keyObj.googleEmail && cleanEmail && keyObj.googleEmail.toLowerCase() !== cleanEmail));

                    const submittedSlot = accountKeySlot(keyObj, cleanUid, ip, previousGuestUid, cleanEmail);
                    if (!submittedSlot.allowed) keyObj = null;
                    let normalizedUsedBy = keyObj ? (submittedSlot.usedBy || (Array.isArray(keyObj.usedBy) ? [...keyObj.usedBy] : [])) : [];
                    if (keyObj && !keyObj.adminCreated && previousGuestUid && normalizedUsedBy.includes(previousGuestUid)) {
                        normalizedUsedBy = [...new Set(normalizedUsedBy.map(id => id === previousGuestUid ? cleanUid : id))];
                    }
                    if (keyObj && !normalizedUsedBy.includes(cleanUid)) normalizedUsedBy.push(cleanUid);
                    if (keyObj && !keyObj.ipCheck && normalizedUsedBy.length > submittedMaxUsers) keyObj = null;
                    if (keyObj && submittedIsMulti && !keyObj.ipCheck && !hasAccountMember(keyObj, cleanUid, cleanEmail)) {
                        const occupied = new Set([...normalizedUsedBy, ...getKeyAccountUsers(keyObj).map(m => m.uid)]);
                        if (occupied.size > submittedMaxUsers) keyObj = null;
                    }

                    if (!boundToOther && keyObj) {
                        // Converting a guest key to Google requires proof of the
                        // anonymous Firebase identity that originally created it.
                        if (!keyObj.googleUid && !keyObj.adminCreated && keyObj.userId && keyObj.userId !== cleanUid) {
                            if (!previousGuestUid || previousGuestUid !== keyObj.userId) {
                                keyObj = null;
                            }
                        }
                    }

                    if (!boundToOther && keyObj) {
                        // If user already has another active key, pick the one with longer duration
                        let shouldBindNewKey = true;
                        if (targetKey && targetKey.key !== cleanKey) {
                            const currentBestExp = effectiveAccessExpiry(targetKey);
                            const newKeyExp = submittedExpiry;
                            if (currentBestExp >= newKeyExp) {
                                shouldBindNewKey = false;
                            }
                        }

                        if (shouldBindNewKey) {
                            const updates = submittedIsMulti ? {
                                accountUsers: [...getKeyAccountUsers(keyObj), ...(hasAccountMember(keyObj, cleanUid, cleanEmail) ? [] : [{ uid: cleanUid, email: cleanEmail, displayName: cleanName, photoURL: cleanPhoto, linkedAt: now }])],
                                usedBy: normalizedUsedBy,
                                usedUsers: normalizedUsedBy.length,
                                ...(submittedSlot.usedIps ? { usedIps: submittedSlot.usedIps } : {}),
                                authProvider: 'google', lastSeen: now
                            } : {
                                userId: cleanUid, googleUid: cleanUid, googleEmail: cleanEmail,
                                displayName: cleanName, photoURL: cleanPhoto,
                                usedBy: normalizedUsedBy, usedUsers: normalizedUsedBy.length,
                                authProvider: 'google', linkedAt: now, lastSeen: now
                            };
                            if (cleanSessionId) updates.activeSessionId = cleanSessionId;

                            await updateKeyInStorage(cleanKey, updates);
                            targetKey = { ...keyObj, ...updates };
                        }
                    }
                }
            }
        }

        // If active key exists / was bound
        if (targetKey) {
            // One Google account owns one effective timer. Retire every shorter
            // linked key so generating another key cannot stack or duplicate
            // time — but NEVER as a suspension: a superseded key is not a ban
            // and must not block the user or show up as "Auto Ban".
            for (const oldKey of usableLinkedKeys()) {
                if (oldKey.key && oldKey.key !== targetKey.key && (parseInt(oldKey.maxUsers, 10) || 1) <= 1) {
                    await updateKeyInStorage(oldKey.key, {
                        revoked: false,
                        revokedAt: null,
                        supersededBy: targetKey.key,
                        supersededReason: 'longer_google_key_selected',
                        supersededAt: now
                    });
                }
            }
            // Self-heal keys that were auto-suspended by an older build of this
            // logic: replacing a shorter key must never lock anyone out.
            await releaseSupersededKeys();
            const sessionUpdates = {};
            // Bandwidth guard: only touch lastSeen when it is stale. Writing it
            // every sync fires the RTDB listener on every open Store tab and
            // re-downloads the whole key document each time.
            if (!targetKey.lastSeen || now - Number(targetKey.lastSeen) > 10 * 60 * 1000) {
                sessionUpdates.lastSeen = now;
            }
            const selectedSlot = accountKeySlot(targetKey, cleanUid, ip, previousGuestUid, cleanEmail);
            if (selectedSlot.usedBy) {
                sessionUpdates.usedBy = selectedSlot.usedBy;
                sessionUpdates.usedUsers = selectedSlot.usedBy.length;
            }
            if (selectedSlot.usedIps) sessionUpdates.usedIps = selectedSlot.usedIps;
            if (cleanSessionId && cleanSessionId !== targetKey.activeSessionId) sessionUpdates.activeSessionId = cleanSessionId;
            if (!targetKey.googleEmail && cleanEmail) sessionUpdates.googleEmail = cleanEmail;
            if (!targetKey.displayName && cleanName) sessionUpdates.displayName = cleanName;
            if (!targetKey.googleUid && (parseInt(targetKey.maxUsers, 10) || 1) <= 1) sessionUpdates.googleUid = cleanUid;
            if (targetKey.authProvider !== 'google') sessionUpdates.authProvider = 'google';

            if (Object.keys(sessionUpdates).length) {
                await updateKeyInStorage(targetKey.key, sessionUpdates);
            }

            if (rtdb) {
                try {
                    await persistGoogleUserState(cleanUid, {
                        uid: cleanUid,
                        email: cleanEmail,
                        displayName: cleanName,
                        photoURL: cleanPhoto,
                        activeKey: targetKey.key,
                        expiresAt: targetKey.expiresAt || 0,
                        lastSeen: now
                    });
                } catch (e) {}
            }

            markOnline(cleanUid, ip, targetKey.key, { email: cleanEmail, displayName: cleanName, uid: cleanUid });

            return res.json({
                success: true,
                hasActiveKey: true,
                key: targetKey.key,
                expiresAt: targetKey.expiresAt || 0,
                tier: targetKey.tier || 'basic',
                provider: targetKey.provider || null,
                displayName: cleanName,
                email: cleanEmail
            });
        }

            if (rtdb) {
                try {
                await persistGoogleUserState(cleanUid, {
                    uid: cleanUid,
                    email: cleanEmail,
                    displayName: cleanName,
                    photoURL: cleanPhoto,
                    lastSeen: now
                });
            } catch (e) {}
        }

        markOnline(cleanUid, ip, null, { email: cleanEmail, displayName: cleanName, uid: cleanUid });

        let expiredFound = false;
        for (const k of memoryKeys.values()) {
            if (isLinkedToGoogleAccount(k, cleanUid, cleanEmail, decoded.email_verified) && k.expiresAt > 0 && k.expiresAt <= now) {
                expiredFound = true;
                break;
            }
        }

        return res.json({
            success: true,
            hasActiveKey: false,
            reason: existingActiveKeys.length ? 'sharing_limit' : (expiredFound ? 'expired' : 'no_key'),
            message: existingActiveKeys.length ? "The linked key has no available user slot. Get a fresh key to attach to this account." : (expiredFound ? "Your access key for this account has expired." : "No active key associated with this Google account."),
            displayName: cleanName,
            email: cleanEmail
        });

    } catch (err) {
        console.error("Sync Google Key error:", err);
        return res.status(500).json({ success: false, error: err.message });
    }
});

// Health Check Endpoint (Render & Frontend Health Probe)
app.get(['/', '/health', '/api/health', '/api/ping', '/ping'], (req, res) => {
    const src = req.query.source || 'probe';
    console.log(`📡 [PING RECEIVED] API Backend health probe from IP: ${req.ip} | Source: "${src}" | Time: ${new Date().toLocaleTimeString()}`);
    res.json({
        status: "ok",
        service: "buy-roblox-apikey-backend",
        apiBuildVersion: API_BUILD_VERSION,
        capabilities: { authHandoff: true, accountKeySync: true, membershipRolePermissions: true, accountRolePersistence: true },
        timestamp: new Date().toISOString(),
        firebaseReady: !!db,
        activeKeys: memoryKeys.size
    });
});

// Return target linkvertise url for frontend to navigate to
app.get('/api/get-link', (req, res) => {
    res.json({ url: LINKVERTISE_TARGET_LINK });
});

// Return target linkvertise extend key url
app.get('/api/get-extend-link', (req, res) => {
    res.json({ url: LINKVERTISE_EXTEND_LINK });
});

// Return target lootlabs url for frontend to navigate to
app.get('/api/get-lootlabs-link', (req, res) => {
    res.json({ url: LOOTLABS_BASE_URL });
});

// Return target NMC Ads URL for frontend to navigate to
app.get('/api/get-nmc-ads-link', (req, res) => {
    res.json({ url: NMC_ADS_LIVE_URL });
});

// Public: provider key durations (hours) & status for the key page cards
app.get('/api/provider-config', (req, res) => {
    res.json({
        success: true,
        durations: {
            linkvertise: getProviderDurationHours('linkvertise'),
            lootlabs: getProviderDurationHours('lootlabs'),
            workink: getProviderDurationHours('workink'),
            nmc_ads: getProviderDurationHours('workink')
        },
        providers: memorySettings.providerSettings
    });
});

// Admin: get provider durations & full config
app.get('/api/admin/provider-config', verifyAdmin, rateLimit('admin'), (req, res) => {
    res.json({
        success: true,
        durations: {
            linkvertise: getProviderDurationHours('linkvertise'),
            lootlabs: getProviderDurationHours('lootlabs'),
            workink: getProviderDurationHours('workink')
        },
        providers: memorySettings.providerSettings
    });
});

// Admin: update provider durations & status (hours, locked, status, tag)
app.post('/api/admin/provider-config', verifyAdmin, rateLimit('admin'), async (req, res) => {
    try {
        const body = req.body || {};
        let changed = false;

        // If 'providers' object was sent
        if (body.providers && typeof body.providers === 'object') {
            for (const p of PROVIDER_KEYS) {
                const pData = body.providers[p];
                if (!pData || typeof pData !== 'object') continue;
                
                if (pData.duration !== undefined) {
                    const h = parseInt(pData.duration, 10);
                    if (!isNaN(h) && h >= MIN_PROVIDER_HOURS && h <= MAX_PROVIDER_HOURS) {
                        memorySettings.providerDurations[p] = h;
                        memorySettings.providerSettings[p].duration = h;
                        changed = true;
                    }
                }
                if (pData.locked !== undefined) {
                    memorySettings.providerSettings[p].locked = !!pData.locked;
                    changed = true;
                }
                if (pData.status !== undefined) {
                    const st = String(pData.status).toLowerCase().trim();
                    if (['working', 'under_review', 'not_working'].includes(st)) {
                        memorySettings.providerSettings[p].status = st;
                        changed = true;
                    }
                }
                if (pData.tag !== undefined) {
                    memorySettings.providerSettings[p].tag = String(pData.tag).slice(0, 30);
                    changed = true;
                }
            }
        }

        // Direct duration keys fallback (e.g. { linkvertise: 6, lootlabs: 2 })
        for (const p of PROVIDER_KEYS) {
            if (body[p] === undefined) continue;
            const h = parseInt(body[p], 10);
            if (!isNaN(h) && h >= MIN_PROVIDER_HOURS && h <= MAX_PROVIDER_HOURS) {
                memorySettings.providerDurations[p] = h;
                memorySettings.providerSettings[p].duration = h;
                changed = true;
            }
        }

        if (!changed) {
            return res.status(400).json({ success: false, error: 'No valid provider settings provided.' });
        }

        if (rtdb) {
            try {
                await Promise.all([
                    rtdb.ref('settings/providerDurations').set(memorySettings.providerDurations),
                    rtdb.ref('settings/providerSettings').set(memorySettings.providerSettings)
                ]);
            } catch (e) {
                console.warn('Could not persist provider settings to RTDB:', e.message);
            }
        }

        res.json({
            success: true,
            durations: { ...memorySettings.providerDurations },
            providers: memorySettings.providerSettings
        });
    } catch (e) {
        res.status(500).json({ success: false, error: e.message });
    }
});

// Browser GET helper for claim-key
app.get('/api/claim-key', (req, res) => {
    res.json({ 
        success: false, 
        message: "This endpoint requires a POST request with { hash, userId } from the frontend application." 
    });
});

// ============================================================
// LOOTLABS INTEGRATION
// ============================================================

// ============================================================
// LOOTLABS AES-256 URL ENCRYPTOR API TOKEN FLOW (GCash / EasyPaisa Protocol)
// 1. POST /api/create-lootlabs-locker -> Creates IP+Browser bound one-time checkpoint,
//    encrypts return URL via https://creators.lootlabs.gg/api/public/url_encryptor
// 2. POST /api/claim-lootlabs-key -> Verifies Token + BrowserToken + IP Hash + Min Time
//    + Atomic One-Time Burn -> Mints key immediately (no postback polling!)
// ============================================================
const LOOTLABS_BASE_URL = String(process.env.LOOTLABS_BASE_URL || 'https://loot-link.com/s?mYpVOUC0').trim();
const MIN_CHECKPOINT_SECONDS = Math.max(0, Number(process.env.MIN_CHECKPOINT_SECONDS || 25));

function sha256Hex(value) {
    return crypto.createHash('sha256').update(String(value || '')).digest('hex');
}

app.post('/api/create-lootlabs-locker', async (req, res) => {
    if (!LOOTLABS_API_TOKEN) {
        return res.status(503).json({ success: false, error: 'Server misconfigured: LOOTLABS_API_TOKEN missing.' });
    }
    const { userId, browserToken } = req.body || {};
    if (!userId || typeof userId !== 'string' || userId.length > 128) {
        return res.status(400).json({ success: false, error: 'Missing or invalid userId.' });
    }
    const cleanBrowserToken = String(browserToken || '').trim();
    if (cleanBrowserToken && (cleanBrowserToken.length < 16 || cleanBrowserToken.length > 128)) {
        return res.status(400).json({ success: false, error: 'Invalid browser session token.' });
    }

    const token = crypto.randomBytes(24).toString('hex');
    const userIp = getClientIp(req);
    const ipHash = sha256Hex(userIp);
    const userCountry = await getCountry(userIp);
    const now = Date.now();
    const expiresAt = now + (20 * 60 * 1000); // 20-minute checkpoint window

    const checkpoint = {
        token,
        userId,
        browserToken: cleanBrowserToken,
        ipHash,
        ip: userIp,
        country: userCountry,
        createdAt: now,
        expiresAt,
        used: false,
        devBypass: false
    };
    memoryLootlabsPending.set(token, checkpoint);
    if (rtdb) {
        rtdb.ref(`lootlabsPending/${token}`).set(checkpoint).catch(() => {});
    }

    // Safely accept the Key page's real HTTPS (or localhost) return URL so LootLabs ALWAYS returns to the exact Key page!
    function resolveReturnUrl(raw) {
        try {
            const u = new URL(String(raw || '').trim());
            if (u.protocol === 'https:' || (u.protocol === 'http:' && (u.hostname === 'localhost' || u.hostname === '127.0.0.1'))) {
                return `${u.origin}${u.pathname}`;
            }
        } catch (_) {}
        return '';
    }

    const requestedUrl = resolveReturnUrl(req.body && req.body.destinationUrl) || resolveReturnUrl(req.headers.origin ? `${req.headers.origin}/index.html` : '');
    const localReturnUrl = resolveReturnUrl(req.body && req.body.localReturnUrl);

    let targetBase = requestedUrl || `${FRONTEND_BASE_URL}/index.html`;
    const sepBase = targetBase.includes('?') ? '&' : '?';
    let destinationUrl = `${targetBase}${sepBase}lootlabs_token=${token}`;
    if (localReturnUrl && !targetBase.includes('localhost') && !targetBase.includes('127.0.0.1')) {
        destinationUrl += `&local_return=${encodeURIComponent(localReturnUrl)}`;
    }
    // Also append #lootlabs_done so both new AND already-deployed Key pages claim immediately!
    destinationUrl += `#lootlabs_done=${token}`;

    try {
        const encRes = await fetch('https://creators.lootlabs.gg/api/public/url_encryptor', {
            method: 'POST',
            headers: {
                'Authorization': `Bearer ${LOOTLABS_API_TOKEN}`,
                'Content-Type': 'application/json'
            },
            body: JSON.stringify({ destination_url: destinationUrl })
        });

        const encData = await encRes.json().catch(() => null);
        if (!encRes.ok || !encData || typeof encData.message !== 'string' || !encData.message) {
            console.error('[LootLabs Encryptor Error]', encRes.status, encData);
            return res.status(502).json({ success: false, error: 'LootLabs URL encryption failed. Please try again.' });
        }

        const sep = LOOTLABS_BASE_URL.includes('?') ? '&' : '?';
        const finalLootUrl = `${LOOTLABS_BASE_URL}${sep}data=${encData.message}`;

        return res.json({
            success: true,
            lockerUrl: finalLootUrl,
            token,
            postbackValue: token
        });
    } catch (err) {
        console.error('LootLabs encryptor error:', err.message);
        return res.status(500).json({ success: false, error: 'LootLabs API error: ' + err.message });
    }
});

// Helper: issue a fresh LootLabs key for a verified checkpoint
async function issueLootlabsKey(userId, checkpointToken, req, pending = null) {
    const keyString = [1, 2, 3].map(() => crypto.randomBytes(2).toString('hex').toUpperCase()).join('-');
    const now = Date.now();
    const expiresAt = now + getProviderDurationMs('lootlabs');

    const ip = (pending && pending.ip && pending.ip !== 'unknown') ? pending.ip : getClientIp(req);
    const country = (pending && pending.country && pending.country !== 'Unknown') ? pending.country : await getCountry(ip);

    const newKeyDoc = {
        key: keyString,
        userId,
        createdAt: now,
        expiresAt,
        revoked: false,
        provider: 'lootlabs',
        providerUsage: { lootlabs: now },
        ip,
        country,
        maxUsers: 1,
        usedUsers: 1,
        usedBy: [userId],
        note: 'Generated via LootLabs (AES-256 Token)',
        lootlabsPostback: checkpointToken || null
    };
    await saveKeyToStorage(keyString, newKeyDoc);

    const claimDoc = { key: keyString, expiresAt, issuedAt: now };
    if (rtdb) {
        rtdb.ref(`lootlabsClaimed/${userId}`).set(claimDoc).catch(() => {});
    }
    memoryLootlabsPending.set(`__claimed_${userId}`, { key: keyString, expiresAt, time: now });
    bumpDashboardRevision();
    console.log(`[Key Issued] ${keyString} for ${userId} via LootLabs AES-256 Token`);
    return { key: keyString, expiresAt };
}

// Anti-Bypasser Verification (Token + Same Browser + Same IP + Min Human Time + One-Time Burn) -> Mint Key
app.post('/api/claim-lootlabs-key', rateLimit('lootlabsPost'), async (req, res) => {
    const body = req.body || {};
    const userId = String(body.userId || '').trim();
    const checkpointToken = String(body.token || body.postbackValue || '').trim();
    const browserToken = String(body.browserToken || '').trim();

    if (!userId || userId.length > 128 || !/^[a-zA-Z0-9_-]+$/.test(userId)) {
        return res.status(400).json({ success: false, error: 'Invalid userId.' });
    }
    if (!checkpointToken || checkpointToken.length < 24 || checkpointToken.length > 128) {
        return res.status(403).json({
            success: false,
            blocked: true,
            error: "Direct access blocked. Click 'LootLabs' and complete the verification."
        });
    }

    try {
        // Look up checkpoint in RAM or RTDB
        let cp = memoryLootlabsPending.get(checkpointToken);
        if (!cp && rtdb) {
            try {
                const snap = await rtdb.ref(`lootlabsPending/${checkpointToken}`).once('value');
                if (snap.exists()) cp = snap.val();
            } catch (e) {}
        }

        const nowMs = Date.now();
        if (!cp || nowMs > Number(cp.expiresAt || 0)) {
            return res.status(403).json({
                success: false,
                blocked: true,
                error: 'Invalid or expired LootLabs checkpoint. Start a fresh verification.'
            });
        }

        if (cp.userId && cp.userId !== userId) {
            return res.status(403).json({
                success: false,
                blocked: true,
                error: 'Session does not match current user.'
            });
        }

        // If already claimed by this exact user (e.g. page reload/retry), return their issued key cleanly!
        if (cp.used) {
            if (cp.issuedKey && Number(cp.issuedExpiresAt || 0) > nowMs) {
                return res.json({
                    success: true,
                    key: cp.issuedKey,
                    expiresAt: cp.issuedExpiresAt
                });
            }
            return res.status(403).json({
                success: false,
                blocked: true,
                error: 'LootLabs checkpoint already used. Start a fresh verification.'
            });
        }

        const devAllow = String(process.env.DEV_ALLOW_DIRECT || 'false').toLowerCase() === 'true' || cp.devBypass === true;
        if (!devAllow) {
            // Shield 1A: Browser session token must match (when present on both sides)
            if (cp.browserToken && browserToken && cp.browserToken !== browserToken) {
                return res.status(403).json({
                    success: false,
                    blocked: true,
                    error: 'Bypass / session mismatch detected! Complete LootLabs in the exact same browser.'
                });
            }

            // Shield 1B: Same IP hash check
            const currentIpHash = sha256Hex(getClientIp(req));
            if (cp.ipHash && cp.ipHash !== currentIpHash) {
                return res.status(403).json({
                    success: false,
                    blocked: true,
                    error: 'Bypass detected (IP mismatch). Disable VPN/bypasser and complete LootLabs normally.'
                });
            }

            // Shield 1C: Minimum human completion time check
            const elapsedSec = (nowMs - Number(cp.createdAt || 0)) / 1000;
            if (elapsedSec < MIN_CHECKPOINT_SECONDS) {
                return res.status(403).json({
                    success: false,
                    blocked: true,
                    error: `Bypass detected (completed too fast: ${Math.floor(elapsedSec)}s). Complete LootLabs genuinely.`
                });
            }
        }

        // Shield 1D: Atomically burn checkpoint (one-time use) and mint key immediately
        const issued = await issueLootlabsKey(userId, checkpointToken, req, cp);
        cp.used = true;
        cp.usedAt = nowMs;
        cp.issuedKey = issued.key;
        cp.issuedExpiresAt = issued.expiresAt;
        memoryLootlabsPending.set(checkpointToken, cp);
        if (rtdb) {
            rtdb.ref(`lootlabsPending/${checkpointToken}`).update({
                used: true,
                usedAt: nowMs,
                issuedKey: issued.key,
                issuedExpiresAt: issued.expiresAt
            }).catch(() => {});
        }

        return res.json({
            success: true,
            key: issued.key,
            expiresAt: issued.expiresAt
        });
    } catch (err) {
        console.error('LootLabs claim error:', err);
        return res.status(500).json({ success: false, error: 'Server error: ' + err.message });
    }
});

// ============================================================
// WORK.INK INTEGRATION
// ============================================================

// ============================================================
// NMC ADS 3-STEP KEY SYSTEM (Anti-Bypass HMAC + Server Clock)
// ============================================================
function signNmcToken(prefix, parts) {
    const body = [prefix, ...parts.map(v => String(v))].join('.');
    const sig = crypto.createHmac('sha256', NMC_ADS_HMAC_SECRET).update(body).digest('hex').slice(0, 32);
    return `${body}.${sig}`;
}

function verifyNmcToken(token, expectedPrefix, expectedPartsCount) {
    if (!token || typeof token !== 'string' || token.length > 256) return null;
    const chunks = token.split('.');
    if (chunks.length !== expectedPartsCount + 2) return null;
    if (chunks[0] !== expectedPrefix) return null;
    const sig = chunks[chunks.length - 1];
    const body = chunks.slice(0, -1).join('.');
    const expectedSig = crypto.createHmac('sha256', NMC_ADS_HMAC_SECRET).update(body).digest('hex').slice(0, 32);
    if (!safeSecretEqual(sig, expectedSig)) return null;
    return chunks.slice(1, -1);
}

function hashUserAgent(req) {
    return crypto.createHash('sha256').update(String(req.get('User-Agent') || 'unknown')).digest('hex').slice(0, 16);
}

async function loadNmcSession(sessionId) {
    if (!sessionId) return null;
    let pending = memoryWorkinkPending.get(sessionId);
    if (!pending && rtdb) {
        try {
            const snap = await rtdb.ref(`nmcAdsPending/${sessionId}`).once('value');
            if (snap.exists()) {
                pending = snap.val();
                if (pending) memoryWorkinkPending.set(sessionId, pending);
            }
        } catch (e) {}
    }
    return pending || null;
}

function saveNmcSession(sessionId, sessionData) {
    memoryWorkinkPending.set(sessionId, sessionData);
    if (rtdb) {
        rtdb.ref(`nmcAdsPending/${sessionId}`).set(sessionData).catch(() => {});
    }
}

// 1. Start a signed NMC Ads session from Key Gateway
app.post('/api/nmc-ads/start', rateLimit('lootlabsPost'), async (req, res) => {
    const { userId, destinationUrl, localReturnUrl, isLocal } = req.body || {};
    if (!userId || typeof userId !== 'string' || userId.length > 128 || !/^[a-zA-Z0-9_-]+$/.test(userId)) {
        return res.status(400).json({ success: false, error: 'Missing or invalid userId.' });
    }

    const now = Date.now();
    const sessionId = crypto.randomBytes(16).toString('hex');
    const userIp = getClientIp(req);
    const userCountry = await getCountry(userIp);
    const uaHash = hashUserAgent(req);

    const resolveReturnUrl = (candidate) => {
        if (!candidate) return '';
        try {
            const u = new URL(String(candidate).trim());
            if (u.username || u.password) return '';
            const origin = u.origin.toLowerCase();
            if (TRUSTED_STORE_ORIGINS.has(origin) || getDynamicStoreOrigins().has(origin) || isLoopbackOrigin(origin) || isPrivateDevelopmentOrigin(origin)) {
                u.hash = '';
                return u.toString();
            }
        } catch (e) {}
        return '';
    };

    const returnBase = resolveReturnUrl(localReturnUrl) || resolveReturnUrl(destinationUrl) || `${FRONTEND_BASE_URL}/`;
    const callerOrigin = String(req.get('Origin') || '').toLowerCase();
    const useLocalAds = Boolean(isLocal) || isLoopbackOrigin(callerOrigin) || isLoopbackOrigin(returnBase);
    const adsBase = (useLocalAds ? NMC_ADS_LOCAL_URL : NMC_ADS_LIVE_URL).replace(/\/+$/, '');

    const sessionData = {
        sessionId,
        userId,
        startedAt: now,
        step1At: 0,
        step2At: 0,
        finishedAt: 0,
        claimExpiresAt: 0,
        claimCode: '',
        redeemed: false,
        ip: userIp,
        country: userCountry,
        uaHash,
        returnBase
    };
    saveNmcSession(sessionId, sessionData);

    const sessionToken = signNmcToken('nmc1', [sessionId, userId, now, crypto.randomBytes(4).toString('hex')]);
    const taskUrl = `${adsBase}/?session=${encodeURIComponent(sessionToken)}`;

    return res.json({
        success: true,
        sessionId,
        sessionToken,
        step1Seconds: NMC_ADS_STEP1_SECS,
        step2Seconds: NMC_ADS_STEP2_SECS,
        step3Seconds: NMC_ADS_STEP3_SECS,
        taskUrl
    });
});

// 1a. Check if direct visitor already has an active unexpired NMC Ads key + return 10% renew eligibility
app.post('/api/nmc-ads/my-key', rateLimit('lootlabsPost'), async (req, res) => {
    try {
        if (memoryKeys.size === 0) await loadKeysFromStorage();
        const { sessionId, key } = req.body || {};
        const reqIp = normalizeIp(getClientIp(req));
        const cleanSessionId = typeof sessionId === 'string' ? sessionId.trim() : '';
        const cleanHintKey = typeof key === 'string' ? key.trim().toUpperCase() : '';
        const now = Date.now();

        let matchedBySession = null;
        let matchedByIp = null;

        for (const candidate of memoryKeys.values()) {
            if (!candidate || isKeyBlocked(candidate)) continue;
            const exp = Number(candidate.expiresAt || 0);
            if (!exp || exp <= now) continue;
            const isNmc = candidate.provider === 'nmc_ads' || candidate.provider === 'workink';
            if (!isNmc) continue;

            if (cleanSessionId && candidate.workinkPostback && String(candidate.workinkPostback) === cleanSessionId) {
                if (!matchedBySession || exp > Number(matchedBySession.expiresAt || 0)) {
                    matchedBySession = candidate;
                }
            } else if (
                (cleanHintKey && candidate.key === cleanHintKey && reqIp && reqIp !== 'unknown' && normalizeIp(candidate.ip) === reqIp) ||
                (reqIp && reqIp !== 'unknown' && normalizeIp(candidate.ip) === reqIp)
            ) {
                if (!matchedByIp || exp > Number(matchedByIp.expiresAt || 0)) {
                    matchedByIp = candidate;
                }
            }
        }

        const activeKey = matchedBySession || matchedByIp;
        if (!activeKey) {
            return res.json({ success: true, hasActiveKey: false });
        }

        const defaultDurationMs = getProviderDurationMs('workink');
        const createdAt = Number(activeKey.createdAt) || Math.max(0, Number(activeKey.expiresAt) - defaultDurationMs);
        const totalDurationMs = Math.max(60000, Number(activeKey.expiresAt) - createdAt);
        const remainingMs = Math.max(0, Number(activeKey.expiresAt) - now);
        const renewThresholdMs = Math.floor(totalDurationMs * 0.10);
        const canRenew = remainingMs <= renewThresholdMs;
        const renewToken = signNmcToken('rnw', [
            activeKey.key,
            String(activeKey.userId || ''),
            String(activeKey.expiresAt),
            String(totalDurationMs)
        ]);

        return res.json({
            success: true,
            hasActiveKey: true,
            key: activeKey.key,
            createdAt,
            expiresAt: Number(activeKey.expiresAt),
            totalDurationMs,
            remainingMs,
            renewThresholdMs,
            canRenew,
            renewToken,
            serverNow: now
        });
    } catch (err) {
        console.error('[NMC Ads my-key Error]:', err);
        return res.status(500).json({ success: false, error: 'Failed to check active key status.' });
    }
});

// 1aa. Start a secure 3-step renewal session ONLY when remaining key time <= 10%
app.post('/api/nmc-ads/start-renew', rateLimit('lootlabsPost'), async (req, res) => {
    try {
        const { renewToken } = req.body || {};
        const parts = verifyNmcToken(renewToken, 'rnw', 4);
        if (!parts) {
            return res.status(403).json({ success: false, error: 'Invalid or tampered renewal token.' });
        }

        const [keyStr, tokenUserId, expectedExpStr, tokenDurStr] = parts;
        const keyData = memoryKeys.get(keyStr) || await getKeyFromStorage(keyStr);
        const now = Date.now();
        if (!keyData || isKeyBlocked(keyData)) {
            return res.status(404).json({ success: false, error: 'Key not found or blocked.' });
        }
        if (Number(keyData.expiresAt || 0) <= now) {
            return res.status(403).json({ success: false, expired: true, error: 'Key has already expired. Please generate a new key from Key Gateway.' });
        }
        if (String(keyData.expiresAt) !== expectedExpStr) {
            return res.status(403).json({ success: false, error: 'Key was already renewed. Please refresh.' });
        }

        const defaultDurationMs = getProviderDurationMs('workink');
        const createdAt = Number(keyData.createdAt) || Math.max(0, Number(keyData.expiresAt) - defaultDurationMs);
        const totalDurationMs = Math.max(60000, Number(tokenDurStr) || (Number(keyData.expiresAt) - createdAt));
        const remainingMs = Math.max(0, Number(keyData.expiresAt) - now);
        const renewThresholdMs = Math.floor(totalDurationMs * 0.10);

        if (remainingMs > renewThresholdMs + 2000) {
            return res.status(403).json({
                success: false,
                error: 'Renew unlocks only when 10% or less time remains on your key.'
            });
        }

        const sessionId = crypto.randomBytes(16).toString('hex');
        const userId = tokenUserId || keyData.userId || `renew_${keyStr}`;
        const userIp = getClientIp(req);
        const userCountry = await getCountry(userIp);
        const uaHash = hashUserAgent(req);

        const sessionData = {
            sessionId,
            userId,
            startedAt: now,
            step1At: 0,
            step2At: 0,
            finishedAt: 0,
            claimExpiresAt: 0,
            claimCode: '',
            redeemed: false,
            renewKey: keyStr,
            renewExpectedExpiresAt: Number(keyData.expiresAt),
            renewTotalDurationMs: totalDurationMs,
            ip: userIp,
            country: userCountry,
            uaHash,
            returnBase: `${FRONTEND_BASE_URL}/`
        };
        saveNmcSession(sessionId, sessionData);

        const sessionToken = signNmcToken('nmc1', [sessionId, userId, now, crypto.randomBytes(4).toString('hex')]);
        return res.json({
            success: true,
            renewing: true,
            key: keyStr,
            sessionId,
            sessionToken,
            step1Seconds: NMC_ADS_STEP1_SECS,
            step2Seconds: NMC_ADS_STEP2_SECS,
            step3Seconds: NMC_ADS_STEP3_SECS
        });
    } catch (err) {
        console.error('[NMC Ads start-renew Error]:', err);
        return res.status(500).json({ success: false, error: 'Failed to start key renewal session.' });
    }
});

// 1b. Refresh / auto-renew an expired or server-restarted unredeemed session on F5 reload
app.post('/api/nmc-ads/refresh', rateLimit('lootlabsPost'), async (req, res) => {
    const { sessionToken, isLocal } = req.body || {};
    const parts = verifyNmcToken(sessionToken, 'nmc1', 4);
    if (!parts) {
        return res.status(403).json({ success: false, error: 'Invalid session token. Please restart from Key Gateway.' });
    }
    const [oldSessionId, tokenUserId] = parts;
    const existing = await loadNmcSession(oldSessionId);
    const now = Date.now();

    if (existing && existing.redeemed) {
        return res.status(403).json({ success: false, redeemed: true, error: 'This verification session has already been claimed.' });
    }
    if (existing && existing.uaHash && existing.uaHash !== hashUserAgent(req)) {
        return res.status(403).json({ success: false, error: 'Browser mismatch detected.' });
    }

    // If session is still alive & unredeemed, keep it; otherwise mint a fresh timed session for the verified UID
    if (existing && existing.userId === tokenUserId && (now - Number(existing.startedAt)) <= NMC_ADS_SESSION_TTL_MS) {
        return res.json({
            success: true,
            renewed: false,
            sessionId: oldSessionId,
            sessionToken,
            step1Seconds: NMC_ADS_STEP1_SECS,
            step2Seconds: NMC_ADS_STEP2_SECS,
            step3Seconds: NMC_ADS_STEP3_SECS
        });
    }

    const newSessionId = crypto.randomBytes(16).toString('hex');
    const userIp = getClientIp(req);
    const userCountry = (existing && existing.country) || await getCountry(userIp);
    const callerOrigin = String(req.get('Origin') || '').toLowerCase();
    const fallbackReturn = (isLocal || isLoopbackOrigin(callerOrigin))
        ? 'http://localhost:5000/'
        : `${FRONTEND_BASE_URL}/`;
    const returnBase = (existing && existing.returnBase) || fallbackReturn;

    const sessionData = {
        sessionId: newSessionId,
        userId: tokenUserId,
        startedAt: now,
        step1At: 0,
        step2At: 0,
        finishedAt: 0,
        claimExpiresAt: 0,
        claimCode: '',
        redeemed: false,
        renewKey: (existing && existing.renewKey) || '',
        renewExpectedExpiresAt: Number((existing && existing.renewExpectedExpiresAt) || 0),
        renewTotalDurationMs: Number((existing && existing.renewTotalDurationMs) || 0),
        ip: userIp,
        country: userCountry,
        uaHash: hashUserAgent(req),
        returnBase
    };
    saveNmcSession(newSessionId, sessionData);

    const newSessionToken = signNmcToken('nmc1', [newSessionId, tokenUserId, now, crypto.randomBytes(4).toString('hex')]);
    return res.json({
        success: true,
        renewed: true,
        sessionId: newSessionId,
        sessionToken: newSessionToken,
        step1Seconds: NMC_ADS_STEP1_SECS,
        step2Seconds: NMC_ADS_STEP2_SECS,
        step3Seconds: NMC_ADS_STEP3_SECS
    });
});

// 2. Verify Step 1 elapsed time (>= 15s server time)
app.post('/api/nmc-ads/step1', rateLimit('lootlabsPost'), async (req, res) => {
    const { sessionToken } = req.body || {};
    const parts = verifyNmcToken(sessionToken, 'nmc1', 4);
    if (!parts) {
        return res.status(403).json({ success: false, error: 'Invalid or tampered session token.' });
    }
    const [sessionId, tokenUserId] = parts;
    const session = await loadNmcSession(sessionId);
    const now = Date.now();

    if (!session || session.userId !== tokenUserId) {
        return res.status(404).json({ success: false, expired: true, error: 'Verification session not found or expired.' });
    }
    if (session.redeemed || now - Number(session.startedAt) > NMC_ADS_SESSION_TTL_MS) {
        return res.status(403).json({ success: false, expired: !session.redeemed, redeemed: Boolean(session.redeemed), error: 'Session expired. Please restart from Key Gateway.' });
    }
    if (session.uaHash && session.uaHash !== hashUserAgent(req)) {
        return res.status(403).json({ success: false, error: 'Browser mismatch detected.' });
    }

    const requiredMs = NMC_ADS_STEP1_SECS * 1000;
    const elapsedMs = now - Number(session.startedAt);
    if (elapsedMs < requiredMs - 500) {
        const waitSeconds = Math.max(1, Math.ceil((requiredMs - elapsedMs) / 1000));
        return res.status(403).json({
            success: false,
            waitSeconds,
            error: `Timer bypass blocked. Please wait ${waitSeconds}s before Step 2.`
        });
    }

    if (!session.step1At) {
        session.step1At = now;
        saveNmcSession(sessionId, session);
    }
    const step1Token = signNmcToken('s1', [sessionId, session.userId, session.step1At]);
    return res.json({ success: true, step1Token, step2Seconds: NMC_ADS_STEP2_SECS });
});

// 3. Verify Step 2 elapsed time (>= 15s after Step 1)
app.post('/api/nmc-ads/step2', rateLimit('lootlabsPost'), async (req, res) => {
    const { sessionToken, step1Token } = req.body || {};
    const sParts = verifyNmcToken(sessionToken, 'nmc1', 4);
    const st1Parts = verifyNmcToken(step1Token, 's1', 3);
    if (!sParts || !st1Parts || sParts[0] !== st1Parts[0] || sParts[1] !== st1Parts[1]) {
        return res.status(403).json({ success: false, error: 'Invalid Step 1 verification token.' });
    }

    const sessionId = sParts[0];
    const session = await loadNmcSession(sessionId);
    const now = Date.now();

    if (!session || session.userId !== sParts[1] || !session.step1At) {
        return res.status(404).json({ success: false, expired: true, error: 'Step 1 not completed on server.' });
    }
    if (session.redeemed || now - Number(session.startedAt) > NMC_ADS_SESSION_TTL_MS) {
        return res.status(403).json({ success: false, expired: !session.redeemed, redeemed: Boolean(session.redeemed), error: 'Session expired. Please restart from Key Gateway.' });
    }
    if (session.uaHash && session.uaHash !== hashUserAgent(req)) {
        return res.status(403).json({ success: false, error: 'Browser mismatch detected.' });
    }

    const requiredMs = NMC_ADS_STEP2_SECS * 1000;
    const elapsedMs = now - Number(session.step1At);
    if (elapsedMs < requiredMs - 500) {
        const waitSeconds = Math.max(1, Math.ceil((requiredMs - elapsedMs) / 1000));
        return res.status(403).json({
            success: false,
            waitSeconds,
            error: `Timer bypass blocked. Please wait ${waitSeconds}s before Step 3.`
        });
    }

    if (!session.step2At) {
        session.step2At = now;
        saveNmcSession(sessionId, session);
    }
    const step2Token = signNmcToken('s2', [sessionId, session.userId, session.step2At]);
    return res.json({ success: true, step2Token, step3Seconds: NMC_ADS_STEP3_SECS });
});

// 4. Step 3 Get Key (enforces 15s wait after Step 2) -> issue single-use signed claimCode
app.post('/api/nmc-ads/finish', rateLimit('lootlabsPost'), async (req, res) => {
    const { sessionToken, step1Token, step2Token } = req.body || {};
    const sParts = verifyNmcToken(sessionToken, 'nmc1', 4);
    const st1Parts = verifyNmcToken(step1Token, 's1', 3);
    const st2Parts = verifyNmcToken(step2Token, 's2', 3);
    if (!sParts || !st1Parts || !st2Parts || sParts[0] !== st1Parts[0] || sParts[0] !== st2Parts[0]) {
        return res.status(403).json({ success: false, error: 'Invalid verification chain.' });
    }

    const sessionId = sParts[0];
    const session = await loadNmcSession(sessionId);
    const now = Date.now();

    if (!session || session.userId !== sParts[1] || !session.step1At || !session.step2At) {
        return res.status(403).json({ success: false, expired: !session, error: 'Verification steps incomplete.' });
    }
    if (session.redeemed || now - Number(session.startedAt) > NMC_ADS_SESSION_TTL_MS) {
        return res.status(403).json({ success: false, expired: !session.redeemed, redeemed: Boolean(session.redeemed), error: 'Session already used or expired.' });
    }
    if (session.uaHash && session.uaHash !== hashUserAgent(req)) {
        return res.status(403).json({ success: false, error: 'Browser mismatch detected.' });
    }

    const requiredStep3Ms = NMC_ADS_STEP3_SECS * 1000;
    const elapsedStep3Ms = now - Number(session.step2At);
    if (elapsedStep3Ms < requiredStep3Ms - 500) {
        const waitSeconds = Math.max(1, Math.ceil((requiredStep3Ms - elapsedStep3Ms) / 1000));
        return res.status(403).json({
            success: false,
            waitSeconds,
            error: `Timer bypass blocked. Please wait ${waitSeconds}s to unlock Get Key.`
        });
    }

    if (session.renewKey) {
        const keyData = memoryKeys.get(session.renewKey) || await getKeyFromStorage(session.renewKey);
        if (!keyData || isKeyBlocked(keyData)) {
            return res.status(404).json({ success: false, error: 'Key not found or blocked.' });
        }
        if (Number(keyData.expiresAt) !== Number(session.renewExpectedExpiresAt)) {
            return res.status(403).json({ success: false, error: 'Key has already been renewed.' });
        }
        const totalDur = Number(session.renewTotalDurationMs) || getProviderDurationMs('workink');
        const remainingAtStart = Number(session.renewExpectedExpiresAt) - Number(session.startedAt);
        if (remainingAtStart > Math.floor(totalDur * 0.10) + 5000) {
            return res.status(403).json({ success: false, error: 'Renew threshold (<= 10%) was not met.' });
        }

        session.finishedAt = now;
        session.redeemed = true;
        session.redeemedAt = now;
        saveNmcSession(sessionId, session);

        const addedDurationMs = getProviderDurationMs('workink');
        keyData.createdAt = now;
        keyData.expiresAt = now + addedDurationMs;
        keyData.provider = 'nmc_ads';
        keyData.workinkPostback = sessionId;
        keyData.note = keyData.note || 'Renewed via NMC Ads';
        await saveKeyToStorage(keyData.key, keyData);
        bumpDashboardRevision();

        console.log(`[Key Renewed] ${keyData.key} extended by NMC Ads until ${new Date(keyData.expiresAt).toISOString()}`);
        return res.json({
            success: true,
            renewed: true,
            key: keyData.key,
            createdAt: keyData.createdAt,
            expiresAt: keyData.expiresAt,
            totalDurationMs: addedDurationMs,
            remainingMs: addedDurationMs,
            sessionId,
            serverNow: now
        });
    }

    const claimCode = session.claimCode && now <= Number(session.claimExpiresAt)
        ? session.claimCode
        : signNmcToken('clm', [sessionId, session.userId, now, crypto.randomBytes(6).toString('hex')]);

    session.finishedAt = session.finishedAt || now;
    session.claimCode = claimCode;
    session.claimExpiresAt = now + NMC_ADS_CLAIM_TTL_MS;
    saveNmcSession(sessionId, session);

    const sepBase = session.returnBase || `${FRONTEND_BASE_URL}/`;
    const redirectUrl = `${sepBase}#nmc_done=${encodeURIComponent(claimCode)}`;
    return res.json({ success: true, claimCode, redirectUrl, sessionId });
});

// Helper: issue a fresh NMC Ads key for a user
async function issueWorkinkKey(userId, postbackValue, req, pending = null) {
    const keyString = [1, 2, 3].map(() => crypto.randomBytes(2).toString('hex').toUpperCase()).join('-');
    const now = Date.now();
    const expiresAt = now + getProviderDurationMs('workink');

    let ip = (pending && pending.ip && pending.ip !== 'unknown') ? pending.ip : getClientIp(req);
    let country = (pending && pending.country && pending.country !== 'Unknown') ? pending.country : await getCountry(ip);

    const newKeyDoc = {
        key: keyString,
        userId: userId,
        createdAt: now,
        expiresAt: expiresAt,
        revoked: false,
        provider: 'nmc_ads',
        providerUsage: { workink: now, nmc_ads: now },
        ip: ip,
        country: country,
        maxUsers: 1,
        usedUsers: 1,
        usedBy: [userId],
        note: 'Generated via NMC Ads',
        workinkPostback: postbackValue || null
    };
    await saveKeyToStorage(keyString, newKeyDoc);

    const claimDoc = {
        key: keyString,
        expiresAt: expiresAt,
        issuedAt: now
    };
    if (rtdb) {
        rtdb.ref(`workinkClaimed/${userId}`).set(claimDoc).catch(() => {});
    }
    memoryWorkinkPending.set(`__claimed_${userId}`, { key: keyString, expiresAt, time: now });
    console.log(`[Key Issued] ${keyString} for ${userId} via NMC Ads`);
    return { key: keyString, expiresAt };
}

// 5. Key Gateway claims key using one-time claimCode from Step 3
async function handleClaimNmcKey(req, res) {
    const { userId, claimCode, postbackValue } = req.body || {};
    const code = claimCode || postbackValue;
    if (!userId || typeof userId !== 'string' || userId.length > 128 || !/^[a-zA-Z0-9_-]+$/.test(userId)) {
        return res.status(400).json({ success: false, error: 'Missing or invalid userId.' });
    }
    const parts = verifyNmcToken(code, 'clm', 4);
    if (!parts) {
        return res.status(403).json({ success: false, error: 'Invalid or tampered NMC Ads claim code.' });
    }
    const [sessionId, claimUserId] = parts;
    if (claimUserId !== userId) {
        return res.status(403).json({ success: false, error: 'Claim code belongs to another user session.' });
    }

    try {
        const session = await loadNmcSession(sessionId);
        const now = Date.now();
        if (!session || session.userId !== userId || !session.step1At || !session.step2At) {
            return res.status(403).json({ success: false, error: 'Verification steps not completed on server.' });
        }
        if (session.redeemed) {
            return res.status(403).json({ success: false, error: 'This NMC Ads claim code has already been redeemed.' });
        }
        if (!session.claimCode || !safeSecretEqual(session.claimCode, code) || now > Number(session.claimExpiresAt)) {
            return res.status(403).json({ success: false, error: 'Claim code expired. Please verify again.' });
        }

        session.redeemed = true;
        session.redeemedAt = now;
        saveNmcSession(sessionId, session);

        const issued = await issueWorkinkKey(userId, sessionId, req, session);
        return res.json({ success: true, key: issued.key, expiresAt: issued.expiresAt });
    } catch (err) {
        console.error('[NMC Ads Claim Error]:', err);
        return res.status(500).json({ success: false, error: 'Internal server error while issuing key.' });
    }
}

app.post('/api/claim-nmc-key', rateLimit('lootlabsPost'), handleClaimNmcKey);
app.post('/api/claim-workink-key', rateLimit('lootlabsPost'), handleClaimNmcKey);

// Browser GET helper for verify-key
app.get('/api/verify-key', (req, res) => {
    res.json({ 
        valid: false, 
        message: "This endpoint requires a POST request with { key, userId } from the frontend application." 
    });
});

// Endpoint to verify Linkvertise hash and generate 12-hour key
app.post('/api/claim-key', rateLimit('claim'), async (req, res) => {
    if (!LINKVERTISE_TOKEN) {
        return res.status(503).json({ success: false, error: 'Linkvertise integration is not configured.' });
    }
    const { hash, userId } = req.body;

    if (!hash || !userId) {
        return res.status(400).json({ success: false, error: "Missing completion hash or userId." });
    }

    // 🔒 Input validation
    if (typeof hash !== 'string' || hash.length > 256) {
        return res.status(400).json({ success: false, error: "Invalid hash format." });
    }
    if (typeof userId !== 'string' || userId.length > 128 || !/^[a-zA-Z0-9_-]+$/.test(userId)) {
        return res.status(400).json({ success: false, error: "Invalid userId format." });
    }

    try {
        console.log(`[Claim Key] Processing hash: ${hash} for user: ${userId}`);

        // 1. Check if hash was already used (Memory & RTDB)
        if (memoryUsedHashes.has(hash)) {
            return res.status(403).json({ success: false, error: "This completion hash has already been used. Please get a new key." });
        }

        if (rtdb) {
            try {
                const snap = await rtdb.ref(`usedHashes/${hash}`).once('value');
                if (snap.exists()) {
                    memoryUsedHashes.set(hash, snap.val() || { time: Date.now() });
                    return res.status(403).json({ success: false, error: "This completion hash has already been used. Please get a new key." });
                }
            } catch (rtdbErr) {}
        }

        // 2. Verify hash with Linkvertise Anti-Bypassing API
        let isValidHash = false;
        let lvErrorMsg = "Invalid Linkvertise verification hash.";
        
        try {
            const lvResponse = await fetch('https://publisher.linkvertise.com/api/v1/anti_bypassing', {
                method: 'POST',
                headers: { 
                    'Content-Type': 'application/json',
                    'Accept': 'application/json',
                    'User-Agent': 'BuyRoblox-KeySystem/1.0'
                },
                body: JSON.stringify({ token: LINKVERTISE_TOKEN, hash: hash })
            });

            const lvData = await lvResponse.json().catch(() => ({}));
            console.log("[Linkvertise Response]", lvResponse.status, lvData);

            if (lvResponse.ok && (lvData.success === true || lvData.status === true || lvData.status === 200 || lvData.status === 'SUCCESS' || lvData.valid === true || lvData.user_id)) {
                isValidHash = true;
            } else if (lvData.success === false && (lvResponse.status === 401 || lvResponse.status === 403)) {
                return res.status(403).json({ 
                    success: false, 
                    error: lvData.message || lvData.error || "Invalid or expired Linkvertise completion hash." 
                });
            } else {
                isValidHash = false;
                lvErrorMsg = "Verification failed. Hash is not recognized by Linkvertise.";
            }
        } catch (lvErr) {
            console.warn("Linkvertise verification network error:", lvErr.message);
            isValidHash = false;
            lvErrorMsg = "Verification Server is busy. Please try clicking Confirm again in 5 seconds.";
        }

        if (!isValidHash) {
            return res.status(403).json({ success: false, error: lvErrorMsg });
        }

        // 3. Mark hash as used
        const usedEntry = { userId, time: Date.now() };
        memoryUsedHashes.set(hash, usedEntry);
        if (rtdb) {
            rtdb.ref(`usedHashes/${hash}`).set(usedEntry).catch(() => {});
        }

        // 4. Generate unique 12-hour key (e.g. 8A3F-D1E2-99C4)
        const keyString = [1,2,3].map(() => crypto.randomBytes(2).toString('hex').toUpperCase()).join('-'); 
        
        const now = Date.now();
        const expiresAt = now + getProviderDurationMs('linkvertise'); // provider-configurable
        const ip = getClientIp(req);
        const country = await getCountry(ip);

        const newKeyDoc = {
            key: keyString,
            userId: userId,
            createdAt: now,
            expiresAt: expiresAt,
            revoked: false,
            provider: 'linkvertise',
            providerUsage: { linkvertise: now },
            ip: ip,
            country: country,
            maxUsers: 1,
            usedUsers: 1,
            usedBy: [userId],
            note: 'Generated via Linkvertise',
            linkvertiseHash: hash
        };

        // Save to RAM + RTDB + Firestore
        await saveKeyToStorage(keyString, newKeyDoc);

        console.log(`✅ [Key Created] Successfully issued key ${keyString} for user ${userId}`);

        return res.json({ success: true, key: keyString, expiresAt });

    } catch (error) {
        console.error("Claim key error:", error);
        return res.status(500).json({ success: false, error: "Server processing error: " + error.message });
    }
});

// Endpoint to verify user key
app.post('/api/verify-key', rateLimit('verify'), async (req, res) => {
    const { key, userId } = req.body;
    const sessionId = req.body && req.body.sessionId ? String(req.body.sessionId).trim() : null;

    if (!key || !userId) {
        return res.status(400).json({ valid: false, error: "Missing key or userId." });
    }

    // 🔒 Input validation
    if (typeof key !== 'string' || key.length > 64 || !/^[A-Z0-9-]+$/i.test(key)) {
        return res.status(400).json({ valid: false, error: "Invalid key format." });
    }
    if (typeof userId !== 'string' || userId.length > 128 || !/^[a-zA-Z0-9_-]+$/.test(userId)) {
        return res.status(400).json({ valid: false, error: "Invalid userId format." });
    }

    try {
        const cleanKey = key.trim().toUpperCase();
        const verifiedUser = await verifyUserToken(req, false);
        if ((req.body.authProvider === 'google' || req.body.googleEmail || req.body.googleUid) && !verifiedUser) {
            return res.status(401).json({ valid: false, error: 'Google session could not be verified.' });
        }

        // 1. Negative cache: if known invalid, reject immediately (0 Firestore reads)
        const invalidSince = memoryInvalidKeys.get(cleanKey);
        if (invalidSince && (Date.now() - invalidSince) < NEGATIVE_CACHE_TTL_MS) {
            return res.status(404).json({ valid: false, error: "Key not found. Please verify you entered it correctly." });
        }

        let keyData = memoryKeys.get(cleanKey);

        // If not in memory, check RTDB
        if (!keyData) {
            keyData = await getKeyFromStorage(cleanKey);
            if (!keyData) {
                memoryInvalidKeys.set(cleanKey, Date.now()); // Cache negative result for 30s only
            }
        }

        if (!keyData) {
            return res.status(404).json({ valid: false, error: "Key not found. Please verify you entered it correctly." });
        }

        if (keyData.revoked && Number(keyData.banUntil || 0) > 0 && Number(keyData.banUntil) <= Date.now()) {
            await restoreKey(cleanKey);
            keyData = memoryKeys.get(cleanKey) || keyData;
        }

        // Check if revoked
        if (isKeyBlocked(keyData)) {
            const described = describeKeyBan(keyData);
            return res.status(403).json({
                valid: false,
                banned: true,
                reason: described.reason || keyData.banReason || 'Key banned by admin',
                banUntil: Number(keyData.banUntil || 0),
                error: 'This key has been banned.'
            });
        }
        if (verifiedUser?.email && (keyData.excludedEmails || []).some(value => String(value).toLowerCase() === String(verifiedUser.email).toLowerCase())) {
            return res.status(403).json({ valid: false, error: 'This account has been moved to a different key.' });
        }
        if (keyData.boundEmail && !keyData.emailOptional && (!verifiedUser?.email_verified || String(verifiedUser.email || '').toLowerCase() !== keyData.boundEmail)) {
            return res.status(403).json({ valid: false, error: 'Sign in with the email assigned to this key.' });
        }

        // Provider-generated keys are always timed. Missing/malformed provider
        // expiry must never be interpreted as lifetime access.
        const effectiveExpiry = effectiveAccessExpiry(keyData);
        if (Number.isNaN(effectiveExpiry)) {
            return res.status(403).json({ valid: false, error: "Key has invalid expiration data. Please generate a fresh key." });
        }
        if (effectiveExpiry !== Infinity && Date.now() >= effectiveExpiry) {
            return res.status(403).json({ valid: false, error: "Key is expired. Please get a new 12-hour key." });
        }

        // Account keys follow the verified Google account on any device. Guest
        // keys remain locked to the anonymous Firebase/device UID that created it.
        const keyMaxUsers = Math.max(1, parseInt(keyData.maxUsers, 10) || 1);
        const isMultiUserKey = keyMaxUsers > 1;
        if (keyData.googleUid && !isMultiUserKey) {
            if (!verifiedUser || verifiedUser.uid !== keyData.googleUid) {
                return res.status(403).json({ valid: false, error: 'Sign in with the Google account linked to this key.' });
            }
        } else if (!isMultiUserKey && !keyData.adminCreated && keyData.userId && keyData.userId !== 'anonymous') {
            const matchesUid = (verifiedUser && verifiedUser.uid === keyData.userId) || (userId && userId === keyData.userId);
            const isGoogleAccount = !!verifiedUser && verifiedUser.firebase?.sign_in_provider !== 'anonymous';
            const reqIpNorm = normalizeIp(getClientIp(req));
            const keyIpNorm = normalizeIp(keyData.ip || '');
            const isSameCreatorIp = !!(reqIpNorm && keyIpNorm && reqIpNorm === keyIpNorm);
            if (!matchesUid) {
                if (isGoogleAccount && !isSameCreatorIp) {
                    return res.status(403).json({ valid: false, error: 'This guest key is locked to the device that created it.' });
                }
                if (!keyData.activeSessionId || isSameCreatorIp) {
                    // Same browser/network transferring from Key Gateway origin -> Store Frontend origin:
                    // smoothly re-bind to the Store's session/UID on 1st visit (no false block.html!).
                    await updateKeyInStorage(cleanKey, {
                        userId,
                        ...(sessionId ? { activeSessionId: sessionId } : {})
                    });
                } else if (sessionId && keyData.activeSessionId && sessionId !== keyData.activeSessionId) {
                    return res.status(403).json({ valid: false, error: 'This guest key is locked to the device that created it.' });
                }
            }
        }

        // Multi-user / Share Limits Check (for Admin generated keys or shared keys)
        if (keyData.adminCreated) {
            let usedBy = Array.isArray(keyData.usedBy) ? [...keyData.usedBy] : [];
            const maxUsers = parseInt(keyData.maxUsers, 10) || 1;
            const reqIp = normalizeIp(getClientIp(req));
            const reservedEmail = verifiedUser?.email_verified && verifiedUser.email ? `email:${String(verifiedUser.email).trim().toLowerCase()}` : '';

            if (keyData.ipCheck) {
                // Sharing counted per unique IP -> people on the same home/wifi can share freely.
                let usedIps = Array.isArray(keyData.usedIps) ? [...keyData.usedIps] : [];
                if (reservedEmail && usedIps.includes(reservedEmail)) {
                    usedIps = [...new Set(usedIps.map(value => value === reservedEmail ? reqIp : value))];
                    if (!usedBy.includes(userId)) usedBy.push(userId);
                    await updateKeyInStorage(cleanKey, { usedIps, usedBy, usedUsers: usedBy.length });
                } else if (usedIps.includes(reqIp)) {
                    // same network -> allowed; ensure current userId is tracked in usedBy so membership role resolves after re-login
                    if (userId && !usedBy.includes(userId)) {
                        usedBy.push(userId);
                        await updateKeyInStorage(cleanKey, { usedBy, usedUsers: usedBy.length });
                    }
                } else if (usedIps.length >= maxUsers) {
                    return res.status(403).json({ valid: false, error: `This key has reached its sharing limit (Max ${maxUsers} networks).` });
                } else {
                    usedIps.push(reqIp);
                    if (!usedBy.includes(userId)) usedBy.push(userId);
                    await updateKeyInStorage(cleanKey, { usedIps, usedBy, usedUsers: usedBy.length });
                }
            } else if (reservedEmail && usedBy.includes(reservedEmail)) {
                usedBy = [...new Set(usedBy.map(value => value === reservedEmail ? userId : value))];
                await updateKeyInStorage(cleanKey, { usedBy, usedUsers: usedBy.length });
            } else if (usedBy.includes(userId)) {
                // User already recognized
            } else {
                if (usedBy.length >= maxUsers) {
                    if (!keyData.activeSessionId && maxUsers === 1) {
                        usedBy = [userId];
                        await updateKeyInStorage(cleanKey, { usedBy, usedUsers: 1 });
                    } else {
                        return res.status(403).json({ valid: false, error: `This key has reached its sharing limit (Max ${maxUsers} users).` });
                    }
                } else {
                    // Register user
                    usedBy.push(userId);
                    await updateKeyInStorage(cleanKey, { usedBy, usedUsers: usedBy.length });
                }
            }
        } else {
            // Normal gateway key: bind or allow valid holder
            if (userId && (!keyData.userId || keyData.userId === 'anonymous')) {
                await updateKeyInStorage(cleanKey, { userId });
            }
        }

        // Session & Concurrency Tracking (Single active device / session per key)
        // Bandwidth guard: only write when something actually changed — RTDB
        // listeners re-download the whole key document on every write below it.
        const updates = {};
        if (!keyData.lastSeen || Date.now() - Number(keyData.lastSeen) > 10 * 60 * 1000) {
            updates.lastSeen = Date.now();
        }
        if (sessionId && sessionId !== keyData.activeSessionId) {
            updates.activeSessionId = sessionId;
        }
        if (verifiedUser && verifiedUser.email) {
            if (isMultiUserKey) {
                const members = getKeyAccountUsers(keyData);
                if (!hasAccountMember(keyData, verifiedUser.uid, verifiedUser.email)) {
                    members.push({ uid: verifiedUser.uid, email: String(verifiedUser.email).toLowerCase(), displayName: verifiedUser.name || '', linkedAt: Date.now() });
                }
                updates.accountUsers = members;
                updates.authProvider = members.length ? 'google' : (keyData.authProvider || 'anonymous');
            } else {
                if (verifiedUser.email && !keyData.googleEmail) updates.googleEmail = String(verifiedUser.email).trim().toLowerCase();
                if (verifiedUser.name && !keyData.displayName) updates.displayName = String(verifiedUser.name).trim();
                if (!keyData.googleUid || keyData.googleUid === 'anonymous') updates.googleUid = verifiedUser.uid;
                updates.userId = verifiedUser.uid;
                updates.authProvider = 'google';
            }
        }

        if (Object.keys(updates).length) {
            await updateKeyInStorage(cleanKey, updates);
        }

        const providerUsage = keyData.providerUsage || (keyData.provider ? { [keyData.provider]: keyData.createdAt || Date.now() } : {});

        return res.json({ 
            valid: true, 
            expiresAt: keyData.expiresAt || 0,
            maxUsers: keyMaxUsers,
            tier: keyData.tier || 'basic',
            provider: keyData.provider || null,
            providerUsage,
            activeSessionId: sessionId || keyData.activeSessionId || null
        });

    } catch (error) {
        console.error("Verify key error:", error);
        return res.status(500).json({ valid: false, error: "Server verify error: " + error.message });
    }
});

// A read-only fallback for clients that cannot subscribe to their RTDB logout
// marker (for example when browser RTDB rules reject the listener).
app.get('/api/auth/logout-state', rateLimit('logoutState'), async (req, res) => {
    try {
        const verifiedUser = await verifyUserToken(req, true);
        if (!rtdb) return res.status(503).json({ success: false, error: 'Account logout sync is unavailable.' });
        const snap = await rtdb.ref(`users/${verifiedUser.uid}/logoutAt`).once('value');
        return res.json({ success: true, logoutAt: Number(snap.val() || 0) });
    } catch (e) {
        const authError = /Firebase sign-in|valid Firebase sign-in/.test(e.message || '');
        return res.status(authError ? 401 : 503).json({ success: false, error: e.message });
    }
});

// Endpoint to logout / disconnect an active key session. The Firebase ID token
// identifies an account. A guest Store with no Firebase login can disconnect
// only its own unbound key, proved by the exact opaque session id.
app.post('/api/logout-key', async (req, res) => {
    try {
        const { key, sessionId } = req.body || {};
        const verifiedUser = await verifyUserToken(req, false);
        const isAccount = !!verifiedUser && verifiedUser.firebase?.sign_in_provider !== 'anonymous';
        if (isAccount && !rtdb) {
            return res.status(503).json({ success: false, error: 'Account logout could not be synced. Please try again.' });
        }
        const logoutAt = Date.now();
        let cleanKey = '';
        let keyData = null;
        if (key) {
            cleanKey = String(key).trim().toUpperCase();
            keyData = memoryKeys.get(cleanKey);
            if (!keyData) keyData = await getKeyFromStorage(cleanKey);
        }
        const mayDisconnect = mayDisconnectKeySession(keyData, verifiedUser) ||
            (!isAccount && mayDisconnectGuestSession(keyData, sessionId));
        if (!isAccount && !mayDisconnect) {
            return res.status(401).json({ success: false, error: 'A valid account or matching guest session is required to log out.' });
        }
        if (isAccount) {
            // Persist the signal before claiming success. This invalidates the
            // account on Key, Store and block.html without relying on same-origin
            // localStorage or an untrusted client-supplied uid.
            await rtdb.ref(`users/${verifiedUser.uid}`).update({ logoutAt, activeKey: null });
        }
        if (mayDisconnect) {
            const logoutPatch = { activeSessionId: null, lastLoggedOut: logoutAt };
            const logoutUid = String(req.body?.userId || verifiedUser?.uid || '').trim();
            if (!isAccount && logoutUid && Array.isArray(keyData?.usedBy) && keyData.usedBy.includes(logoutUid)) {
                const nextUsedBy = keyData.usedBy.filter(id => id !== logoutUid);
                logoutPatch.usedBy = nextUsedBy;
                logoutPatch.usedUsers = nextUsedBy.length;
            }
            await updateKeyInStorage(cleanKey, logoutPatch);
        }
        return res.json({ success: true, logoutAt });
    } catch (e) {
        const authError = /Firebase sign-in|valid Firebase sign-in/.test(e.message || '');
        return res.status(authError ? 401 : 503).json({ success: false, error: e.message });
    }
});

// Store fetched Roblox player username & displayName on the active key (no avatar/profile URL, no admin domain exposed)
app.post('/api/key-player-profile', rateLimit('verify'), async (req, res) => {
    try {
        const { key, username, displayName } = req.body || {};
        if (!key || typeof key !== 'string' || key.length > 64 || !/^[A-Z0-9-]+$/i.test(key.trim())) {
            return res.status(400).json({ success: false, error: 'Invalid key.' });
        }
        const cleanKey = key.trim().toUpperCase();
        const cleanUsername = String(username || '').trim().replace(/[^\w.-]/g, '').slice(0, 32);
        const cleanDisplayName = String(displayName || cleanUsername || '').trim().replace(/[<>"'`&\x00-\x1F\x7F]/g, '').slice(0, 50);
        if (!cleanUsername && !cleanDisplayName) {
            return res.status(400).json({ success: false, error: 'Missing player name.' });
        }
        let keyData = memoryKeys.get(cleanKey);
        if (!keyData) keyData = await getKeyFromStorage(cleanKey);
        if (!keyData || isKeyBlocked(keyData)) {
            return res.status(404).json({ success: false, error: 'Key not found or inactive.' });
        }
        const effectiveExpiry = effectiveAccessExpiry(keyData);
        if (Number.isNaN(effectiveExpiry) || (effectiveExpiry !== Infinity && Date.now() >= effectiveExpiry)) {
            return res.status(403).json({ success: false, error: 'Key expired.' });
        }
        if (keyData.robloxUsername !== cleanUsername || keyData.robloxDisplayName !== cleanDisplayName) {
            await updateKeyInStorage(cleanKey, {
                robloxUsername: cleanUsername,
                robloxDisplayName: cleanDisplayName || cleanUsername,
                robloxUpdatedAt: Date.now()
            });
        }
        return res.json({ success: true, robloxUsername: cleanUsername, robloxDisplayName: cleanDisplayName || cleanUsername });
    } catch (e) {
        return res.status(500).json({ success: false, error: 'Failed to update player profile.' });
    }
});

// Endpoint to fetch key cooldowns and remaining time for frontend UI
app.get('/api/key-cooldowns', async (req, res) => {
    try {
        const key = req.query.key;
        if (!key) return res.status(400).json({ success: false, error: "Missing key parameter." });
        const cleanKey = String(key).trim().toUpperCase();

        let keyData = memoryKeys.get(cleanKey);
        if (!keyData) keyData = await getKeyFromStorage(cleanKey);
        if (!keyData) return res.status(404).json({ success: false, error: "Key not found." });

        const providerUsage = keyData.providerUsage || (keyData.provider ? { [keyData.provider]: keyData.createdAt || Date.now() } : {});

        // Calculate daily extension limits (max 3 per 24 hours)
        const ONE_DAY_MS = 24 * 60 * 60 * 1000;
        const now = Date.now();
        const extensionTimestamps = (Array.isArray(keyData.extensionTimestamps) ? keyData.extensionTimestamps : []).filter(t => (now - t) < ONE_DAY_MS);
        const maxDaily = 3;
        const dailyCount = extensionTimestamps.length;
        const dailyRemaining = Math.max(0, maxDaily - dailyCount);

        return res.json({
            success: true,
            expiresAt: keyData.expiresAt || 0,
            tier: keyData.tier || 'basic',
            providerUsage,
            dailyCount,
            dailyRemaining,
            maxDaily,
            dailyLimitReached: dailyCount >= maxDaily,
            durations: {
                linkvertise: getProviderDurationHours('linkvertise'),
                lootlabs: getProviderDurationHours('lootlabs'),
                workink: getProviderDurationHours('workink')
            }
        });
    } catch (e) {
        return res.status(500).json({ success: false, error: e.message });
    }
});

// Endpoint to extend key access duration (+6h Linkvertise, +2h LootLabs, +12h Workink)
app.post('/api/extend-key', rateLimit('extend'), async (req, res) => {
    const { key, userId, provider, hash, postbackValue } = req.body || {};

    if (!key || !userId || !provider) {
        return res.status(400).json({ success: false, error: "Missing key, userId, or provider." });
    }

    const cleanKey = String(key).trim().toUpperCase();
    const cleanProvider = String(provider).trim().toLowerCase();

    if (!PROVIDER_KEYS.includes(cleanProvider)) {
        return res.status(400).json({ success: false, error: `Invalid provider: ${cleanProvider}` });
    }

    try {
        let keyData = memoryKeys.get(cleanKey);
        if (!keyData) {
            keyData = await getKeyFromStorage(cleanKey);
        }

        if (!keyData) {
            return res.status(404).json({ success: false, error: "Access key not found. Please re-enter a valid key." });
        }

        if (keyData.revoked) {
            return res.status(403).json({ success: false, error: "This key has been revoked." });
        }

        if (!keyData.adminCreated && userId && (!keyData.userId || keyData.userId === 'anonymous')) {
            await updateKeyInStorage(cleanKey, { userId });
        }

        // 🔒 Daily Limit Enforcement: Maximum 3 extensions per day (24 hours)
        const ONE_DAY_MS = 24 * 60 * 60 * 1000;
        const now = Date.now();
        const extensionTimestamps = (Array.isArray(keyData.extensionTimestamps) ? keyData.extensionTimestamps : []).filter(t => (now - t) < ONE_DAY_MS);
        const maxDaily = 3;

        if (extensionTimestamps.length >= maxDaily) {
            return res.status(403).json({
                success: false,
                error: "Daily limit reached: You can only extend your key 3 times per day. Please come back tomorrow.",
                dailyLimitReached: true,
                dailyCount: extensionTimestamps.length,
                maxDaily,
                dailyRemaining: 0
            });
        }

        // Completion Verification
        if (cleanProvider === 'linkvertise') {
            if (!LINKVERTISE_TOKEN) {
                return res.status(503).json({ success: false, error: 'Linkvertise integration is not configured.' });
            }
            if (!hash) {
                return res.status(400).json({ success: false, error: "Missing Linkvertise completion hash." });
            }
            if (memoryUsedHashes.has(hash)) {
                return res.status(403).json({ success: false, error: "This completion hash has already been used." });
            }
            if (rtdb) {
                const snap = await rtdb.ref(`usedHashes/${hash}`).once('value');
                if (snap.exists()) {
                    return res.status(403).json({ success: false, error: "This completion hash has already been used." });
                }
            }

            let isValidHash = false;
            try {
                const lvResponse = await fetch('https://publisher.linkvertise.com/api/v1/anti_bypassing', {
                    method: 'POST',
                    headers: { 
                        'Content-Type': 'application/json',
                        'Accept': 'application/json',
                        'User-Agent': 'BuyRoblox-KeySystem/1.0'
                    },
                    body: JSON.stringify({ token: LINKVERTISE_TOKEN, hash: hash })
                });
                const lvData = await lvResponse.json().catch(() => ({}));
                if (lvResponse.ok && (lvData.success === true || lvData.status === true || lvData.status === 200 || lvData.valid === true || lvData.user_id)) {
                    isValidHash = true;
                }
            } catch (e) {
                console.warn("Linkvertise verification error in extend-key:", e.message);
            }

            if (!isValidHash) {
                return res.status(403).json({ success: false, error: "Linkvertise completion hash verification failed." });
            }

            // Mark hash as used
            const usedEntry = { userId, time: Date.now(), extendKey: cleanKey };
            memoryUsedHashes.set(hash, usedEntry);
            if (rtdb) rtdb.ref(`usedHashes/${hash}`).set(usedEntry).catch(() => {});

        } else if (cleanProvider === 'lootlabs') {
            if (!postbackValue) {
                return res.status(400).json({ success: false, error: "Missing LootLabs postback confirmation." });
            }
            let pending = memoryLootlabsPending.get(postbackValue);
            if (!pending && rtdb) {
                try {
                    const snap = await rtdb.ref(`lootlabsPending/${postbackValue}`).once('value');
                    if (snap.exists()) pending = snap.val();
                } catch (e) {}
            }
            if (!pending) {
                return res.status(202).json({
                    success: false,
                    pending: true,
                    retryable: true,
                    retryAfter: 2,
                    error: "LootLabs completion is still being confirmed."
                });
            }
            if (pending.extendRedeemed) {
                return res.status(403).json({ success: false, error: "This LootLabs completion has already been redeemed." });
            }
            if (!pending.redeemed) {
                return res.status(202).json({
                    success: false,
                    pending: true,
                    retryable: true,
                    retryAfter: 2,
                    error: "LootLabs completion is still being confirmed."
                });
            }
            pending.extendRedeemed = true;
            pending.redeemed = true;
            memoryLootlabsPending.set(postbackValue, pending);
            if (rtdb) rtdb.ref(`lootlabsPending/${postbackValue}`).update({ redeemed: true, extendRedeemed: true, redeemedAt: Date.now() }).catch(() => {});

        } else if (cleanProvider === 'workink') {
            if (!postbackValue) {
                return res.status(400).json({ success: false, error: "Missing Work.ink postback confirmation." });
            }
            let pending = memoryWorkinkPending.get(postbackValue);
            if (!pending && rtdb) {
                try {
                    const snap = await rtdb.ref(`workinkPending/${postbackValue}`).once('value');
                    if (snap.exists()) pending = snap.val();
                } catch (e) {}
            }
            if (!pending) {
                return res.status(202).json({
                    success: false,
                    pending: true,
                    retryable: true,
                    retryAfter: 2,
                    error: "Work.ink completion is still being confirmed."
                });
            }
            if (pending.extendRedeemed) {
                return res.status(403).json({ success: false, error: "This Work.ink completion has already been redeemed." });
            }
            if (!pending.redeemed) {
                return res.status(202).json({
                    success: false,
                    pending: true,
                    retryable: true,
                    retryAfter: 2,
                    error: "Work.ink completion is still being confirmed."
                });
            }
            pending.extendRedeemed = true;
            pending.redeemed = true;
            memoryWorkinkPending.set(postbackValue, pending);
            if (rtdb) rtdb.ref(`workinkPending/${postbackValue}`).update({ redeemed: true, extendRedeemed: true, redeemedAt: Date.now() }).catch(() => {});
        }

        // Apply Duration Extension
        const providerHours = getProviderDurationHours(cleanProvider);
        const addedMs = getProviderDurationMs(cleanProvider);
        const currentExpires = (keyData.expiresAt && keyData.expiresAt > Date.now()) ? keyData.expiresAt : Date.now();
        const newExpiresAt = currentExpires + addedMs;

        if (!keyData.providerUsage) keyData.providerUsage = {};
        keyData.providerUsage[cleanProvider] = Date.now();

        // Add to daily extension history
        extensionTimestamps.push(now);

        const updates = {
            expiresAt: newExpiresAt,
            providerUsage: keyData.providerUsage,
            extensionTimestamps: extensionTimestamps,
            lastExtendedAt: Date.now(),
            lastExtendedProvider: cleanProvider
        };

        keyData.extensionTimestamps = extensionTimestamps;
        keyData.expiresAt = newExpiresAt;

        await updateKeyInStorage(cleanKey, updates);

        if (db) {
            try {
                await db.collection('keys').doc(cleanKey).set(updates, { merge: true });
            } catch (e) {}
        }

        console.log(`🎉 [Key Extended] ${cleanKey} extended +${providerHours}h via ${cleanProvider}. Daily used: ${extensionTimestamps.length}/${maxDaily}. New expiresAt: ${newExpiresAt}`);

        return res.json({
            success: true,
            key: cleanKey,
            newExpiresAt,
            addedHours: providerHours,
            dailyCount: extensionTimestamps.length,
            dailyRemaining: Math.max(0, maxDaily - extensionTimestamps.length),
            maxDaily: maxDaily,
            providerUsage: keyData.providerUsage
        });

    } catch (error) {
        console.error("Extend key error:", error);
        return res.status(500).json({ success: false, error: "Internal server error: " + error.message });
    }
});

// ============================================================
// ADMIN ROUTES (Protected)
// ============================================================
// Whitelist of allowed admin emails - loaded from env for security.
// Set ADMIN_EMAILS env var in Render/local .env as comma-separated list.
// Falls back to a safe default list if not set.
const ADMIN_EMAILS_ENV = process.env.ADMIN_EMAILS || '';
const ALLOWED_ADMIN_EMAILS = ADMIN_EMAILS_ENV
    .split(',')
    .map(e => e.toLowerCase().trim())
    .filter(Boolean);

function extractBearer(req) {
    const authHeader = req.headers.authorization || '';
    if (authHeader.startsWith('Bearer ')) return authHeader.substring(7);
    return null;
}

let adminAuth = null;
function getAdminAuth() {
    if (!adminAuth && getApps().length > 0) {
        try { adminAuth = getAuth(); } catch (e) { /* ignore */ }
    }
    return adminAuth;
}

function verifyAdmin(req, res, next) {
    const idToken = extractBearer(req);
    if (!idToken) {
        return res.status(401).json({ error: 'Unauthorized: Missing authentication token' });
    }

    // 🔒 Firebase Auth ID Token verification
    const a = getAdminAuth();
    if (!a) {
        return res.status(503).json({ error: 'Firebase Auth not available. Please contact admin.' });
    }

    a.verifyIdToken(idToken, true)
        .then((decoded) => {
            const email = (decoded.email || '').toLowerCase().trim();
            if (decoded.email_verified !== true) {
                return res.status(403).json({ error: 'Forbidden: Admin email must be verified' });
            }
            if (!ALLOWED_ADMIN_EMAILS.includes(email)) {
                return res.status(403).json({ error: `Forbidden: Email "${email}" is not authorized` });
            }
            req.adminEmail = email;
            req.adminUid = decoded.uid;
            next();
        })
        .catch((err) => {
            return res.status(401).json({ error: 'Unauthorized: Invalid or expired token' });
        });
}

app.post('/api/admin/login', rateLimit('admin'), verifyAdmin, (req, res) => {
    res.json({ success: true, email: req.adminEmail });
});

// In-memory presence snapshot (0 RTDB reads on normal path)
// presence and serverPresence are continuously maintained in RAM by child listeners.
async function getSharedPresence() {
    const snapshot = {};
    const now = Date.now();
    const cutoff = now - ONLINE_WINDOW_MS;
    for (const [nodeId, p] of presenceSessions.entries()) {
        if (p && (p.lastSeen || 0) > cutoff) {
            snapshot[nodeId] = p;
        }
    }
    return snapshot;
}

function enrichKeyForAdmin(k, now, sharedKeyPresence, presenceIndex = null) {
    const provider = k.provider || (k.linkvertiseHash ? 'linkvertise' : (k.lootlabsPostback || k.lootlabsLocal ? 'lootlabs' : (k.workinkPostback ? 'workink' : (k.adminCreated ? 'admin' : 'unknown'))));
    const isLifetime = !k.expiresAt || k.expiresAt === 0;
    const expired = !isLifetime && k.expiresAt <= now;
    const ipBan = k.ip ? memoryBans.get(normalizeIp(k.ip)) : null;
    const ipBanned = !!(ipBan && ipBan.active && (!ipBan.banUntil || ipBan.banUntil > now));
    const isOnlineKey = isKeyOnline(k.key) || 
        isUserOnline(k.userId) || 
        isUserOnline(k.googleUid) || 
        isUserOnline(k.googleEmail) || 
        isUserOnline(k.email) || 
        isUserOnline(k.ip) || 
        (Array.isArray(k.usedBy) && k.usedBy.some(u => isUserOnline(u)));
    const online = !expired && !isKeyBlocked(k) && !ipBanned && isOnlineKey;
    const onlineBreakdown = getKeyOnlineBreakdown(k.key, sharedKeyPresence, presenceIndex);
    const described = describeKeyBan(k);
    return {
        key: k.key,
        provider: provider,
        userId: k.userId || '-',
        ip: k.ip || '-',
        country: k.country || '-',
        expiresAt: k.expiresAt || 0,
        revoked: k.revoked || false,
        expired: expired,
        online: online || onlineBreakdown.onlineUsers > 0,
        ...onlineBreakdown,
        banned: isKeyBlocked(k) || ipBanned,
        banUntil: ipBan ? (ipBan.banUntil || 0) : 0,
        banReason: (isKeyBlocked(k) || ipBanned) ? described.reason : '',
        autoBan: (isKeyBlocked(k) || ipBanned) ? described.auto : false,
        superseded: described.superseded === true,
        createdAt: k.createdAt || 0,
        maxUsers: k.maxUsers || 1,
        usedUsers: Array.isArray(k.usedBy) ? k.usedBy.length : (k.usedUsers || 0),
        usedBy: k.usedBy || [],
        usedIps: k.usedIps || [],
        ipCheck: !!k.ipCheck,
        tier: k.tier || 'none',
        boundEmail: k.boundEmail || '',
        subscriptionExpiresAt: k.subscriptionExpiresAt || 0,
        note: k.note || '',
        googleUser: k.authProvider === 'google' || !!k.googleEmail || !!k.userEmail,
        email: k.googleEmail || k.userEmail || k.email || '',
        displayName: k.displayName || k.name || '',
        robloxUsername: k.robloxUsername || '',
        robloxDisplayName: k.robloxDisplayName || '',
        robloxUpdatedAt: k.robloxUpdatedAt || 0,
        authProvider: k.authProvider || (k.googleEmail ? 'google' : 'anonymous'),
        accountUsers: Array.isArray(k.accountUsers) ? k.accountUsers : []
    };
}

async function computeDashboardStats(now, sharedPresence) {
    const allKeys = Array.from(memoryKeys.values());
    const totalKeys = allKeys.length;
    const activeKeys = allKeys.filter(k => !isKeyBlocked(k) && (!k.expiresAt || k.expiresAt === 0 || k.expiresAt > now)).length;
    const expiredKeys = allKeys.filter(k => !isKeyBlocked(k) && k.expiresAt > 0 && k.expiresAt <= now).length;
    
    const uniqueUsersSet = new Set();
    allKeys.forEach(k => {
        if (Array.isArray(k.usedBy) && k.usedBy.length > 0) {
            k.usedBy.forEach(u => uniqueUsersSet.add(u));
        } else if (k.userId) {
            uniqueUsersSet.add(k.userId);
        }
    });
    const uniqueUsers = uniqueUsersSet.size;

    const linkvertiseCount = allKeys.filter(k => k.provider === 'linkvertise' || k.linkvertiseHash).length;
    const lootlabsCount = allKeys.filter(k => k.provider === 'lootlabs' || k.lootlabsPostback || k.lootlabsLocal).length;
    const workinkCount = allKeys.filter(k => k.provider === 'workink' || k.workinkPostback).length;
    const adminCount = allKeys.filter(k => k.provider === 'admin' || k.adminCreated).length;

    const cutoff = now - ONLINE_WINDOW_MS;
    const apiDevices = new Set();
    for (const [nodeId, p] of presenceSessions.entries()) {
        if (!nodeId.startsWith('api:') || !p || (p.lastSeen || 0) <= cutoff) continue;
        apiDevices.add(String(p.visitorId || nodeId));
    }
    const apiPresenceCount = apiDevices.size;
    const onlineCount = countDevices({ ...sharedPresence, ...Object.fromEntries(presenceSessions) }, now);

    let bannedCount = 0;
    allKeys.forEach(k => {
        const ban = k.ip ? memoryBans.get(normalizeIp(k.ip)) : null;
        const ipBanned = !!(ban && ban.active && (!ban.banUntil || ban.banUntil > now));
        if (isKeyBlocked(k) || ipBanned) bannedCount++;
    });

    const tierCounts = { basic: 0, plus: 0, vip: 0 };
    allKeys.forEach(k => { if (tierCounts[k.tier] !== undefined) tierCounts[k.tier]++; });

    const dateKey = getDailyDateKey(now);
    const dailyRec = await getDailyActivityRecord(dateKey);

    const midnightToday = new Date();
    midnightToday.setHours(0, 0, 0, 0);
    const dayStartMs = midnightToday.getTime();
    const nextMidnight = dayStartMs + (24 * 60 * 60 * 1000);

    allKeys.forEach(k => {
        if ((k.createdAt || 0) >= dayStartMs && (!dailyRec.keysLog || !dailyRec.keysLog[k.key])) {
            void recordDailyKeyGeneration(k.key, k);
        }
    });

    const totalKeysToday = Math.max(dailyRec.totalKeysGenerated || 0, Object.keys(dailyRec.keysLog || {}).length);
    const lootlabsToday = dailyRec.lootlabsCount || 0;
    const linkvertiseToday = dailyRec.linkvertiseCount || 0;
    const workinkToday = dailyRec.workinkCount || 0;
    const adminToday = dailyRec.adminCount || 0;

    let activeKeysToday = 0;
    let expiredKeysToday = 0;
    let deletedKeysToday = 0;

    const loggedTodayKeys = Object.values(dailyRec.keysLog || {});
    loggedTodayKeys.forEach(loggedKey => {
        const current = memoryKeys.get(loggedKey.key);
        if (!current) {
            deletedKeysToday++;
        } else if (isKeyBlocked(current)) {
            expiredKeysToday++;
        } else if (!current.expiresAt || current.expiresAt === 0 || current.expiresAt > now) {
            activeKeysToday++;
        } else {
            expiredKeysToday++;
        }
    });

    const googleUsersMap = new Map();
    if (dailyRec.googleLogins) {
        Object.values(dailyRec.googleLogins).forEach(u => {
            if (u && (u.email || u.uid)) {
                googleUsersMap.set((u.uid || u.email).toLowerCase(), u);
            }
        });
    }
    allKeys.forEach(k => {
        if (k.googleEmail || k.googleUid) {
            if ((k.lastSeen && k.lastSeen >= dayStartMs) || (k.createdAt && k.createdAt >= dayStartMs)) {
                const id = (k.googleUid || k.googleEmail).toLowerCase();
                if (!googleUsersMap.has(id)) {
                    googleUsersMap.set(id, {
                        uid: k.googleUid || '',
                        email: k.googleEmail || '',
                        displayName: k.googleName || (k.googleEmail ? k.googleEmail.split('@')[0] : 'Google User'),
                        photoURL: k.googlePhoto || '',
                        firstSeen: k.createdAt || dayStartMs,
                        lastSeen: k.lastSeen || k.createdAt || now,
                        ip: k.ip || '',
                        keyUsed: k.key || ''
                    });
                }
            }
        }
    });

    const googleUsers = Array.from(googleUsersMap.values()).sort((a, b) => (b.lastSeen || 0) - (a.lastSeen || 0));
    const googleLoginsCount = googleUsers.length;

    const dailyLoginsSet = new Set();
    for (const [nodeId, p] of Object.entries({ ...sharedPresence, ...Object.fromEntries(presenceSessions) })) {
        if (p && (p.lastSeen || 0) >= dayStartMs) {
            const identifier = p.email || p.googleUid || p.uid || p.visitorId || nodeId;
            if (identifier) dailyLoginsSet.add(identifier);
        }
    }
    googleUsers.forEach(u => {
        if (u.email) dailyLoginsSet.add(u.email);
        else if (u.uid) dailyLoginsSet.add(u.uid);
    });
    allKeys.forEach(k => {
        if ((k.lastSeen && k.lastSeen >= dayStartMs) || (k.createdAt && k.createdAt >= dayStartMs)) {
            if (k.googleEmail) dailyLoginsSet.add(k.googleEmail);
            else if (k.googleUid) dailyLoginsSet.add(k.googleUid);
            else if (k.userId) dailyLoginsSet.add(k.userId);
        }
    });
    const loginsToday = Math.max(dailyLoginsSet.size, googleLoginsCount);
    const anonymousLoginsToday = Math.max(0, loginsToday - googleLoginsCount);

    const dailyStats = {
        date: dateKey,
        startOfDay: dayStartMs,
        endOfDay: nextMidnight,
        totalKeysToday,
        activeKeysToday,
        expiredKeysToday,
        deletedKeysToday,
        linkvertiseToday,
        lootlabsToday,
        workinkToday,
        adminToday,
        loginsToday,
        googleLoginsCount,
        anonymousLoginsToday
    };

    return {
        totalKeys, activeKeys, expiredKeys, uniqueUsers,
        linkvertiseCount, lootlabsCount, workinkCount, adminCount,
        onlineCount, localOnlineCount: apiPresenceCount, sharedPresence: true, bannedCount, tierCounts,
        daily: dailyStats
    };
}

app.get('/api/admin/dashboard-snapshot', verifyAdmin, rateLimit('admin'), async (req, res) => {
    try {
        const clientETag = req.headers['if-none-match'];
        const clientRev = req.query.revision;
        // Keep this ETag stable until key data actually changes. Live presence is
        // delivered separately as a small payload, avoiding repeated full key lists.
        const currentRevStr = String(dashboardRevision);
        if (clientETag === `"${currentRevStr}"` || clientRev === currentRevStr) {
            return res.status(304).end();
        }

        if (memoryKeys.size === 0 || req.query.refresh === '1') {
            await loadKeysFromStorage(true);
        }

        const now = Date.now();
        const sharedKeyPresence = await getSharedPresence();
        const presenceIndex = buildKeyPresenceIndex(sharedKeyPresence);
        const stats = await computeDashboardStats(now, sharedKeyPresence);

        const keys = Array.from(memoryKeys.values());
        const enriched = keys.map(k => enrichKeyForAdmin(k, now, sharedKeyPresence, presenceIndex));
        enriched.sort((a, b) => (b.createdAt || 0) - (a.createdAt || 0));

        res.set('ETag', `"${currentRevStr}"`);
        res.set('Cache-Control', 'private, no-cache');
        return res.json({
            success: true,
            revision: currentRevStr,
            generatedAt: now,
            stats,
            keys: enriched,
            totalKeys: enriched.length
        });
    } catch (e) {
        res.status(500).json({ success: false, error: e.message });
    }
});

app.get('/api/admin/dashboard-presence', verifyAdmin, rateLimit('admin'), async (req, res) => {
    try {
        const now = Date.now();
        const sharedPresence = await getSharedPresence();
        const presenceIndex = buildKeyPresenceIndex(sharedPresence);
        const keys = [];
        for (const keyData of memoryKeys.values()) {
            const breakdown = getKeyOnlineBreakdown(keyData.key, sharedPresence, presenceIndex);
            const online = breakdown.onlineUsers > 0 || isKeyOnline(keyData.key) ||
                isUserOnline(keyData.userId) || isUserOnline(keyData.googleUid) ||
                isUserOnline(keyData.googleEmail) || isUserOnline(keyData.email);
            if (online && !isKeyBlocked(keyData) && (!keyData.expiresAt || keyData.expiresAt > now)) {
                keys.push({
                    key: keyData.key,
                    online: true,
                    robloxUsername: keyData.robloxUsername || '',
                    robloxDisplayName: keyData.robloxDisplayName || '',
                    ...breakdown
                });
            }
        }
        res.set('Cache-Control', 'private, no-store');
        // Count canonical browser/device sessions. getOnlineUserIds() contains
        // useful aliases (UID, email and key) and therefore is not a safe
        // person counter: one browser can legitimately populate all of them.
        return res.json({ success: true, generatedAt: now, onlineCount: countDevices(sharedPresence, now), keys });
    } catch (e) {
        return res.status(500).json({ success: false, error: e.message });
    }
});

app.get('/api/admin/stats', verifyAdmin, rateLimit('admin'), async (req, res) => {
    try {
        const now = Date.now();
        if (memoryKeys.size === 0 || req.query.refresh === '1') {
            await loadKeysFromStorage(true);
        }
        const sharedPresence = await getSharedPresence();
        const stats = await computeDashboardStats(now, sharedPresence);
        res.json(stats);
    } catch (e) {
        res.status(500).json({ error: e.message });
    }
});

app.get('/api/admin/keys', verifyAdmin, rateLimit('admin'), async (req, res) => {
    try {
        if (memoryKeys.size === 0) {
            await loadKeysFromStorage(true);
        }
        const search = (req.query.search || '').toLowerCase();
        const sort = (req.query.sort || 'newest').toLowerCase();
        let keys = Array.from(memoryKeys.values());

        if (search) {
            keys = keys.filter(k => 
                (k.key && k.key.toLowerCase().includes(search)) || 
                (k.userId && k.userId.toLowerCase().includes(search)) ||
                (k.note && k.note.toLowerCase().includes(search)) ||
                (k.country && k.country.toLowerCase().includes(search)) ||
                (k.tier && k.tier.toLowerCase().includes(search)) ||
                (k.robloxUsername && k.robloxUsername.toLowerCase().includes(search)) ||
                (k.robloxDisplayName && k.robloxDisplayName.toLowerCase().includes(search)) ||
                (k.boundEmail && k.boundEmail.includes(search)) ||
                getKeyAccountUsers(k).some(m => String(m.email || '').toLowerCase().includes(search)) ||
                (k.ip && k.ip.toLowerCase().includes(search))
            );
        }

        const now = Date.now();
        const sharedKeyPresence = await getSharedPresence();
        let enriched = keys.map(k => enrichKeyForAdmin(k, now, sharedKeyPresence));

        // Sorting / grouping. Most options group matching keys first, then newest.
        const newest = (a, b) => (b.createdAt || 0) - (a.createdAt || 0);
        const isActive = (k) => !k.revoked && !k.expired && (k.expiresAt === 0 || k.expiresAt > now);
        switch (sort) {
            case 'expire':
                enriched.sort((a, b) => {
                    const ae = (a.expiresAt === 0) ? Infinity : a.expiresAt;
                    const be = (b.expiresAt === 0) ? Infinity : b.expiresAt;
                    return ae - be;
                });
                break;
            case 'active':
                enriched.sort((a, b) => (isActive(b) ? 1 : 0) - (isActive(a) ? 1 : 0) || newest(a, b));
                break;
            case 'online':
                enriched.sort((a, b) => (b.online ? 1 : 0) - (a.online ? 1 : 0) || newest(a, b));
                break;
            case 'ban':
                enriched.sort((a, b) => (b.banned ? 1 : 0) - (a.banned ? 1 : 0) || newest(a, b));
                break;
            case 'vip':
            case 'basic':
            case 'plus':
                enriched.sort((a, b) => ((b.tier === sort) ? 1 : 0) - ((a.tier === sort) ? 1 : 0) || newest(a, b));
                break;
            case 'admin':
            case 'lootlabs':
            case 'linkvertise':
            case 'workink':
            case 'advertise':
                enriched.sort((a, b) => ((b.provider === sort) ? 1 : 0) - ((a.provider === sort) ? 1 : 0) || newest(a, b));
                break;
            default:
                enriched.sort(newest);
        }

        res.json({ keys: enriched, total: enriched.length });
    } catch (e) {
        res.status(500).json({ error: e.message });
    }
});

app.post('/api/admin/create-key', verifyAdmin, rateLimit('admin'), async (req, res) => {
    try {
        const { prefix, name, duration, maxUsers, note, customKey, useCustomKey, ipCheck, tier } = req.body;
        const now = Date.now();
        const durationNum = parseInt(duration, 10);
        const expiresAt = (durationNum === 0 || isNaN(durationNum)) ? 0 : now + durationNum;

        // Custom key support (user typed / pre-filled a specific key)
        let keyString;
        if (useCustomKey && customKey && String(customKey).trim()) {
            keyString = String(customKey).trim().toUpperCase().replace(/[^A-Z0-9-]/g, '');
            if (keyString.length < 6 || keyString.length > 64) {
                return res.status(400).json({ error: 'Custom key must be 6-64 characters (A-Z, 0-9, dash).' });
            }
            const existing = await getKeyFromStorage(keyString);
            if (existing) {
                return res.status(409).json({ error: 'A key with this value already exists.' });
            }
        } else {
            const keyName = (name || prefix || '').toString().trim().toUpperCase().replace(/[^A-Z0-9-]/g, '');
            keyString = keyName + [1,2,3].map(() => crypto.randomBytes(2).toString('hex').toUpperCase()).join('-');
        }

        const ip = getClientIp(req);
        const country = await getCountry(ip);
        const membershipConfig = await membership.config();
        const cleanTier = String(tier || 'none').toLowerCase();
        if (cleanTier !== 'none' && !membershipConfig.roles.some(r => r.id === cleanTier)) return res.status(400).json({ error: 'Choose an existing role.' });
        const premium = cleanTier !== 'none' && cleanTier !== 'basic';
        const isEmailOptional = req.body.emailOptional === true;
        const boundEmail = premium ? String(req.body.boundEmail || '').trim().toLowerCase() : '';
        if (premium && !isEmailOptional && !/^[^\s@]+@[^\s@]+\.[^\s@]+$/.test(boundEmail)) return res.status(400).json({ error: 'Enter the assigned email or enable email optional.' });
        const subscriptionDuration = Number(req.body.subscriptionDuration ?? durationNum);
        if (premium && (!Number.isFinite(subscriptionDuration) || subscriptionDuration < 0)) return res.status(400).json({ error: 'Invalid subscription duration.' });

        const newKey = {
            key: keyString,
            userId: `admin_${Date.now()}`,
            createdAt: now,
            expiresAt: expiresAt,
            revoked: false,
            adminCreated: true,
            provider: 'admin',
            maxUsers: parseInt(maxUsers, 10) || 1,
            usedBy: [],
            usedUsers: 0,
            usedIps: [],
            ipCheck: !!ipCheck,   // when true -> sharing counted per unique IP (same home/wifi allowed)
            tier: cleanTier,
            boundEmail,
            emailOptional: isEmailOptional || !boundEmail,
            subscriptionExpiresAt: premium && subscriptionDuration > 0 ? now + subscriptionDuration : 0,
            note: note || '',
            ip: ip,
            country: country
        };

        await saveKeyToStorage(keyString, newKey);
        res.json({ success: true, key: keyString, expiresAt, tier: cleanTier, ipCheck: !!ipCheck });
    } catch (e) {
        res.status(500).json({ error: e.message });
    }
});

app.post('/api/admin/revoke-key/:key', verifyAdmin, rateLimit('admin'), async (req, res) => {
    try {
        const key = req.params.key.toUpperCase();
        let data = await getKeyFromStorage(key);
        if (!data) return res.status(404).json({ error: 'Key not found' });

        const reason = 'Key revoked by admin';
        await updateKeyInStorage(key, { revoked: true, revokedAt: Date.now(), banReason: reason, bannedBy: req.adminEmail || 'admin', bannedAt: Date.now() });
        await publishKeyAction(key, 'banned', reason, 0);
        res.json({ success: true });
    } catch (e) {
        res.status(500).json({ error: e.message });
    }
});

app.delete('/api/admin/delete-key/:key', verifyAdmin, rateLimit('admin'), async (req, res) => {
    try {
        const key = req.params.key.toUpperCase();
        let data = await getKeyFromStorage(key);
        if (!data) return res.status(404).json({ error: 'Key not found' });

        await deleteKeyFromStorage(key);

        // Manual delete also lifts the ban that belongs to this user's IP,
        // otherwise the account (and everyone sharing that IP) stays blocked.
        let unbannedIp = null;
        const delIp = data.ip && data.ip !== '-' ? normalizeIp(data.ip) : '';
        if (delIp && await isIpBanned(delIp)) {
            await clearBan(delIp);
            unbannedIp = delIp;
        }
        res.json({ success: true, key, unbannedIp, source: 'rtdb+firestore+memory' });
    } catch (e) {
        res.status(500).json({ error: e.message });
    }
});

// BAN: revoke a key AND ban its associated IP (with optional timer)
app.post('/api/admin/ban-key/:key', verifyAdmin, rateLimit('admin'), async (req, res) => {
    try {
        const key = req.params.key.toUpperCase();
        const { durationMs, reason } = req.body || {};
        let data = await getKeyFromStorage(key);
        if (!data) return res.status(404).json({ error: 'Key not found' });

        const banReason = reason || 'Key banned by admin';
        const cleanDurationMs = Math.max(0, parseInt(durationMs, 10) || 0);
        const banUntil = cleanDurationMs > 0 ? Date.now() + cleanDurationMs : 0;
        // Revoke the key across RAM + RTDB + Firestore
        await updateKeyInStorage(key, {
            revoked: true,
            revokedAt: Date.now(),
            banReason,
            bannedBy: req.adminEmail || 'admin',
            bannedAt: Date.now(),
            banUntil
        });

        // Ban the IP if available
        const banIp = data.ip && data.ip !== '-' ? data.ip : null;
        let ban = null;
        if (banIp) {
            ban = await saveBan(banIp, cleanDurationMs, banReason, req.adminEmail);
        }
        await publishKeyAction(key, 'banned', banReason, ban?.banUntil || banUntil);
        res.json({ success: true, bannedIp: banIp, ban });
    } catch (e) {
        res.status(500).json({ error: e.message });
    }
});

// BAN an arbitrary IP
app.post('/api/admin/ban-ip', verifyAdmin, rateLimit('admin'), async (req, res) => {
    try {
        const { ip, durationMs, reason } = req.body || {};
        if (!ip || !normalizeIp(ip)) return res.status(400).json({ error: 'IP is required' });
        const ban = await saveBan(ip, parseInt(durationMs, 10) || 0, reason || 'Banned by admin', req.adminEmail);
        res.json({ success: true, ban });
    } catch (e) {
        res.status(500).json({ error: e.message });
    }
});

// Remote clear-cache push (all users or single user by IP / key) — preserves key login
app.post('/api/admin/clear-user-cache', verifyAdmin, rateLimit('admin'), async (req, res) => {
    try {
        const { scope, ip, key } = req.body || {};
        const now = Date.now();

        if (scope === 'all') {
            globalClearCacheAt = now;
            if (rtdb) {
                rtdb.ref('adminClearCache/globalAt').set(now).catch(() => {});
            }
            console.log(`[Admin Clear Cache] Global cache clear triggered by ${req.adminEmail}`);
            return res.json({ success: true, scope: 'all', clearCacheAt: now });
        }

        const normIp = ip ? normalizeIp(ip) : '';
        const cleanKey = key ? String(key).trim().toUpperCase() : '';
        if ((!normIp || normIp === '-' || normIp === 'unknown') && !cleanKey) {
            return res.status(400).json({ success: false, error: 'Valid IP address or key is required.' });
        }

        if (normIp && normIp !== '-' && normIp !== 'unknown') {
            ipClearCacheMap.set(normIp, now);
            if (rtdb) {
                const ipHash = crypto.createHash('sha256').update(normIp).digest('hex');
                rtdb.ref(`adminClearCache/ips/${ipHash}`).set({ ip: normIp, at: now }).catch(() => {});
            }
        }
        if (cleanKey) {
            keyClearCacheMap.set(cleanKey, now);
            if (rtdb) {
                const safeKey = cleanKey.replace(/[^A-Z0-9_-]/g, '_');
                rtdb.ref(`adminClearCache/keys/${safeKey}`).set({ key: cleanKey, at: now }).catch(() => {});
            }
        }

        console.log(`[Admin Clear Cache] Single cache clear for ip=${normIp || '-'} key=${cleanKey || '-'} by ${req.adminEmail}`);
        return res.json({
            success: true,
            scope: 'single',
            ip: normIp || null,
            key: cleanKey || null,
            clearCacheAt: now
        });
    } catch (e) {
        res.status(500).json({ success: false, error: e.message });
    }
});

app.post('/api/admin/unban-ip', verifyAdmin, rateLimit('admin'), async (req, res) => {
    try {
        const { ip } = req.body || {};
        if (!ip) return res.status(400).json({ error: 'IP is required' });
        await clearBan(ip);

        // The IP ban is only half of the block: keys banned together with it are
        // also marked revoked, so restore those too (auto-superseded keys stay).
        if (memoryKeys.size === 0) await loadKeysFromStorage(true);
        let restored = 0;
        for (const k of keysOnIp(ip)) {
            if (k.revoked && !k.supersededReason) {
                await restoreKey(k.key);
                restored++;
            }
        }
        res.json({ success: true, restored });
    } catch (e) {
        res.status(500).json({ error: e.message });
    }
});

// UNBAN a single user/key: restore the key and lift the IP ban blocking it.
app.post('/api/admin/unban-key/:key', verifyAdmin, rateLimit('admin'), async (req, res) => {
    try {
        const key = req.params.key.toUpperCase();
        const data = await getKeyFromStorage(key);
        if (!data) return res.status(404).json({ error: 'Key not found' });

        await restoreKey(key);

        // Banning is done per IP, so an IP ban would keep this user locked out
        // even after the key itself is restored.
        let unbannedIp = null;
        const keyIp = data.ip && data.ip !== '-' ? normalizeIp(data.ip) : '';
        if (keyIp && (activeIpBan(keyIp) || await isIpBanned(keyIp))) {
            await clearBan(keyIp);
            unbannedIp = keyIp;
        }
        res.json({ success: true, key, unbannedIp, restored: true });
    } catch (e) {
        res.status(500).json({ error: e.message });
    }
});

app.get('/api/admin/bans', verifyAdmin, rateLimit('admin'), async (req, res) => {
    try {
        const now = Date.now();
        if (memoryKeys.size === 0) await loadKeysFromStorage(true);

        // Fast in-memory ban listing (0 Firestore reads)
        const ipBans = Array.from(memoryBans.values())
            .filter(b => b.active && (!b.banUntil || b.banUntil > now))
            .map(b => {
                const affected = keysOnIp(b.ip);
                return {
                    ...b,
                    type: 'ip',
                    keyCount: affected.length,
                    keys: affected.slice(0, 12).map(k => k.key)
                };
            })
            .sort((a, b) => (b.bannedAt || 0) - (a.bannedAt || 0));

        // Suspended keys (auto-banned or revoked) have no ban record at all, so
        // they never appeared in this tab and could not be undone from here.
        // A superseded key (a longer key replaced it) is NOT a suspension.
        const keyBans = [];
        for (const k of memoryKeys.values()) {
            if (!isKeyBlocked(k)) continue;
            const kIp = k.ip && k.ip !== '-' ? normalizeIp(k.ip) : '';
            const ipBan = kIp ? memoryBans.get(kIp) : null;
            const ipBanned = !!(ipBan && ipBan.active && (!ipBan.banUntil || ipBan.banUntil > now));
            const described = describeKeyBan(k);
            keyBans.push({
                type: 'key',
                key: k.key,
                ip: k.ip || '-',
                reason: described.reason,
                auto: described.auto,
                bannedAt: k.bannedAt || k.revokedAt || k.createdAt || 0,
                banUntil: ipBanned ? (ipBan.banUntil || 0) : 0,
                ipBanned,
                expired: !!(k.expiresAt && k.expiresAt > 0 && k.expiresAt <= now)
            });
        }
        keyBans.sort((a, b) => (b.bannedAt || 0) - (a.bannedAt || 0));

        res.json({ bans: [...ipBans, ...keyBans], ipBans, keyBans });
    } catch (e) {
        res.status(500).json({ error: e.message });
    }
});

app.post('/api/admin/extend-key/:key', verifyAdmin, rateLimit('admin'), async (req, res) => {
    try {
        const key = req.params.key.toUpperCase();
        let { hours, minutes, deltaMs } = req.body || {};
        hours = parseInt(hours, 10) || 0;
        minutes = parseInt(minutes, 10) || 0;

        let changeMs = (typeof deltaMs === 'number') ? deltaMs : (hours * 3600000 + minutes * 60000);
        if (!changeMs) return res.status(400).json({ error: 'No time change provided. Use hours/minutes (can be negative).' });

        let data = await getKeyFromStorage(key);
        if (!data) return res.status(404).json({ error: 'Key not found' });

        // Lifetime keys (expiresAt === 0) cannot be reduced; allow positive to convert to timed? Keep simple: skip.
        let newExpiresAt = data.expiresAt;
        if (!data.expiresAt || data.expiresAt === 0) {
            if (changeMs <= 0) return res.status(400).json({ error: 'Cannot reduce a lifetime key.' });
            newExpiresAt = Date.now() + changeMs;
        } else {
            // If already expired, base is "now"; otherwise base is current expiry (so +/- applied to remaining time)
            const baseTime = (data.expiresAt > Date.now()) ? data.expiresAt : Date.now();
            newExpiresAt = baseTime + changeMs;
        }

        const updates = { expiresAt: newExpiresAt };
        if (changeMs > 0) updates.revoked = false;

        await updateKeyInStorage(key, updates);
        res.json({ success: true, expiresAt: newExpiresAt, changeMs });
    } catch (e) {
        res.status(500).json({ error: e.message });
    }
});

app.post('/api/admin/purge-expired', verifyAdmin, async (req, res) => {
    try {
        const now = Date.now();
        const force = !!(req.body && req.body.force);
        // Default: remove keys expired for more than 2 days (48 hours).
        // force=true (manual click): remove ALL currently expired keys immediately.
        const cutoff = force ? now : (now - 2 * 24 * 3600000);
        let deletedCount = 0;

        const toDelete = [];
        for (const [key, data] of memoryKeys.entries()) {
            if (data.expiresAt && data.expiresAt > 0 && data.expiresAt < cutoff) {
                toDelete.push(key);
            }
        }

        if (toDelete.length > 0) {
            // 1. Delete from RTDB
            if (rtdb) {
                const rtdbUpdates = {};
                toDelete.forEach(k => {
                    rtdbUpdates[`keys/${k}`] = null;
                });
                try {
                    await rtdb.ref().update(rtdbUpdates);
                } catch (e) {
                    console.warn("RTDB purge error:", e.message);
                }
            }

            toDelete.forEach(k => memoryKeys.delete(k));
            deletedCount = toDelete.length;
        }

        res.json({ success: true, deleted: deletedCount, force });
    } catch (e) {
        res.status(500).json({ error: e.message });
    }
});

// Preview or delete active timed keys that are close to expiry. This never
// touches lifetime, expired, revoked or banned keys.
app.post('/api/admin/keys/short-expiry', verifyAdmin, rateLimit('admin'), async (req, res) => {
    try {
        const minutes = Number(req.body?.minutes);
        const action = req.body?.action === 'delete' ? 'delete' : 'preview';
        if (!Number.isInteger(minutes) || minutes < 1 || minutes > 525600) {
            return res.status(400).json({ success: false, error: 'Minutes must be a whole number between 1 and 525600.' });
        }

        const now = Date.now();
        const cutoff = now + (minutes * 60000);
        const keys = [];
        for (const [key, data] of memoryKeys.entries()) {
            const expiresAt = Number(data?.expiresAt || 0);
            if (!expiresAt || expiresAt <= now || expiresAt > cutoff) continue;
            if (data.revoked || data.banned || isKeyBlocked(data)) continue;
            keys.push(key);
        }

        if (action === 'preview') {
            return res.json({ success: true, count: keys.length, minutes });
        }
        if (!rtdb) return res.status(503).json({ success: false, error: 'Persistent key storage is unavailable.' });

        if (keys.length) {
            const updates = { ...collectPresenceRemovalUpdates(keys) };
            keys.forEach(key => {
                updates[`keys/${key}`] = null;
                const payload = keyActionPayload('deleted', 'This access key was deleted by an administrator.', 0);
                updates[`key_actions/${keyActionChannel(key)}`] = payload;
                broadcastKeyAction(key, payload);
            });
            await rtdb.ref().update(updates);
            keys.forEach(key => memoryKeys.delete(key));
            forgetKeyPresence(keys);
            bumpDashboardRevision();
        }
        res.json({ success: true, deleted: keys.length, minutes });
    } catch (e) {
        res.status(500).json({ success: false, error: e.message });
    }
});

// ============================================================
// ANNOUNCEMENTS
// ============================================================
app.get('/api/admin/announcements', verifyAdmin, async (req, res) => {
    try {
        res.set('Cache-Control', 'no-cache, no-store, must-revalidate');
        const list = await loadAnnouncementsFromFirestore(true);
        const announcements = [...list];
        announcements.sort((a, b) => new Date(b.createdAt || 0) - new Date(a.createdAt || 0));
        res.json({ announcements });
    } catch (e) {
        res.status(500).json({ error: e.message });
    }
});

app.post('/api/admin/announcements', verifyAdmin, async (req, res) => {
    try {
        const { heading, content, startAt, endAt, theme, username } = req.body;
        if (!heading || !content || !startAt || !endAt) {
            return res.status(400).json({ error: 'Missing required announcement fields' });
        }
        const id = `ann_${Date.now()}_${crypto.randomBytes(3).toString('hex')}`;
        const data = {
            id,
            username: username ? String(username).trim() : 'Roblox',
            heading,
            content,
            startAt: new Date(startAt).toISOString(),
            endAt: new Date(endAt).toISOString(),
            theme: theme || 'info',
            active: true,
            activeUpdatedAt: new Date().toISOString(),
            createdAt: new Date().toISOString(),
            createdBy: 'admin'
        };
        memoryAnnouncements.set(id, data);
        announcementsLastLoaded = Date.now();
        announcementsRevision = Date.now();

        if (rtdb) {
            try {
                await rtdb.ref(`announcements/${id}`).set(data);
            } catch (e) {
                console.warn("RTDB announcement save error:", e.message);
            }
        }
        return res.json({ success: true, id, data });
    } catch (e) {
        res.status(500).json({ error: e.message });
    }
});

app.put('/api/admin/announcements/:id', verifyAdmin, async (req, res) => {
    try {
        const id = req.params.id;
        const { heading, content, startAt, endAt, theme, username } = req.body;
        const updates = {};
        if (heading) updates.heading = heading;
        if (content) updates.content = content;
        if (username !== undefined) updates.username = String(username).trim() || 'Roblox';
        if (startAt) updates.startAt = new Date(startAt).toISOString();
        if (endAt) updates.endAt = new Date(endAt).toISOString();
        if (theme) updates.theme = theme;
        updates.activeUpdatedAt = new Date().toISOString();

        let existing = memoryAnnouncements.get(id);
        if (!existing && rtdb) {
            const snap = await rtdb.ref(`announcements/${id}`).once('value');
            if (snap.exists()) {
                existing = { id, ...snap.val() };
            }
        }
        const merged = { ...(existing || { id }), ...updates };
        memoryAnnouncements.set(id, merged);
        announcementsLastLoaded = Date.now();
        announcementsRevision = Date.now();

        if (rtdb) {
            try {
                await rtdb.ref(`announcements/${id}`).update(updates);
            } catch (e) {}
        }
        res.json({ success: true, data: merged });
    } catch (e) {
        res.status(500).json({ error: e.message });
    }
});

app.delete('/api/admin/announcements/:id', verifyAdmin, async (req, res) => {
    try {
        const id = req.params.id;
        memoryAnnouncements.delete(id);
        announcementsLastLoaded = Date.now();
        announcementsRevision = Date.now();

        if (rtdb) {
            try {
                await rtdb.ref(`announcements/${id}`).remove();
            } catch (e) {}
        }
        res.json({ success: true, id });
    } catch (e) {
        res.status(500).json({ error: e.message });
    }
});

app.post('/api/admin/announcements/:id/toggle', verifyAdmin, async (req, res) => {
    try {
        const id = req.params.id;
        if (memoryAnnouncements.size === 0) {
            await loadAnnouncementsFromFirestore(true);
        }
        let inMem = memoryAnnouncements.get(id);
        if (!inMem && rtdb) {
            const snap = await rtdb.ref(`announcements/${id}`).once('value');
            if (snap.exists()) {
                inMem = { id, ...snap.val() };
                memoryAnnouncements.set(id, inMem);
            }
        }
        if (!inMem) {
            return res.status(404).json({ error: 'Announcement not found' });
        }
        const newActive = !inMem.active;
        inMem.active = newActive;
        const nowIso = new Date().toISOString();
        if (newActive) {
            inMem.activeUpdatedAt = nowIso;
        }
        memoryAnnouncements.set(id, inMem);
        announcementsLastLoaded = Date.now();
        announcementsRevision = Date.now();

        if (rtdb) {
            try {
                const rtdbUpdate = { active: newActive };
                if (newActive) rtdbUpdate.activeUpdatedAt = nowIso;
                await rtdb.ref(`announcements/${id}`).update(rtdbUpdate);
            } catch (e) {}
        }
        res.json({ success: true, id, active: newActive, activeUpdatedAt: inMem.activeUpdatedAt });
    } catch (e) {
        res.status(500).json({ error: e.message });
    }
});

// Public endpoint for frontend to fetch active announcements (cached in memory)
app.get('/api/announcements/active', async (req, res) => {
    try {
        res.set('Cache-Control', 'no-cache, no-store, must-revalidate');
        const all = await loadAnnouncementsFromFirestore(false);
        const nowIso = new Date().toISOString();
        const announcements = [];
        all.forEach(data => {
            if (data.active === true && data.startAt <= nowIso && data.endAt >= nowIso) {
                announcements.push(data);
            }
        });
        res.json({ announcements, revision: announcementsRevision });
    } catch (e) {
        res.status(500).json({ error: e.message });
    }
});

// Roblox avatar headshot lookup endpoint (resolves any username to real Roblox avatar headshot)
const robloxAvatarMemoryCache = new Map();
app.get('/api/roblox-avatar', async (req, res) => {
    try {
        const username = String(req.query.username || '').trim();
        if (!username) {
            return res.status(400).json({ success: false, error: 'Username required' });
        }
        const cacheKey = username.toLowerCase();
        const cached = robloxAvatarMemoryCache.get(cacheKey);
        if (cached && (Date.now() - cached.time < 3600 * 1000 * 12)) {
            return res.json({ success: true, avatar: cached.avatar, userId: cached.userId, username: cached.username });
        }

        // 1. Resolve username to userId via Roblox API
        const uRes = await fetch('https://users.roblox.com/v1/usernames/users', {
            method: 'POST',
            headers: { 'Content-Type': 'application/json' },
            body: JSON.stringify({ usernames: [username], excludeBannedUsers: false })
        });
        const uData = await uRes.json().catch(() => ({}));
        const user = uData && Array.isArray(uData.data) && uData.data[0];
        if (!user || !user.id) {
            return res.json({ success: false, error: 'User not found on Roblox' });
        }

        // 2. Resolve userId to avatar headshot
        const tRes = await fetch(`https://thumbnails.roblox.com/v1/users/avatar-headshot?userIds=${user.id}&size=150x150&format=Png&isCircular=false`);
        const tData = await tRes.json().catch(() => ({}));
        const thumb = tData && Array.isArray(tData.data) && tData.data[0];
        const avatarUrl = thumb && thumb.imageUrl ? thumb.imageUrl : null;
        if (avatarUrl) {
            robloxAvatarMemoryCache.set(cacheKey, { avatar: avatarUrl, userId: user.id, username: user.name, time: Date.now() });
            return res.json({ success: true, avatar: avatarUrl, userId: user.id, username: user.name });
        }
        return res.json({ success: false, error: 'Thumbnail not available' });
    } catch (err) {
        return res.status(500).json({ success: false, error: err.message });
    }
});

// ============================================================
// FEATURES & WHAT'S NEW NOTICE (KEY PAGE & ADMIN)
// ============================================================

// Public: Get current features update notice
app.get('/api/features-notice', async (req, res) => {
    try {
        const notice = await loadFeaturesNoticeFromFirestore(false);
        const copy = JSON.parse(JSON.stringify(notice || DEFAULT_FEATURES_NOTICE));
        if (copy.poll && copy.poll.enabled) {
            try {
                const voterIp = normalizeIp(getClientIp(req));
                const verifiedUser = await verifyUserToken(req, false).catch(() => null);
                const voterKey = verifiedUser?.uid || ('ip_' + crypto.createHash('sha256').update(voterIp).digest('hex').slice(0, 20));
                if (pollVotersCache.has(voterKey)) {
                    copy.poll.userVotedOption = pollVotersCache.get(voterKey);
                } else if (rtdb) {
                    const snap = await rtdb.ref(`featuresNotice/poll/voters/${voterKey}`).once('value').catch(() => null);
                    if (snap && snap.exists()) {
                        const votedOpt = snap.val()?.optionId;
                        if (votedOpt) {
                            pollVotersCache.set(voterKey, votedOpt);
                            copy.poll.userVotedOption = votedOpt;
                        }
                    }
                }
            } catch (e) {}
        }
        res.json(copy);
    } catch (e) {
        res.status(500).json({ error: e.message });
    }
});

// Admin: Get features notice details
app.get('/api/admin/features-notice', verifyAdmin, async (req, res) => {
    try {
        const notice = await loadFeaturesNoticeFromFirestore(false);
        res.json({ success: true, notice: notice || DEFAULT_FEATURES_NOTICE });
    } catch (e) {
        res.status(500).json({ error: e.message });
    }
});

// Admin: Save / Publish features notice configuration (including poll)
app.post('/api/admin/features-notice', verifyAdmin, async (req, res) => {
    try {
        const { title, badge, subtitle, items, active, poll, displayMode, resetPollVotes } = req.body || {};
        const current = await loadFeaturesNoticeFromFirestore(false);
        const effectiveMode = displayMode || (poll?.enabled ? 'poll' : (current.displayMode || 'features'));
        let updatedPoll = current.poll || DEFAULT_FEATURES_NOTICE.poll;
        if (poll !== undefined) {
            updatedPoll = {
                ...DEFAULT_FEATURES_NOTICE.poll,
                ...(current.poll || {}),
                ...poll,
                enabled: effectiveMode === 'poll',
                options: Array.isArray(poll.options) ? poll.options : (current.poll?.options || DEFAULT_FEATURES_NOTICE.poll.options)
            };
            if (resetPollVotes) {
                updatedPoll.totalVotes = 0;
                updatedPoll.options = updatedPoll.options.map(opt => ({ ...opt, votes: 0 }));
                pollVotersCache.clear();
                if (rtdb) {
                    try { await rtdb.ref('featuresNotice/poll/voters').remove(); } catch (e) {}
                }
            }
        } else {
            updatedPoll = {
                ...updatedPoll,
                enabled: effectiveMode === 'poll'
            };
        }
        const updated = {
            ...current,
            displayMode: effectiveMode,
            title: title !== undefined ? String(title).trim() : current.title,
            badge: badge !== undefined ? String(badge).trim() : current.badge,
            subtitle: subtitle !== undefined ? String(subtitle).trim() : current.subtitle,
            items: Array.isArray(items) ? items : current.items,
            active: active !== undefined ? !!active : current.active,
            poll: updatedPoll,
            version: (parseInt(current.version, 10) || 0) + 1,
            updatedAt: new Date().toISOString()
        };
        cachedFeaturesNotice = updated;
        featuresNoticeLastLoaded = Date.now();

        if (rtdb) {
            try {
                await rtdb.ref('featuresNotice').set(updated);
            } catch (e) {
                console.warn("RTDB save features notice warning:", e.message);
            }
        }
        res.json({ success: true, notice: updated });
    } catch (e) {
        res.status(500).json({ error: e.message });
    }
});

// Public: Submit vote on community poll (Single vote per user)
app.post('/api/features-notice/vote', async (req, res) => {
    try {
        const { optionId } = req.body || {};
        if (!optionId) return res.status(400).json({ success: false, error: 'Option ID is required.' });
        const notice = await loadFeaturesNoticeFromFirestore(false);
        const isPollActive = notice && notice.poll && (notice.poll.enabled || notice.displayMode === 'poll');
        if (!isPollActive) {
            return res.status(400).json({ success: false, error: 'No active poll is currently open.' });
        }
        const voterIp = normalizeIp(getClientIp(req));
        const verifiedUser = await verifyUserToken(req, false).catch(() => null);
        const voterKey = verifiedUser?.uid || ('ip_' + crypto.createHash('sha256').update(voterIp).digest('hex').slice(0, 20));

        if (pollVotersCache.has(voterKey)) {
            return res.status(400).json({ success: false, error: 'You have already voted in this poll.', userVotedOption: pollVotersCache.get(voterKey) });
        }

        if (rtdb) {
            try {
                const snap = await rtdb.ref(`featuresNotice/poll/voters/${voterKey}`).once('value');
                if (snap.exists()) {
                    const votedOpt = snap.val()?.optionId || true;
                    pollVotersCache.set(voterKey, votedOpt);
                    return res.status(400).json({ success: false, error: 'You have already voted in this poll.', userVotedOption: votedOpt });
                }
            } catch (err) {}
        }

        const poll = notice.poll;
        const opt = (poll.options || []).find(o => o.id === optionId);
        if (!opt) return res.status(400).json({ success: false, error: 'Option not found in poll.' });

        opt.votes = (opt.votes || 0) + 1;
        poll.totalVotes = (poll.totalVotes || 0) + 1;
        pollVotersCache.set(voterKey, optionId);
        cachedFeaturesNotice = notice;

        if (rtdb) {
            try {
                await rtdb.ref('featuresNotice/poll').update({
                    options: poll.options,
                    totalVotes: poll.totalVotes
                });
                await rtdb.ref(`featuresNotice/poll/voters/${voterKey}`).set({
                    optionId,
                    votedAt: Date.now()
                });
            } catch (err) {
                console.warn("RTDB vote update warning:", err.message);
            }
        }
        res.json({ success: true, poll, userVotedOption: optionId });
    } catch (e) {
        res.status(500).json({ success: false, error: e.message });
    }
});

// Admin: Start / Stop (Toggle Active) features notice
app.post('/api/admin/features-notice/toggle', verifyAdmin, async (req, res) => {
    try {
        const current = await loadFeaturesNoticeFromFirestore(false);
        const newActive = !current.active;
        current.active = newActive;
        current.updatedAt = new Date().toISOString();
        if (newActive) {
            current.version = (parseInt(current.version, 10) || 0) + 1;
        }
        cachedFeaturesNotice = current;
        featuresNoticeLastLoaded = Date.now();

        if (rtdb) {
            try {
                const rtdbUpdate = { active: newActive, updatedAt: current.updatedAt };
                if (newActive) rtdbUpdate.version = current.version;
                await rtdb.ref('featuresNotice').update(rtdbUpdate);
            } catch (e) {
                console.warn("RTDB toggle features notice warning:", e.message);
            }
        }
        res.json({ success: true, active: newActive, notice: current });
    } catch (e) {
        res.status(500).json({ error: e.message });
    }
});

// ============================================================
// SUPPORT: BUG REPORTS & FEATURE SUGGESTIONS
// ============================================================
function todayKey() {
    return new Date().toISOString().slice(0, 10);
}

// Support replies are routed to the access key that created the report. Only
// this one-way channel is persisted; the user's raw site key is never stored in
// a support document or RTDB reply.
function supportKeyChannel(key) {
    const cleanKey = String(key || '').trim().toUpperCase();
    return cleanKey ? crypto.createHash('sha256').update(`support-reply:${cleanKey}`).digest('hex') : '';
}

function isUsableSupportKey(keyData) {
    if (!keyData || isKeyBlocked(keyData)) return false;
    return !keyData.expiresAt || Number(keyData.expiresAt) <= 0 || Number(keyData.expiresAt) > Date.now();
}

// Reports created before key-channel routing did not record their key. Resolve
// the best active key belonging to that identity once, then persist the channel
// so every later "Reply Again" goes to the same key.
function resolveLegacySupportKeyChannel(report) {
    const userId = String(report?.userId || report?.googleUid || '').trim();
    const email = String(report?.email || '').trim().toLowerCase();
    const matches = [];
    for (const [key, keyData] of memoryKeys.entries()) {
        if (!isUsableSupportKey(keyData)) continue;
        const usedBy = Array.isArray(keyData.usedBy) ? keyData.usedBy.map(value => String(value)) : [];
        const members = getKeyAccountUsers(keyData);
        const identityMatch =
            (userId && (keyData.userId === userId || keyData.googleUid === userId || usedBy.includes(userId))) ||
            (email && (
                String(keyData.googleEmail || keyData.boundEmail || '').toLowerCase() === email ||
                usedBy.includes(`email:${email}`) ||
                members.some(member => member.uid === userId || String(member.email || '').toLowerCase() === email)
            ));
        if (identityMatch) matches.push({ key, lastSeen: Number(keyData.lastSeen || keyData.updatedAt || keyData.createdAt || 0) });
    }
    matches.sort((a, b) => b.lastSeen - a.lastSeen);
    return matches.length ? supportKeyChannel(matches[0].key) : '';
}

// Firestore free tier: /api/support/mine is polled by every open tab and used
// to cost 1–3 queries per call. Memoise the merged answer per identity for a
// minute, and drop it as soon as a report is submitted or an admin touches one.
const supportMineCache = new Map();
const SUPPORT_MINE_TTL_MS = 5 * 60 * 1000;
function invalidateSupportMine() { supportMineCache.clear(); }
function rememberSupportMine(cacheKey, value) {
    if (supportMineCache.size > 200) supportMineCache.clear();
    supportMineCache.set(cacheKey, { value, expiresAt: Date.now() + SUPPORT_MINE_TTL_MS });
}

// Public: submit a bug report or feature suggestion (stored 100% in Firestore only)
app.post('/api/support/submit', rateLimit('claim'), async (req, res) => {
    try {
        let { userId, type, message, email, accessKey } = req.body || {};
        const kind = (type === 'suggestion') ? 'suggestion' : 'bug';
        const verifiedUser = await verifyUserToken(req, false);
        const googleUser = verifiedUser && verifiedUser.email_verified && verifiedUser.email && verifiedUser.firebase?.sign_in_provider !== 'anonymous';
        if (kind === 'suggestion' && !googleUser) return res.status(401).json({ success: false, error: 'Sign in with Google to send a suggestion.' });
        userId = verifiedUser?.uid || ('guest_' + crypto.createHash('sha256').update(normalizeIp(getClientIp(req))).digest('hex'));
        if (googleUser) email = verifiedUser.email;
        if (!userId || typeof userId !== 'string' || userId.length > 128 || !/^[a-zA-Z0-9_-]+$/.test(userId)) {
            return res.status(400).json({ success: false, error: 'Invalid userId.' });
        }
        const text = String(message || '').trim();
        if (text.length < 5 || text.length > 2000) {
            return res.status(400).json({ success: false, error: 'Message must be between 5 and 2000 characters.' });
        }
        const emailClean = email ? String(email).trim().toLowerCase().slice(0, 160) : '';
        const cleanAccessKey = String(accessKey || '').trim().toUpperCase();
        if (!cleanAccessKey || cleanAccessKey.length > 64 || !/^[A-Z0-9-]+$/.test(cleanAccessKey)) {
            return res.status(401).json({ success: false, error: 'Your access key session is missing. Please unlock the site again.' });
        }
        const supportAccessKey = await getKeyFromStorage(cleanAccessKey);
        if (!isUsableSupportKey(supportAccessKey)) {
            return res.status(403).json({ success: false, error: 'Your access key is expired or unavailable. Please unlock the site again.' });
        }
        const keyChannel = supportKeyChannel(cleanAccessKey);
        const day = todayKey();
        const norm = text.toLowerCase().replace(/\s+/g, ' ');

        const supportId = 'sup_' + Date.now() + '_' + Math.random().toString(36).substring(2, 8);

        const doc = {
            id: supportId,
            userId,
            type: kind,
            message: text,
            normalizedMessage: norm,
            email: emailClean,
            googleUid: googleUser ? verifiedUser.uid : null,
            supportKeyChannel: keyChannel,
            authProvider: googleUser ? 'google' : 'anonymous',
            status: 'pending',
            unique: true,
            keyIssued: false,
            issuedKey: null,
            createdAt: Date.now(),
            createdAtIso: new Date().toISOString(),
            dayKey: day
        };

        // 100% Firestore store for support reports/suggestions
        if (!db) return res.status(503).json({ error: 'Support storage is unavailable. Please try again.' });
        // The same login key/device can submit once per rolling 24 hours.
        const quotaIdentity = `access-key:${keyChannel}`;
        const accepted = await saveDailySubmission(db, quotaIdentity, doc);
        if (!accepted) return res.status(429).json({ error: 'You can send one bug report or suggestion every 24 hours.' });
        invalidateSupportMine();
        const legacyEmail = googleUser ? String(verifiedUser.email || '').trim() : '';
        const ownSnaps = await Promise.all([
            db.collection('supportRequests').where('userId', '==', userId).get(),
            ...(googleUser ? [db.collection('supportRequests').where('email', '==', emailClean).get()] : []),
            ...(googleUser && legacyEmail !== emailClean ? [db.collection('supportRequests').where('email', '==', legacyEmail).get()] : [])
        ]);
        const ownRecordsById = new Map();
        ownSnaps.forEach((snap, index) => snap.forEach(item => { if (index === 0 || item.data().authProvider === 'google') ownRecordsById.set(item.id, { id: item.id, data: item.data() }); }));
        const ownRecords = [...ownRecordsById.values()];
        const oldIds = removableOldSubmissionIds(ownRecords, 5);
        if (oldIds.length) {
            const cleanup = db.batch();
            oldIds.forEach(id => cleanup.delete(db.collection('supportRequests').doc(id)));
            await cleanup.commit();
        }

        let note = '';
        if (kind === 'suggestion') {
            note = 'Thanks! Your suggestion has been submitted. If approved, you will get a FREE 24-hour key.';
            note += emailClean
                ? ' We will contact you at ' + emailClean + ' if approved.'
                : ' Add your email next time so we can send you the reward key if approved.';
        } else {
            note = 'Thanks for the bug report! Our team will review it soon.';
            if (emailClean) note += ' We will contact you at ' + emailClean + ' if needed.';
        }

        res.json({ success: true, id: supportId, unique: true, message: note });
    } catch (e) {
        console.error('Support submit error:', e.message);
        res.status(500).json({ success: false, error: 'Server error. Please try again.' });
    }
});

// Public: view my own submissions (direct from Firestore)
app.get('/api/support/mine', async (req, res) => {
    try {
        const verifiedUser = await verifyUserToken(req, false);
        const userId = verifiedUser?.uid || ('guest_' + crypto.createHash('sha256').update(normalizeIp(getClientIp(req))).digest('hex'));
        
        if (!db) return res.json({ requests: [] });
        const googleEmail = verifiedUser?.email_verified && verifiedUser.email && verifiedUser.firebase?.sign_in_provider !== 'anonymous' ? verifiedUser.email.trim().toLowerCase() : '';
        const legacyEmail = googleEmail ? verifiedUser.email.trim() : '';
        const cacheKey = `${userId}|${googleEmail}|${legacyEmail}`;
        const hit = supportMineCache.get(cacheKey);
        if (hit && hit.expiresAt > Date.now()) return res.json(hit.value);
        const snaps = await Promise.all([
            db.collection('supportRequests').where('userId', '==', userId).get(),
            ...(googleEmail ? [db.collection('supportRequests').where('email', '==', googleEmail).get()] : []),
            ...(legacyEmail !== googleEmail ? [db.collection('supportRequests').where('email', '==', legacyEmail).get()] : [])
        ]);
        const own = new Map();
        snaps.forEach((snap, index) => snap.forEach(docSnap => { if (index === 0 || docSnap.data().authProvider === 'google') own.set(docSnap.id, docSnap.data()); }));
        const requests = [...own.values()];
        const payload = { requests: latestSubmissions(requests) };
        rememberSupportMine(cacheKey, payload);
        res.json(payload);
    } catch (e) {
        res.status(500).json({ success: false, error: e.message });
    }
});

// Admin: list all support requests (direct from Firestore)
app.get('/api/admin/support', verifyAdmin, rateLimit('admin'), async (req, res) => {
    try {
        if (!db) return res.json({ requests: [] });
        const snap = await db.collection('supportRequests').get();
        const requests = [];
        snap.forEach(docSnap => {
            requests.push({ id: docSnap.id, ...docSnap.data() });
        });
        requests.sort((a, b) => (Number(b.pinned) - Number(a.pinned)) || ((b.createdAt || 0) - (a.createdAt || 0)));
        res.json({ requests });
    } catch (e) {
        res.status(500).json({ error: e.message });
    }
});

// Admin: approve / reject a request (approve issues a FREE 24h key to that user)
app.post('/api/admin/support/:id/action', verifyAdmin, rateLimit('admin'), async (req, res) => {
    try {
        const supportId = req.params.id;
        const { action } = req.body || {};
        if (!db) return res.status(503).json({ error: 'Firestore database not connected.' });
        invalidateSupportMine();

        const docRef = db.collection('supportRequests').doc(supportId);
        const docSnap = await docRef.get();
        if (!docSnap.exists) return res.status(404).json({ error: 'Request not found' });
        const data = docSnap.data();

        if (data.status === 'approved' && action === 'approve') {
            return res.json({ success: true, status: 'approved', key: data.rewardKey || data.issuedKey || null, expiresAt: data.issuedExpiresAt || 0, alreadyProcessed: true });
        }

        if (action === 'reject') {
            const updates = { status: 'rejected', resolvedAt: Date.now() };
            await docRef.update(updates);
            return res.json({ success: true, status: 'rejected' });
        }

        if (action === 'approve') {
            const now = Date.now();
            const rewardMs = 24 * 60 * 60 * 1000;
            let existing = null;
            if (data.type === 'suggestion' && data.googleUid) {
                for (const candidate of memoryKeys.values()) {
                    const linked = candidate.googleUid === data.googleUid || (data.email && candidate.googleEmail && candidate.googleEmail.toLowerCase() === data.email.toLowerCase());
                    const active = !candidate.revoked && (!candidate.expiresAt || candidate.expiresAt === 0 || candidate.expiresAt > now);
                    if (linked && active && (!existing || (candidate.expiresAt || Infinity) > (existing.expiresAt || Infinity))) existing = candidate;
                }
            }
            if (existing) {
                const expiresAt = existing.expiresAt === 0 ? 0 : Math.max(now, existing.expiresAt) + rewardMs;
                await updateKeyInStorage(existing.key, { expiresAt, lastRewardAt: now, lastRewardSupportId: supportId });
                const updates = { status: 'approved', keyIssued: false, rewardType: 'extended', rewardKey: existing.key, issuedKey: existing.key, issuedExpiresAt: expiresAt, resolvedAt: now };
                await docRef.update(updates);
                return res.json({ success: true, status: 'approved', extended: true, key: existing.key, expiresAt });
            }

            // No active account key exists: create one already bound to the account.
            const keyString = [1,2,3].map(() => crypto.randomBytes(2).toString('hex').toUpperCase()).join('-');
            const expiresAt = now + rewardMs;
            const newKey = {
                key: keyString,
                userId: data.googleUid || data.userId,
                googleUid: data.googleUid || null,
                googleEmail: data.email || '',
                authProvider: data.googleUid ? 'google' : 'anonymous',
                createdAt: now,
                expiresAt,
                revoked: false,
                adminCreated: true,
                provider: 'admin',
                maxUsers: 1,
                usedBy: [],
                usedUsers: 0,
                usedIps: [],
                ipCheck: false,
                tier: 'none',
                note: `Reward for approved ${data.type} (${data.userId})`,
                ip: '-',
                country: '-'
            };
            await saveKeyToStorage(keyString, newKey);
            const updates = { status: 'approved', keyIssued: true, issuedKey: keyString, issuedExpiresAt: expiresAt, resolvedAt: now };
            await docRef.update(updates);
            return res.json({ success: true, status: 'approved', key: keyString, expiresAt });
        }

        return res.status(400).json({ error: 'Invalid action. Use approve or reject.' });
    } catch (e) {
        res.status(500).json({ error: e.message });
    }
});

app.post('/api/admin/support/:id/pin', verifyAdmin, rateLimit('admin'), async (req, res) => {
    try {
        if (!db) return res.status(503).json({ error: 'Firestore database not connected.' });
        const refDoc = db.collection('supportRequests').doc(req.params.id);
        const snap = await refDoc.get();
        if (!snap.exists) return res.status(404).json({ error: 'Request not found' });
        const pinned = req.body && typeof req.body.pinned === 'boolean' ? req.body.pinned : !snap.data().pinned;
        await refDoc.update({ pinned, pinnedAt: pinned ? Date.now() : null });
        invalidateSupportMine();
        res.json({ success: true, pinned });
    } catch (e) { res.status(500).json({ error: e.message }); }
});

app.delete('/api/admin/support/:id', verifyAdmin, rateLimit('admin'), async (req, res) => {
    try {
        if (!db) return res.status(503).json({ error: 'Firestore database not connected.' });
        await db.collection('supportRequests').doc(req.params.id).delete();
        if (rtdb) await rtdb.ref(`support_replies/${req.params.id}`).remove().catch(() => {});
        invalidateSupportMine();
        res.json({ success: true });
    } catch (e) { res.status(500).json({ error: e.message }); }
});

app.delete('/api/admin/support', verifyAdmin, rateLimit('admin'), async (req, res) => {
    try {
        if (!db) return res.status(503).json({ error: 'Firestore database not connected.' });
        const snap = await db.collection('supportRequests').get();
        let batch = db.batch();
        let count = 0;
        for (const docSnap of snap.docs) {
            batch.delete(docSnap.ref);
            count++;
            if (count % 400 === 0) { await batch.commit(); batch = db.batch(); }
        }
        if (count % 400 !== 0) await batch.commit();
        if (rtdb) await rtdb.ref('support_replies').remove().catch(() => {});
        invalidateSupportMine();
        res.json({ success: true, deleted: count });
    } catch (e) { res.status(500).json({ error: e.message }); }
});

// Admin: Reply to a bug report or suggestion
app.post('/api/admin/support/:id/reply', verifyAdmin, rateLimit('admin'), async (req, res) => {
    try {
        const supportId = req.params.id;
        const { username, message } = req.body || {};
        const cleanUser = String(username || '').trim();
        const cleanMsg = String(message || '').trim();

        if (!cleanUser) {
            return res.status(400).json({ success: false, error: 'Roblox Username is required for reply profile.' });
        }
        if (!cleanMsg) {
            return res.status(400).json({ success: false, error: 'Reply message cannot be empty.' });
        }
        if (!db) return res.status(503).json({ success: false, error: 'Firestore database not connected.' });

        let docRef = db.collection('supportRequests').doc(supportId);
        let docSnap = await docRef.get();
        if (!docSnap.exists) {
            const qSnap = await db.collection('supportRequests').where('id', '==', supportId).limit(1).get();
            if (!qSnap.empty) {
                docSnap = qSnap.docs[0];
                docRef = docSnap.ref;
            }
        }
        if (!docSnap || !docSnap.exists) return res.status(404).json({ success: false, error: 'Support request not found.' });

        const data = docSnap.data() || {};
        const isBug = data.type === 'bug';
        const replyTitle = isBug ? 'Bug Replay' : 'Suggestion Replay';
        const replyVersion = Math.max(0, Number(data.replyVersion || data.reply?.replyVersion || 0)) + 1;
        const keyChannel = String(data.supportKeyChannel || '').trim() || resolveLegacySupportKeyChannel(data);

        const replyObj = {
            title: replyTitle,
            username: cleanUser,
            message: cleanMsg,
            repliedAt: Date.now(),
            replyVersion
        };

        const updates = {
            reply: replyObj,
            replied: true,
            replyAt: replyObj.repliedAt,
            replyVersion,
            replyCount: replyVersion
        };
        if (keyChannel && !data.supportKeyChannel) updates.supportKeyChannel = keyChannel;
        await docRef.update(updates);

        if (rtdb) {
            try {
                await rtdb.ref(`support_replies/${supportId}`).set({
                    supportId,
                    userId: data.userId || '',
                    googleUid: data.googleUid || '',
                    email: data.email || '',
                    keyChannel,
                    type: data.type || (isBug ? 'bug' : 'suggestion'),
                    ...replyObj
                });
            } catch (err) {
                console.warn('RTDB support reply save warning:', err.message);
            }
        }

        invalidateSupportMine();
        res.json({ success: true, reply: replyObj });
    } catch (e) {
        res.status(500).json({ success: false, error: e.message });
    }
});

// Public: Get support replies for the verified identity or locally submitted IDs.
app.get('/api/support/my-replies', async (req, res) => {
    try {
        const verifiedUser = await verifyUserToken(req, false).catch(() => null);
        const userId = verifiedUser?.uid || ('guest_' + crypto.createHash('sha256').update(normalizeIp(getClientIp(req))).digest('hex'));
        const googleEmail = verifiedUser?.email_verified && verifiedUser.email && verifiedUser.firebase?.sign_in_provider !== 'anonymous' ? verifiedUser.email.trim().toLowerCase() : '';
        const submittedIds = req.query.ids ? String(req.query.ids).split(',').map(s => s.trim()).filter(Boolean) : [];
        const requestKey = String(req.get('x-access-key') || '').trim().toUpperCase();
        const requestKeyChannel = requestKey && requestKey.length <= 64 && /^[A-Z0-9-]+$/.test(requestKey)
            ? supportKeyChannel(requestKey)
            : '';

        const repliesMap = new Map();
        let rtdbChecked = false;

        // 1. Check RTDB for immediate replies if available
        if (rtdb) {
            try {
                const rSnap = await rtdb.ref('support_replies').once('value');
                rtdbChecked = true;
                if (rSnap.exists()) {
                    const val = rSnap.val() || {};
                    Object.entries(val).forEach(([k, item]) => {
                        if (!item) return;
                        const sId = item.supportId || k;
                        const matchesId = submittedIds.includes(sId) || submittedIds.includes(k);
                        const matchesUser = (item.userId && item.userId === userId) || (item.googleUid && verifiedUser?.uid && item.googleUid === verifiedUser.uid);
                        const matchesEmail = googleEmail && item.email && item.email.toLowerCase() === googleEmail;
                        // Resolve already-sent replies from before key routing
                        // without requiring the admin to press Reply Again once
                        // more. This is memory-only and adds no Firestore reads.
                        const routedKeyChannel = String(item.keyChannel || '').trim() || resolveLegacySupportKeyChannel(item);
                        const hasKeyChannel = !!routedKeyChannel;
                        const matchesKey = !!requestKeyChannel && routedKeyChannel === requestKeyChannel;

                        // Key-routed replies must only reach the browser using
                        // that exact access key. Identity/ID matching remains a
                        // compatibility fallback for old, un-routed replies.
                        if ((hasKeyChannel && matchesKey) || (!hasKeyChannel && (matchesId || matchesUser || matchesEmail))) {
                            repliesMap.set(sId, {
                                id: sId,
                                type: item.type || 'bug',
                                title: item.title,
                                username: item.username,
                                message: item.message,
                                repliedAt: item.repliedAt,
                                replyVersion: item.replyVersion,
                                repliedBy: item.repliedBy
                            });
                        }
                    });
                }
            } catch (err) {}
        }

        // 2. Firestore is only a fallback when RTDB is unavailable. Normal
        // reply polling therefore consumes no Firestore document reads.
        if (db && !rtdbChecked) {
            const snaps = await Promise.all([
                db.collection('supportRequests').where('userId', '==', userId).get(),
                ...(googleEmail ? [db.collection('supportRequests').where('email', '==', googleEmail).get()] : [])
            ]);

            snaps.forEach(snap => snap.forEach(docSnap => {
                const d = docSnap.data();
                const hasKeyChannel = !!String(d?.supportKeyChannel || '').trim();
                if (d && d.reply && ((!hasKeyChannel && (d.userId === userId || (googleEmail && String(d.email || '').toLowerCase() === googleEmail))) || (hasKeyChannel && d.supportKeyChannel === requestKeyChannel))) {
                    repliesMap.set(docSnap.id, { id: docSnap.id, type: d.type, ...d.reply });
                }
            }));

            if (submittedIds.length) {
                for (const sId of submittedIds.slice(0, 15)) {
                    if (!repliesMap.has(sId)) {
                        try {
                            const sDoc = await db.collection('supportRequests').doc(sId).get();
                            if (sDoc.exists) {
                                const d = sDoc.data();
                                const hasKeyChannel = !!String(d?.supportKeyChannel || '').trim();
                                if (d && d.reply && ((!hasKeyChannel) || (hasKeyChannel && d.supportKeyChannel === requestKeyChannel))) {
                                    repliesMap.set(sId, { id: sId, type: d.type, ...d.reply });
                                }
                            }
                        } catch (e) {}
                    }
                }
            }

        }

        res.json({ replies: [...repliesMap.values()] });
    } catch (e) {
        res.status(500).json({ error: e.message });
    }
});

// Background Auto-Purge job: runs every 6 hours to clean expired keys > 2 days (48h) (RTDB + Firestore)
setInterval(async () => {
    try {
        const now = Date.now();
        const twoDays = 2 * 24 * 3600000;
        const cutoff = now - twoDays;

        const toDelete = [];
        for (const [key, data] of memoryKeys.entries()) {
            if (data.expiresAt && data.expiresAt > 0 && data.expiresAt < cutoff) {
                toDelete.push(key);
            }
        }

        if (toDelete.length > 0) {
            // 1. Delete from RTDB
            if (rtdb) {
                const rtdbUpdates = {};
                toDelete.forEach(k => {
                    rtdbUpdates[`keys/${k}`] = null;
                });
                try {
                    await rtdb.ref().update(rtdbUpdates);
                } catch (e) {
                    console.warn("[Auto-Purge RTDB Error]:", e.message);
                }
            }
            console.log(`[Auto-Purge Job] Removed ${toDelete.length} keys expired more than 2 days ago from RTDB.`);
        }

        toDelete.forEach(k => memoryKeys.delete(k));
    } catch (err) {
        console.warn("[Auto-Purge Job Error]:", err.message);
    }
}, 6 * 60 * 60 * 1000);

// ============================================================
// STORE / CATALOG CONFIGURATION (RTDB-backed)
// ============================================================
const DEFAULT_STORE_CONFIG = {
    activeBannerId: "gold-crown-ozymandias",
    avatarItems: [
        {
            id: "gold-crown-ozymandias",
            name: "Gold Crown of Ozymandias",
            creator: "Roblox",
            verified: true,
            tagline: "Custom Player Tag",
            badgeText: "2 days left",
            imageUrl: "https://images.rbxcdn.com/192a7bd92c19b511.gif",
            overlayImageUrl: "",
            bannerImageUrl: "",
            bannerBgColor: "#e9ebed",
            bannerCropX: 50,
            bannerCropY: 50,
            bannerScale: 100,
            bannerFit: "cover",
            bannerHeight: 230,
            bannerWidth: 100,
            bannerAlign: "center",
            bannerOverlayColor: "#000000",
            bannerOverlayOpacity: 0,
            bannerLeftDarkness: 55,
            bannerRightDarkness: 20,
            bannerDarknessSpread: 34,
            bannerFilterHue: 0,
            imageOffsetX: 0,
            imageOffsetY: 0,
            imageScale: 100,
            imageAlign: "center",
            titleColor: "#191b1d",
            subtitleColor: "#4b5563",
            titleFontSize: 24,
            subtitleFontSize: 12,
            textOffsetX: 0,
            textOffsetY: 0,
            textAlign: "left",
            borderRadius: 16,
            robux: 24000,
            originalRobux: 22500,
            bonusText: "+ 1,500 more",
            priceUsd: "$199.99",
            tiers: [
                { id: "t1", robux: 24000, originalRobux: 22500, bonusText: "+ 1,500 more", priceUsd: "$199.99", enabled: true },
                { id: "t2", robux: 11000, originalRobux: 10000, bonusText: "+ 1,000 more", priceUsd: "$99.99", enabled: true },
                { id: "t3", robux: 5250, originalRobux: 4500, bonusText: "+ 750 more", priceUsd: "$49.99", enabled: true },
                { id: "t4", robux: 3625, originalRobux: 3150, bonusText: "+ 475 more", priceUsd: "$34.99", enabled: true },
                { id: "t5", robux: 2000, originalRobux: 1700, bonusText: "+ 300 more", priceUsd: "$19.99", enabled: true }
            ],
            enabled: true
        }
    ],
    packages: [
        { id: "pkg-11000", robux: 11000, originalRobux: 10000, priceUsd: "$99.99", bonusText: "", featured: false, forYou: false, enabled: true },
        { id: "pkg-5250", robux: 5250, originalRobux: 4500, priceUsd: "$49.99", bonusText: "", featured: false, forYou: false, enabled: true },
        { id: "pkg-3625", robux: 3625, originalRobux: 3150, priceUsd: "$34.99", bonusText: "", featured: false, forYou: false, enabled: true },
        { id: "pkg-2000", robux: 2000, originalRobux: 1700, priceUsd: "$19.99", bonusText: "", featured: false, forYou: false, enabled: true },
        { id: "pkg-1500", robux: 1500, originalRobux: 1200, priceUsd: "$14.99", bonusText: "", featured: false, forYou: false, enabled: true },
        { id: "pkg-1000", robux: 1000, originalRobux: 800, priceUsd: "$9.99", bonusText: "+ 200 more", featured: true, forYou: true, enabled: true },
        { id: "pkg-500", robux: 500, originalRobux: 400, priceUsd: "$4.99", bonusText: "", featured: false, forYou: false, enabled: true }
    ],
    sectionTitles: {
        avatarSection: "Limited-time avatar items",
        packagesSection: "Robux packages"
    },
    updatedAt: Date.now()
};

// Public: Get current store catalog configuration with zero-bandwidth 304/notModified check
app.get('/api/store-config', async (req, res) => {
    try {
        // Never answer from a half-booted memory image: the published UI
        // must be visible on the very first request after a cold start.
        await settingsLoadPromise.catch(() => {});
        // The version query string is stable, so forbid every cache layer
        // (browser, CDN, Render's proxy) from replaying an older snapshot.
        res.set('Cache-Control', 'no-store, no-cache, must-revalidate, max-age=0');
        res.set('Pragma', 'no-cache');
        const clientVersion = req.query.v ? parseInt(req.query.v, 10) : null;
        const currentUpdated = memorySettings.storeConfigUpdatedAt || Date.now();
        const activeSource = memorySettings.storeConfigStorageSource || 'rtdb';

        // Zero-bandwidth check: if client already has latest version, return notModified
        if (clientVersion && clientVersion === currentUpdated) {
            return res.json({ 
                success: true, 
                notModified: true, 
                storageSource: activeSource,
                updatedAt: currentUpdated
            });
        }

        const config = memorySettings.storeConfig || DEFAULT_STORE_CONFIG;
        return res.json({ 
            success: true, 
            config, 
            updatedAt: currentUpdated,
            storageSource: activeSource 
        });
    } catch (e) {
        console.error('[Store Config GET Error]:', e.message);
        res.set('Cache-Control', 'no-store');
        return res.json({ 
            success: true, 
            config: DEFAULT_STORE_CONFIG, 
            updatedAt: Date.now(), 
            storageSource: 'rtdb' 
        });
    }
});

// Admin: Save updated store catalog configuration and select storage source (RTDB or Firestore)
app.post('/api/store-config', verifyAdmin, rateLimit('admin'), async (req, res) => {
    try {
        const body = req.body || {};
        const config = body.config ? body.config : body;
        const storageSource = (body.storageSource === 'firestore' || body.storageSource === 'rtdb') 
            ? body.storageSource 
            : (memorySettings.storeConfigStorageSource || 'rtdb');

        if (!config || typeof config !== 'object') {
            return res.status(400).json({ success: false, error: 'Invalid store config data.' });
        }
        config.updatedAt = Date.now();

        // Update in-memory cache for instant zero-lag serving
        memorySettings.storeConfig = config;
        memorySettings.storeConfigUpdatedAt = config.updatedAt;
        memorySettings.storeConfigStorageSource = storageSource;

        // Persist to selected database
        if (storageSource === 'firestore') {
            if (db) {
                await db.collection('settings').doc('storeConfig').set(config);
                await db.collection('settings').doc('activeStorageSource').set({ source: 'firestore', updatedAt: Date.now() });
            }
            if (rtdb) {
                // Record active source in RTDB too for sync
                rtdb.ref('settings/activeStorageSource').set({ source: 'firestore', updatedAt: Date.now() }).catch(() => {});
            }
            console.log('✅ Store Catalog Config saved to FIRESTORE');
        } else {
            // Realtime Database
            if (rtdb) {
                await rtdb.ref('settings/storeConfig').set(config);
                await rtdb.ref('settings/activeStorageSource').set({ source: 'rtdb', updatedAt: Date.now() });
            }
            if (db) {
                db.collection('settings').doc('activeStorageSource').set({ source: 'rtdb', updatedAt: Date.now() }).catch(() => {});
            }
            console.log('✅ Store Catalog Config saved to RTDB');
        }

        return res.json({ 
            success: true, 
            config, 
            storageSource, 
            updatedAt: config.updatedAt 
        });
    } catch (e) {
        console.error('[Store Config POST Error]:', e.message);
        return res.status(500).json({ success: false, error: e.message });
    }
});

// Store Domains: Get active store domains and gateway config
// Also issues the CSS style unlock token ONLY to Admin-approved Origins (never to clones).
app.get('/api/store-domains', async (req, res) => {
    try {
        await settingsLoadPromise;
        const stored = JSON.parse(JSON.stringify(memorySettings.storeDomains || DEFAULT_STORE_DOMAINS));
        const primaryStoreUrl = normalizeAdminHttpsUrl(stored.primaryStoreUrl, DEFAULT_STORE_DOMAINS.primaryStoreUrl);
        let keyGatewayUrl = normalizeAdminHttpsUrl(stored.keyGatewayUrl, DEFAULT_STORE_DOMAINS.keyGatewayUrl);
        const searchBackendUrl = normalizeTrustedUrl(stored.searchBackendUrl, TRUSTED_SEARCH_ORIGINS, DEFAULT_STORE_DOMAINS.searchBackendUrl);
        const list = Array.isArray(stored.allowedDomains)
            ? stored.allowedDomains.map(value => normalizeAdminHttpsUrl(value, '')).filter(Boolean)
            : [];
        if (primaryStoreUrl && !list.includes(primaryStoreUrl)) {
            list.unshift(primaryStoreUrl);
        }
        if (!keyGatewayUrl || keyGatewayUrl === primaryStoreUrl || list.includes(keyGatewayUrl)) {
            keyGatewayUrl = DEFAULT_STORE_DOMAINS.keyGatewayUrl;
        }
        const domains = { primaryStoreUrl, keyGatewayUrl, searchBackendUrl, allowedDomains: [...new Set(list)], updatedAt: Number(stored.updatedAt) || 0 };

        const reqOrigin = req.get('Origin') ? normalizeAdminHttpsUrl(req.get('Origin'), '') : '';
        const approvedStoreSet = new Set([
            ...domains.allowedDomains,
            primaryStoreUrl
        ].filter(Boolean));
        const isApprovedStoreOrigin = Boolean(reqOrigin && (approvedStoreSet.has(reqOrigin) || isLoopbackOrigin(reqOrigin)));

        const responsePayload = { success: true, domains };
        if (isApprovedStoreOrigin) {
            responsePayload.authorizedOrigin = true;
            responsePayload.styleUnlock = STORE_STYLE_SECRET;
        }
        return res.json(responsePayload);
    } catch (e) {
        return res.json({ success: true, domains: DEFAULT_STORE_DOMAINS });
    }
});

// Admin: Save and broadcast updated store domains (accepts any valid HTTPS domain from verified Admin)
app.post('/api/admin/store-domains', verifyAdmin, rateLimit('admin'), async (req, res) => {
    try {
        const body = req.body || {};
        const requestedPrimary = String(body.primaryStoreUrl || '').trim();
        const requestedGateway = String(body.keyGatewayUrl || '').trim();
        const requestedSearch = String(body.searchBackendUrl || body.activeStoreUrl || '').trim();
        const primaryStoreUrl = normalizeAdminHttpsUrl(requestedPrimary, '');
        const keyGatewayUrl = normalizeAdminHttpsUrl(requestedGateway, '');
        const searchBackendUrl = normalizeTrustedUrl(requestedSearch, TRUSTED_SEARCH_ORIGINS, '') || normalizeAdminHttpsUrl(requestedSearch, '');
        if ((requestedPrimary && !primaryStoreUrl) || (requestedGateway && !keyGatewayUrl) || (requestedSearch && !searchBackendUrl)) {
            return res.status(400).json({ success: false, error: 'Please enter valid HTTPS URLs (e.g. https://your-domain.pages.dev).' });
        }
        const allowedDomains = Array.isArray(body.allowedDomains)
            ? body.allowedDomains.map(d => normalizeAdminHttpsUrl(d, '')).filter(Boolean)
            : (primaryStoreUrl ? [primaryStoreUrl] : []);
        if (primaryStoreUrl && !allowedDomains.includes(primaryStoreUrl)) {
            allowedDomains.unshift(primaryStoreUrl);
        }
        if (keyGatewayUrl && (keyGatewayUrl === primaryStoreUrl || allowedDomains.includes(keyGatewayUrl))) {
            return res.status(400).json({ success: false, error: 'Key Gateway URL cannot be the same as Primary Store URL. Enter your Key site URL (e.g. https://nmc-pass.vercel.app).' });
        }

        const payload = {
            primaryStoreUrl: primaryStoreUrl || DEFAULT_STORE_DOMAINS.primaryStoreUrl,
            keyGatewayUrl: keyGatewayUrl || DEFAULT_STORE_DOMAINS.keyGatewayUrl,
            allowedDomains: allowedDomains.length > 0 ? [...new Set(allowedDomains)] : [primaryStoreUrl || DEFAULT_STORE_DOMAINS.primaryStoreUrl],
            searchBackendUrl: searchBackendUrl || DEFAULT_STORE_DOMAINS.searchBackendUrl || 'https://roblox-backend-1jck.onrender.com',
            updatedAt: Date.now()
        };

        memorySettings.storeDomains = payload;

        if (rtdb) {
            await rtdb.ref('settings/storeDomains').set(payload).catch(err => {
                console.warn('RTDB storeDomains save warning:', err.message);
            });
            if (searchBackendUrl) {
                await rtdb.ref('settings/serverConfig/activeStoreUrl').set(searchBackendUrl).catch(() => {});
            }
        }
        if (db) {
            await db.collection('settings').doc('storeDomains').set(payload).catch(() => {});
        }
        console.log('✅ Store Domains saved successfully via Admin API:', payload);

        return res.json({ success: true, domains: payload });
    } catch (e) {
        console.error('[Store Domains POST Error]:', e.message);
        return res.status(500).json({ success: false, error: e.message });
    }
});

// ====================
// Server Cloud Configuration Endpoint
// ====================
const DEFAULT_SERVER_CONFIG = {
    selectedStoreId: 'render-b',
    selectedApiKeyId: 'render-d',
    activeStoreUrl: 'https://roblox-backend-1jck.onrender.com',
    activeApiKeyUrl: 'https://api-keysystem.onrender.com',
    customStoreUrl: '',
    customApiKeyUrl: '',
    updatedAt: Date.now()
};

let memoryServerConfig = { ...DEFAULT_SERVER_CONFIG };
let serverConfigRtdbCache = { cfg: null, fetchedAt: 0 };
const SERVER_CONFIG_RTDB_TTL_MS = 5 * 60 * 1000;

// Every deployed API instance follows the same routing document immediately.
// This prevents a warm secondary instance from serving a stale destination.
if (rtdb) {
    rtdb.ref('settings/serverConfig').on('value', (snap) => {
        try {
            if (!snap.exists()) return;
            memoryServerConfig = sanitizeServerConfig({ ...DEFAULT_SERVER_CONFIG, ...snap.val() });
            serverConfigRtdbCache = { cfg: memoryServerConfig, fetchedAt: Date.now() };
        } catch (e) {
            console.warn('Server routing live-sync warning:', e.message);
        }
    });
}

async function getLiveServerConfig() {
    if (rtdb && (Date.now() - serverConfigRtdbCache.fetchedAt) > SERVER_CONFIG_RTDB_TTL_MS) {
        try {
            const snap = await rtdb.ref('settings/serverConfig').once('value');
            if (snap.exists()) {
                const stored = { ...DEFAULT_SERVER_CONFIG, ...snap.val() };
                serverConfigRtdbCache = {
                    cfg: sanitizeServerConfig(stored),
                    fetchedAt: Date.now()
                };
                memoryServerConfig = serverConfigRtdbCache.cfg;
            }
        } catch (e) {
            console.warn('Live server config RTDB read failed, using cached memory config:', e.message);
        }
    }
    return serverConfigRtdbCache.cfg || memoryServerConfig;
}

function sanitizeServerConfig(input) {
    const config = input && typeof input === 'object' ? input : {};
    return {
        selectedStoreId: String(config.selectedStoreId || DEFAULT_SERVER_CONFIG.selectedStoreId).slice(0, 64),
        selectedApiKeyId: String(config.selectedApiKeyId || DEFAULT_SERVER_CONFIG.selectedApiKeyId).slice(0, 64),
        activeStoreUrl: normalizeTrustedUrl(config.activeStoreUrl, TRUSTED_SEARCH_ORIGINS, DEFAULT_SERVER_CONFIG.activeStoreUrl),
        activeApiKeyUrl: normalizeTrustedUrl(config.activeApiKeyUrl, TRUSTED_API_ORIGINS, DEFAULT_SERVER_CONFIG.activeApiKeyUrl),
        customStoreUrl: normalizeTrustedUrl(config.customStoreUrl, TRUSTED_SEARCH_ORIGINS, ''),
        customApiKeyUrl: normalizeTrustedUrl(config.customApiKeyUrl, TRUSTED_API_ORIGINS, ''),
        updatedAt: Number(config.updatedAt) || Date.now()
    };
}

app.get('/api/server-config', async (req, res) => {
    res.json({ success: true, config: await getLiveServerConfig() });
});

app.get('/api/admin/server-config', verifyAdmin, rateLimit('admin'), async (req, res) => {
    res.json({ success: true, config: await getLiveServerConfig() });
});

app.post('/api/admin/server-config', verifyAdmin, rateLimit('admin'), async (req, res) => {
    try {
        const body = req.body || {};
        const config = body.config || body;
        if (!config || typeof config !== 'object') {
            return res.status(400).json({ success: false, error: 'Invalid server configuration.' });
        }
        const requestedStore = String(config.activeStoreUrl || '').trim();
        const requestedApi = String(config.activeApiKeyUrl || '').trim();
        if ((requestedStore && !normalizeTrustedUrl(requestedStore, TRUSTED_SEARCH_ORIGINS, '')) ||
            (requestedApi && !normalizeTrustedUrl(requestedApi, TRUSTED_API_ORIGINS, ''))) {
            return res.status(400).json({ success: false, error: 'Server URL is outside the trusted origin allowlist.' });
        }
        memoryServerConfig = sanitizeServerConfig({ ...DEFAULT_SERVER_CONFIG, ...config, updatedAt: Date.now() });
        serverConfigRtdbCache = { cfg: memoryServerConfig, fetchedAt: Date.now() };

        if (rtdb) {
            await rtdb.ref('settings/serverConfig').set(memoryServerConfig).catch(() => {});
            await rtdb.ref('announcements/serverRouting').set({
                activeStoreUrl: memoryServerConfig.activeStoreUrl,
                selectedStoreId: memoryServerConfig.selectedStoreId,
                activeApiKeyUrl: memoryServerConfig.activeApiKeyUrl,
                selectedApiKeyId: memoryServerConfig.selectedApiKeyId,
                updatedAt: Date.now()
            }).catch(() => {});
        }
        if (db) {
            await db.collection('settings').doc('serverConfig').set(memoryServerConfig).catch(() => {});
        }
        console.log('✅ Server Cloud Configuration updated and saved');
        return res.json({ success: true, config: memoryServerConfig });
    } catch(e) {
        console.error('[Server Config Error]:', e.message);
        return res.status(500).json({ success: false, error: e.message });
    }
});

// Admin health checks run server-to-server. Browsers cannot reliably ping a
// Render service directly because production CORS correctly rejects localhost.
app.get('/api/admin/probe-server', verifyAdmin, rateLimit('admin'), async (req, res) => {
    const requested = String(req.query.url || '').trim();
    let target;
    try { target = new URL(requested); } catch (e) {
        return res.status(400).json({ success: false, error: 'Invalid server URL.' });
    }
    const targetOrigin = target.origin.toLowerCase();
    const isLocalApi = isLoopbackOrigin(targetOrigin) && target.port === '3000';
    if (!TRUSTED_API_ORIGINS.has(targetOrigin) && !isLocalApi) {
        return res.status(400).json({ success: false, error: 'Server URL is outside the trusted API allowlist.' });
    }
    if (isLocalApi) {
        return res.json({ success: true, online: true, status: 200, latencyMs: 0, url: targetOrigin });
    }
    const startedAt = Date.now();
    try {
        const response = await fetch(`${targetOrigin}/health?source=AdminApiRouting&t=${Date.now()}`, {
            headers: { 'X-Roblox-Health-Probe': 'admin' },
            signal: AbortSignal.timeout(10000)
        });
        return res.status(response.ok ? 200 : 502).json({
            success: response.ok,
            online: response.ok,
            status: response.status,
            latencyMs: Date.now() - startedAt,
            url: targetOrigin
        });
    } catch (e) {
        return res.status(502).json({
            success: false,
            online: false,
            error: e.name === 'TimeoutError' ? 'Server timed out or is waking up.' : e.message,
            latencyMs: Date.now() - startedAt,
            url: targetOrigin
        });
    }
});

const { installMembership } = require('./membership');
const membership = installMembership({
    app, db, verifyAdmin, verifyUserToken, getKeyFromStorage, updateKeyInStorage,
    mutateKeyInStorage: async (name, change) => {
        if (!rtdb) throw new Error('Persistent key storage is unavailable.');
        const cleanKey = String(name || '').trim().toUpperCase();
        const ref = rtdb.ref(`keys/${cleanKey}`);
        let validationError = null;
        const result = await ref.transaction(current => {
            if (!current) {
                validationError = Object.assign(new Error('Key not found.'), { status: 404 });
                return;
            }
            try {
                validationError = null;
                return { ...current, ...change({ key: cleanKey, ...current }) };
            } catch (e) {
                validationError = e;
                return;
            }
        }, undefined, false);
        if (!result.committed) throw validationError || Object.assign(new Error('Key changed while assigning access. Please retry.'), { status: 409 });
        const saved = { key: cleanKey, ...(result.snapshot.val() || {}) };
        memoryKeys.set(cleanKey, saved);
        return saved;
    },
    listKeysFromStorage: async () => {
        if (!rtdb) throw new Error('Persistent key storage is unavailable.');
        const snap = await rtdb.ref('keys').once('value');
        const records = snap.val() || {};
        return Object.entries(records).filter(([, data]) => data && typeof data === 'object').map(([key, data]) => ({ key: String(data.key || key).toUpperCase(), ...data }));
    }
});

// =============================================================================
//  ROBLOX GAME KEY GENERATION, STATUS & VERIFICATION API
//  Dual-Syncs every generated key to BOTH Admin Dashboards:
//    1) buy-r-bl0x (Backend (Admin)\Admin -> keys/<KEY>)
//    2) roblox-app-69feb (My Visuals\Admin-Dashboard -> access_keys/<KEY>)
// =============================================================================
const ROBLOX_GAME_API_KEY = String(process.env.ROBLOX_GAME_API_KEY || 'rbx_game_live_9f4c8e2a7b1d6053c8a4e2f91d7b3c60a5e8f124').trim();
const VISUALS_ADMIN_RTDB_URL = String(process.env.VISUALS_ADMIN_RTDB_URL || 'https://roblox-app-69feb-default-rtdb.firebaseio.com').trim().replace(/\/+$/, '');
const VISUALS_ADMIN_RTDB_SECRET = String(process.env.VISUALS_ADMIN_RTDB_SECRET || '').trim();
const VISUALS_ADMIN_API_KEY = String(process.env.VISUALS_ADMIN_API_KEY || 'AIzaSyBcKtQIXcFsWmsZols5cmOgJWdOeZYIWCA').trim();
const VISUALS_ADMIN_EMAIL = String(process.env.VISUALS_ADMIN_EMAIL || '').trim();
const VISUALS_ADMIN_PASSWORD = String(process.env.VISUALS_ADMIN_PASSWORD || '').trim();
const VISUALS_ADMIN_ALLOWED_APPS = String(process.env.VISUALS_ADMIN_ALLOWED_APPS || 'roblox_desktop,gcash,easypaisa')
    .split(',')
    .map(s => s.trim())
    .filter(Boolean);
const VALID_GAME_TIERS = new Set(['basic', 'plus', 'vip']);

let visualsIdTokenCache = { token: '', expiresAt: 0 };

async function getVisualsAdminAuthToken(forceRefresh = false) {
    // Priority 1: Direct RTDB Database Secret (if provided)
    if (VISUALS_ADMIN_RTDB_SECRET) return VISUALS_ADMIN_RTDB_SECRET;

    // Priority 2: Firebase Auth Email/Password ID Token (matches database.rules.json allowlist!)
    if (!VISUALS_ADMIN_EMAIL || !VISUALS_ADMIN_PASSWORD || !VISUALS_ADMIN_API_KEY) {
        return '';
    }
    const now = Date.now();
    if (!forceRefresh && visualsIdTokenCache.token && now < visualsIdTokenCache.expiresAt) {
        return visualsIdTokenCache.token;
    }
    try {
        const res = await fetch(`https://identitytoolkit.googleapis.com/v1/accounts:signInWithPassword?key=${encodeURIComponent(VISUALS_ADMIN_API_KEY)}`, {
            method: 'POST',
            headers: { 'Content-Type': 'application/json' },
            body: JSON.stringify({
                email: VISUALS_ADMIN_EMAIL,
                password: VISUALS_ADMIN_PASSWORD,
                returnSecureToken: true
            }),
            signal: AbortSignal.timeout(7000)
        });
        const data = await res.json().catch(() => null);
        if (res.ok && data && data.idToken) {
            const ttlSec = Math.max(300, (Number(data.expiresIn) || 3600) - 300);
            visualsIdTokenCache = { token: data.idToken, expiresAt: now + ttlSec * 1000 };
            return data.idToken;
        }
        console.warn('[Visuals Admin Auth] Sign-in failed:', data?.error?.message || res.status);
    } catch (e) {
        console.warn('[Visuals Admin Auth] Error:', e.message);
    }
    return '';
}

function formatDurationLabel(durationMs) {
    if (!durationMs || durationMs <= 0) return 'Lifetime';
    const days = Math.round(durationMs / 86400000);
    if (days >= 1 && Math.abs(durationMs - days * 86400000) < 60000) {
        return days === 1 ? '1 Day' : `${days} Days`;
    }
    const hours = Math.round(durationMs / 3600000);
    if (hours >= 1) return hours === 1 ? '1 Hour' : `${hours} Hours`;
    return `${Math.max(1, Math.round(durationMs / 60000))} Mins`;
}

async function mirrorKeyToVisualsAdmin(keyString, data, method = 'PUT', retried = false) {
    if (!VISUALS_ADMIN_RTDB_URL || !keyString) return { ok: false, reason: 'not_configured' };
    try {
        const authToken = await getVisualsAdminAuthToken(retried);
        const authQuery = authToken ? `?auth=${encodeURIComponent(authToken)}` : '';
        const targetUrl = `${VISUALS_ADMIN_RTDB_URL}/access_keys/${encodeURIComponent(keyString)}.json${authQuery}`;
        const res = await fetch(targetUrl, {
            method,
            headers: { 'Content-Type': 'application/json' },
            body: JSON.stringify(data),
            signal: AbortSignal.timeout(7000)
        });
        if ((res.status === 401 || res.status === 403) && !retried && VISUALS_ADMIN_EMAIL && VISUALS_ADMIN_PASSWORD) {
            return mirrorKeyToVisualsAdmin(keyString, data, method, true);
        }
        if (!res.ok) {
            const errTxt = await res.text().catch(() => '');
            console.warn(`[Visuals Admin Mirror] ${method} ${keyString} failed (${res.status}): ${errTxt.slice(0, 180)}`);
            return { ok: false, status: res.status, error: errTxt.slice(0, 160) };
        }
        return { ok: true, status: res.status };
    } catch (e) {
        console.warn(`[Visuals Admin Mirror] ${method} ${keyString} error:`, e.message);
        return { ok: false, error: e.message };
    }
}

function verifyRobloxGameApi(req, res, next) {
    const provided = String(
        req.headers['x-api-key'] ||
        req.headers['x-game-api-key'] ||
        extractBearer(req) ||
        (req.body && req.body.apiKey) ||
        (req.query && req.query.apiKey) ||
        ''
    ).trim();

    if (!provided || !ROBLOX_GAME_API_KEY) {
        return res.status(401).json({ success: false, error: 'Missing API key. Pass x-api-key header.' });
    }
    const a = Buffer.from(provided, 'utf8');
    const b = Buffer.from(ROBLOX_GAME_API_KEY, 'utf8');
    if (a.length !== b.length || !crypto.timingSafeEqual(a, b)) {
        return res.status(403).json({ success: false, error: 'Invalid Roblox Game API key.' });
    }
    next();
}

function parseRobloxDurationMs(body = {}) {
    if (body.duration !== undefined && body.duration !== null && body.duration !== '') {
        if (typeof body.duration === 'number' && Number.isFinite(body.duration)) {
            return body.duration <= 0 ? 0 : Math.floor(body.duration);
        }
        const raw = String(body.duration).trim().toLowerCase();
        if (raw === '0' || raw === 'lifetime' || raw === 'permanent' || raw === 'forever') return 0;
        const m = raw.match(/^(\d+(?:\.\d+)?)\s*(s|sec|secs|m|min|mins|h|hr|hrs|hour|hours|d|day|days|w|week|weeks|mo|month|months)$/);
        if (m) {
            const val = parseFloat(m[1]);
            const unit = m[2];
            if (unit.startsWith('s')) return Math.round(val * 1000);
            if (unit.startsWith('mo')) return Math.round(val * 30 * 24 * 60 * 60 * 1000);
            if (unit.startsWith('m')) return Math.round(val * 60 * 1000);
            if (unit.startsWith('h')) return Math.round(val * 60 * 60 * 1000);
            if (unit.startsWith('d')) return Math.round(val * 24 * 60 * 60 * 1000);
            if (unit.startsWith('w')) return Math.round(val * 7 * 24 * 60 * 60 * 1000);
        }
        const numeric = Number(raw);
        if (Number.isFinite(numeric) && numeric >= 0) return Math.floor(numeric);
    }
    if (body.durationDays !== undefined) {
        const d = Number(body.durationDays);
        return Number.isFinite(d) && d > 0 ? Math.round(d * 24 * 60 * 60 * 1000) : 0;
    }
    if (body.durationHours !== undefined) {
        const h = Number(body.durationHours);
        return Number.isFinite(h) && h > 0 ? Math.round(h * 60 * 60 * 1000) : 0;
    }
    if (body.durationMinutes !== undefined) {
        const mins = Number(body.durationMinutes);
        return Number.isFinite(mins) && mins > 0 ? Math.round(mins * 60 * 1000) : 0;
    }
    if (body.durationMs !== undefined) {
        const ms = Number(body.durationMs);
        return Number.isFinite(ms) && ms > 0 ? Math.floor(ms) : 0;
    }
    // Default: 24 hours
    return 24 * 60 * 60 * 1000;
}

function formatRemainingTime(ms) {
    if (ms === null) return 'Lifetime';
    if (ms <= 0) return 'Expired';
    const totalSeconds = Math.floor(ms / 1000);
    const days = Math.floor(totalSeconds / 86400);
    const hours = Math.floor((totalSeconds % 86400) / 3600);
    const minutes = Math.floor((totalSeconds % 3600) / 60);
    const seconds = totalSeconds % 60;
    if (days > 0) return `${days}d ${hours}h ${minutes}m`;
    if (hours > 0) return `${hours}h ${minutes}m`;
    if (minutes > 0) return `${minutes}m ${seconds}s`;
    return `${seconds}s`;
}

function normalizeGameTier(raw) {
    const clean = String(raw || 'basic').trim().toLowerCase();
    if (clean === 'vip' || clean === 'plus' || clean === 'basic') return clean;
    if (clean === 'free' || clean === 'none') return 'basic';
    if (clean === 'premium' || clean === 'pro') return 'plus';
    return null;
}

function buildRobloxKeyPayload(record, now = Date.now()) {
    const isLifetime = !record.expiresAt || Number(record.expiresAt) === 0;
    const expired = !isLifetime && Number(record.expiresAt) <= now;
    const banned = !!(record.banned || (record.banUntil && Number(record.banUntil) > now));
    const revoked = !!record.revoked;
    let status = 'active';
    if (banned) status = 'banned';
    else if (revoked) status = 'revoked';
    else if (expired) status = 'expired';

    const remainingMs = isLifetime ? null : Math.max(0, Number(record.expiresAt) - now);
    const tier = normalizeGameTier(record.tier) || 'basic';

    return {
        key: record.key,
        valid: status === 'active',
        status,
        tier,
        tierLabel: tier === 'vip' ? 'VIP' : (tier === 'plus' ? 'Plus' : 'Basic'),
        isLifetime,
        createdAt: Number(record.createdAt) || 0,
        expiresAt: isLifetime ? 0 : Number(record.expiresAt),
        remainingMs: isLifetime ? 0 : remainingMs,
        remainingSeconds: isLifetime ? 0 : Math.floor(remainingMs / 1000),
        remainingFormatted: formatRemainingTime(remainingMs),
        maxUsers: Number(record.maxUsers) || 1,
        usedUsers: Array.isArray(record.usedBy) ? record.usedBy.length : (Number(record.usedUsers) || 0),
        revoked,
        banned,
        robloxUserId: record.robloxUserId || null,
        robloxUsername: record.robloxUsername || '',
        note: record.note || ''
    };
}

const pendingVisualsMirrors = new Map(); // keyString -> mirrorPayload (auto-flushed once token arrives)

async function flushPendingVisualsMirrors() {
    if (!pendingVisualsMirrors.size) return 0;
    let flushed = 0;
    for (const [k, payload] of [...pendingVisualsMirrors.entries()]) {
        const r = await mirrorKeyToVisualsAdmin(k, payload, 'PUT');
        if (r && r.ok) {
            pendingVisualsMirrors.delete(k);
            flushed++;
        }
    }
    if (flushed > 0) console.log(`[Visuals Admin Mirror] ✅ Flushed ${flushed} queued key(s) to roblox-app-69feb!`);
    return flushed;
}

// Local Admin-Dashboard token bridge + backfill sync
app.options('/api/internal/visuals-token', (req, res) => {
    res.setHeader('Access-Control-Allow-Origin', req.headers.origin || '*');
    res.setHeader('Access-Control-Allow-Methods', 'POST, OPTIONS');
    res.setHeader('Access-Control-Allow-Headers', 'Content-Type, x-api-key');
    return res.sendStatus(204);
});

app.post('/api/internal/visuals-token', async (req, res) => {
    res.setHeader('Access-Control-Allow-Origin', req.headers.origin || '*');
    const ip = getClientIp(req);
    const isLocal = ip === '127.0.0.1' || ip === '::1' || ip === '::ffff:127.0.0.1' || ip === 'localhost';
    const hasApiKey = req.headers['x-api-key'] && req.headers['x-api-key'] === ROBLOX_GAME_API_KEY;
    if (!isLocal && !hasApiKey) {
        return res.status(403).json({ success: false, error: 'Forbidden' });
    }
    const token = String((req.body && req.body.idToken) || '').trim();
    if (!token || token.length < 50) {
        return res.status(400).json({ success: false, error: 'Invalid idToken' });
    }
    visualsIdTokenCache = { token, expiresAt: Date.now() + (50 * 60 * 1000) };
    const flushed = await flushPendingVisualsMirrors();
    return res.json({ success: true, flushed });
});

app.options('/api/internal/visuals-game-keys', (req, res) => {
    res.setHeader('Access-Control-Allow-Origin', req.headers.origin || '*');
    res.setHeader('Access-Control-Allow-Methods', 'GET, OPTIONS');
    res.setHeader('Access-Control-Allow-Headers', 'Content-Type, x-api-key');
    return res.sendStatus(204);
});

app.get('/api/internal/visuals-game-keys', (req, res) => {
    res.setHeader('Access-Control-Allow-Origin', req.headers.origin || '*');
    const ip = getClientIp(req);
    const isLocal = ip === '127.0.0.1' || ip === '::1' || ip === '::ffff:127.0.0.1' || ip === 'localhost';
    const hasApiKey = req.headers['x-api-key'] && req.headers['x-api-key'] === ROBLOX_GAME_API_KEY;
    if (!isLocal && !hasApiKey) {
        return res.status(403).json({ success: false, error: 'Forbidden' });
    }
    const gameKeys = [];
    for (const [k, rec] of memoryKeys.entries()) {
        if (!rec || rec.provider !== 'roblox_game') continue;
        const durMs = (rec.expiresAt && rec.createdAt && rec.expiresAt > rec.createdAt) ? (rec.expiresAt - rec.createdAt) : 0;
        const t = String(rec.tier || 'basic').toLowerCase();
        gameKeys.push({
            code: k,
            tier: t === 'vip' ? 'VIP' : (t === 'plus' ? 'Plus' : 'Basic'),
            allowedApps: VISUALS_ADMIN_ALLOWED_APPS,
            durationMs: durMs,
            durationLabel: formatDurationLabel(durMs),
            createdAt: Number(rec.createdAt) || Date.now(),
            activatedAt: Number(rec.createdAt) || Date.now(),
            expiresAt: rec.expiresAt > 0 ? Number(rec.expiresAt) : null,
            maxUsers: Number(rec.maxUsers) || 1,
            allowSameHomeIp: !!rec.ipCheck,
            source: 'roblox_game',
            createdBy: rec.robloxUsername || 'Roblox Game API',
            robloxUserId: rec.robloxUserId || null,
            robloxUsername: rec.robloxUsername || '',
            note: rec.note || '',
            revoked: !!rec.revoked
        });
    }
    return res.json({ success: true, keys: gameKeys });
});

// 1. Generate a new key from a Roblox game (VIP / Plus / Basic + custom time)
app.post('/api/roblox/generate-key', verifyRobloxGameApi, async (req, res) => {
    try {
        const body = req.body || {};
        const tier = normalizeGameTier(body.tier || body.plan || body.role || 'basic');
        if (!tier || !VALID_GAME_TIERS.has(tier)) {
            return res.status(400).json({ success: false, error: 'Invalid tier. Allowed values: basic, plus, vip.' });
        }

        const now = Date.now();
        const durationMs = parseRobloxDurationMs(body);
        const expiresAt = durationMs === 0 ? 0 : now + durationMs;
        const maxUsers = Math.max(1, Math.min(1000, parseInt(body.maxUsers, 10) || 1));

        let keyString = '';
        if (body.customKey && String(body.customKey).trim()) {
            keyString = String(body.customKey).trim().toUpperCase().replace(/[^A-Z0-9-]/g, '');
            if (keyString.length < 6 || keyString.length > 64) {
                return res.status(400).json({ success: false, error: 'customKey must be 6-64 characters (A-Z, 0-9, dash).' });
            }
            const existing = await getKeyFromStorage(keyString);
            if (existing) {
                return res.status(409).json({ success: false, error: 'Key already exists.' });
            }
        } else {
            const defaultPrefix = tier.toUpperCase() + '-';
            const rawPrefix = body.prefix !== undefined ? String(body.prefix).trim().toUpperCase().replace(/[^A-Z0-9-]/g, '') : defaultPrefix;
            const prefix = rawPrefix ? (rawPrefix.endsWith('-') ? rawPrefix : `${rawPrefix}-`) : '';
            keyString = prefix + [1, 2, 3].map(() => crypto.randomBytes(2).toString('hex').toUpperCase()).join('-');
        }

        const ip = getClientIp(req);
        const boundEmail = String(body.boundEmail || '').trim().toLowerCase();
        const robloxUserId = body.robloxUserId ? String(body.robloxUserId).trim() : '';
        const robloxUsername = body.robloxUsername ? String(body.robloxUsername).trim().slice(0, 64) : '';
        const note = String(body.note || (robloxUsername ? `Roblox Game (${robloxUsername})` : 'Generated via Roblox Game API')).slice(0, 200);

        const newKey = {
            key: keyString,
            userId: robloxUserId ? `rblx_${robloxUserId}` : `game_${now}`,
            robloxUserId: robloxUserId || null,
            robloxUsername,
            createdAt: now,
            expiresAt,
            revoked: false,
            adminCreated: true,
            provider: 'roblox_game',
            maxUsers,
            usedBy: [],
            usedUsers: 0,
            usedIps: [],
            ipCheck: !!body.ipCheck,
            tier,
            boundEmail,
            emailOptional: body.emailOptional !== false && !boundEmail,
            subscriptionExpiresAt: (tier !== 'basic' && expiresAt > 0) ? expiresAt : 0,
            note,
            ip,
            country: 'RBX'
        };

        await saveKeyToStorage(keyString, newKey);
        bumpDashboardRevision();

        // Dual-sync exact same key to D:\UnderControl\My Visuals\Admin-Dashboard (roblox-app-69feb/access_keys)
        const allowedApps = Array.isArray(body.allowedApps) && body.allowedApps.length
            ? body.allowedApps.map(a => String(a).trim()).filter(Boolean)
            : VISUALS_ADMIN_ALLOWED_APPS;
        const mirrorPayload = {
            code: keyString,
            tier: tier === 'vip' ? 'VIP' : (tier === 'plus' ? 'Plus' : 'Basic'),
            allowedApps,
            durationMs,
            durationLabel: formatDurationLabel(durationMs),
            createdAt: now,
            activatedAt: now,
            expiresAt: expiresAt > 0 ? expiresAt : null,
            maxUsers,
            allowSameHomeIp: !!body.ipCheck,
            source: 'roblox_game',
            createdBy: robloxUsername || 'Roblox Game API',
            robloxUserId: robloxUserId || null,
            robloxUsername,
            note,
            revoked: false
        };
        const mirrorResult = await mirrorKeyToVisualsAdmin(keyString, mirrorPayload, 'PUT');
        if (!mirrorResult.ok) {
            pendingVisualsMirrors.set(keyString, mirrorPayload);
        }

        res.json({
            success: true,
            durationMs,
            visualsAdminSynced: mirrorResult.ok === true,
            ...buildRobloxKeyPayload(newKey, now)
        });
    } catch (e) {
        res.status(500).json({ success: false, error: e.message });
    }
});

// 2. Check key status, remaining time, and tier (VIP / Plus / Basic)
app.get('/api/roblox/key-status/:key', verifyRobloxGameApi, async (req, res) => {
    try {
        const cleanKey = String(req.params.key || '').trim().toUpperCase();
        if (!cleanKey) return res.status(400).json({ success: false, error: 'Key parameter is required.' });
        const record = await getKeyFromStorage(cleanKey);
        if (!record) {
            return res.status(404).json({
                success: false,
                valid: false,
                key: cleanKey,
                status: 'not_found',
                tier: 'none',
                error: 'Key not found.'
            });
        }
        res.json({ success: true, ...buildRobloxKeyPayload(record) });
    } catch (e) {
        res.status(500).json({ success: false, error: e.message });
    }
});

// 3. Verify & redeem a key for a Roblox player (tracks usedUsers / maxUsers)
app.post('/api/roblox/verify-key', verifyRobloxGameApi, async (req, res) => {
    try {
        const body = req.body || {};
        const cleanKey = String(body.key || '').trim().toUpperCase();
        const playerId = String(body.robloxUserId || body.userId || '').trim();
        if (!cleanKey) return res.status(400).json({ success: false, valid: false, error: 'key is required.' });

        const record = await getKeyFromStorage(cleanKey);
        if (!record) {
            return res.status(404).json({ success: false, valid: false, key: cleanKey, status: 'not_found', tier: 'none', error: 'Invalid key.' });
        }

        const payload = buildRobloxKeyPayload(record);
        if (!payload.valid) {
            return res.status(403).json({ success: false, ...payload, error: `Key is ${payload.status}.` });
        }

        if (playerId) {
            const tag = `rblx_${playerId}`;
            const usedBy = Array.isArray(record.usedBy) ? [...record.usedBy] : [];
            const maxUsers = Number(record.maxUsers) || 1;
            if (!usedBy.includes(tag)) {
                if (usedBy.length >= maxUsers) {
                    return res.status(403).json({
                        success: false,
                        valid: false,
                        ...payload,
                        status: 'max_users_reached',
                        error: `Key device/player limit reached (${maxUsers}).`
                    });
                }
                usedBy.push(tag);
                await updateKeyInStorage(cleanKey, {
                    usedBy,
                    usedUsers: usedBy.length,
                    lastVerifiedAt: Date.now()
                });
                record.usedBy = usedBy;
                record.usedUsers = usedBy.length;
                bumpDashboardRevision();
            }
        }

        res.json({ success: true, ...buildRobloxKeyPayload(record) });
    } catch (e) {
        res.status(500).json({ success: false, valid: false, error: e.message });
    }
});

// 4. Update a key's tier (vip/plus/basic), extend/set time, or revoke/restore
app.post('/api/roblox/update-key/:key', verifyRobloxGameApi, async (req, res) => {
    try {
        const cleanKey = String(req.params.key || '').trim().toUpperCase();
        const body = req.body || {};
        const record = await getKeyFromStorage(cleanKey);
        if (!record) return res.status(404).json({ success: false, error: 'Key not found.' });

        const patch = {};
        const now = Date.now();

        if (body.tier || body.plan || body.role) {
            const nextTier = normalizeGameTier(body.tier || body.plan || body.role);
            if (!nextTier) return res.status(400).json({ success: false, error: 'Invalid tier. Use basic, plus, or vip.' });
            patch.tier = nextTier;
        }

        if (body.duration !== undefined || body.durationHours !== undefined || body.durationMinutes !== undefined || body.durationDays !== undefined || body.durationMs !== undefined) {
            const ms = parseRobloxDurationMs(body);
            if (body.extend === true && ms > 0) {
                const base = (record.expiresAt && record.expiresAt > now) ? record.expiresAt : now;
                patch.expiresAt = base + ms;
            } else {
                patch.expiresAt = ms === 0 ? 0 : now + ms;
            }
            if ((patch.tier || record.tier) !== 'basic') {
                patch.subscriptionExpiresAt = patch.expiresAt;
            }
        }

        if (body.status) {
            const st = String(body.status).trim().toLowerCase();
            if (st === 'revoked' || st === 'banned') {
                patch.revoked = true;
                patch.banned = st === 'banned';
                patch.revokedAt = now;
                patch.banReason = String(body.reason || `Key ${st} via Roblox Game API`);
            } else if (st === 'active') {
                patch.revoked = false;
                patch.banned = false;
                patch.banReason = '';
            }
        }

        if (body.note !== undefined) patch.note = String(body.note).slice(0, 200);
        if (body.maxUsers !== undefined) patch.maxUsers = Math.max(1, Math.min(1000, parseInt(body.maxUsers, 10) || 1));

        await updateKeyInStorage(cleanKey, patch);
        const updated = { ...record, ...patch };
        bumpDashboardRevision();

        // Mirror updates (tier / duration / revoked / status) to roblox-app-69feb Admin-Dashboard as well
        const mirrorPatch = {};
        if (patch.tier) mirrorPatch.tier = patch.tier === 'vip' ? 'VIP' : (patch.tier === 'plus' ? 'Plus' : 'Basic');
        if (patch.expiresAt !== undefined) mirrorPatch.expiresAt = patch.expiresAt > 0 ? patch.expiresAt : null;
        if (patch.revoked !== undefined) mirrorPatch.revoked = !!patch.revoked;
        if (patch.maxUsers !== undefined) mirrorPatch.maxUsers = patch.maxUsers;
        if (patch.note !== undefined) mirrorPatch.note = patch.note;
        if (Object.keys(mirrorPatch).length > 0) {
            await mirrorKeyToVisualsAdmin(cleanKey, mirrorPatch, 'PATCH');
        }

        res.json({ success: true, ...buildRobloxKeyPayload(updated, now) });
    } catch (e) {
        res.status(500).json({ success: false, error: e.message });
    }
});

// Start Express API server
app.listen(PORT, '0.0.0.0', () => {
    console.log(`🚀 ApiKey system running successfully on port ${PORT} (0.0.0.0)`);
});

const express = require('express');
const auth = require('./auth');

function authRoutes(db) {
    const router = express.Router();

    router.post('/login', auth.login(db));
    router.post('/logout', auth.logout);
    router.get('/me', auth.me);

    return router;
}

module.exports = authRoutes;
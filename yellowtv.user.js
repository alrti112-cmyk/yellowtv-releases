// ==UserScript==
// @name         yellowtv auto-skip
// @namespace    https://github.com/alrti112-cmyk/yellowtv-releases
// @version      2026.12.29
// @description  Clicks skip/close buttons on overlays and ads, hides ad banners. Same engine as the yellowtv app.
// @match        *://*/*
// @run-at       document-start
// @grant        none
// @updateURL    https://raw.githubusercontent.com/alrti112-cmyk/yellowtv-releases/main/yellowtv.user.js
// @downloadURL  https://raw.githubusercontent.com/alrti112-cmyk/yellowtv-releases/main/yellowtv.user.js
// ==/UserScript==

/**
 * yellowtv auto-skip engine.
 *
 * Runs in an isolated world (page JS cannot see or tamper with it) but shares
 * the DOM, so MutationObserver / click() work normally. Also loadable from
 * Node (jsdom) for tests.
 *
 *   const s = YellowTVAutoSkip.start(window, config);  // -> { stop, scanNow, stats }
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) module.exports = factory();
  else root.YellowTVAutoSkip = factory();
})(typeof self !== 'undefined' ? self : this, function () {
  'use strict';

  const DEFAULTS = {
    selectors: [],            // explicit site rules: clicked without label check
    heuristics: true,         // also match generic skip/close buttons by label
    labelsSkip: ['skip', 'skip ad', 'skip ads', 'skip now', 'skip intro', '건너뛰기', '광고 건너뛰기', '스킵'],
    labelsClose: ['close', 'dismiss', 'close ad', '닫기', '광고 닫기', '×', '✕', '✖'],
    requireVideoContext: true, // heuristic matches must overlap a <video> rect
    checkLayout: true,         // false only in jsdom (no layout engine)
    fullPointerSequence: false,// dispatch pointer/mouse events before click()
    debounceMs: 50,
    minScanGapMs: 200,         // never scan more often than this (busy pages like YouTube mutate constantly)
    retryMs: 250,              // re-check found-but-not-yet-clickable candidates
    pendingTimeoutMs: 15000,
    cooldownMs: 1500,          // per element
    maxClicksPerElement: 3,
    maxClicksPer10s: 20,       // global brake against re-render loops
    onClick: null,             // (info) => void
    hideAdFrames: false,       // hide off-site iframes / ad containers that have a standard ad-banner size (728x90, 300x250, ...)
    hideLinkedBanners: false,  // hide banner-shaped images/videos wrapped in a link to ANOTHER site (typical ad banners)
    nativeClick: null,         // (x, y) => void : ask the host app for a real (trusted) mouse click; top frame only
    adFastForward: null,       // {adSelector, videoSelector}: speed through ad playback when no button exists
    debug: false,              // console.log what was found / why it was not clicked
  };

  const CANDIDATE_SEL =
    'button,[role="button"],a,input[type="button"],[aria-label],[title],' +
    '[class*="skip" i],[class*="close" i],[id*="skip" i],[id*="close" i]';

  const norm = (s) =>
    String(s || '')
      .toLowerCase()
      .replace(/[\s​]+/g, ' ')
      .replace(/[\s›»>→▶▷⏭.…]+$/u, '') // "Skip Ad ›" -> "skip ad"
      .trim();

  // Small heuristic for the registrable domain (same idea as the desktop guard).
  const MULTI_TLD = new Set(['co.kr', 'or.kr', 'ne.kr', 'go.kr', 'co.uk', 'org.uk', 'com.au', 'co.jp', 'com.br', 'com.cn']);
  function siteOf(hostname) {
    const p = String(hostname).toLowerCase().split('.');
    if (p.length <= 2) return p.join('.');
    const last2 = p.slice(-2).join('.');
    return MULTI_TLD.has(last2) ? p.slice(-3).join('.') : last2;
  }

  function createAutoSkipper(win, userCfg) {
    const cfg = Object.assign({}, DEFAULTS, userCfg || {});
    const doc = win.document;
    const skipSet = new Set(cfg.labelsSkip.map(norm));
    const closeSet = new Set(cfg.labelsClose.map(norm));
    const explicitSel = (cfg.selectors || []).join(',');

    const clicks = new WeakMap();        // el -> {count, last}
    const observed = new WeakSet();      // roots (document / shadowRoots)
    const pending = new Map();           // el -> firstSeen ts
    const recentClicks = [];
    const stats = { clicked: 0, scans: 0, skippedOffsite: 0, hiddenBanners: 0 };

    let dirty = new Set();
    let flushTimer = null;
    let lastFlush = 0;
    let retryTimer = null;
    let stopped = false;
    const observers = [];

    // ---------- candidate discovery ----------
    function collect(node, out, skipShadow) {
      if (!node || (node.nodeType !== 1 && node.nodeType !== 11 && node.nodeType !== 9)) return;
      if (node.nodeType === 1) {
        if (explicitSel && node.matches(explicitSel)) out.add(node);
        if (cfg.heuristics) {
          const c = node.closest && node.closest(CANDIDATE_SEL); // text changed inside a button
          if (c) out.add(c);
        }
      }
      const q = node.querySelectorAll ? node : null;
      if (q) {
        if (explicitSel) q.querySelectorAll(explicitSel).forEach((e) => out.add(e));
        if (cfg.heuristics) q.querySelectorAll(CANDIDATE_SEL).forEach((e) => out.add(e));
        // open shadow roots: observe + descend
        if (!skipShadow) q.querySelectorAll('*').forEach((e) => {
          if (e.shadowRoot) {
            observeRoot(e.shadowRoot);
            collect(e.shadowRoot, out);
          }
        });
      }
      if (node.nodeType === 1 && node.shadowRoot) {
        observeRoot(node.shadowRoot);
        collect(node.shadowRoot, out);
      }
    }

    // ---------- classification ----------
    function labelOf(el) {
      return norm(
        el.getAttribute('aria-label') || el.getAttribute('title') || el.value || el.textContent
      );
    }

    function classify(el) {
      if (explicitSel && el.matches(explicitSel)) return 'rule';
      if (!cfg.heuristics) return null;
      const raw = el.getAttribute('aria-label') || el.getAttribute('title') || el.value || el.textContent || '';
      if (raw.length > 40) return null; // real buttons are short; avoids matching containers
      const label = norm(raw);
      if (skipSet.has(label)) return 'skip';
      if (closeSet.has(label)) return 'close';
      return null;
    }

    function overlapsVideo(el) {
      const r = el.getBoundingClientRect();
      const vids = doc.querySelectorAll('video');
      for (const v of vids) {
        const b = v.getBoundingClientRect();
        if (b.width < 50 || b.height < 50) continue;
        if (r.right >= b.left && r.left <= b.right && r.bottom >= b.top && r.top <= b.bottom) return true;
      }
      return false;
    }

    // Returns null when clickable, otherwise a short reason string.
    function whyNot(el) {
      if (!el.isConnected) return 'detached';
      if (el.disabled || el.getAttribute('aria-disabled') === 'true') return 'disabled';
      if (el.hasAttribute('inert')) return 'inert';
      if (!cfg.checkLayout) return null;
      const cs = win.getComputedStyle(el);
      if (cs.display === 'none') return 'display:none';
      if (cs.visibility === 'hidden') return 'visibility:hidden';
      if (cs.pointerEvents === 'none') return 'pointer-events:none';
      if (parseFloat(cs.opacity) === 0) return 'opacity:0';
      const r = el.getBoundingClientRect();
      if (r.width < 1 || r.height < 1) return 'zero-size';
      if (r.bottom < 0 || r.right < 0 || r.top > win.innerHeight || r.left > win.innerWidth) return 'offscreen';
      const x = Math.min(Math.max(r.left + r.width / 2, 0), win.innerWidth - 1);
      const y = Math.min(Math.max(r.top + r.height / 2, 0), win.innerHeight - 1);
      const top = (el.getRootNode().elementFromPoint || doc.elementFromPoint).call(el.getRootNode(), x, y);
      if (!top) return 'no-hit-target';
      return top === el || el.contains(top) || top.contains(el) ? null : 'covered-by:' + top.tagName + '.' + top.className;
    }
    const isInteractable = (el) => whyNot(el) === null;

    function leavesSite(el) {
      if (el.tagName !== 'A' || !el.getAttribute('href')) return false;
      try {
        const u = new win.URL(el.href, win.location.href);
        if (u.protocol === 'javascript:' || u.hash && u.pathname === win.location.pathname) return false;
        return u.origin !== win.location.origin;
      } catch (_) {
        return true;
      }
    }

    // ---------- action ----------
    function allowedByBudget(el) {
      const now = Date.now();
      const st = clicks.get(el);
      if (st && (st.count >= cfg.maxClicksPerElement || now - st.last < cfg.cooldownMs)) return false;
      while (recentClicks.length && now - recentClicks[0] > 10000) recentClicks.shift();
      return recentClicks.length < cfg.maxClicksPer10s;
    }

    function fire(el, kind) {
      if (leavesSite(el)) { // never follow a sponsor link by accident
        stats.skippedOffsite++;
        return false;
      }
      if (cfg.fullPointerSequence) {
        const r = el.getBoundingClientRect();
        const init = { bubbles: true, cancelable: true, view: win, clientX: r.left + r.width / 2, clientY: r.top + r.height / 2 };
        for (const t of ['pointerdown', 'mousedown', 'pointerup', 'mouseup']) {
          const Ctor = t.startsWith('pointer') && win.PointerEvent ? win.PointerEvent : win.MouseEvent;
          el.dispatchEvent(new Ctor(t, init));
        }
      }
      const prior = (clicks.get(el) || { count: 0 }).count;
      let how = 'el.click';
      if (cfg.nativeClick && prior === 0 && win.top === win) {
        const r = el.getBoundingClientRect();
        cfg.nativeClick(Math.round(r.left + r.width / 2), Math.round(r.top + r.height / 2));
        how = 'native';
      } else {
        el.click();
      }
      if (cfg.debug) console.log('[yellowtv] CLICKED via', how, kind, JSON.stringify(labelOf(el)), el.className);
      const now = Date.now();
      const st = clicks.get(el) || { count: 0, last: 0 };
      st.count++; st.last = now;
      clicks.set(el, st);
      recentClicks.push(now);
      stats.clicked++;
      if (cfg.onClick) {
        try { cfg.onClick({ kind, label: labelOf(el), tag: el.tagName, host: win.location.host }); } catch (_) {}
      }
      return true;
    }

    function process(el, now) {
      const kind = classify(el);
      if (!kind) { pending.delete(el); return; }
      if (kind !== 'rule' && cfg.requireVideoContext && cfg.checkLayout && !overlapsVideo(el)) {
        pending.delete(el); return;
      }
      const why = whyNot(el);
      if (why) { // present but not clickable yet: keep watching
        if (!pending.has(el)) {
          pending.set(el, now);
          if (cfg.debug) console.log('[yellowtv] found', kind, JSON.stringify(labelOf(el)), '- waiting:', why);
        }
        return;
      }
      pending.delete(el);
      if (allowedByBudget(el)) fire(el, kind);
    }

    // ---------- banner hiding ----------
    function isOffsiteHref(a) {
      try {
        const u = new win.URL(a.href, win.location.href);
        return /^https?:$/.test(u.protocol) && siteOf(u.hostname) !== siteOf(win.location.hostname);
      } catch (_) {
        return false;
      }
    }

    function bannerShaped(m) {
      if (!cfg.checkLayout) return true;
      const r = m.getBoundingClientRect();
      return r.width >= 250 && r.height >= 40 && r.height <= 200 && r.width / r.height >= 2.2;
    }

    const AD_SIZES = [[728, 90], [970, 90], [970, 250], [970, 66], [468, 60], [320, 50], [320, 100], [300, 250], [300, 600], [336, 280], [160, 600], [120, 600], [250, 250], [300, 50], [234, 60], [120, 240], [300, 100], [980, 120], [930, 180], [750, 100], [750, 200]];
    const isAdSize = (r) => AD_SIZES.some(([w, h]) => Math.abs(r.width - w) <= 3 && Math.abs(r.height - h) <= 3);
    function hideAdFrames(root) {
      if (!root || !root.querySelectorAll) return;
      const found = [];
      if (root.nodeType === 1 && root.matches && root.matches('iframe, ins.adsbygoogle')) found.push(root);
      root.querySelectorAll('iframe, ins.adsbygoogle').forEach((f) => found.push(f));
      for (const f of found) {
        if (f.hasAttribute('data-yellowtv-hidden')) continue;
        let ad = f.tagName === 'INS';
        if (!ad) {
          try {
            const u = new win.URL(f.src || '', win.location.href);
            if (!f.src || !/^https?:$/.test(u.protocol) || siteOf(u.hostname) === siteOf(win.location.hostname)) continue;
          } catch (_) { continue; }
          ad = isAdSize(f.getBoundingClientRect());
        }
        if (!ad) continue;
        const par = f.parentElement;
        const box = par && par.children.length === 1 && !/^(BODY|HTML|MAIN)$/.test(par.tagName) ? par : f; // an otherwise empty wrapper goes too
        box.style.setProperty('display', 'none', 'important');
        f.setAttribute('data-yellowtv-hidden', '1');
        stats.hiddenBanners++;
        if (cfg.debug) console.log('[yellowtv] hid ad frame ->', f.src || f.className);
      }
    }
    function hideBanners(root) {
      if (!root || !root.querySelectorAll) return;
      const media = [];
      if (root.nodeType === 1 && root.matches && root.matches('img,video')) media.push(root);
      root.querySelectorAll('a[href] img, a[href] video').forEach((m) => media.push(m));
      for (const m of media) {
        const a = m.closest('a[href]');
        if (!a || a.hasAttribute('data-yellowtv-hidden')) continue;
        if (a.textContent.trim().length > 40) continue;   // a card with real text, not a pure banner
        if (!isOffsiteHref(a) || !bannerShaped(m)) continue;
        a.style.setProperty('display', 'none', 'important');
        a.setAttribute('data-yellowtv-hidden', '1');
        stats.hiddenBanners++;
        if (cfg.debug) console.log('[yellowtv] hid banner ->', a.href);
      }
    }

    // ---------- scheduling ----------
    function flush() {
      flushTimer = null;
      if (stopped) return;
      lastFlush = Date.now();
      stats.scans++;
      const out = new Set();
      if (cfg.hideLinkedBanners) (dirty.size > 300 ? [doc] : [...dirty]).forEach(hideBanners);
      if (cfg.hideAdFrames) (dirty.size > 300 ? [doc] : [...dirty]).forEach(hideAdFrames);
      if (dirty.size > 300) collect(doc, out, true); // storm: rescan without the costly shadow-root walk
      else dirty.forEach((n) => collect(n, out));
      dirty = new Set();
      const now = Date.now();
      out.forEach((el) => process(el, now));
      schedulePendingRetry();
    }

    function schedule() {
      if (!flushTimer && !stopped) {
        const wait = Math.max(cfg.debounceMs, cfg.minScanGapMs - (Date.now() - lastFlush));
        flushTimer = win.setTimeout(flush, wait);
      }
    }

    function schedulePendingRetry() {
      if (retryTimer || !pending.size || stopped) return;
      retryTimer = win.setTimeout(() => {
        retryTimer = null;
        const now = Date.now();
        for (const [el, since] of pending) {
          if (now - since > cfg.pendingTimeoutMs || !el.isConnected) pending.delete(el);
          else process(el, now);
        }
        schedulePendingRetry();
      }, cfg.retryMs);
    }

    function observeRoot(r) {
      if (observed.has(r) || stopped) return;
      observed.add(r);
      const mo = new win.MutationObserver((muts) => {
        for (const m of muts) {
          if (m.type === 'childList') m.addedNodes.forEach((n) => dirty.add(n.nodeType === 1 ? n : m.target)); // text swap -> re-scan its element
          else if (m.type === 'characterData') dirty.add(m.target.parentElement || m.target.parentNode);
          else dirty.add(m.target); // attribute flips (disabled, class, style, aria-*)
        }
        schedule();
      });
      mo.observe(r, {
        childList: true,
        subtree: true,
        characterData: true,
        attributes: true,
        attributeFilter: ['class', 'style', 'hidden', 'disabled', 'aria-disabled', 'aria-hidden', 'aria-label', 'title'],
      });
      observers.push(mo);
    }

    // ---------- ad playback fast-forward (for ads that have no skip button) ----------
    let adSaved = null;
    let adTimer = null;
    function adTick() {
      const ff = cfg.adFastForward;
      const video = doc.querySelector(ff.videoSelector || 'video');
      const inAd = !!(video && doc.querySelector(ff.adSelector));
      if (inAd) {
        if (!adSaved) {
          adSaved = { muted: video.muted, rate: video.playbackRate };
          if (cfg.debug) console.log('[yellowtv] ad playback detected, fast-forwarding');
        }
        video.muted = true;
        video.playbackRate = 16;
        if (isFinite(video.duration) && video.duration > 0 && video.currentTime < video.duration - 0.1) {
          video.currentTime = video.duration - 0.05;
          stats.adSeeks = (stats.adSeeks || 0) + 1;
        }
      } else if (adSaved) { // ad ended: restore the user's own audio/speed
        if (video) { video.muted = adSaved.muted; video.playbackRate = adSaved.rate; }
        adSaved = null;
      }
    }
    if (cfg.adFastForward && cfg.adFastForward.adSelector) adTimer = win.setInterval(adTick, 200);

    function scanNow() {
      dirty.add(doc);
      flush();
    }

    if (cfg.debug) console.log('[yellowtv] engine started on', win.location.href, 'rules:', (cfg.selectors || []).length);
    // images report their size only after loading; 'load' doesn't bubble, so listen in the capture phase
    if (cfg.hideLinkedBanners || cfg.hideAdFrames) doc.addEventListener('load', (e) => { if (e.target && ['IMG', 'IFRAME'].includes(e.target.tagName)) { dirty.add(e.target); schedule(); } }, true);
    observeRoot(doc);
    scanNow();

    return {
      stats,
      scanNow,
      stop() {
        stopped = true;
        observers.forEach((o) => o.disconnect());
        if (flushTimer) win.clearTimeout(flushTimer);
        if (retryTimer) win.clearTimeout(retryTimer);
        if (adTimer) win.clearInterval(adTimer);
        pending.clear();
      },
    };
  }

  return {
    start: createAutoSkipper,
    createAutoSkipper,
    DEFAULTS,
    _norm: norm,
  };
});

// Videos that stop by themselves: find out why (no data / data but not moving) and get them going again.
// In the Android app, after repeated freezes the stream is first offered to the native player
// (YellowTVNative.stalled -> true = the app takes over). Works in userscripts too.
(function () {
  'use strict';
  if (window.__yellowtvUnfreeze) return;
  window.__yellowtvUnfreeze = true;
  const log = (m) => { try { console.log('[yellowtv-media] ' + location.hostname + ' ' + m); } catch (_) { /* no console */ } };
  // Keep downloading well ahead while the video plays, and do not hoard what was already watched (hls.js keeps ALL of it by
  // default, which fills the memory of a weak TV box). These are ordinary settings of the hls.js player most sites use.
  const AHEAD = 90;    // seconds
  const BEHIND = 30;
  (function loadAhead() {
    try {
      const page = window.wrappedJSObject || window;   // an extension sees the page's own objects through this
      const bare = (o) => (o && o.wrappedJSObject) || o;
      const expose = (f) => (typeof exportFunction === 'function' ? exportFunction(f, window) : f);
      const tune = (c) => {
        if (!c) return;
        if (!(c.maxBufferLength >= AHEAD)) c.maxBufferLength = AHEAD;
        if (!(c.maxMaxBufferLength >= AHEAD)) c.maxMaxBufferLength = AHEAD;
        if (!(c.backBufferLength <= BEHIND)) c.backBufferLength = BEHIND;
      };
      const patch = (H) => {
        const load = H && H.prototype && H.prototype.loadSource;
        if (typeof load !== 'function') return;
        H.prototype.loadSource = expose(function (url) {
          const me = bare(this);
          try { tune(me.config); log('load ahead ' + me.config.maxBufferLength + 's'); } catch (_) { /* unknown version */ }
          return load.call(me, url);
        });
      };
      let Hls = bare(page.Hls);
      if (Hls) { patch(Hls); return; }
      Object.defineProperty(page, 'Hls', {
        configurable: true, enumerable: true,
        get: expose(() => Hls),
        set: expose((v) => { Hls = bare(v); try { patch(Hls); } catch (_) { /* not hls.js */ } }),
      });
    } catch (_) { /* locked page */ }
  })();
  if (!window.__ytvToast) {   // yellowtv Fx brings its own (wheel.js)
    window.__ytvToast = (msg) => {
      let t = document.getElementById('__ytv_toast');
      if (!t) {
        t = document.createElement('div'); t.id = '__ytv_toast';
        t.style.cssText = 'position:fixed;left:50%;top:12%;transform:translateX(-50%);z-index:2147483647;background:rgba(0,0,0,.8);color:#fff;font:600 20px sans-serif;padding:10px 18px;border-radius:10px;pointer-events:none';
      }
      const host = document.fullscreenElement || document.documentElement;   // only this part is drawn in fullscreen
      if (t.parentNode !== host) host.appendChild(t);
      t.textContent = msg; t.style.display = 'block';
      clearTimeout(t._h); t._h = setTimeout(() => { t.style.display = 'none'; }, 1800);
    };
  }
  const watch = new WeakMap();
  // the site's player gives up with "영상을 불러오지 못했습니다 ... 다시 시도" (e.g. bufferAppendError): press retry and come back to where it was
  let lastGood = 0;
  let resumeAt = 0;
  let resumeUntil = 0;
  let retries = 0;
  let retryAt = 0;
  let lastLen = 0;
  let textAt = 0;
  const retryIfBroken = () => {
    // reading the page's text makes the browser lay it out: never while a video plays, and not often (weak TV boxes)
    if (Date.now() - textAt < 2000) return;
    if ([...document.querySelectorAll('video')].some((v) => !v.paused && !v.ended && v.readyState >= 3)) return;
    textAt = Date.now();
    const txt = document.body && document.body.innerText || '';
    // "재생 시간이 만료되었습니다. 페이지를 새로고침해 주세요.": the site's play address ran out, only a new page gets a new one
    if (/만료[\s\S]{0,30}새로\s*고침/.test(txt) && (back || lastGood > 5)) {
      if (Date.now() - retryAt < 25000) return;
      retryAt = Date.now();
      reload(back ? back.stop : lastGood, back ? back.d : lastLen);
      return;
    }
    if (Date.now() - retryAt < 6000 || retries >= 8) return;
    if (txt.indexOf('불러오지 못했') < 0) return;
    const btn = [...document.querySelectorAll('button,a,[role=button],div,span')].find((e) => {
      const t = (e.textContent || '').trim();
      return t.length <= 8 && /다시\s*시도/.test(t) && e.getBoundingClientRect().width > 0;
    });
    if (!btn) return;
    retryAt = Date.now(); retries++;
    if (lastGood > 5) { resumeAt = lastGood - 2; resumeUntil = Date.now() + 60000; }
    log('player error screen: retry ' + retries + ', resume at ' + resumeAt.toFixed(0));
    btn.click();
  };
  // ---- freeze handling: what to do depends on WHY it froze ----
  //  data is there but it does not move -> the player/decoder is stuck: nudge, replay, then step over the spot
  //  no data ahead                      -> wait; when nothing arrives for long, make the player ask again; when that
  //                                        does not help (player gave up / address expired) load the player anew
  //  the network keeps running dry      -> collect a reserve once instead of stopping every few seconds
  const STUCK_MS = 2500;        // data ahead, not moving
  const GAP_MS = 3500;          // between two attempts, so one can take effect
  const ASK_AGAIN_MS = 7000;    // no new data: doubles every time (asking again restarts the piece being downloaded)
  const RESERVE = 10;           // seconds to collect
  const RESERVE_MAX_MS = 25000;
  const RELOAD_MS = 8000;       // asked again and still nothing
  const num = (x) => x.toFixed(1);
  const toast = (m) => { try { window.__ytvToast(m); } catch (_) { /* no page yet */ } };
  // downloads finished since the picture stopped: 0 = the player is not getting (or not asking for) anything at all
  let doneAt = null;   // stays null where the browser does not tell
  try {
    new PerformanceObserver((l) => { const n = l.getEntries().length; doneAt = (doneAt || []).concat(Array(n).fill(Date.now())).slice(-50); }).observe({ entryTypes: ['resource'] });
  } catch (_) { /* old engine */ }

  // ---- loading the player anew, and going on where it stopped ----
  // The site's play address is only good for a while, and the player's frame keeps the old one: the WHOLE page is loaded
  // anew. The top page keeps the note too, because the new player frame may come from another host.
  const KEY = '__ytvResume';
  const TOP = window === window.top;
  const FRESH = 180000;
  const read = () => { try { return JSON.parse(sessionStorage.getItem(KEY)); } catch (_) { return null; } };
  const write = (o) => { try { sessionStorage.setItem(KEY, JSON.stringify(o)); } catch (_) { /* no storage in this frame */ } };
  const usable = (o) => !!o && typeof o.t === 'number' && typeof o.d === 'number' && Date.now() - o.at < FRESH;
  let note = read();
  let back = null;
  let backFs = false;
  const adopt = (o) => { note = o; if (!o.done) { back = o; backFs = !!o.fs; } };
  if (usable(note)) adopt(note); else note = null;
  // Not location.reload(): Firefox then opens the frames inside with their OLD address again (the expired one).
  // Opening the page's own address does not, but may take the page from the cache, so fetch a new copy into it first.
  const openAnew = () => {
    const url = location.href.split('#')[0];
    let gone = false;
    const go = () => { if (!gone) { gone = true; location.replace(url); } };
    setTimeout(go, 6000);
    try {
      const f = typeof content !== 'undefined' && content && content.fetch ? content.fetch.bind(content) : window.fetch.bind(window);   // the page's own fetch (same cache)
      f(url, { cache: 'reload', credentials: 'include' }).then((x) => x.text()).then(go, go);
    } catch (_) { go(); }
  };
  const topReload = (o) => {
    write(o);
    let last = 0;
    try { last = +sessionStorage.getItem(KEY + 'Top') || 0; sessionStorage.setItem(KEY + 'Top', String(Date.now())); } catch (_) { return; }
    if (Date.now() - last > 10000) openAnew();
  };
  const reload = (t, d) => {   // -> false: gave up
    const again = usable(note) && Math.abs(note.stop - t) < 20 ? note.n : 0;
    if (again >= 3) return false;
    // third time at the same spot: that piece itself is missing, go on behind it
    const o = { stop: t, t: again === 2 ? t + 12 : Math.max(0, t - 1), d: d, n: again + 1, at: Date.now(), fs: backFs || !!document.fullscreenElement };
    note = o; write(o);
    toast('영상을 새로 불러와서 이어 틀게요 (' + o.n + '/3)');
    log('reload ' + o.n + ' at ' + num(t));
    setTimeout(() => { if (TOP) topReload(o); else window.top.postMessage({ __ytvReload: o }, '*'); }, 700);
    return true;
  };
  window.addEventListener('message', (e) => {
    const m = e.data;
    if (!m || typeof m !== 'object' || e.source === window) return;
    if (TOP) {
      if (usable(m.__ytvReload)) topReload(m.__ytvReload);
      else if (m.__ytvWant && usable(read()) && !read().done && e.source) e.source.postMessage({ __ytvBack: read() }, '*');
      else if (m.__ytvDone && read()) write(Object.assign(read(), { done: 1 }));
    } else if (m.__ytvBack && e.source === window.top && usable(m.__ytvBack) && (!note || note.at < m.__ytvBack.at)) adopt(m.__ytvBack);
  });
  if (!TOP) { try { window.top.postMessage({ __ytvWant: 1 }, '*'); } catch (_) { /* gone */ } }
  const goBack = (now) => {
    if (now - back.at > FRESH) { back = null; return; }
    for (const v of document.querySelectorAll('video')) {
      if (v.readyState < 1 || !(Math.abs(v.duration - back.d) < 3)) continue;   // not loaded yet, or an ad
      if (Math.abs(v.currentTime - back.t) > 5) v.currentTime = back.t;
      back = null; note.done = 1; write(note);
      if (!TOP) window.top.postMessage({ __ytvDone: 1 }, '*');
      play(v);
      const ask = () => {
        let shown = 0;
        const remind = setInterval(() => {   // a note fades after ~2 s: keep it up for a while
          if (++shown > 10) { clearInterval(remind); return; }
          toast(v.paused ? '화면을 한 번 누르면 이어서 나와요' : '화면을 한 번 누르면 전체화면으로 돌아가요');
        }, 1000);
        const tap = (e) => {   // a real tap may start sound and fullscreen; the player must not take it as "pause"
          const r = v.getBoundingClientRect();
          if (e.clientX < r.left || e.clientX > r.right || e.clientY < r.top || e.clientY > r.bottom) return;
          document.removeEventListener('click', tap, true); clearInterval(remind);
          if (!v.paused && !backFs) return;
          e.preventDefault(); e.stopImmediatePropagation();
          play(v);
          if (backFs && window.__ytvFullscreen) window.__ytvFullscreen(v);
          backFs = false;
        };
        document.addEventListener('click', tap, true);
        setTimeout(() => { document.removeEventListener('click', tap, true); backFs = false; }, 60000);
      };
      setTimeout(() => { if (v.paused || backFs) ask(); }, 1200);   // sound without a tap may be refused
      return;
    }
  };
  const aheadOf = (v, t) => {
    for (let i = 0; i < v.buffered.length; i++) if (v.buffered.start(i) <= t + 0.1 && v.buffered.end(i) > t) return v.buffered.end(i) - t;
    return 0;
  };
  // a small hole right after the playable part: the start of the next part
  const nextPart = (v, t) => {
    for (let i = 0; i < v.buffered.length; i++) { const s = v.buffered.start(i); if (s > t + 0.1 && s < t + 3) return s; }
    return 0;
  };
  const tell = (v, t, a, what) => {
    log('video FROZEN at ' + num(t) + ' ahead=' + num(a) + ' ready=' + v.readyState + ': ' + what);
    try {
      const q = v.getVideoPlaybackQuality ? v.getVideoPlaybackQuality() : null;
      if (window.__ytvToast) window.__ytvToast('멈춤 ' + t.toFixed(0) + '초 · ' + what + ' · 버퍼 ' + num(a) + ' · 상태 ' + v.readyState + (q ? ' · 버림 ' + q.droppedVideoFrames : '') + (a < 1 && doneAt ? ' · 받음 ' + doneAt.filter((x) => x > Date.now() - 7000).length : ''));
    } catch (_) { /* diagnostics only */ }
  };
  const play = (v) => { const p = v.play(); if (p && p.catch) p.catch(() => {}); };
  const replayAt = (v, to) => { v.pause(); v.currentTime = to; play(v); };
  const fresh = (t, now) => ({ t: t, a: 0, moved: now, grew: now, acted: 0, step: 0, asks: 0, kicks: 0, okSince: now, dry: [], wasDry: false, hold: null, noHold: 0, jumping: 0, gaveUp: false });

  const check = (v, w, now) => {
    const t = v.currentTime || 0;
    const a = aheadOf(v, t);
    if (now < w.jumping) return;

    if (w.hold) {
      if (a > w.hold.a + 0.05) { w.hold.a = a; w.hold.grew = now; }
      const user = !v.paused || Math.abs(t - w.hold.t) > 0.5;   // someone pressed play or moved the slider
      if (user) w.noHold = now + 60000;
      if (user || a >= RESERVE || now - w.hold.at > RESERVE_MAX_MS || now - w.hold.grew > 9000 || v.duration - t - a < 1) {
        w.hold = null; w.t = t; w.a = a; w.moved = w.grew = w.okSince = now;
        if (!user) play(v);
      } else if (window.__ytvToast) window.__ytvToast('끊김 방지: 미리 받는 중 ' + a.toFixed(0) + '/' + RESERVE + '초');
      return;
    }

    if (v.paused || v.ended || t <= 0.5 || (isFinite(v.duration) && v.duration - t < 1)) { w.t = t; w.a = a; w.moved = w.grew = w.okSince = now; w.wasDry = false; return; }

    if (Math.abs(t - w.t) >= 0.05) {   // it moves
      const stood = now - w.moved;
      w.t = t; w.a = a; w.moved = w.grew = now;
      if (now - w.okSince > 15000) { w.step = 0; w.asks = 0; w.kicks = 0; w.gaveUp = false; }
      if (w.wasDry) {
        w.wasDry = false;
        w.dry = w.dry.filter((x) => now - x < 180000);
        if (stood >= 1500) w.dry.push(now);   // shorter ones are not worth a longer stop
        if (stood >= 1500 && w.dry.length >= 2 && a < RESERVE - 2 && now > w.noHold) { v.pause(); w.hold = { t: t, a: a, at: now, grew: now }; }
      }
      return;
    }

    if (a > w.a + 0.05) w.grew = now;
    w.a = a;
    const hole = a < 1 ? nextPart(v, t) : 0;
    if (a < 1 && !hole) w.wasDry = true;
    const still = now - w.moved;
    if (still < 1500) return;
    w.okSince = now;
    if (now - w.acted < GAP_MS) return;

    if (a >= 1 || hole) {
      if (now - Math.max(w.moved, w.grew) < STUCK_MS) return;   // data just came in: it may start by itself
      w.acted = now; w.kicks++;
      if (w.kicks >= 3) {
        try { if (window.YellowTVNative && YellowTVNative.stalled && YellowTVNative.stalled(t)) return; } catch (_) { /* not in the app */ }
      }
      if (hole) { tell(v, t, a, '빈 구간 넘기기'); replayAt(v, hole + 0.05); return; }
      if (w.step === 0 && v.readyState >= 3) w.step = 1;   // looks playable yet stands still: only a replay helps there
      const s = w.step++;
      if (s === 0) { tell(v, t, a, '받았는데 안 나감, 살짝 밀기'); v.currentTime = t + 0.1; }
      else if (s === 1) { tell(v, t, a, '받았는데 안 나감, 되감아 재생'); replayAt(v, Math.max(0, t - 3)); }
      else if (s === 2) { tell(v, t, a, '받았는데 안 나감, 0.5초 넘기기'); replayAt(v, t + 0.5); }
      else { const d = Math.min(10, 2 * (s - 1)); tell(v, t, a, '받았는데 안 나감, ' + d + '초 넘기기'); replayAt(v, t + d); }
      return;
    }

    // Seeking back or forward by a little does not help here: the player keeps waiting for the same dead download.
    // Jumping far away makes it drop that download; coming back makes it ask for the piece anew.
    const idle = now - Math.max(w.moved, w.grew, w.acted);
    if (w.asks && !w.gaveUp && isFinite(v.duration) && idle >= RELOAD_MS) {
      if (reload(t, v.duration)) { w.jumping = now + 15000; return; }
      w.gaveUp = true;
      tell(v, t, a, '새로 불러와도 이 부분이 안 와요');
    }
    if (idle < ASK_AGAIN_MS * Math.pow(2, Math.min(w.asks, 2))) return;
    w.acted = now; w.asks++;
    tell(v, t, a, '인터넷에서 안 옴, 다시 요청 ' + w.asks);
    if (!isFinite(v.duration)) return;   // live
    // it must be a place that is not downloaded yet and not in the same piece, or the player sees no reason to drop anything
    const away = [t + 90, t + 45, t + 20, t - 60, t - 120, t - 300, 0].find((x) => x >= 0 && x < v.duration - 1 && Math.abs(x - t) >= 15 && !aheadOf(v, x));
    if (away === undefined) { replayAt(v, Math.max(0, t - 3)); return; }
    w.jumping = now + 1500;
    v.currentTime = away;
    setTimeout(() => { try { v.currentTime = t; play(v); } catch (_) { /* gone */ } }, 500);
  };

  setInterval(() => {
    try { retryIfBroken(); } catch (_) { /* page gone */ }
    const now = Date.now();
    try { if (back) goBack(now); } catch (_) { /* not ready */ }
    for (const v of document.querySelectorAll('video')) {
      let w = watch.get(v);
      if (!w) { w = fresh(v.currentTime || 0, now); watch.set(v, w); }
      if (now >= w.jumping) {
        if (resumeAt && now < resumeUntil && v.readyState >= 1 && v.currentTime < resumeAt - 3 && v.duration > resumeAt) {
          try { v.currentTime = resumeAt; } catch (_) { /* not seekable yet */ }
          resumeAt = 0;
        }
        if (!v.paused && v.currentTime > 5) { lastGood = v.currentTime; lastLen = v.duration; if (retries && v.currentTime > 10) retries = 0; }
      }
      try { check(v, w, now); } catch (_) { /* gone */ }
    }
  }, 500);
})();

// Picks the per-site config (same rules/sites.json as the desktop app) and starts the engine.
// The two placeholder tokens below are replaced by MainActivity before injection.
(function () {
  if (window.__yellowtvBooted) return;
  window.__yellowtvBooted = true;
  var SITES = {
  "_comment": "host: exact or '*.suffix'. selectors are clicked as-is (no label check). Verify selectors against the live site; they change.",
  "defaults": {
    "heuristics": true,
    "hideLinkedBanners": true,
    "hideAdFrames": true,
    "labelsSkip": ["skip", "skip ad", "skip ads", "skip now", "skip intro", "건너뛰기", "광고 건너뛰기", "스킵"],
    "labelsClose": ["close", "dismiss", "close ad", "닫기", "광고 닫기", "×", "✕", "✖"]
  },
  "sites": [
    {
      "hosts": ["*.youtube.com"],
      "selectors": [
        ".ytp-ad-skip-button",
        ".ytp-ad-skip-button-modern",
        ".ytp-skip-ad-button",
        ".ytp-ad-overlay-close-button"
      ],
      "adFastForward": { "adSelector": ".ad-showing", "videoSelector": "video.html5-main-video" }
    },
    {
      "hosts": ["*"],
      "selectors": [
        ".videoAdUiSkipButton",
        ".jw-skip",
        ".vjs-skip-button",
        "button[aria-label='Skip Ad']",
        "button[aria-label='Close ad']"
      ]
    }
  ]
};
  function hostMatches(p, h) {
    if (p === '*') return true;
    if (p.indexOf('*.') === 0) { var b = p.slice(2); return h === b || h.endsWith('.' + b); }
    return h === p;
  }
  var host = (location.hostname || '').toLowerCase();
  var cfg = Object.assign({}, SITES.defaults, { selectors: [] });
  SITES.sites.forEach(function (s) {
    if (s.hosts.some(function (h) { return hostMatches(h, host); })) {
      cfg.selectors.push.apply(cfg.selectors, s.selectors || []);
      if (s.adFastForward) cfg.adFastForward = s.adFastForward;
    }
  });
  cfg.fullPointerSequence = true; // synthetic click() alone is ignored by some players
  cfg.debug = false;
  if (window.YellowTVAutoSkip) window.YellowTVAutoSkip.start(window, cfg);
})();

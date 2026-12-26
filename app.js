(() => {
'use strict';

const hypot = Math.hypot;
const clamp = (v, lo, hi) => (v < lo ? lo : v > hi ? hi : v);

// ============================================================================
// 1. Scrollbar Visibility Controller
// ============================================================================
(function initScrollbarVisibility() {
    const SCROLLABLE = '.placeholder, .sample-text-input, .svg-output-textarea, .vec-help-body';
    const isFF = navigator.userAgent.toLowerCase().includes('firefox') &&
                 navigator.userAgent.toLowerCase().includes('windows');
    if (isFF) {
        document.querySelectorAll(SCROLLABLE).forEach(el => {
            el.style.setProperty('scrollbar-width', 'thin');
            el.style.setProperty('scrollbar-color', 'transparent transparent');
        });
    }
    document.addEventListener('mouseover', (e) => {
        const el = e.target?.closest?.(SCROLLABLE);
        if (!el) return;
        el.setAttribute('data-scrollbar-visible', '');
        if (isFF) el.style.setProperty('scrollbar-color', 'var(--ui-border-light) transparent');
    }, true);
    document.addEventListener('mouseout', (e) => {
        const el = e.target?.closest?.(SCROLLABLE);
        if (!el) return;
        if (e.relatedTarget && el.contains(e.relatedTarget)) return;
        el.removeAttribute('data-scrollbar-visible');
        if (isFF) el.style.setProperty('scrollbar-color', 'transparent transparent');
    }, true);
    document.addEventListener('scroll', (e) => {
        const el = e.target?.closest?.(SCROLLABLE);
        if (!el) return;
        el.setAttribute('data-scrollbar-visible', '');
        if (isFF) el.style.setProperty('scrollbar-color', 'var(--ui-border-light) transparent');
    }, true);
})();

// ============================================================================
// 2. Canvas Theme Palette & Node/Keypoint Sprite Renderer
// ============================================================================
function readInkShaderTheme() {
    const rs = getComputedStyle(document.documentElement);
    const getVar = (name, fallback) => rs.getPropertyValue(name).trim() || fallback;
    return {
        path_stroke_color: getVar('--cvs-path-stroke', '#808080'),
        handle_line_color: getVar('--cvs-handle-line', '#b0b0b0'),
        path_fill_color: getVar('--cvs-path-fill', '#000000'),
        oncurve_stroke_color: getVar('--cvs-oncurve-stroke', 'rgba(2, 132, 199, 1)'),
        oncurve_fill_color: getVar('--cvs-oncurve-fill', 'rgba(2, 132, 199, 0.6)'),
        control_stroke_color: getVar('--cvs-ctrl-stroke', 'rgba(14, 165, 233, 1)'),
        control_fill_color: getVar('--cvs-ctrl-fill', 'rgba(14, 165, 233, 0.6)'),
        control_back_color: getVar('--cvs-ctrl-back', 'rgba(220, 38, 38, 0.9)'),
        selected_fill_color: getVar('--cvs-selected-fill', 'rgba(250, 204, 21, 0.5)'),
        selected_stroke_color: getVar('--cvs-selected-stroke', 'rgba(202, 138, 4, 1)'),
        body_bg_color: getVar('--cvs-body-bg', 'rgba(255, 255, 255, 1)'),
        panel_bg: getVar('--ui-bg-placeholder', '#f8fafc'),
        guide_stroke: getVar('--cvs-guide-stroke', 'rgba(2, 132, 199, 0.6)'),
        guide_hover_stroke: getVar('--cvs-guide-hover-stroke', 'rgba(250, 204, 21, 0.8)'),
        path_stroke_width: 1,
    };
}

let _theme = readInkShaderTheme();
let _spriteCache = null;
let _spriteDPR = 0;

function _makeSprite(cssSize, drawFn) {
    const dpr = Math.ceil(window.devicePixelRatio || 1);
    const px = Math.ceil(cssSize * dpr);
    const canvas = document.createElement('canvas');
    canvas.width = px;
    canvas.height = px;
    const ctx = canvas.getContext('2d');
    ctx.scale(dpr, dpr);
    drawFn(ctx, cssSize / 2, cssSize / 2);
    return { canvas, half: cssSize / 2, dpr };
}

// Offscreen sprite builder for Bezier on-curve nodes: mode 0=diamond, 1=square, 2=circle
function _buildNodeSprite(mode, baseR, fillStyle, strokeStyle, lineWidth) {
    const extent = mode === 0 ? baseR * 1.25 : mode === 2 ? baseR : baseR * 0.9;
    const cssSize = Math.ceil((extent + Math.max(1, lineWidth / 2)) * 2 + 2);
    return _makeSprite(cssSize, (ctx, cx, cy) => {
        ctx.lineWidth = lineWidth;
        ctx.fillStyle = fillStyle;
        ctx.strokeStyle = strokeStyle;
        ctx.beginPath();
        if (mode === 2) {
            ctx.arc(cx, cy, baseR, 0, Math.PI * 2);
        } else if (mode === 0) {
            const d = baseR * 1.25;
            ctx.moveTo(cx, cy - d); ctx.lineTo(cx + d, cy);
            ctx.lineTo(cx, cy + d); ctx.lineTo(cx - d, cy);
            ctx.closePath();
        } else {
            const s = baseR * 0.9;
            ctx.rect(cx - s, cy - s, s * 2, s * 2);
        }
        ctx.fill();
        ctx.stroke();
    });
}

function _buildHandleSprite(radius, fillStyle, strokeStyle, lineWidth) {
    const cssSize = Math.ceil((radius + Math.max(1, lineWidth / 2)) * 2 + 2);
    return _makeSprite(cssSize, (ctx, cx, cy) => {
        ctx.lineWidth = lineWidth;
        ctx.fillStyle = fillStyle;
        ctx.strokeStyle = strokeStyle;
        ctx.beginPath();
        ctx.arc(cx, cy, radius, 0, Math.PI * 2);
        ctx.fill();
        ctx.stroke();
    });
}

// Offscreen 5-pointed star sprite for user-editable guide keypoints
function _buildStarSprite(outerR, innerR, fillStyle, strokeStyle, lineWidth) {
    const cssSize = Math.ceil((outerR + lineWidth) * 2 + 4);
    return _makeSprite(cssSize, (ctx, cx, cy) => {
        ctx.lineWidth = lineWidth;
        ctx.lineJoin = 'round';
        ctx.lineCap = 'round';
        ctx.fillStyle = fillStyle;
        ctx.strokeStyle = strokeStyle;
        ctx.beginPath();
        for (let i = 0; i < 10; i++) {
            const r = (i % 2 === 0) ? outerR : innerR;
            const ang = -Math.PI / 2 + (i * Math.PI) / 5;
            const x = cx + r * Math.cos(ang), y = cy + r * Math.sin(ang);
            if (i === 0) ctx.moveTo(x, y); else ctx.lineTo(x, y);
        }
        ctx.closePath();
        ctx.fill();
        ctx.stroke();
    });
}

// Directional 30-degree triangle indicator for the start anchor of a Bezier chain
function _drawStartArrow(ctx, cx, cy, angle, baseLength, fillStyle, strokeStyle, lineWidth) {
    const halfAngle = Math.PI / 12;
    const height = (baseLength / 2) / Math.tan(halfAngle);
    const halfBase = baseLength / 2;
    const cos = Math.cos(angle), sin = Math.sin(angle);
    const perpX = -sin, perpY = cos;
    const offset = (2 * height) / 3;
    const ax = cx + offset * cos, ay = cy + offset * sin;
    const bcx = ax - height * cos, bcy = ay - height * sin;
    ctx.beginPath();
    ctx.moveTo(ax, ay);
    ctx.lineTo(bcx + halfBase * perpX, bcy + halfBase * perpY);
    ctx.lineTo(bcx - halfBase * perpX, bcy - halfBase * perpY);
    ctx.closePath();
    ctx.fillStyle = fillStyle;
    ctx.fill();
    ctx.strokeStyle = strokeStyle;
    ctx.lineWidth = lineWidth;
    ctx.stroke();
}

function _ensureSprites() {
    const dpr = Math.ceil(window.devicePixelRatio || 1);
    if (_spriteCache && _spriteDPR === dpr) return;
    const t = _theme;
    const sw = t.path_stroke_width;
    const cache = {};
    for (const mode of [0, 1, 2]) {
        cache[`n_${mode}`] = _buildNodeSprite(mode, 4.2, t.oncurve_fill_color, t.oncurve_stroke_color, sw);
    }
    cache['h'] = _buildHandleSprite(3, t.control_fill_color, t.control_stroke_color, sw);

    cache['star_smooth']     = _buildStarSprite(6.8, 3.0, '#ffffff', t.oncurve_stroke_color, 1.5);
    cache['star_smooth_hov'] = _buildStarSprite(8.0, 3.5, '#ffffff', t.selected_stroke_color, 1.8);
    cache['star_shade']      = _buildStarSprite(6.8, 3.0, '#ffffff', t.control_back_color, 1.5);
    cache['star_shade_hov']  = _buildStarSprite(8.0, 3.5, '#ffffff', t.control_back_color, 1.8);
    cache['star_corner']     = _buildStarSprite(6.8, 3.0, '#ffffff', t.selected_stroke_color, 1.5);
    cache['star_corner_hov'] = _buildStarSprite(8.0, 3.5, '#ffffff', t.selected_stroke_color, 1.8);

    const buildBreakSprite = (arm, strokeColor, lw) => {
        const half = Math.ceil(arm + lw + 3), size = half * 2;
        const c = document.createElement('canvas'); c.width = size * dpr; c.height = size * dpr;
        const g = c.getContext('2d'); g.scale(dpr, dpr); g.translate(half, half);
        g.lineCap = 'round';
        // Crisp white halo so X stays readable on both solid ink and white paper
        g.strokeStyle = '#ffffff'; g.lineWidth = lw + 2.2;
        g.beginPath(); g.moveTo(-arm, -arm); g.lineTo(arm, arm); g.moveTo(arm, -arm); g.lineTo(-arm, arm); g.stroke();
        g.strokeStyle = strokeColor; g.lineWidth = lw;
        g.beginPath(); g.moveTo(-arm, -arm); g.lineTo(arm, arm); g.moveTo(arm, -arm); g.lineTo(-arm, arm); g.stroke();
        return { canvas: c, half };
    };
    cache['break_pt']     = buildBreakSprite(5.0, t.control_back_color, 2.0);
    cache['break_pt_hov'] = buildBreakSprite(6.0, t.selected_stroke_color, 2.3);

    _spriteCache = cache;
    _spriteDPR = dpr;
}

function _drawSprite(ctx, sprite, x, y) {
    const cssSize = sprite.half * 2;
    ctx.drawImage(sprite.canvas, 0, 0, sprite.canvas.width, sprite.canvas.height, x - sprite.half, y - sprite.half, cssSize, cssSize);
}

// Draws read-only Bezier anchor nodes, control handle stems, and control handles.
// Canvas state is isolated with save/restore to prevent style leakage across passes.
function drawInkShaderBezierChain(ctx, chain, mapPt, closed = false) {
    if (!chain || chain.length === 0) return;
    _ensureSprites();
    const t = _theme;

    const nodes = [];
    const nSegs = chain.length;
    for (let i = 0; i < nSegs; i++) {
        const prevSeg = i > 0 ? chain[i - 1] : (closed ? chain[nSegs - 1] : null);
        const seg = chain[i];
        const pt = seg[0], c1 = seg[1], c2 = prevSeg ? prevSeg[2] : null;
        let mode = 1;
        if (c1 && c2) {
            const v1x = c1[0] - pt[0], v1y = c1[1] - pt[1];
            const v2x = pt[0] - c2[0], v2y = pt[1] - c2[1];
            const n1 = hypot(v1x, v1y), n2 = hypot(v2x, v2y);
            if (n1 > 1e-4 && n2 > 1e-4) {
                const dot = (v1x * v2x + v1y * v2y) / (n1 * n2);
                if (dot < 0.985) mode = 0;
                else if (Math.abs(n1 - n2) / Math.max(n1, n2) < 0.12) mode = 2;
            }
        } else if (!closed && i === 0) {
            mode = 0;
        }
        nodes.push({ x: pt[0], y: pt[1], c1, c2, mode, isStart: i === 0, nextPt: seg[3] });
    }
    if (!closed) {
        const last = chain[nSegs - 1];
        nodes.push({ x: last[3][0], y: last[3][1], c1: null, c2: last[2], mode: 0, isStart: false, nextPt: null });
    }

    ctx.save();
    ctx.globalAlpha = 1;
    ctx.setLineDash([]);
    ctx.lineWidth = t.path_stroke_width * 0.75;
    ctx.strokeStyle = t.handle_line_color;
    for (const nd of nodes) {
        const sp = mapPt(nd.x, nd.y);
        if (nd.c1) { const cp = mapPt(nd.c1[0], nd.c1[1]); ctx.beginPath(); ctx.moveTo(sp.x, sp.y); ctx.lineTo(cp.x, cp.y); ctx.stroke(); }
        if (nd.c2) { const cp = mapPt(nd.c2[0], nd.c2[1]); ctx.beginPath(); ctx.moveTo(sp.x, sp.y); ctx.lineTo(cp.x, cp.y); ctx.stroke(); }
    }

    for (const nd of nodes) {
        const sp = mapPt(nd.x, nd.y);
        if (nd.isStart) {
            const fwd = nd.c1 || nd.nextPt;
            if (fwd) {
                const fp = mapPt(fwd[0], fwd[1]);
                const ang = Math.atan2(fp.y - sp.y, fp.x - sp.x);
                _drawStartArrow(ctx, sp.x, sp.y, ang, 4.2 * 0.9 * 2,
                    t.oncurve_fill_color, t.oncurve_stroke_color, t.path_stroke_width);
            } else {
                _drawSprite(ctx, _spriteCache[`n_${nd.mode}`], sp.x, sp.y);
            }
        } else {
            _drawSprite(ctx, _spriteCache[`n_${nd.mode}`], sp.x, sp.y);
        }
    }

    const hs = _spriteCache['h'];
    for (const nd of nodes) {
        if (nd.c1) { const cp = mapPt(nd.c1[0], nd.c1[1]); _drawSprite(ctx, hs, cp.x, cp.y); }
        if (nd.c2) { const cp = mapPt(nd.c2[0], nd.c2[1]); _drawSprite(ctx, hs, cp.x, cp.y); }
    }
    ctx.restore();
}

// ============================================================================
// 3. Dockable Panel & Tab Layout Manager
// ============================================================================
const MIN_PANEL_WIDTH = 200;
const MIN_PANEL_HEIGHT = 100;
function createDockNode(type, data = {}) { return { type, ...data }; }

class DockLayout {
    constructor(container, callbacks = {}) {
        this.container = container;
        this.root = null;
        this.panelDefs = {};
        this._componentRefs = {};
        this._dragInfo = null;
        this._previewEl = document.createElement('div');
        this._previewEl.className = 'dock-preview';
        document.body.appendChild(this._previewEl);
        this._floatedPanels = new Map();
        this._floatGroups = new Map();
        this._panelToGroup = new Map();
        this._floatGroupCounter = 0;
        this._floatZCounter = 1000;
        this.onTabActivate = callbacks.onTabActivate || (() => {});
        this.onPanelClose = callbacks.onPanelClose || (() => {});
        this.onLayoutChange = callbacks.onLayoutChange || (() => {});
    }

    registerPanel(id, def, element) { this.panelDefs[id] = def; this._componentRefs[id] = element; }
    unregisterPanel(id) { delete this.panelDefs[id]; delete this._componentRefs[id]; }
    panelLabel(id) { return this.panelDefs[id]?.label || id; }
    setPanelLabel(id, label) {
        if (this.panelDefs[id]) this.panelDefs[id].label = label;
        document.querySelectorAll(`.dock-tab[data-panel-id="${id}"] > .dock-tab-label`).forEach(el => {
            el.textContent = label;
            el.title = label;
        });
    }
    isClosable(id) { return !!this.panelDefs[id]?.closable; }

    initializeDefault() {
        this.root = createDockNode('split', {
            direction: 'h',
            sizes: [24, 76],
            children: [
                createDockNode('split', {
                    direction: 'v',
                    sizes: [56, 44],
                    children: [
                        createDockNode('leaf', { id: 'properties' }),
                        createDockNode('leaf', { id: 'svg_output' }),
                    ]
                }),
                createDockNode('leaf', { id: 'workspace_empty' }),
            ]
        });
        this._buildDOM();
    }

    // Traverses the dock tree and floating windows to return open image tab IDs in visual order
    getOrderedImageIds(validIds) {
        const order = [], seen = new Set();
        const walk = (n) => {
            if (!n) return;
            if (n.type === 'leaf') {
                if (validIds.has(n.id) && !seen.has(n.id)) { seen.add(n.id); order.push(n.id); }
            } else if (n.type === 'tabs' || n.type === 'split') {
                n.children.forEach(walk);
            }
        };
        walk(this.root);
        for (const group of this._floatGroups.values()) {
            for (const pid of group.panelIds) {
                if (validIds.has(pid) && !seen.has(pid)) { seen.add(pid); order.push(pid); }
            }
        }
        return order;
    }

    addImageTab(id, label, element, existingImageIds) {
        this.registerPanel(id, { label, closable: true, isImageTab: true }, element);
        if (this._replaceLeafId(this.root, 'workspace_empty', id)) { this._rebuild(); this.activatePanel(id); return; }
        for (const eid of existingImageIds) {
            if (eid === id) continue;
            if (this._hasPanelLeaf(eid)) { this._mergeIntoTabs(id, eid, -1, true); this.activatePanel(id); return; }
            if (this._panelToGroup.has(eid)) { this._addPanelToFloat(this._panelToGroup.get(eid), id); this.activatePanel(id); return; }
        }
        if (!this.root) this.root = createDockNode('leaf', { id });
        else if (this.root.type === 'split' && this.root.direction === 'h') {
            this.root.children.push(createDockNode('leaf', { id }));
            this.root.sizes = this.root.children.map((_, i) => i === this.root.children.length - 1 ? 65 : 35 / (this.root.children.length - 1));
        } else {
            this.root = createDockNode('split', { direction: 'h', sizes: [25, 75], children: [this.root, createDockNode('leaf', { id })] });
        }
        this._rebuild();
        this.activatePanel(id);
    }

    removeImageTab(id, hasMoreImages) {
        if (this._panelToGroup.has(id)) {
            this._removePanelFromFloat(id);
        } else if (!hasMoreImages) {
            if (this._replaceLeafId(this.root, id, 'workspace_empty')) { this.unregisterPanel(id); this._rebuild(); return; }
        } else {
            this._removeLeaf(id);
        }
        this.unregisterPanel(id);
        if (!hasMoreImages && !this._hasPanelLeaf('workspace_empty')) {
            if (!this.root) this.root = createDockNode('leaf', { id: 'workspace_empty' });
            else this.root = createDockNode('split', { direction: 'h', sizes: [24, 76], children: [this.root, createDockNode('leaf', { id: 'workspace_empty' })] });
        }
        this._rebuild();
    }

    activatePanel(panelId) {
        const leafEl = this.container.querySelector(`.dock-leaf[data-panel-id="${panelId}"]`);
        if (leafEl) {
            const tabsEl = leafEl.closest('.dock-tabs');
            if (tabsEl) {
                const idx = Array.from(tabsEl.querySelectorAll(':scope > .dock-leaf')).indexOf(leafEl);
                if (idx >= 0) this._activateTab(tabsEl, idx, false);
            }
        }
        const gid = this._panelToGroup.get(panelId);
        if (gid) {
            const group = this._floatGroups.get(gid);
            if (group) {
                const idx = group.panelIds.indexOf(panelId);
                if (idx >= 0) this._activateFloatTab(gid, idx, false);
                this._bringToFront(group.floatEl);
            }
        }
        this.onTabActivate(panelId);
    }

    _replaceLeafId(node, oldId, newId) {
        if (!node) return false;
        if (node.type === 'leaf' && node.id === oldId) { node.id = newId; return true; }
        if (node.type === 'tabs' || node.type === 'split') {
            for (const c of node.children) if (this._replaceLeafId(c, oldId, newId)) return true;
        }
        return false;
    }

    _hasPanelLeaf(panelId) {
        const walk = (n) => {
            if (!n) return false;
            if (n.type === 'leaf') return n.id === panelId;
            if (n.type === 'tabs' || n.type === 'split') return n.children.some(walk);
            return false;
        };
        return walk(this.root);
    }

    _buildDOM() {
        this.container.textContent = '';
        if (!this.root) return;
        this.container.appendChild(this._buildNodeDOM(this.root));
        this._attachComponentElements();
        this._initDragHandles();
        this.onLayoutChange();
    }

    _buildNodeDOM(n) {
        if (n.type === 'leaf') return this._createTabsEl({ type: 'tabs', activeIndex: 0, children: [n], _singleLeaf: true });
        if (n.type === 'tabs') return this._createTabsEl(n);
        if (n.type === 'split') return this._createSplitEl(n);
    }

    _makeTabEl(pid, isActive, onClick) {
        const tb = document.createElement('span');
        tb.className = 'dock-tab' + (isActive ? ' active' : '');
        tb.dataset.panelId = pid;
        const lbl = document.createElement('span');
        lbl.className = 'dock-tab-label';
        lbl.textContent = this.panelLabel(pid);
        lbl.title = this.panelLabel(pid);
        tb.appendChild(lbl);
        if (this.isClosable(pid)) {
            const closeBtn = document.createElement('span');
            closeBtn.className = 'dock-tab-close';
            closeBtn.textContent = '×';
            closeBtn.title = 'Close';
            closeBtn.addEventListener('mousedown', (e) => e.stopPropagation());
            closeBtn.addEventListener('click', (e) => { e.stopPropagation(); this.onPanelClose(pid); });
            tb.appendChild(closeBtn);
        }
        tb.addEventListener('click', onClick);
        return tb;
    }

    _createTabsEl(n) {
        const el = document.createElement('div');
        el.className = 'dock-tabs';
        const actIdx = clamp(n.activeIndex || 0, 0, Math.max(0, n.children.length - 1));
        n.activeIndex = actIdx;
        el.dataset.activeIndex = actIdx;
        el._treeNode = n;
        const skipTabBar = n.children.length === 1 && n.children[0].id === 'workspace_empty';
        if (!skipTabBar) {
            const tabBar = document.createElement('div');
            tabBar.className = 'dock-tab-bar';
            n.children.forEach((c, i) => {
                tabBar.appendChild(this._makeTabEl(c.id, i === actIdx, () => this._activateTab(el, i, true)));
            });
            el.appendChild(tabBar);
        }
        n.children.forEach((c, i) => {
            const leafEl = document.createElement('div');
            leafEl.className = 'dock-leaf' + (i === actIdx ? '' : ' dock-hidden');
            leafEl.dataset.panelId = c.id;
            const content = document.createElement('div');
            content.className = 'dock-content';
            leafEl.appendChild(content);
            el.appendChild(leafEl);
        });
        return el;
    }

    _createSplitEl(n) {
        const el = document.createElement('div');
        el.className = 'dock-split dock-split-' + n.direction;
        el._treeNode = n;
        n.children.forEach((c, i) => {
            if (i > 0) el.appendChild(this._createResizer());
            el.appendChild(this._buildNodeDOM(c));
        });
        const children = Array.from(el.children).filter(ch => !ch.classList.contains('dock-resizer'));
        children.forEach((ch, i) => {
            const basis = n.sizes ? n.sizes[i] + '%' : (100 / children.length) + '%';
            ch.style.flex = `1 1 ${basis}`;
        });
        return el;
    }

    _createResizer() {
        const r = document.createElement('div');
        r.className = 'dock-resizer';
        r.addEventListener('mousedown', (e) => this._startResize(e, r));
        return r;
    }

    _attachComponentElements() {
        for (const id of Object.keys(this.panelDefs)) {
            const comp = this._componentRefs[id];
            if (!comp || this._panelToGroup.has(id)) continue;
            const area = this.container.querySelector(`.dock-leaf[data-panel-id="${id}"] > .dock-content`);
            if (area && !area.contains(comp)) area.appendChild(comp);
        }
    }

    _initDragHandles() {
        this.container.querySelectorAll('.dock-tab').forEach(tab => {
            const pid = tab.dataset.panelId;
            if (!pid || pid === 'workspace_empty') return;
            tab._dragPid = pid;
            tab.removeEventListener('mousedown', this._onPanelDragStart);
            tab.addEventListener('mousedown', this._onPanelDragStart);
        });
    }

    _activateTab(tabsEl, idx, notify = true) {
        const leaves = Array.from(tabsEl.querySelectorAll(':scope > .dock-leaf'));
        const tabs = Array.from(tabsEl.querySelectorAll(':scope > .dock-tab-bar > .dock-tab'));
        leaves.forEach((l, i) => l.classList.toggle('dock-hidden', i !== idx));
        tabs.forEach((t, i) => t.classList.toggle('active', i === idx));
        tabsEl.dataset.activeIndex = idx;
        if (tabsEl._treeNode) tabsEl._treeNode.activeIndex = idx;
        const activeLeaf = leaves[idx];
        if (activeLeaf) {
            const pid = activeLeaf.dataset.panelId;
            const comp = this._componentRefs[pid];
            const content = activeLeaf.querySelector('.dock-content');
            if (comp && content && !content.contains(comp)) content.appendChild(comp);
            if (notify) this.onTabActivate(pid);
        }
        this.onLayoutChange();
    }

    _startResize(e, resizer) {
        e.preventDefault();
        const splitEl = resizer.parentElement;
        if (!splitEl || !splitEl.classList.contains('dock-split')) return;
        const direction = splitEl.classList.contains('dock-split-h') ? 'h' : 'v';
        const children = Array.from(splitEl.children).filter(ch => !ch.classList.contains('dock-resizer'));
        let leftIdx = -1, cnt = 0;
        for (const ch of splitEl.children) {
            if (ch === resizer) { leftIdx = cnt - 1; break; }
            if (!ch.classList.contains('dock-resizer')) cnt++;
        }
        const leftChild = children[leftIdx], rightChild = children[leftIdx + 1];
        if (!leftChild || !rightChild) return;
        const total = direction === 'h' ? splitEl.getBoundingClientRect().width : splitEl.getBoundingClientRect().height;
        const startPos = direction === 'h' ? e.clientX : e.clientY;
        const lStart = direction === 'h' ? leftChild.getBoundingClientRect().width : leftChild.getBoundingClientRect().height;
        const rStart = direction === 'h' ? rightChild.getBoundingClientRect().width : rightChild.getBoundingClientRect().height;
        const minPx = direction === 'h' ? MIN_PANEL_WIDTH : MIN_PANEL_HEIGHT;
        document.body.classList.add(direction === 'h' ? 'is-resizing-h' : 'is-resizing-v');
        const onMove = (ev) => {
            let delta = (direction === 'h' ? ev.clientX : ev.clientY) - startPos;
            delta = clamp(delta, Math.min(0, -(lStart - minPx)), Math.max(0, rStart - minPx));
            const lp = ((lStart + delta) / total) * 100, rp = ((rStart - delta) / total) * 100;
            leftChild.style.flex = `1 1 ${lp}%`;
            rightChild.style.flex = `1 1 ${rp}%`;
            if (splitEl._treeNode && splitEl._treeNode.sizes) {
                splitEl._treeNode.sizes[leftIdx] = lp; splitEl._treeNode.sizes[leftIdx + 1] = rp;
            }
            this.onLayoutChange();
        };
        const onUp = () => {
            document.body.classList.remove('is-resizing-h', 'is-resizing-v');
            document.removeEventListener('mousemove', onMove);
            document.removeEventListener('mouseup', onUp);
        };
        document.addEventListener('mousemove', onMove);
        document.addEventListener('mouseup', onUp);
    }

    _onPanelDragStart = (e) => {
        if (e.button !== 0 || e.target.closest('.dock-tab-close')) return;
        const handle = e.currentTarget;
        this._dragInfo = { panelId: handle._dragPid, startMouseX: e.clientX, startMouseY: e.clientY, handle };
        document.addEventListener('mousemove', this._onPanelDragThreshold);
        document.addEventListener('mouseup', this._onPanelDragCancel);
        e.preventDefault();
    };

    _onPanelDragThreshold = (e) => {
        const info = this._dragInfo;
        if (!info || hypot(e.clientX - info.startMouseX, e.clientY - info.startMouseY) < 6) return;
        document.removeEventListener('mousemove', this._onPanelDragThreshold);
        document.removeEventListener('mouseup', this._onPanelDragCancel);
        const panelId = info.panelId;
        const tabRect = info.handle.getBoundingClientRect();
        const offsetX = info.startMouseX - tabRect.left, offsetY = info.startMouseY - tabRect.top;
        this._dragInfo = null;
        this._floatPanel(panelId, { left: e.clientX, top: e.clientY });
        const group = this._floatGroups.get(this._panelToGroup.get(panelId));
        if (group) {
            group.floatEl.style.left = (e.clientX - offsetX - 6) + 'px';
            group.floatEl.style.top = (e.clientY - offsetY - 6) + 'px';
            this._startFloatLabelDrag(e, group.floatEl, true);
        }
    };

    _onPanelDragCancel = () => {
        document.removeEventListener('mousemove', this._onPanelDragThreshold);
        document.removeEventListener('mouseup', this._onPanelDragCancel);
        this._dragInfo = null;
    };

    _floatPanel(panelId, pos) {
        const comp = this._componentRefs[panelId];
        if (!comp) return;
        const prevRect = comp.getBoundingClientRect();
        this._removeLeaf(panelId);
        const groupId = 'fg_' + (++this._floatGroupCounter);
        const floatEl = document.createElement('div');
        floatEl.className = 'dock-float-window';
        floatEl.dataset.floatGroup = groupId;
        floatEl.dataset.panelId = panelId;
        const w = Math.max(300, Math.min(720, prevRect.width || 420));
        const h = Math.max(240, Math.min(540, prevRect.height || 360));
        floatEl.style.width = w + 'px'; floatEl.style.height = h + 'px';
        floatEl.style.left = clamp(pos.left - w * 0.3, 10, window.innerWidth - 120) + 'px';
        floatEl.style.top = clamp(pos.top - 14, 34, window.innerHeight - 80) + 'px';
        const tabBar = document.createElement('div'); tabBar.className = 'dock-tab-bar';
        floatEl.appendChild(tabBar);
        const body = document.createElement('div'); body.className = 'dock-float-body';
        body.appendChild(comp); floatEl.appendChild(body);
        for (const dir of ['n', 's', 'e', 'w', 'ne', 'nw', 'se', 'sw']) {
            const rh = document.createElement('div');
            rh.className = `dock-float-resize handle-${dir}`;
            rh.addEventListener('mousedown', (ev) => {
                ev.preventDefault(); ev.stopPropagation(); this._bringToFront(floatEl);
                const sx = ev.clientX, sy = ev.clientY, r0 = floatEl.getBoundingClientRect();
                const onMove = (m) => {
                    const dx = m.clientX - sx, dy = m.clientY - sy;
                    let l = r0.left, t = r0.top, nw = r0.width, nh = r0.height;
                    if (dir.includes('e')) nw = Math.max(MIN_PANEL_WIDTH, r0.width + dx);
                    if (dir.includes('s')) nh = Math.max(MIN_PANEL_HEIGHT, r0.height + dy);
                    if (dir.includes('w')) { nw = Math.max(MIN_PANEL_WIDTH, r0.width - dx); l = r0.right - nw; }
                    if (dir.includes('n')) { nh = Math.max(MIN_PANEL_HEIGHT, r0.height - dy); t = Math.max(28, r0.bottom - nh); }
                    floatEl.style.left = l + 'px'; floatEl.style.top = t + 'px';
                    floatEl.style.width = nw + 'px'; floatEl.style.height = nh + 'px';
                    this.onLayoutChange();
                };
                const onUp = () => { document.removeEventListener('mousemove', onMove); document.removeEventListener('mouseup', onUp); };
                document.addEventListener('mousemove', onMove); document.addEventListener('mouseup', onUp);
            });
            floatEl.appendChild(rh);
        }
        tabBar.addEventListener('mousedown', (e) => {
            if (e.target.closest('.dock-tab-close')) return;
            const tab = e.target.closest('.dock-tab');
            if (tab) {
                const pid = tab.dataset.panelId, group = this._floatGroups.get(groupId);
                if (group) {
                    const idx = group.panelIds.indexOf(pid);
                    if (idx >= 0) this._activateFloatTab(groupId, idx, true);
                    if (group.panelIds.length > 1) this._startFloatTabDrag(e, floatEl, pid);
                    else this._startFloatLabelDrag(e, floatEl, false);
                }
                return;
            }
            this._startFloatLabelDrag(e, floatEl, false);
        });
        floatEl.addEventListener('mousedown', () => this._bringToFront(floatEl));
        document.body.appendChild(floatEl);
        this._floatGroups.set(groupId, { floatEl, panelIds: [panelId] });
        this._panelToGroup.set(panelId, groupId);
        this._floatedPanels.set(panelId, { floatEl, comp });
        this._updateFloatTabBar(groupId);
        this._bringToFront(floatEl);
        this._rebuild();
    }

    _bringToFront(floatEl) { floatEl.style.zIndex = ++this._floatZCounter; }

    _updateFloatTabBar(groupId) {
        const group = this._floatGroups.get(groupId); if (!group) return;
        const tabBar = group.floatEl.querySelector('.dock-tab-bar'); tabBar.textContent = '';
        const activePid = group.floatEl.dataset.panelId;
        group.panelIds.forEach((pid, i) => {
            tabBar.appendChild(this._makeTabEl(pid, pid === activePid, () => this._activateFloatTab(groupId, i, true)));
        });
    }

    _activateFloatTab(groupId, idx, notify = true) {
        const group = this._floatGroups.get(groupId);
        if (!group || idx < 0 || idx >= group.panelIds.length) return;
        const pid = group.panelIds[idx];
        group.floatEl.dataset.panelId = pid;
        const body = group.floatEl.querySelector('.dock-float-body'); body.textContent = '';
        const comp = this._componentRefs[pid]; if (comp) body.appendChild(comp);
        this._updateFloatTabBar(groupId);
        if (notify) this.onTabActivate(pid);
        this.onLayoutChange();
    }

    _addPanelToFloat(targetGroupId, panelId, insertIdx = -1) {
        const comp = this._componentRefs[panelId]; if (!comp) return;
        this._removePanelFromFloat(panelId); this._removeLeaf(panelId);
        const group = this._floatGroups.get(targetGroupId); if (!group) return;
        if (insertIdx >= 0 && insertIdx <= group.panelIds.length) group.panelIds.splice(insertIdx, 0, panelId);
        else group.panelIds.push(panelId);
        this._panelToGroup.set(panelId, targetGroupId);
        this._floatedPanels.set(panelId, { floatEl: group.floatEl, comp });
        this._activateFloatTab(targetGroupId, group.panelIds.indexOf(panelId), true);
        this._rebuild();
    }

    _removePanelFromFloat(panelId) {
        const gid = this._panelToGroup.get(panelId); if (!gid) return;
        const group = this._floatGroups.get(gid);
        this._panelToGroup.delete(panelId); this._floatedPanels.delete(panelId);
        if (!group) return;
        const idx = group.panelIds.indexOf(panelId);
        if (idx >= 0) group.panelIds.splice(idx, 1);
        if (group.panelIds.length === 0) { group.floatEl.remove(); this._floatGroups.delete(gid); }
        else this._activateFloatTab(gid, Math.max(0, idx - 1), false);
    }

    _startFloatTabDrag(e, floatEl, tabPanelId) {
        const sx = e.clientX, sy = e.clientY;
        const onThreshold = (ev) => {
            if (hypot(ev.clientX - sx, ev.clientY - sy) < 6) return;
            document.removeEventListener('mousemove', onThreshold); document.removeEventListener('mouseup', onCancel);
            this._removePanelFromFloat(tabPanelId);
            this._floatPanel(tabPanelId, { left: ev.clientX, top: ev.clientY });
            const ng = this._floatGroups.get(this._panelToGroup.get(tabPanelId));
            if (ng) this._startFloatLabelDrag(ev, ng.floatEl, true);
        };
        const onCancel = () => { document.removeEventListener('mousemove', onThreshold); document.removeEventListener('mouseup', onCancel); };
        document.addEventListener('mousemove', onThreshold); document.addEventListener('mouseup', onCancel);
    }

    _startFloatLabelDrag(e, floatEl, bypassThreshold = false) {
        e.preventDefault(); this._bringToFront(floatEl);
        const panelId = floatEl.dataset.panelId, sx = e.clientX, sy = e.clientY;
        const sl = parseFloat(floatEl.style.left) || 0, st = parseFloat(floatEl.style.top) || 0;
        const onMove = (ev) => {
            floatEl.style.left = clamp(sl + ev.clientX - sx, -floatEl.offsetWidth + 60, window.innerWidth - 60) + 'px';
            floatEl.style.top = clamp(st + ev.clientY - sy, 28, window.innerHeight - 40) + 'px';
            this._dragInfo = { panelId };
            const target = this._findFloatDropTarget(ev.clientX, ev.clientY, floatEl) || this._findDropTarget(ev.clientX, ev.clientY);
            this._dragInfo = null;
            this._updateDragPreview(target);
        };
        const onUp = (ev) => {
            document.removeEventListener('mousemove', onMove); document.removeEventListener('mouseup', onUp);
            this._cleanupDragPreview();
            this._dragInfo = { panelId };
            const target = this._findFloatDropTarget(ev.clientX, ev.clientY, floatEl) || this._findDropTarget(ev.clientX, ev.clientY);
            this._dragInfo = null;
            if (!target) return;
            if (target.zone === 'float-merge' && target.groupId) this._addPanelToFloat(target.groupId, panelId, target.insertIdx ?? -1);
            else if (target.zone === 'empty-dock') { this._removePanelFromFloat(panelId); this.root = createDockNode('leaf', { id: panelId }); this._rebuild(); }
            else {
                this._removePanelFromFloat(panelId);
                if (target.zone === 'merge' && target.panelId) this._mergeIntoTabs(panelId, target.panelId, target.insertIdx ?? -1, true);
                else if (target.zone === 'insert' && target.panelId) this._insertAtPanel(panelId, target.panelId, target.edge);
            }
            this.activatePanel(panelId);
        };
        if (bypassThreshold) { document.addEventListener('mousemove', onMove); document.addEventListener('mouseup', onUp); onMove(e); }
        else {
            const onThreshold = (ev) => {
                if (hypot(ev.clientX - sx, ev.clientY - sy) < 5) return;
                document.removeEventListener('mousemove', onThreshold); document.removeEventListener('mouseup', onCancel);
                document.addEventListener('mousemove', onMove); document.addEventListener('mouseup', onUp); onMove(ev);
            };
            const onCancel = () => { document.removeEventListener('mousemove', onThreshold); document.removeEventListener('mouseup', onCancel); };
            document.addEventListener('mousemove', onThreshold); document.addEventListener('mouseup', onCancel);
        }
    }

    _calcTabInsertIndex(tabBar, cx) {
        const tabs = Array.from(tabBar.querySelectorAll('.dock-tab'));
        let insertIdx = tabs.length, lineX = tabBar.getBoundingClientRect().left + 6;
        for (let i = 0; i < tabs.length; i++) {
            const r = tabs[i].getBoundingClientRect();
            if (cx < r.left + r.width / 2) return { insertIdx: i, lineX: r.left, top: r.top, height: r.height };
            lineX = r.right;
        }
        const br = tabBar.getBoundingClientRect();
        return { insertIdx, lineX, top: br.top + 3, height: br.height - 6 };
    }

    _findFloatDropTarget(cx, cy, currentFloatEl) {
        for (const [gid, group] of this._floatGroups.entries()) {
            if (group.floatEl === currentFloatEl) continue;
            const tabBar = group.floatEl.querySelector('.dock-tab-bar'); if (!tabBar) continue;
            const r = tabBar.getBoundingClientRect();
            if (cx >= r.left && cx <= r.right && cy >= r.top && cy <= r.bottom) {
                const ins = this._calcTabInsertIndex(tabBar, cx);
                return { zone: 'float-merge', groupId: gid, insertIdx: ins.insertIdx, rect: { left: ins.lineX - 1.5, top: ins.top, width: 3, height: ins.height }, isLine: true };
            }
        }
        return null;
    }

    _findDropTarget(cx, cy) {
        const cr = this.container.getBoundingClientRect();
        if (cx < cr.left || cx > cr.right || cy < cr.top || cy > cr.bottom) return null;
        if (!this.root) return { zone: 'empty-dock', rect: cr };
        for (const tabBar of this.container.querySelectorAll('.dock-tab-bar')) {
            const r = tabBar.getBoundingClientRect();
            if (r.width === 0 || r.height === 0) continue;
            if (cx >= r.left && cx <= r.right && cy >= r.top && cy <= r.bottom) {
                const firstTab = tabBar.querySelector('.dock-tab');
                if (firstTab) {
                    const ins = this._calcTabInsertIndex(tabBar, cx);
                    return { zone: 'merge', panelId: firstTab.dataset.panelId, insertIdx: ins.insertIdx, rect: { left: ins.lineX - 1.5, top: ins.top, width: 3, height: ins.height }, isLine: true };
                }
            }
        }
        for (const tabsEl of this.container.querySelectorAll('.dock-tabs')) {
            const leaf = tabsEl.querySelector(':scope > .dock-leaf'); if (!leaf) continue;
            const pid = leaf.dataset.panelId, r = tabsEl.getBoundingClientRect();
            if (cx < r.left || cx > r.right || cy < r.top || cy > r.bottom) continue;
            const rx = (cx - r.left) / r.width, ry = (cy - r.top) / r.height;
            if (rx < 0.25) return { zone: 'insert', panelId: pid, edge: 'left', rect: { left: r.left, top: r.top, width: 4, height: r.height }, isLine: true };
            if (rx > 0.75) return { zone: 'insert', panelId: pid, edge: 'right', rect: { left: r.right - 4, top: r.top, width: 4, height: r.height }, isLine: true };
            if (ry < 0.25) return { zone: 'insert', panelId: pid, edge: 'top', rect: { left: r.left, top: r.top, width: r.width, height: 4 }, isLine: true };
            if (ry > 0.75) return { zone: 'insert', panelId: pid, edge: 'bottom', rect: { left: r.left, top: r.bottom - 4, width: r.width, height: 4 }, isLine: true };
            return { zone: 'merge', panelId: pid, insertIdx: -1, rect: r, isLine: false };
        }
        return null;
    }

    _updateDragPreview(target) {
        if (!target || !target.rect) { this._cleanupDragPreview(); return; }
        const p = this._previewEl;
        p.className = 'dock-preview visible ' + (target.isLine ? 'dock-preview-insert' : 'dock-preview-merge');
        p.style.left = target.rect.left + 'px'; p.style.top = target.rect.top + 'px';
        p.style.width = target.rect.width + 'px'; p.style.height = target.rect.height + 'px';
    }
    _cleanupDragPreview() { this._previewEl.className = 'dock-preview'; }

    _findParentInfo(targetId) {
        const walk = (n, parent) => {
            if (!n) return null;
            if (n.type === 'leaf' && n.id === targetId) return { node: n, parent, idx: parent ? parent.children.indexOf(n) : -1 };
            if (n.type === 'tabs' && n.children.some(c => c.id === targetId)) return { node: n, parent, idx: parent ? parent.children.indexOf(n) : -1 };
            if (n.type === 'split') { for (const c of n.children) { const r = walk(c, n); if (r) return r; } }
            return null;
        };
        return walk(this.root, null);
    }

    _mergeIntoTabs(draggedId, targetId, insertIdx = -1, activate = true) {
        this._removeLeaf(draggedId);
        const info = this._findParentInfo(targetId);
        if (!info) { this.root = createDockNode('leaf', { id: draggedId }); this._rebuild(); return; }
        const tn = info.node, newLeaf = createDockNode('leaf', { id: draggedId });
        if (tn.type === 'leaf') {
            const ch = (insertIdx === 0) ? [newLeaf, tn] : [tn, newLeaf];
            const tabsNode = createDockNode('tabs', { activeIndex: activate ? ch.indexOf(newLeaf) : 0, children: ch });
            if (info.parent) info.parent.children[info.idx] = tabsNode; else this.root = tabsNode;
        } else if (tn.type === 'tabs') {
            const pos = (insertIdx >= 0 && insertIdx <= tn.children.length) ? insertIdx : tn.children.length;
            tn.children.splice(pos, 0, newLeaf);
            if (activate) tn.activeIndex = pos;
        }
        this._rebuild();
    }

    _insertAtPanel(draggedId, targetId, edge) {
        this._removeLeaf(draggedId);
        const info = this._findParentInfo(targetId);
        if (!info) { this.root = createDockNode('leaf', { id: draggedId }); this._rebuild(); return; }
        const dir = (edge === 'left' || edge === 'right') ? 'h' : 'v';
        const before = (edge === 'left' || edge === 'top');
        const newLeaf = createDockNode('leaf', { id: draggedId });
        if (info.parent && info.parent.type === 'split' && info.parent.direction === dir) {
            const pos = before ? info.idx : info.idx + 1;
            info.parent.children.splice(pos, 0, newLeaf);
            info.parent.sizes = info.parent.children.map(() => 100 / info.parent.children.length);
        } else {
            const split = createDockNode('split', { direction: dir, sizes: [50, 50], children: before ? [newLeaf, info.node] : [info.node, newLeaf] });
            if (info.parent) info.parent.children[info.idx] = split; else this.root = split;
        }
        this._rebuild();
    }

    _removeLeaf(id) {
        if (!this.root) return;
        const walk = (n, parent) => {
            if (n.type === 'split') {
                for (let i = n.children.length - 1; i >= 0; i--) {
                    const c = n.children[i];
                    if (c.type === 'leaf' && c.id === id) {
                        n.children.splice(i, 1);
                        if (n.sizes && n.sizes.length > n.children.length) {
                            n.sizes.splice(i, 1);
                            const tot = n.sizes.reduce((a, b) => a + b, 0);
                            if (tot > 0) n.sizes = n.sizes.map(s => (s / tot) * 100);
                        }
                    } else walk(c, n);
                }
                if (n.children.length === 1 && parent) parent.children[parent.children.indexOf(n)] = n.children[0];
            } else if (n.type === 'tabs') {
                for (let i = n.children.length - 1; i >= 0; i--) {
                    if (n.children[i].id === id) {
                        n.children.splice(i, 1);
                        if (i === n.activeIndex) n.activeIndex = Math.max(0, i - 1);
                        else if (n.activeIndex >= n.children.length) n.activeIndex = Math.max(0, n.children.length - 1);
                        if (n.children.length === 1 && parent) parent.children[parent.children.indexOf(n)] = n.children[0];
                        return;
                    }
                }
            }
        };
        walk(this.root, null);
        while (this.root && this.root.type === 'split' && this.root.children.length === 1) this.root = this.root.children[0];
        while (this.root && this.root.type === 'tabs' && this.root.children.length === 1) {
            this.root = this.root.children[0]; if (this.root.type !== 'leaf') this.root.type = 'leaf';
        }
        if (this.root && this.root.type === 'tabs' && this.root.children.length === 0) this.root = null;
        if (this.root?.type === 'leaf' && this.root.id === id) this.root = null;
    }

    _rebuild() { this._buildDOM(); }
}


// ============================================================================
// 4. Non-Blocking v25 Web Worker Bridge (4-Tier Incremental Latest-Wins Queue)
// ============================================================================
class V25WorkerBridge {
    constructor() {
        // Algorithm worker entry (pure computation; separate from UI code).
        this._url = new URL('vectorizer-worker.js', document.baseURI).href;
        this._jobCounter = 0;
        // One dedicated Web Worker per open tab: zero cross-tab queueing delay, instant termination on close!
        this._slots = new Map(); // docId -> { worker, inFlight, pending, handlers }
    }

    _ensureSlot(docId) {
        let slot = this._slots.get(docId);
        if (!slot) {
            const worker = new Worker(this._url);
            slot = { worker, inFlight: false, pending: null, handlers: null };
            worker.onmessage = (ev) => {
                const msg = ev.data;
                if (!msg) return;
                const h = slot.handlers;
                if (msg.type === 'progress') {
                    if (h && h.onProgress) h.onProgress(msg.jobId, msg.pct, msg.message);
                } else if (msg.type === 'result') {
                    slot.inFlight = false;
                    if (h && h.onResult) h.onResult(msg.jobId, msg.result, msg.stats);
                    this._pumpSlot(docId);
                } else if (msg.type === 'error') {
                    slot.inFlight = false;
                    if (h && h.onError) h.onError(msg.jobId, msg.error);
                    this._pumpSlot(docId);
                }
            };
            worker.onerror = (err) => {
                const failedJobId = slot.activeJobId;
                slot.inFlight = false;
                console.error('V25 Worker Error:', err);
                const msg = (err && (err.message || err.error)) ? String(err.message || err.error) : String(err);
                if (slot.handlers && slot.handlers.onError) slot.handlers.onError(failedJobId, msg);
                this._pumpSlot(docId);
            };
            this._slots.set(docId, slot);
        }
        return slot;
    }

    registerDoc(docId, handlers) {
        const slot = this._ensureSlot(docId);
        slot.handlers = handlers;
    }

    disposeDoc(docId) {
        const slot = this._slots.get(docId);
        if (!slot) return;
        this._slots.delete(docId);
        try { slot.worker.terminate(); } catch (_) {}
    }

    enqueueInit(docId, rgbaBuffer, origW, origH, params) {
        const slot = this._ensureSlot(docId);
        const jobId = ++this._jobCounter;
        slot.pending = {
            payload: { type: 'initDoc', docId, jobId, rgbaBuffer, origW, origH, params },
            transfer: [rgbaBuffer]
        };
        this._pumpSlot(docId);
        return jobId;
    }

    enqueueSolve(docId, params) {
        const slot = this._ensureSlot(docId);
        const jobId = ++this._jobCounter;
        if (slot.pending && slot.pending.payload.type === 'initDoc') {
            slot.pending.payload.params = params;
            slot.pending.payload.jobId = jobId;
            return jobId;
        }
        const prevWasReextract = slot.pending && slot.pending.payload.type === 'reextractDoc';
        slot.pending = {
            payload: { type: prevWasReextract ? 'reextractDoc' : 'solveDoc', docId, jobId, params },
            transfer: []
        };
        this._pumpSlot(docId);
        return jobId;
    }

    enqueueReextract(docId, params) {
        const slot = this._ensureSlot(docId);
        const jobId = ++this._jobCounter;
        if (slot.pending && slot.pending.payload.type === 'initDoc') {
            slot.pending.payload.params = params;
            slot.pending.payload.jobId = jobId;
            return jobId;
        }
        slot.pending = {
            payload: { type: 'reextractDoc', docId, jobId, params },
            transfer: []
        };
        this._pumpSlot(docId);
        return jobId;
    }

    _pumpSlot(docId) {
        const slot = this._slots.get(docId);
        if (!slot || slot.inFlight || !slot.pending) return;
        const item = slot.pending;
        slot.pending = null;
        slot.inFlight = true;
        slot.activeJobId = item.payload ? item.payload.jobId : null;
        slot.worker.postMessage(item.payload, item.transfer);
    }
}

const v25Worker = new V25WorkerBridge();

function extractImageRgbaBuffer(img) {
    const w = img.naturalWidth || img.width;
    const h = img.naturalHeight || img.height;
    const oc = document.createElement('canvas');
    oc.width = w; oc.height = h;
    const ctx = oc.getContext('2d', { willReadFrequently: true });
    ctx.drawImage(img, 0, 0, w, h);
    return ctx.getImageData(0, 0, w, h).data.buffer;
}

// ============================================================================
// 5. SVG Serialization & Project Import/Export
// ============================================================================
function escAttr(s) {
    return String(s).replace(/&/g, '&amp;').replace(/"/g, '&quot;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
}

function escXmlText(s) {
    return String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
}

function ensureImageDataUrl(img, existingUrl) {
    if (existingUrl && typeof existingUrl === 'string' && existingUrl.startsWith('data:image/')) {
        return existingUrl;
    }
    const oc = document.createElement('canvas');
    oc.width = img.naturalWidth || img.width;
    oc.height = img.naturalHeight || img.height;
    oc.getContext('2d').drawImage(img, 0, 0);
    return oc.toDataURL('image/png');
}

function serializeDocProjectPayload(doc) {
    const f = v => Number(Number(v).toFixed(2));
    return {
        version: 1,
        filename: doc.filename,
        width: doc.W,
        height: doc.H,
        imageDataUrl: ensureImageDataUrl(doc.img, doc.imageDataUrl),
        settings: {
            imageOpacity: doc.imageOpacity,
            shadeFillOpacity: doc.shadeFillOpacity,
            shadeStrokeOpacity: doc.shadeStrokeOpacity,
            hairlineOpacity: doc.hairlineOpacity,
            strokeWidth: doc.strokeWidth,
            workSize: doc.workSize,
            hairSens: doc.hairSens,
            searchR: doc.searchR,
            breakR: doc.breakR,
            fitErr: doc.fitErr,
            showKeypointUI: !!doc.showKeypointUI,
            showBezierUI: !!doc.showBezierUI,
            solveMode: doc.solveMode || 'auto_guide'
        },
        strokes: doc.strokes.map(st => ({
            pts: (st.pts || []).map(p => ({
                x: f(p.x),
                y: f(p.y),
                kind: p.kind === 'corner' ? 'corner' : 'smooth',
                shadeAfter: !!p.shadeAfter
            }))
        })),
        breaks: (doc.breaks || []).map(b => ({
            x: f(b.x),
            y: f(b.y),
            r: f(clamp((b.r !== undefined && b.r !== null && Number.isFinite(Number(b.r))) ? Number(b.r) : doc.breakR, 1, 60))
        }))
    };
}

function buildLayerGroupLines(doc, layerId, includeProjectData = false) {
    const f = v => Number(v.toFixed(2));
    const sw = f(doc.strokeWidth);
    const hairStrokeAttrs = sw > 0
        ? `stroke="#000000" stroke-width="${sw}" stroke-linecap="round" stroke-linejoin="miter" stroke-miterlimit="3.5"`
        : `stroke="none"`;
    const shadeStrokeAttrs = sw > 0
        ? `stroke="#000000" stroke-width="${sw}" stroke-linecap="round" stroke-linejoin="round"`
        : `stroke="none"`;
    const safeName = escAttr(doc.filename);
    const lines = [
        `  <g id="${escAttr(layerId)}" data-name="${safeName}">`
    ];
    if (includeProjectData) {
        const jsonStr = JSON.stringify(serializeDocProjectPayload(doc));
        lines.push(`    <metadata data-inkshader-layer="1">${escXmlText(jsonStr)}</metadata>`);
    }
    const res = doc.result;
    if (res) {
        res.hairPaths.forEach((chain, idx) => {
            if (!chain.length) return;
            let d = `M ${f(chain[0][0][0])} ${f(chain[0][0][1])}`;
            for (const b of chain) d += ` C ${f(b[1][0])} ${f(b[1][1])}, ${f(b[2][0])} ${f(b[2][1])}, ${f(b[3][0])} ${f(b[3][1])}`;
            lines.push(`    <path id="${escAttr(layerId)}_hairline_${idx}" d="${d}" fill="none" ${hairStrokeAttrs}/>`);
        });
        res.shadePaths.forEach((sh, idx) => {
            let d = `M ${f(sh.left[0][0][0])} ${f(sh.left[0][0][1])}`;
            for (const b of sh.left) d += ` C ${f(b[1][0])} ${f(b[1][1])}, ${f(b[2][0])} ${f(b[2][1])}, ${f(b[3][0])} ${f(b[3][1])}`;
            for (let i = sh.right.length - 1; i >= 0; i--) {
                const b = sh.right[i];
                d += ` C ${f(b[2][0])} ${f(b[2][1])}, ${f(b[1][0])} ${f(b[1][1])}, ${f(b[0][0])} ${f(b[0][1])}`;
            }
            d += ' Z';
            lines.push(`    <path id="${escAttr(layerId)}_shade_${idx}" d="${d}" fill="#000000" ${shadeStrokeAttrs}/>`);
        });
    }
    lines.push('  </g>');
    return lines;
}

function sanitizeSvgId(name, usedIds) {
    let base = String(name).replace(/[^a-zA-Z0-9_\-\.]/g, '_');
    if (!base || !/^[a-zA-Z_]/.test(base)) base = 'layer_' + base;
    let id = base, n = 2;
    while (usedIds.has(id)) id = `${base}_${n++}`;
    usedIds.add(id);
    return id;
}

function buildSingleDocSvg(doc) {
    const used = new Set(), lid = sanitizeSvgId(doc.filename, used);
    return [
        `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 ${doc.W} ${doc.H}" width="${doc.W}" height="${doc.H}">`,
        ...buildLayerGroupLines(doc, lid, false),
        '</svg>'
    ].join('\n');
}

function buildCombinedMultiLayerSvg(docs, includeProjectData = false) {
    if (!docs || docs.length === 0) return '';
    let maxW = 0, maxH = 0;
    for (const d of docs) { if (d.W > maxW) maxW = d.W; if (d.H > maxH) maxH = d.H; }
    const used = new Set();
    const projectAttr = includeProjectData ? ' data-inkshader-project="1"' : '';
    const lines = [
        `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 ${maxW} ${maxH}" width="${maxW}" height="${maxH}"${projectAttr}>`
    ];
    for (const doc of docs) lines.push(...buildLayerGroupLines(doc, sanitizeSvgId(doc.filename, used), includeProjectData));
    lines.push('</svg>');
    return lines.join('\n');
}

function parseProjectSvgText(svgText) {
    const parser = new DOMParser();
    const xmlDoc = parser.parseFromString(svgText, 'image/svg+xml');
    if (xmlDoc.querySelector('parsererror')) return null;
    const metaNodes = xmlDoc.querySelectorAll('metadata[data-inkshader-layer]');
    if (!metaNodes || metaNodes.length === 0) return [];
    const layers = [];
    for (const node of metaNodes) {
        try {
            const payload = JSON.parse(node.textContent || '');
            if (payload && typeof payload.imageDataUrl === 'string' && payload.imageDataUrl.startsWith('data:image/')) {
                const parentG = node.parentElement;
                const fallbackName = parentG?.getAttribute('data-name') || parentG?.getAttribute('id') || `layer_${layers.length + 1}.png`;
                layers.push({
                    filename: payload.filename || fallbackName,
                    imageDataUrl: payload.imageDataUrl,
                    settings: payload.settings || {},
                    strokes: Array.isArray(payload.strokes) ? payload.strokes : [],
                    breaks: Array.isArray(payload.breaks) ? payload.breaks : []
                });
            }
        } catch (_) {
            // Skip malformed layer metadata entries
        }
    }
    return layers;
}

// ============================================================================
// 6. Command History Stack (Undo / Redo)
// ============================================================================
class CommandHistory {
    constructor(maxLen = 200) { this.undoStack = []; this.redoStack = []; this.maxLen = maxLen; }
    execute(cmd) {
        cmd.execute(); this.undoStack.push(cmd);
        if (this.undoStack.length > this.maxLen) this.undoStack.shift();
        this.redoStack.length = 0;
    }
    pushExecuted(cmd) {
        this.undoStack.push(cmd);
        if (this.undoStack.length > this.maxLen) this.undoStack.shift();
        this.redoStack.length = 0;
    }
    undo() { if (!this.undoStack.length) return false; const cmd = this.undoStack.pop(); cmd.undo(); this.redoStack.push(cmd); return true; }
    redo() { if (!this.redoStack.length) return false; const cmd = this.redoStack.pop(); cmd.execute(); this.undoStack.push(cmd); return true; }
}

class AddKeypointCommand {
    constructor(doc, pt, shadeForIncomingSeg) {
        this.doc = doc; this.pt = { ...pt }; this.shadeForIncomingSeg = !!shadeForIncomingSeg;
        this.prevActiveStroke = doc.activeStroke;
        this.createdStroke = (doc.activeStroke < 0 || !doc.strokes[doc.activeStroke]);
        this.strokeIdx = this.createdStroke ? doc.strokes.length : doc.activeStroke;
        this.prevTailShade = (!this.createdStroke && doc.strokes[this.strokeIdx].pts.length > 0)
            ? doc.strokes[this.strokeIdx].pts[doc.strokes[this.strokeIdx].pts.length - 1].shadeAfter : false;
    }
    execute() {
        if (this.createdStroke) this.doc.strokes.splice(this.strokeIdx, 0, { pts: [{ ...this.pt }] });
        else {
            const st = this.doc.strokes[this.strokeIdx];
            if (st.pts.length > 0) st.pts[st.pts.length - 1].shadeAfter = this.shadeForIncomingSeg;
            st.pts.push({ ...this.pt });
        }
        this.doc.activeStroke = this.strokeIdx;
    }
    undo() {
        if (this.createdStroke) this.doc.strokes.splice(this.strokeIdx, 1);
        else {
            const st = this.doc.strokes[this.strokeIdx]; st.pts.pop();
            if (st.pts.length > 0) st.pts[st.pts.length - 1].shadeAfter = this.prevTailShade;
        }
        this.doc.activeStroke = this.prevActiveStroke;
    }
}

class MoveKeypointCommand {
    constructor(doc, si, pi, fromX, fromY, toX, toY) {
        this.doc = doc; this.si = si; this.pi = pi;
        this.fromX = fromX; this.fromY = fromY; this.toX = toX; this.toY = toY;
    }
    execute() { const pt = this.doc.strokes[this.si]?.pts[this.pi]; if (pt) { pt.x = this.toX; pt.y = this.toY; } }
    undo()    { const pt = this.doc.strokes[this.si]?.pts[this.pi]; if (pt) { pt.x = this.fromX; pt.y = this.fromY; } }
}

class DeleteKeypointCommand {
    constructor(doc, si, pi) {
        this.doc = doc; this.si = si; this.pi = pi;
        const st = doc.strokes[si];
        this.removedPt = { ...st.pts[pi] };
        this.removedWholeStroke = (st.pts.length <= 1);
        this.wasTail = (!this.removedWholeStroke && pi === st.pts.length - 1);
        this.prevNewTailShade = this.wasTail ? !!st.pts[pi - 1].shadeAfter : false;
        this.prevActiveStroke = doc.activeStroke;
    }
    execute() {
        if (this.removedWholeStroke) {
            this.doc.strokes.splice(this.si, 1);
            if (this.doc.activeStroke === this.si) this.doc.activeStroke = -1;
            else if (this.doc.activeStroke > this.si) this.doc.activeStroke--;
        } else {
            const pts = this.doc.strokes[this.si].pts;
            pts.splice(this.pi, 1);
            if (this.wasTail && pts.length > 0) {
                pts[pts.length - 1].shadeAfter = (pts.length >= 2) ? !!pts[pts.length - 2].shadeAfter : false;
            }
        }
    }
    undo() {
        if (this.removedWholeStroke) this.doc.strokes.splice(this.si, 0, { pts: [{ ...this.removedPt }] });
        else {
            const pts = this.doc.strokes[this.si].pts;
            if (this.wasTail && pts.length > 0) pts[pts.length - 1].shadeAfter = this.prevNewTailShade;
            pts.splice(this.pi, 0, { ...this.removedPt });
        }
        this.doc.activeStroke = this.prevActiveStroke;
    }
}

class InsertKeypointCommand {
    constructor(doc, si, insertIdx, pt) { this.doc = doc; this.si = si; this.insertIdx = insertIdx; this.pt = { ...pt }; }
    execute() { this.doc.strokes[this.si].pts.splice(this.insertIdx, 0, { ...this.pt }); }
    undo()    { this.doc.strokes[this.si].pts.splice(this.insertIdx, 1); }
}

class AddBreakCommand {
    constructor(doc, pt) {
        const r = clamp((pt.r !== undefined && pt.r !== null && Number.isFinite(Number(pt.r))) ? Number(pt.r) : doc.breakR, 1, 60);
        this.doc = doc; this.pt = { x: pt.x, y: pt.y, r }; this.idx = doc.breaks.length;
    }
    execute() { this.doc.breaks.splice(this.idx, 0, { ...this.pt }); }
    undo()    { this.doc.breaks.splice(this.idx, 1); }
}

class MoveBreakCommand {
    constructor(doc, bi, fromX, fromY, toX, toY) { this.doc = doc; this.bi = bi; this.fromX = fromX; this.fromY = fromY; this.toX = toX; this.toY = toY; }
    execute() { const b = this.doc.breaks[this.bi]; if (b) { b.x = this.toX; b.y = this.toY; } }
    undo()    { const b = this.doc.breaks[this.bi]; if (b) { b.x = this.fromX; b.y = this.fromY; } }
}

class DeleteBreakCommand {
    constructor(doc, bi) { this.doc = doc; this.bi = bi; this.removed = { ...doc.breaks[bi] }; }
    execute() { this.doc.breaks.splice(this.bi, 1); }
    undo()    { this.doc.breaks.splice(this.bi, 0, { ...this.removed }); }
}

class ChangeDocSettingsCommand {
    constructor(doc, before, after) { this.doc = doc; this.before = { ...before }; this.after = { ...after }; }
    execute() { Object.assign(this.doc, this.after); }
    undo()    { Object.assign(this.doc, this.before); }
}


// ============================================================================
// 7. Per-Image Document Tab Controller (Non-Blocking Async v25 + Incremental Cache)
// ============================================================================
class ImageDocument {
    constructor(id, filename, img, app, imageDataUrl = null, restored = null) {
        this.id = id;
        this.filename = filename;
        this.img = img;
        this.imageDataUrl = ensureImageDataUrl(img, imageDataUrl);
        this.W = img.naturalWidth || img.width;
        this.H = img.naturalHeight || img.height;
        this.app = app;

        const stg = restored?.settings || {};
        const numOr = (v, fb, lo, hi) => (typeof v === 'number' && Number.isFinite(v)) ? clamp(v, lo, hi) : fb;
        this.strokes = [];
        if (restored && Array.isArray(restored.strokes)) {
            for (const st of restored.strokes) {
                if (!st || !Array.isArray(st.pts)) continue;
                const cleanPts = [];
                for (const p of st.pts) {
                    if (!p || !Number.isFinite(Number(p.x)) || !Number.isFinite(Number(p.y))) continue;
                    cleanPts.push({
                        x: clamp(Number(p.x), 0, this.W - 1),
                        y: clamp(Number(p.y), 0, this.H - 1),
                        kind: p.kind === 'corner' ? 'corner' : 'smooth',
                        shadeAfter: !!p.shadeAfter
                    });
                }
                if (cleanPts.length > 0) this.strokes.push({ pts: cleanPts });
            }
        }
        this.activeStroke = -1;
        this.imageOpacity = numOr(stg.imageOpacity, 100, 0, 100);
        this.shadeFillOpacity = numOr(stg.shadeFillOpacity, 100, 0, 100);
        this.shadeStrokeOpacity = numOr(stg.shadeStrokeOpacity, 100, 0, 100);
        this.hairlineOpacity = numOr(stg.hairlineOpacity, 100, 0, 100);
        this.strokeWidth = numOr(stg.strokeWidth, 4.0, 0, 10);
        const validWorkSizes = [0, 1400, 2200, 3200];
        this.workSize = (typeof stg.workSize === 'number' && validWorkSizes.includes(stg.workSize)) ? stg.workSize : app.defaultWorkSize;
        this.hairSens = numOr(stg.hairSens, 0, -50, 100);
        this.searchR = numOr(stg.searchR, 22, 0, 100);
        const defaultBreakR = (typeof stg.searchR === 'number' && Number.isFinite(stg.searchR))
            ? clamp(Math.max(2.5, 0.5 * this.searchR), 1, 60)
            : 11;
        this.breakR = numOr(stg.breakR, defaultBreakR, 1, 60);
        this.breaks = [];
        if (restored && Array.isArray(restored.breaks)) {
            for (const b of restored.breaks) {
                if (!b || !Number.isFinite(Number(b.x)) || !Number.isFinite(Number(b.y))) continue;
                const br = (b.r !== undefined && b.r !== null && Number.isFinite(Number(b.r)))
                    ? clamp(Number(b.r), 1, 60)
                    : this.breakR;
                this.breaks.push({
                    x: clamp(Number(b.x), 0, this.W - 1),
                    y: clamp(Number(b.y), 0, this.H - 1),
                    r: br
                });
            }
        }
        this.fitErr = numOr(stg.fitErr, 0.9, 0.2, 12.0);
        this.solveMode = (stg.solveMode === 'guide_only' || stg.solveMode === 'auto_guide') ? stg.solveMode : app.defaultSolveMode;
        this.showKeypointUI = typeof stg.showKeypointUI === 'boolean' ? stg.showKeypointUI : !!app.defaultShowKeypointUI;
        this.showBezierUI = typeof stg.showBezierUI === 'boolean' ? stg.showBezierUI : !!app.defaultShowBezierUI;

        this.result = { hairPaths: [], shadePaths: [] };
        this.svgText = buildSingleDocSvg(this);
        this.history = new CommandHistory();

        this.computing = false;
        this.computePct = 0;
        this.computeStage = '';
        this.progressLogs = [];
        this.latestJobId = 0;
        this._dragTimer = null;

        this.zoom = 1; this.panX = 0; this.panY = 0;
        this._fittedOnce = false;
        this.hoverPt = null; this.hoverBreak = -1; this.hoverSeg = null; this.hoverImgPt = null;
        this.draggingPt = null; this.draggingBreak = null; this.panning = false; this.panStart = null;

        this.el = document.createElement('image-tab-panel');
        this.area = document.createElement('div');
        this.area.className = 'painting_area';
        this.canvas = document.createElement('canvas');
        this.canvas.className = 'core_canvas';
        this.canvas.style.width = '100%';
        this.canvas.style.height = '100%';
        this.area.appendChild(this.canvas);

        // Subtle non-blocking reconstruction status badge (top-right of canvas)
        this.overlayEl = document.createElement('div');
        this.overlayEl.className = 'vec-compute-overlay is-hidden';
        this.overlayEl.innerHTML = `
            <div class="vec-compute-head">
                <span class="vec-compute-title"></span>
                <span class="vec-compute-pct">0%</span>
            </div>
            <div class="vec-compute-track"><div class="vec-compute-fill"></div></div>
            <div class="vec-compute-detail"></div>
        `;
        this.overlayTitleEl = this.overlayEl.querySelector('.vec-compute-title');
        this.overlayPctEl = this.overlayEl.querySelector('.vec-compute-pct');
        this.overlayFillEl = this.overlayEl.querySelector('.vec-compute-fill');
        this.overlayDetailEl = this.overlayEl.querySelector('.vec-compute-detail');
        this.area.appendChild(this.overlayEl);

        this.el.appendChild(this.area);
        this.ctx = this.canvas.getContext('2d');

        this._bindEvents();
        this._ro = new ResizeObserver(() => this.resize());
        this._ro.observe(this.area);

        // Register with background v25 Web Worker & kick off Tier 0 extraction immediately (non-blocking)
        v25Worker.registerDoc(this.id, {
            onProgress: (jobId, pct, message) => this._handleWorkerProgress(jobId, pct, message),
            onResult: (jobId, result, stats) => this._handleWorkerResult(jobId, result, stats),
            onError: (jobId, err) => this._handleWorkerError(jobId, err)
        });
        this._startInitialExtraction();
    }

    _collectSolveParams() {
        return {
            strokes: this.strokes.map(st => ({
                pts: (st.pts || []).map(p => ({ x: p.x, y: p.y, kind: p.kind, shadeAfter: !!p.shadeAfter }))
            })),
            breaks: this.breaks.map(b => ({ x: b.x, y: b.y, r: (typeof b.r === 'number' && Number.isFinite(b.r)) ? b.r : this.breakR })),
            workSize: this.workSize,
            hairSens: this.hairSens,
            searchR: this.searchR,
            breakR: this.breakR,
            fitErr: this.fitErr,
            solveMode: this.solveMode
        };
    }

    _beginComputeUI(initialMsg) {
        this.computing = true;
        this.lastError = null;
        this.computePct = 2;
        this.computeStage = initialMsg;
        const ts = new Date().toLocaleTimeString([], { hour12: false });
        this.progressLogs = [`[${ts}] [0%] ${initialMsg}`];
        this.updateOverlayChrome();
        this.app.syncOutputAreaFromActiveDoc();
    }

    updateOverlayChrome() {
        const dict = I18N[this.app.lang] || I18N.en;
        this.overlayTitleEl.textContent = dict.status_reconstructing || 'Reconstructing...';
        this.overlayPctEl.textContent = `${Math.round(this.computePct)}%`;
        this.overlayFillEl.style.width = `${clamp(this.computePct, 0, 100)}%`;
        this.overlayDetailEl.textContent = this.computeStage || '';
        this.overlayEl.classList.toggle('is-hidden', !this.computing);
    }

    _startInitialExtraction() {
        const dict = I18N[this.app.lang] || I18N.en;
        this._beginComputeUI(dict.log_init_start || 'Initializing v25 worker & extracting ink field...');
        const rgbaBuf = extractImageRgbaBuffer(this.img);
        this.latestJobId = v25Worker.enqueueInit(this.id, rgbaBuf, this.W, this.H, this._collectSolveParams());
    }

    _handleWorkerProgress(jobId, pct, message) {
        if (jobId !== this.latestJobId) return;
        this.computing = true;
        this.computePct = pct;
        this.computeStage = message;
        const ts = new Date().toLocaleTimeString([], { hour12: false });
        this.progressLogs.push(`[${ts}] [${String(Math.round(pct)).padStart(3, ' ')}%] ${message}`);
        if (this.progressLogs.length > 60) this.progressLogs.shift();
        this.updateOverlayChrome();
        this.app.syncOutputAreaFromActiveDoc();
    }

    _handleWorkerResult(jobId, result, stats) {
        if (jobId !== this.latestJobId) return;
        this.computing = false;
        this.lastError = null;
        this.computePct = 100;
        this.result = result || { hairPaths: [], shadePaths: [] };
        this.svgText = buildSingleDocSvg(this);
        this.updateOverlayChrome();
        this.render();
        this.app.syncPanelsFromActiveDoc();
    }

    _handleWorkerError(jobId, err) {
        if (jobId !== this.latestJobId) return;
        console.error('V25 Worker Job Error:', err);
        this.computing = false;
        this.lastError = String(err);
        this.computeStage = `Error: ${err}`;
        this.progressLogs.push(`[ERROR] ${err}`);
        this.updateOverlayChrome();
        this.app.syncOutputAreaFromActiveDoc();
    }

    destroy() {
        if (this._dragTimer) { clearTimeout(this._dragTimer); this._dragTimer = null; }
        this._ro.disconnect();
        this._unbindWindow();
        v25Worker.disposeDoc(this.id);
    }

    screenToImg(sx, sy) { return [(sx - this.panX) / this.zoom, (sy - this.panY) / this.zoom]; }
    imgToScreen(ix, iy) { return { x: ix * this.zoom + this.panX, y: iy * this.zoom + this.panY }; }

    resize() {
        const rect = this.area.getBoundingClientRect();
        if (rect.width < 2 || rect.height < 2) return;
        const dpr = window.devicePixelRatio || 1;
        this.canvas.width = Math.round(rect.width * dpr);
        this.canvas.height = Math.round(rect.height * dpr);
        this.ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
        if (!this._fittedOnce) { this._fittedOnce = true; this.fitView(); }
        else this.render();
    }

    fitView() {
        const rect = this.area.getBoundingClientRect();
        if (rect.width < 2 || rect.height < 2) return;
        const pad = 36;
        this.zoom = clamp(Math.min((rect.width - pad * 2) / this.W, (rect.height - pad * 2) / this.H), 0.15, 4.0);
        this.panX = (rect.width - this.W * this.zoom) * 0.5;
        this.panY = (rect.height - this.H * this.zoom) * 0.5;
        this.render();
    }

    refreshSvgAndRender() {
        this.svgText = buildSingleDocSvg(this);
        this.render();
        this.app.syncPanelsFromActiveDoc();
    }

    recompute(throttled = false) {
        this.render(); // Keep guide star & dashed line UI instant at 60 FPS
        const dispatch = () => {
            this._dragTimer = null;
            const dict = I18N[this.app.lang] || I18N.en;
            this._beginComputeUI(dict.log_incremental_start || 'Incremental v25 update queued...');
            this.latestJobId = v25Worker.enqueueSolve(this.id, this._collectSolveParams());
        };
        if (throttled) {
            if (!this._dragTimer) this._dragTimer = setTimeout(dispatch, 85);
        } else {
            if (this._dragTimer) { clearTimeout(this._dragTimer); this._dragTimer = null; }
            dispatch();
        }
    }

    reextract(throttled = false) {
        this.render();
        const dispatch = () => {
            this._dragTimer = null;
            const dict = I18N[this.app.lang] || I18N.en;
            this._beginComputeUI(dict.log_reextract_start || 'Re-extracting ink field with updated resolution/sensitivity...');
            this.latestJobId = v25Worker.enqueueReextract(this.id, this._collectSolveParams());
        };
        if (throttled) {
            if (this._dragTimer) clearTimeout(this._dragTimer);
            this._dragTimer = setTimeout(dispatch, 260);
        } else {
            if (this._dragTimer) { clearTimeout(this._dragTimer); this._dragTimer = null; }
            dispatch();
        }
    }

    hitTestBreak(sx, sy) {
        let bestBi = -1, bestD = 9.5;
        for (let bi = this.breaks.length - 1; bi >= 0; bi--) {
            const sp = this.imgToScreen(this.breaks[bi].x, this.breaks[bi].y);
            const d = hypot(sp.x - sx, sp.y - sy);
            if (d <= bestD) { bestD = d; bestBi = bi; }
        }
        return bestBi;
    }

    hitTestKeypoint(sx, sy) {
        let best = null, bestD = 9.5;
        for (let si = 0; si < this.strokes.length; si++) {
            const pts = this.strokes[si].pts;
            for (let pi = 0; pi < pts.length; pi++) {
                const sp = this.imgToScreen(pts[pi].x, pts[pi].y);
                const d = hypot(sp.x - sx, sp.y - sy);
                if (d <= bestD) { bestD = d; best = { si, pi }; }
            }
        }
        return best;
    }

    hitTestDashedSegment(sx, sy) {
        let best = null, bestDist = 9.5;
        for (let si = 0; si < this.strokes.length; si++) {
            const pts = this.strokes[si].pts;
            for (let i = 0; i < pts.length - 1; i++) {
                const a = this.imgToScreen(pts[i].x, pts[i].y), b = this.imgToScreen(pts[i + 1].x, pts[i + 1].y);
                const vx = b.x - a.x, vy = b.y - a.y, l2 = vx * vx + vy * vy;
                if (l2 < 1e-4) continue;
                const t = clamp(((sx - a.x) * vx + (sy - a.y) * vy) / l2, 0.04, 0.96);
                const px = a.x + t * vx, py = a.y + t * vy, d = hypot(sx - px, sy - py);
                if (d < bestDist) {
                    bestDist = d;
                    const [ix, iy] = this.screenToImg(px, py);
                    best = { si, segIdx: i, projX: ix, projY: iy };
                }
            }
        }
        return best;
    }

    _bindEvents() {
        this.canvas.addEventListener('contextmenu', (e) => {
            e.preventDefault();
            this.app.setActiveDoc(this.id);
            if (!this.showKeypointUI) return;
            const rect = this.canvas.getBoundingClientRect();
            const sx = e.clientX - rect.left, sy = e.clientY - rect.top;
            const bHit = this.hitTestBreak(sx, sy);
            if (bHit >= 0) {
                this.draggingBreak = null; this.draggingPt = null;
                this.hoverBreak = -1; this.hoverPt = null; this.hoverSeg = null;
                this.history.execute(new DeleteBreakCommand(this, bHit));
                this.recompute(false);
                return;
            }
            const hit = this.hitTestKeypoint(sx, sy);
            if (hit) {
                this.draggingBreak = null; this.draggingPt = null;
                this.hoverBreak = -1; this.hoverPt = null; this.hoverSeg = null;
                this.history.execute(new DeleteKeypointCommand(this, hit.si, hit.pi));
                this.recompute(false);
                return;
            }
            if (this.activeStroke >= 0) { this.activeStroke = -1; this.render(); }
        });

        this.canvas.addEventListener('mousedown', (e) => {
            this.app.setActiveDoc(this.id);
            const rect = this.canvas.getBoundingClientRect();
            const sx = e.clientX - rect.left, sy = e.clientY - rect.top;
            if (e.button === 1 || (e.button === 0 && this.app.spaceDown)) {
                this.panning = true;
                this.panStart = { x: e.clientX, y: e.clientY, px: this.panX, py: this.panY };
                return;
            }
            if (e.button !== 0 || !this.showKeypointUI) return;

            const bHit = this.hitTestBreak(sx, sy);
            if (bHit >= 0) {
                const bp = this.breaks[bHit];
                this.draggingBreak = { bi: bHit, fromX: bp.x, fromY: bp.y };
                return;
            }

            const hit = this.hitTestKeypoint(sx, sy);
            if (hit) {
                const pt = this.strokes[hit.si].pts[hit.pi];
                this.draggingPt = { si: hit.si, pi: hit.pi, fromX: pt.x, fromY: pt.y };
                return;
            }

            const [ix, iy] = this.screenToImg(sx, sy);
            if (this.app.mode === 'break') {
                if (ix < -20 || iy < -20 || ix > this.W + 20 || iy > this.H + 20) return;
                const cx = clamp(ix, 0, this.W - 1), cy = clamp(iy, 0, this.H - 1);
                this.history.execute(new AddBreakCommand(this, { x: cx, y: cy, r: this.breakR }));
                this.recompute(false);
                return;
            }

            const segHit = this.hitTestDashedSegment(sx, sy);
            if (segHit) {
                if (e.detail === 2) {
                    const st = this.strokes[segHit.si];
                    if (st && st.pts[segHit.segIdx]) {
                        const inheritShade = !!st.pts[segHit.segIdx].shadeAfter;
                        const kind = this.app.mode === 'corner' ? 'corner' : 'smooth';
                        const insIdx = segHit.segIdx + 1;
                        this.history.execute(new InsertKeypointCommand(
                            this, segHit.si, insIdx,
                            { x: segHit.projX, y: segHit.projY, kind, shadeAfter: inheritShade }
                        ));
                        this.hoverSeg = null;
                        this.hoverPt = { si: segHit.si, pi: insIdx };
                        this.recompute(false);
                    }
                }
                return;
            }

            if (ix < -20 || iy < -20 || ix > this.W + 20 || iy > this.H + 20) return;

            const cx = clamp(ix, 0, this.W - 1), cy = clamp(iy, 0, this.H - 1);
            const kind = this.app.mode === 'corner' ? 'corner' : 'smooth';
            const cmd = new AddKeypointCommand(
                this,
                { x: cx, y: cy, kind, shadeAfter: this.app.shadeOn },
                this.app.shadeOn
            );
            this.history.execute(cmd);
            // Only trigger solver when the stroke has >= 2 points (single point is just a seed)
            const curSt = this.strokes[this.activeStroke];
            if (curSt && curSt.pts.length >= 2) this.recompute(false);
            else this.render();
        });

        this.canvas.addEventListener('wheel', (e) => {
            e.preventDefault();
            const rect = this.canvas.getBoundingClientRect();
            const sx = e.clientX - rect.left, sy = e.clientY - rect.top;
            const [ix, iy] = this.screenToImg(sx, sy);
            const factor = e.deltaY < 0 ? 1.14 : 1 / 1.14;
            this.zoom = clamp(this.zoom * factor, 0.15, 12.0);
            this.panX = sx - ix * this.zoom;
            this.panY = sy - iy * this.zoom;
            this.render();
        }, { passive: false });

        this._onWinMove = (e) => {
            const rect = this.canvas.getBoundingClientRect();
            if (rect.width < 2 || rect.height < 2) return;
            const sx = e.clientX - rect.left, sy = e.clientY - rect.top;
            if (this.panning && this.panStart) {
                this.panX = this.panStart.px + (e.clientX - this.panStart.x);
                this.panY = this.panStart.py + (e.clientY - this.panStart.y);
                this.render();
                return;
            }
            const inside = (sx >= 0 && sy >= 0 && sx <= rect.width && sy <= rect.height);
            if (inside || this.draggingPt || this.draggingBreak) {
                const [ix, iy] = this.screenToImg(sx, sy);
                this.hoverImgPt = [ix, iy];
                this.app.updateMousePos(ix, iy);
                if (!this.showKeypointUI) {
                    this.draggingPt = null; this.draggingBreak = null; this.hoverPt = null; this.hoverBreak = -1; this.hoverSeg = null;
                    this.canvas.style.cursor = this.app.spaceDown ? 'grab' : 'default';
                    return;
                }
                if (this.draggingBreak) {
                    const bp = this.breaks[this.draggingBreak.bi];
                    if (bp) {
                        bp.x = clamp(ix, 0, this.W - 1);
                        bp.y = clamp(iy, 0, this.H - 1);
                        this.recompute(true);
                    }
                    return;
                }
                if (this.draggingPt) {
                    const st = this.strokes[this.draggingPt.si];
                    const pt = st?.pts[this.draggingPt.pi];
                    if (pt) {
                        pt.x = clamp(ix, 0, this.W - 1);
                        pt.y = clamp(iy, 0, this.H - 1);
                        if (st.pts.length >= 2) this.recompute(true);
                        else this.render();
                    }
                    return;
                }
                const hb = this.hitTestBreak(sx, sy);
                const hp = hb >= 0 ? null : this.hitTestKeypoint(sx, sy);
                const hs = (hb >= 0 || hp || this.app.mode === 'break') ? null : this.hitTestDashedSegment(sx, sy);
                const prevB = this.hoverBreak, prevH = this.hoverPt, prevS = this.hoverSeg;
                this.hoverBreak = hb; this.hoverPt = hp; this.hoverSeg = hs;
                if (this.app.spaceDown) this.canvas.style.cursor = 'grab';
                else if (hb >= 0 || hp) this.canvas.style.cursor = 'move';
                else if (hs) this.canvas.style.cursor = 'copy';
                else this.canvas.style.cursor = 'crosshair';
                const changed = (prevB !== hb) ||
                                (prevH?.si !== hp?.si || prevH?.pi !== hp?.pi) ||
                                (prevS?.si !== hs?.si || prevS?.segIdx !== hs?.segIdx) ||
                                (this.activeStroke >= 0 && this.app.mode !== 'break') ||
                                (this.app.mode === 'break');
                if (changed) this.render();
            }
        };

        this._onWinUp = () => {
            if (this.draggingBreak) {
                const { bi, fromX, fromY } = this.draggingBreak;
                const bp = this.breaks[bi];
                this.draggingBreak = null;
                if (bp && hypot(bp.x - fromX, bp.y - fromY) > 0.35) {
                    this.history.pushExecuted(new MoveBreakCommand(this, bi, fromX, fromY, bp.x, bp.y));
                    this.recompute(false);
                }
            }
            if (this.draggingPt) {
                const { si, pi, fromX, fromY } = this.draggingPt;
                const st = this.strokes[si];
                const pt = st?.pts[pi];
                this.draggingPt = null;
                if (pt && hypot(pt.x - fromX, pt.y - fromY) > 0.35) {
                    this.history.pushExecuted(new MoveKeypointCommand(this, si, pi, fromX, fromY, pt.x, pt.y));
                    if (st.pts.length >= 2) this.recompute(false);
                    else this.render();
                }
            }
            this.panning = false;
        };

        window.addEventListener('mousemove', this._onWinMove);
        window.addEventListener('mouseup', this._onWinUp);
    }

    _unbindWindow() {
        window.removeEventListener('mousemove', this._onWinMove);
        window.removeEventListener('mouseup', this._onWinUp);
    }

    render() {
        const rect = this.area.getBoundingClientRect();
        if (rect.width < 2 || rect.height < 2) return;
        const ctx = this.ctx, t = _theme;
        _ensureSprites();

        ctx.save();
        ctx.clearRect(0, 0, rect.width, rect.height);
        ctx.fillStyle = t.panel_bg;
        ctx.fillRect(0, 0, rect.width, rect.height);

        const mapPt = (x, y) => ({ x: x * this.zoom + this.panX, y: y * this.zoom + this.panY });
        const p00 = mapPt(0, 0), sw = this.W * this.zoom, sh = this.H * this.zoom;

        ctx.fillStyle = t.body_bg_color;
        ctx.fillRect(p00.x, p00.y, sw, sh);

        const imgAlpha = clamp(this.imageOpacity / 100, 0, 1);
        if (imgAlpha > 0) {
            ctx.save(); ctx.globalAlpha = imgAlpha;
            ctx.drawImage(this.img, p00.x, p00.y, sw, sh);
            ctx.restore();
        }
        ctx.strokeStyle = 'rgba(0, 0, 0, 0.12)'; ctx.lineWidth = 1;
        ctx.strokeRect(p00.x + 0.5, p00.y + 0.5, sw, sh);
        ctx.restore();

        const res = this.result, scaledStrokeW = this.strokeWidth * this.zoom;

        if (res && res.shadePaths.length > 0) {
            const fillAlpha = clamp(this.shadeFillOpacity / 100, 0, 1);
            const strokeAlpha = clamp(this.shadeStrokeOpacity / 100, 0, 1);
            ctx.save();
            ctx.fillStyle = '#000000'; ctx.strokeStyle = '#000000';
            ctx.lineWidth = scaledStrokeW; ctx.lineCap = 'round'; ctx.lineJoin = 'round'; ctx.setLineDash([]);
            for (const shade of res.shadePaths) {
                ctx.beginPath();
                const s0 = mapPt(shade.left[0][0][0], shade.left[0][0][1]);
                ctx.moveTo(s0.x, s0.y);
                for (const b of shade.left) {
                    const c1 = mapPt(b[1][0], b[1][1]), c2 = mapPt(b[2][0], b[2][1]), p3 = mapPt(b[3][0], b[3][1]);
                    ctx.bezierCurveTo(c1.x, c1.y, c2.x, c2.y, p3.x, p3.y);
                }
                for (let i = shade.right.length - 1; i >= 0; i--) {
                    const b = shade.right[i];
                    const c1 = mapPt(b[2][0], b[2][1]), c2 = mapPt(b[1][0], b[1][1]), p3 = mapPt(b[0][0], b[0][1]);
                    ctx.bezierCurveTo(c1.x, c1.y, c2.x, c2.y, p3.x, p3.y);
                }
                ctx.closePath();
                if (fillAlpha > 0) { ctx.globalAlpha = fillAlpha; ctx.fill(); }
                if (strokeAlpha > 0 && scaledStrokeW > 0) { ctx.globalAlpha = strokeAlpha; ctx.stroke(); }
            }
            ctx.restore();
        }

        if (res && res.hairPaths.length > 0) {
            const hairAlpha = clamp(this.hairlineOpacity / 100, 0, 1);
            if (hairAlpha > 0 && scaledStrokeW > 0) {
                ctx.save();
                ctx.globalAlpha = hairAlpha; ctx.strokeStyle = '#000000';
                ctx.lineWidth = scaledStrokeW; ctx.lineCap = 'round'; ctx.lineJoin = 'miter'; ctx.miterLimit = 3.5; ctx.setLineDash([]);
                for (const chain of res.hairPaths) {
                    if (!chain.length) continue;
                    ctx.beginPath();
                    const s0 = mapPt(chain[0][0][0], chain[0][0][1]);
                    ctx.moveTo(s0.x, s0.y);
                    for (const b of chain) {
                        const c1 = mapPt(b[1][0], b[1][1]), c2 = mapPt(b[2][0], b[2][1]), p3 = mapPt(b[3][0], b[3][1]);
                        ctx.bezierCurveTo(c1.x, c1.y, c2.x, c2.y, p3.x, p3.y);
                    }
                    ctx.stroke();
                }
                ctx.restore();
            }
        }

        if (res && this.showBezierUI) {
            for (const shade of res.shadePaths) {
                const revRight = shade.right.slice().reverse().map(b => [b[3], b[2], b[1], b[0]]);
                drawInkShaderBezierChain(ctx, [...shade.left, ...revRight], mapPt, true);
            }
            for (const chain of res.hairPaths) drawInkShaderBezierChain(ctx, chain, mapPt, false);
        }

        if (this.showKeypointUI) {
            for (let si = 0; si < this.strokes.length; si++) {
                const pts = this.strokes[si].pts;
                for (let i = 0; i < pts.length - 1; i++) {
                    const a = mapPt(pts[i].x, pts[i].y), b = mapPt(pts[i + 1].x, pts[i + 1].y);
                    const isHovSeg = this.hoverSeg && this.hoverSeg.si === si && this.hoverSeg.segIdx === i;
                    ctx.save();
                    ctx.strokeStyle = isHovSeg ? t.guide_hover_stroke : (pts[i].shadeAfter ? t.control_back_color : t.guide_stroke);
                    ctx.lineWidth = isHovSeg ? 2.2 : (pts[i].shadeAfter ? 1.6 : 1.15);
                    ctx.setLineDash([5, 4]);
                    ctx.beginPath(); ctx.moveTo(a.x, a.y); ctx.lineTo(b.x, b.y); ctx.stroke();
                    ctx.restore();
                }
            }
            if (this.activeStroke >= 0 && this.app.mode !== 'break' && this.hoverImgPt && !this.draggingPt && !this.draggingBreak) {
                const st = this.strokes[this.activeStroke];
                if (st && st.pts.length > 0) {
                    const last = mapPt(st.pts[st.pts.length - 1].x, st.pts[st.pts.length - 1].y);
                    const cur = mapPt(this.hoverImgPt[0], this.hoverImgPt[1]);
                    ctx.save();
                    ctx.strokeStyle = this.app.shadeOn ? t.control_back_color : t.guide_stroke;
                    ctx.lineWidth = 1.1; ctx.setLineDash([4, 4]);
                    ctx.beginPath(); ctx.moveTo(last.x, last.y); ctx.lineTo(cur.x, cur.y); ctx.stroke();
                    ctx.restore();
                }
            }
            const breakRadPx = this.breakR * this.zoom;
            if (this.app.mode === 'break' && this.hoverImgPt && !this.draggingBreak && !this.draggingPt && this.hoverBreak < 0 && !this.hoverPt) {
                const [hx, hy] = this.hoverImgPt;
                if (hx >= -20 && hy >= -20 && hx <= this.W + 20 && hy <= this.H + 20) {
                    const hp = mapPt(clamp(hx, 0, this.W - 1), clamp(hy, 0, this.H - 1));
                    ctx.save();
                    ctx.strokeStyle = t.control_back_color;
                    ctx.globalAlpha = 0.40;
                    ctx.lineWidth = 1.0; ctx.setLineDash([3, 3]);
                    ctx.beginPath(); ctx.arc(hp.x, hp.y, breakRadPx, 0, Math.PI * 2); ctx.stroke();
                    ctx.restore();
                }
            }
            ctx.save(); ctx.globalAlpha = 1;
            for (let si = 0; si < this.strokes.length; si++) {
                const pts = this.strokes[si].pts;
                for (let pi = 0; pi < pts.length; pi++) {
                    const p = pts[pi], sp = mapPt(p.x, p.y);
                    const isHov = (this.hoverPt && this.hoverPt.si === si && this.hoverPt.pi === pi) ||
                                  (this.draggingPt && this.draggingPt.si === si && this.draggingPt.pi === pi);
                    const effShade = (pi < pts.length - 1)
                        ? !!p.shadeAfter
                        : (pi > 0 ? !!pts[pi - 1].shadeAfter : !!p.shadeAfter);
                    let key = 'star_smooth';
                    if (p.kind === 'corner') key = 'star_corner';
                    else if (effShade) key = 'star_shade';
                    if (isHov) key += '_hov';
                    _drawSprite(ctx, _spriteCache[key], sp.x, sp.y);
                }
            }
            for (let bi = 0; bi < this.breaks.length; bi++) {
                const b = this.breaks[bi], sp = mapPt(b.x, b.y);
                const bRadPx = ((typeof b.r === 'number' && Number.isFinite(b.r)) ? b.r : this.breakR) * this.zoom;
                const isHov = (this.hoverBreak === bi) || (this.draggingBreak && this.draggingBreak.bi === bi);
                ctx.save();
                ctx.strokeStyle = isHov ? t.selected_stroke_color : t.control_back_color;
                ctx.fillStyle = t.control_back_color;
                ctx.globalAlpha = isHov ? 0.14 : 0.06;
                ctx.beginPath(); ctx.arc(sp.x, sp.y, bRadPx, 0, Math.PI * 2); ctx.fill();
                ctx.globalAlpha = isHov ? 0.85 : 0.50;
                ctx.lineWidth = isHov ? 1.4 : 1.0; ctx.setLineDash([3, 3]);
                ctx.stroke();
                ctx.restore();
                _drawSprite(ctx, _spriteCache[isHov ? 'break_pt_hov' : 'break_pt'], sp.x, sp.y);
            }
            ctx.restore();
        }
    }
}

const I18N = {
    en: {
        menu_upload: 'Upload Image',
        menu_import_svg: 'Import SVG',
        menu_export_svg: 'Export SVG',
        menu_export_project: 'Export Project SVG',
        menu_export_clean: 'Export Clean SVG',
        menu_lang: 'Language',
        menu_help: 'Help',
        mouse_pos_prefix: 'Mouse Pos',
        panel_properties: 'Properties',
        panel_svg_output: 'SVG Output',
        close_tip: 'Close',
        lbl_keypoint: 'Guide Point (A)',
        btn_smooth: 'Smooth',
        btn_corner: 'Corner',
        btn_break: 'Break',
        lbl_shade: 'Stroke Type (S)',
        btn_hairline: 'Hairline',
        btn_shade: 'Shade',
        lbl_solve_mode: 'Solve Mode',
        btn_auto_guide: 'Auto + Guide',
        btn_guide_only: 'Guide Only',
        lbl_img_opacity: 'Image Opacity',
        lbl_shade_fill_op: 'Shade Fill Opacity',
        lbl_shade_stroke_op: 'Shade Stroke Opacity',
        lbl_hair_op: 'Hairline Opacity',
        lbl_stroke_w: 'Stroke Width',
        lbl_work_res: 'Work Resolution',
        btn_work_full: 'Full',
        lbl_hair_sens: 'Hairline Sensitivity',
        lbl_search_r: 'Guide Snap Radius',
        lbl_break_r: 'Break Radius',
        lbl_fit_err: 'Curve Fit Tolerance',
        lbl_keypoint_ui: 'Guide Point Icons',
        lbl_bezier_ui: 'Curve Node Icons',
        btn_show: 'Show',
        btn_hide: 'Hide',
        status_reconstructing: 'Reconstructing...',
        log_init_start: 'Initializing v25 worker & extracting ink field...',
        log_incremental_start: 'Running incremental v25 update...',
        log_reextract_start: 'Re-extracting ink field with updated resolution/sensitivity...',
        msg_import_invalid: 'Failed to parse SVG file.',
        msg_import_no_project: 'No InkShader project data (embedded image and guide points) was found in this SVG file.',
        help_markdown: `## Introduction

InkShader Handwriting Vectorizer is a tool for rapidly converting pointed-pen calligraphy into clean vector curve data suited for type design.

## Shortcuts & Controls

- **Mouse wheel**: Zoom the canvas; **Middle-drag** or **Space + Left-drag**: Pan the canvas.
- **Right-click**: Delete a guide point / break point, or end the current guide path (when clicking empty space).
- **Left-drag**: Move an existing guide point; **Double-click** a dashed guide segment: Insert a guide point.
- **A**: Cycle guide point type (Smooth / Corner / Break).
- **S**: Toggle stroke type (Hairline / Shade).
- **Ctrl + Z**: Undo.
- **Ctrl + Y / Ctrl + Shift + Z**: Redo.

## Getting Started

- Click **Help** in the top menu—well, you're already here.
- Click **Upload Image**, drag and drop an image directly onto the workspace, or paste a copied image to load the handwriting you want to vectorize. The image takes a moment to preprocess.
- Once preprocessing finishes, the automatically vectorized curves appear immediately over the image. Don't worry if the result looks rough—that's only step one.
- Refine the result by placing guide points. There are 5 kinds of guide points:
  - **Hairline Smooth**: Guides hairlines smoothly along the path while forcing pixels along the route to be treated as hairlines rather than shades.
  - **Hairline Corner**: Guides hairlines to meet at a corner here, increasing the algorithm's tendency to place a non-smooth corner node.
  - **Shade Smooth**: Guides shades to continue along the path while increasing the algorithm's tendency to classify nearby pixels as shades rather than hairlines.
  - **Shade Corner**: Encourages a finer, narrower shade here with a corner at its tip. Even without using Shade Corners, the algorithm's single-point entry and single-point exit assumption automatically produces two corners for every shade, but guiding with them can help produce more tapered tips. Placing a Shade Corner as a non-endpoint is meaningless and causes confusion.
  - **Break**: Prevents the algorithm from treating nearby pixels as valid ink, letting it ignore noise or stray non-letter marks.
- Still sounds abstract? Follow these concrete examples:
  - **A hairline breaks where it shouldn't / zigzags / bulges out / looks bumpy**: Connect the entire region with Hairline Smooth points, extending a bit past both ends into clean areas. The longer the continuous guide path, the better the hairline self-corrects overall. Place a few more points where curvature is tight. Placing points densely generally won't hurt curve quality, since the actual Bezier nodes generated do not increase with guide point density.
  - **A hairline gets tangled at a crossing**: Guide each branch through the intersection separately using Hairline Smooth points, following the same principle above.
  - **A shade has a poor shape**: Place two Shade Corners as endpoints with Shade Smooth points along the middle near the shade's centerline, then adjust the guide points until the shade looks right.
  - **A shade is misclassified as a hairline**: Same as above—adding Shade guide points increases the algorithm's tendency to classify that region as a shade.
  - **A hairline is misclassified as a shade**: Rare, but adding Hairline Smooth points strictly forces nearby strokes to be treated as hairlines.
  - **Noise is picked up as ink / two distant strokes get bridged nonsensically / burrs stick out of stroke edges**: Drop Break points directly onto the offending spots, taking care not to overlap valid strokes. Break size can be adjusted in **Properties**.
  - **No matter how you adjust Hairline Smooth points, a hairline stubbornly takes a detour in the middle**: The algorithm is being pulled toward the pixels at that bend—drop a Break point there to block that path.
- Right-click empty space or press **Esc** to end the current guide path. Within a single guide path, nearby pixels are strongly encouraged to form a continuous stroke, so even long faded gaps in a hairline may be forcibly bridged. Always break the guide path where you do not want strokes connected. The algorithm will still attempt to bridge endpoints of separate guide paths, though with much weaker continuity bias.
- Existing guide points can be dragged; double-click a dashed guide segment to insert a point in between; right-click a guide point to delete it and link its predecessor directly to its successor.
- If tweaking guide points still won't fix a stubborn issue, adjust these parameters:
  - **Work Resolution**: If you upload a very large image, it gets downsampled, which can wipe out fine ink details. Setting the resolution higher than the image's own size (or **Full**) avoids downsampling.
  - **Hairline Sensitivity**: Lower it if there is too much background noise, or raise it if many hairlines go undetected. Usually you won't need to touch this, though very blurry or faint images may benefit from adjustment.
  - **Guide Snap Radius**: Larger values allow the curve to deviate further from your guide points, meaning you can click more loosely—at the risk of accidentally snapping onto unrelated neighboring strokes.
  - **Curve Fit Tolerance**: Larger values permit greater fitting error. When the original handwriting itself isn't flawless, raising this is very helpful: the algorithm will favor cleaner, more harmonious strokes (soft G2 continuity and stable convexity) instead of faithfully copying wobbles from the original ink.
  - **Break Radius**: Controls the pixel radius for newly placed Break points without altering existing ones.

## Notes & Limitations

- As you view this documentation—or probably before you began—a sample project was automatically loaded. Try deleting some of the guide points and you can see how these points direct the vectorization process.
- This tool has some tolerance for low-quality images, though we still don't recommend uploading images with heavily inked guidelines or photos taken on a potato.
- Direct Bezier curve editing is intentionally omitted so the tool stays focused on rapid guided vectorization. For final polish, export the SVG and tweak it manually in a vector/font editor rather than fighting guide points forever.
- And adjusting a guide point often triggers a butterfly effect—a slight shift can lead to unexpected changes in strokes located far away. Don't panic.
- This tool is specifically tuned for Spencerian and parts of Roundhand, so it may have limitations on other pointed-pen styles, broad-edge scripts, or other calligraphic hands. In particular, forms such as teardrop terminal dots drawn off hairlines in Roundhand capitals or squared-off flat cut-offs are, in a sense, built-up strokes rather than natural products of a single pointed-pen stroke—they cannot be naturally expressed as single-point-entry, single-point-exit shades, so algorithmic support is limited.
- Unpleasantly enough, the algorithm's results seem noticeably correlated with the quality of the handwriting itself. This tool was tuned on Spencerian specimens by the renowned American penman Albert D. Taylor (1863-1898)—if it performs poorly on your own writing, you may want to consider putting a bit more time into penmanship practice. Smooth paper and a smooth, fine nib also make a huge difference.

## Other Features

- **Import / Export SVG**: Export either a **Clean SVG** containing only vector curves, or a **Project SVG** embedding the reference image and guide points so you can re-import it later to resume your work.
- **Image Opacity**: Adjusts reference image opacity so you can inspect the curves clearly.
- **Shade Fill Opacity**: Adjusts shade fill opacity so you can see the image underneath—do I have to walk through every single one of these like this?
- **Guide Point Icons**: Hide guide point icons to avoid visual clutter when inspecting the curves.
- **Curve Node Icons**: Same as above.
- **SVG Output**: Streams live preprocessing progress while computing, then displays the resulting SVG output once finished.
- **Guide Only Mode**: Disables automatic full-image vectorization and traces only the strokes you explicitly guide—useful for isolating specific letters from cluttered backgrounds or full-page scans. Might be faster.

## About

Silhouette Z, a penman with a very long name.

Found a bug? Let me know!

silhouette AT inkshader DOT com`
    },
    zh: {
        menu_upload: '上传图片',
        menu_import_svg: '导入 SVG',
        menu_export_svg: '导出 SVG',
        menu_export_project: '导出项目 SVG',
        menu_export_clean: '导出纯净 SVG',
        menu_lang: '语言',
        menu_help: '帮助',
        mouse_pos_prefix: '鼠标位置',
        panel_properties: '属性',
        panel_svg_output: 'SVG 输出',
        close_tip: '关闭',
        lbl_keypoint: '引导点 (A)',
        btn_smooth: '平滑点',
        btn_corner: '角点',
        btn_break: '断点',
        lbl_shade: '笔画类型 (S)',
        btn_hairline: '游丝',
        btn_shade: '粗笔画',
        lbl_solve_mode: '求解模式',
        btn_auto_guide: '自动 + 引导',
        btn_guide_only: '仅引导',
        lbl_img_opacity: '图片透明度',
        lbl_shade_fill_op: '粗笔画填充透明度',
        lbl_shade_stroke_op: '粗笔画描边透明度',
        lbl_hair_op: '游丝透明度',
        lbl_stroke_w: '描边宽度',
        lbl_work_res: '工作分辨率',
        btn_work_full: '原图',
        lbl_hair_sens: '游丝灵敏度',
        lbl_search_r: '引导吸附半径',
        lbl_break_r: '断点半径',
        lbl_fit_err: '曲线拟合容差',
        lbl_keypoint_ui: '引导点图标',
        lbl_bezier_ui: '曲线节点图标',
        btn_show: '显示',
        btn_hide: '隐藏',
        status_reconstructing: '正在重构...',
        log_init_start: '正在初始化 v25 后台线程并提取墨迹场...',
        log_incremental_start: '正在增量更新 v25 拓扑与曲线...',
        log_reextract_start: '正在按新分辨率/灵敏度重新提取墨迹场...',
        msg_import_invalid: '无法解析该 SVG 文件。',
        msg_import_no_project: '该 SVG 文件中未包含可复原的 InkShader 项目数据（参考图片与引导点）。',
        help_markdown: `## 介绍

InkShader Handwriting Vectorizer 是一个用于快速将点尖书法字迹转换为适合字体设计的矢量曲线数据的工具。

## 快捷交互

- 使用鼠标滚轮缩放画布；使用中键或 Space + 左键拖拽平移画布。
- 使用鼠标右键移除节点 / 结束引导段。
- 鼠标左键可以拖动引导点；左键双击引导虚线段插入一个引导点。
- A：切换引导点类型（平滑点 / 角点 / 断点）。
- S：切换笔画类型（游丝 / 粗笔画）。
- Ctrl + Z：撤销操作。
- Ctrl + Y / Ctrl + Shift + Z：重做操作。

## 开始

- 点击顶部菜单查看帮助——你已经进来了。
- 点击上传图片 / 直接拖入图片 / 粘贴复制的图片上传你希望矢量化的字迹图片。图片需要时间进行预处理。
- 处理完成后，自动识别的矢量曲线结果会立即显示在图片上层。不必担心质量不佳，这只是第一步。
- 通过添加引导点来改良处理结果。引导点有 5 种：
  - 游丝平滑点：引导游丝沿引导路线平滑连接，同时强制保证路线上像素被识别为游丝而不是粗笔画。
  - 游丝角点：引导游丝在此处通过角点连接，即增加算法在此处创建一个非平滑点的倾向。
  - 粗笔画平滑点：引导粗笔画沿引导路线延续，同时增加算法将附近像素识别为粗笔画而不是游丝的倾向。
  - 粗笔画角点：使此处更容易出现更细长，狭窄的粗笔画，并在末尾产生一个角点。即使不使用粗笔画角点，由于粗笔画“单点张开，单点闭合”的假设，也会自动产生两个角点，但使用这种点引导可以更容易地产生更纤细的末端。将这种引导点作为非端点创建无意义，会造成混乱。
  - 断点：阻止算法将附近像素识别为有效笔迹，从而使算法忽略噪点或非字迹像素的干扰。
- 很难懂？可以依照下面的具体例子操作：
  - 游丝在不该断开的地方断开 / 产生 Z 字形错开 / 出现一个异常凸出 / 整段凹凸不平：使用游丝平滑点连接整片区域，并可以向两边没有明显问题的区域额外延伸一段。连续段越长，游丝整体自纠正效果越好。在曲率较大处多点几个点。点过于密集通常不会影响曲线的质量，因为实际画出曲线的贝塞尔曲线节点并不会随之增多。
  - 游丝在交叉处出现拓扑错误：使用游丝平滑点分别引导交叉路口的两部分，原理和上面相同。
  - 粗笔画形状不佳：使用两个粗笔画角点作为端点，中间插入粗笔画平滑点，在粗笔画的骨架附近引导整条笔画的识别，适当调整引导点直到粗笔画形状符合要求。
  - 粗笔画被识别为游丝：同上，添加粗笔画类型引导点即可增加算法将该区域识别为粗笔画的倾向。
  - 游丝被识别为粗笔画：少见，但添加游丝平滑点引导可强制保证附近笔画被识别为游丝。
  - 噪点被识别为笔画 / 两条很远的笔画毫无道理地连起来 / 笔画边缘产生毛刺：使用断点直接去掉这些部分，注意不要点到正确连接的笔画上，断点大小可以在属性中调整。
  - 无论如何调整游丝平滑点，游丝都死活要在中间拐一个弯：算法被那个弯附近的像素吸引过去了，在那里放一个断点可以阻断那条路。
- 右键空白处或按 Esc 中断当前引导路径。对于每段引导路径内部，附近的像素会倾向于被识别为具有很强连续性的笔画，因此即使大段消失的游丝也可能被强行连起来。应在不希望连接的地方断开引导路径。算法仍然会尝试连接两条引导路径的端点，但连续性尝试弱得多。
- 已经创建的引导点可以拖动；双击虚线引导段可以在中间插入引导点；右键引导点可以将其删除，并连接其前驱和后继。
- 如果怎么调都感觉效果不对 / 解决不了某个错误，修改以下参数：
  - 工作分辨率：如果你上传了过大的图片，图片会被强制降采样，这可能直接导致关键字迹信息丢失。将分辨率设定为比图片本身更大的值（或原图）可以避免图片被降采样。
  - 游丝灵敏度：如果噪点过多，可以降低灵敏度，反之如果大量游丝无法被识别，可以提高灵敏度。这通常不是个问题，但过于模糊的图片可能需要进行调整。
  - 引导吸附半径：增大时，允许曲线更大幅度地偏离引导点，这意味着引导点的位置设置可以更随意，但有可能导致无关的相邻笔画被误吸附。
  - 曲线拟合容差：增大时，允许更大的拟合误差，当字迹本身并非完美时，增大这个参数将非常有益，因为算法会倾向于创建整体更和谐（G2，凹凸性稳定）的笔画，而不是复制原始字迹的错误。
  - 断点半径：控制新放置断点的像素影响半径，不影响已经放置的断点。

## 注意事项

- 在你看这个帮助文档时或者早在这之前，页面自动加载了一个示例项目，尝试删除图上的一些引导点，看看引导点如何指导这个矢量化过程。
- 本工具对质量较差的图片有一定兼容性，但仍不建议上传带有颜色过深辅助线的图片或用门锁拍摄的照片。
- 由于偏离快速引导书法字迹矢量化的目标，本工具未引入直接编辑贝塞尔曲线的功能。细节处建议导出 SVG 后手动调整，不建议和引导点死磕。
- 同时，引导点的调整往往具有蝴蝶效应，稍微移动引导点可能对很远处的笔画产生意想不到的作用，不必惊讶。
- 本工具只针对 Spencerian 和部分 Roundhand 字体做过优化，因此对任何其他点尖字体、平尖字体乃至其他类别的书法字体可能存在局限性。特别地，诸如 Roundhand 大写中由游丝引出的水滴形圆点，平切起笔这样的写法从特定角度看属于补笔，而非点尖自然表达的产物；换句话说，它们无法自然地表示为单点张开、单点闭合的粗笔画，因此算法支持存在局限性。
- 令人不快的是，算法的处理效果似乎与字迹本身的质量有很明显的相关性。本工具在著名美国书法家 Albert D. Taylor (1863-1898) 的 Spencerian 手稿上进行调试，但如果你发现它在你的字迹上工作很差，你可能会考虑投入更多时间练习书法。此外，使用光滑的纸张和顺滑，细腻的笔尖会大大优化处理效果。

## 其他功能

- 导入 / 导出 SVG：可以导出仅包含曲线数据的纯净 SVG 和包含引导点 / 图片数据的项目 SVG，后者可以稍后导入来恢复进度。
- 图片透明度：调整图片透明度，方便观察曲线本身。
- 粗笔画填充透明度：调整粗笔画填充的透明度，方便观察后面的图片——我真的有必要全部像这样说一遍吗？
- 引导点图标：可以隐藏引导点图标，避免过多图标干扰对曲线本身的观察。
- 曲线节点图标：同上。
- SVG 输出：实时显示未完成的预处理进度，在处理完成后显示当前的曲线输出为 SVG 的结果。
- 仅引导模式：禁用自动求解，仅对手动添加的引导点附近笔画进行矢量化，适合从杂乱背景或整页扫描图中只提取局部字迹。速度也可能更快。

## 关于

Silhouette Z，一个名字很长的 penman。

遇到 Bug？欢迎反馈。

silhouette AT inkshader DOT com`
    }
};

function appendMarkdownInline(parent, text) {
    const tokenRe = /(\*\*[^*]+\*\*|`[^`]+`|\*[^*]+\*)/g;
    let last = 0, m;
    while ((m = tokenRe.exec(text)) !== null) {
        if (m.index > last) parent.appendChild(document.createTextNode(text.slice(last, m.index)));
        const tok = m[0];
        if (tok.startsWith('**') && tok.endsWith('**')) {
            const el = document.createElement('strong'); appendMarkdownInline(el, tok.slice(2, -2)); parent.appendChild(el);
        } else if (tok.startsWith('`') && tok.endsWith('`')) {
            const el = document.createElement('code'); el.textContent = tok.slice(1, -1); parent.appendChild(el);
        } else if (tok.startsWith('*') && tok.endsWith('*')) {
            const el = document.createElement('em'); appendMarkdownInline(el, tok.slice(1, -1)); parent.appendChild(el);
        }
        last = tokenRe.lastIndex;
    }
    if (last < text.length) parent.appendChild(document.createTextNode(text.slice(last)));
}

function renderMarkdownToDOM(mdText) {
    const root = document.createElement('div'); root.className = 'vec-help-md';
    const lines = String(mdText || '').replace(/\r\n/g, '\n').split('\n');
    const listStack = []; // [{ el, type, indent }]
    let paraBuf = [];
    const flushPara = () => {
        if (!paraBuf.length) return;
        const p = document.createElement('p');
        appendMarkdownInline(p, paraBuf.join(' '));
        root.appendChild(p);
        paraBuf = [];
    };
    const closeLists = () => { listStack.length = 0; };
    const appendListItem = (type, indent, text) => {
        flushPara();
        while (listStack.length > 0 && indent < listStack[listStack.length - 1].indent) listStack.pop();
        let top = listStack[listStack.length - 1];
        if (!top) {
            const el = document.createElement(type);
            root.appendChild(el);
            top = { el, type, indent };
            listStack.push(top);
        } else if (indent > top.indent) {
            const parentLi = top.el.lastElementChild;
            const el = document.createElement(type);
            (parentLi || top.el).appendChild(el);
            top = { el, type, indent };
            listStack.push(top);
        } else if (top.type !== type) {
            listStack.pop();
            const host = listStack.length > 0 ? (listStack[listStack.length - 1].el.lastElementChild || listStack[listStack.length - 1].el) : root;
            const el = document.createElement(type);
            host.appendChild(el);
            top = { el, type, indent };
            listStack.push(top);
        }
        const li = document.createElement('li');
        appendMarkdownInline(li, text);
        top.el.appendChild(li);
    };
    for (const raw of lines) {
        const line = raw.trim();
        if (!line) { flushPara(); closeLists(); continue; }
        const hMatch = line.match(/^(#{2,3})\s+(.*)$/);
        if (hMatch) { flushPara(); closeLists(); const h = document.createElement('h' + hMatch[1].length); appendMarkdownInline(h, hMatch[2]); root.appendChild(h); continue; }
        const indent = raw.match(/^(\s*)/)[1].replace(/\t/g, '  ').length;
        const olMatch = line.match(/^\d+\.\s+(.*)$/);
        if (olMatch) { appendListItem('ol', indent, olMatch[1]); continue; }
        const ulMatch = line.match(/^[-*]\s+(.*)$/);
        if (ulMatch) { appendListItem('ul', indent, ulMatch[1]); continue; }
        closeLists(); paraBuf.push(line);
    }
    flushPara();
    return root;
}

const dockContainer = document.getElementById('dock_container');
const propPanelEl = document.getElementById('main_property_panel');
const svgPanelEl = document.getElementById('main_svg_output_panel');
const emptyPanelEl = document.getElementById('workspace_empty_panel');
const mousePosEl = document.getElementById('mouse_pos');
const fileInput = document.getElementById('file_upload_input');
const svgImportInput = document.getElementById('svg_import_input');
const svgTextarea = document.getElementById('svg_output_textarea');
const helpOverlay = document.getElementById('help_modal_overlay');
const helpBodyEl = document.getElementById('help_modal_body');
const helpCloseBtn = document.getElementById('help_close_btn');
const menuExportBtn = document.getElementById('menu_export_svg');
const exportDropdown = document.getElementById('export_dropdown');
const menuLangBtn = document.getElementById('menu_lang');
const langDropdown = document.getElementById('lang_dropdown');
const langCheckEn = document.getElementById('lang_check_en');
const langCheckZh = document.getElementById('lang_check_zh');

const rngOpacity = document.getElementById('rng_opacity');
const valOpacity = document.getElementById('val_opacity');
const rngShadeFillOp = document.getElementById('rng_shade_fill_op');
const valShadeFillOp = document.getElementById('val_shade_fill_op');
const rngShadeStrokeOp = document.getElementById('rng_shade_stroke_op');
const valShadeStrokeOp = document.getElementById('val_shade_stroke_op');
const rngHairOp = document.getElementById('rng_hair_op');
const valHairOp = document.getElementById('val_hair_op');
const rngStrokeW = document.getElementById('rng_stroke_w');
const valStrokeW = document.getElementById('val_stroke_w');
const btnWorkBtns = [
    document.getElementById('btn_work_1400'),
    document.getElementById('btn_work_2200'),
    document.getElementById('btn_work_3200'),
    document.getElementById('btn_work_0')
];
const rngHairSens = document.getElementById('rng_hair_sens');
const valHairSens = document.getElementById('val_hair_sens');
const rngSearchR = document.getElementById('rng_search_r');
const rngBreakR = document.getElementById('rng_break_r');
const valBreakR = document.getElementById('val_break_r');
const valSearchR = document.getElementById('val_search_r');
const rngFitErr = document.getElementById('rng_fit_err');
const valFitErr = document.getElementById('val_fit_err');

const btnModeSmooth = document.getElementById('btn_mode_smooth');
const btnModeCorner = document.getElementById('btn_mode_corner');
const btnModeBreak = document.getElementById('btn_mode_break');
const btnPressHairline = document.getElementById('btn_pressure_hairline');
const btnPressShade = document.getElementById('btn_pressure_shade');
const btnSolveAutoGuide = document.getElementById('btn_solve_auto_guide');
const btnSolveGuideOnly = document.getElementById('btn_solve_guide_only');
const btnKpUiShow = document.getElementById('btn_kp_ui_show');
const btnKpUiHide = document.getElementById('btn_kp_ui_hide');
const btnBezUiShow = document.getElementById('btn_bez_ui_show');
const btnBezUiHide = document.getElementById('btn_bez_ui_hide');

function paintSliderTrack(slider) {
    const min = Number(slider.min), max = Number(slider.max), val = Number(slider.value);
    const pct = max > min ? clamp(((val - min) / (max - min)) * 100, 0, 100) : 0;
    slider.style.setProperty(
        '--track-bg',
        `linear-gradient(to right, var(--ui-accent) 0%, var(--ui-accent) ${pct}%, var(--ui-bg-base) ${pct}%, var(--ui-bg-base) 100%)`
    );
}

const SLIDER_SPECS = [
    { el: rngOpacity,       valEl: valOpacity,       key: 'imageOpacity',       def: 100, fmt: v => `${Math.round(v)}%`,       mode: 'render' },
    { el: rngShadeFillOp,   valEl: valShadeFillOp,   key: 'shadeFillOpacity',   def: 100, fmt: v => `${Math.round(v)}%`,       mode: 'render' },
    { el: rngShadeStrokeOp, valEl: valShadeStrokeOp, key: 'shadeStrokeOpacity', def: 100, fmt: v => `${Math.round(v)}%`,       mode: 'render' },
    { el: rngHairOp,        valEl: valHairOp,        key: 'hairlineOpacity',    def: 100, fmt: v => `${Math.round(v)}%`,       mode: 'render' },
    { el: rngStrokeW,       valEl: valStrokeW,       key: 'strokeWidth',        def: 4.0, fmt: v => `${Number(v).toFixed(1)}px`, mode: 'svg' },
    { el: rngHairSens,      valEl: valHairSens,      key: 'hairSens',           def: 0,   fmt: v => `${v > 0 ? '+' : ''}${Math.round(v)}`, mode: 'reextract' },
    { el: rngSearchR,       valEl: valSearchR,       key: 'searchR',            def: 22,  fmt: v => `${Math.round(v)}px`,      mode: 'recompute' },
    { el: rngBreakR,        valEl: valBreakR,        key: 'breakR',             def: 11,  fmt: v => `${Number(v).toFixed(1)}px`, mode: 'render' },
    { el: rngFitErr,        valEl: valFitErr,        key: 'fitErr',             def: 0.9, fmt: v => `${Number(v).toFixed(1)}px`, mode: 'recompute' },
];

const app = {
    docs: new Map(),
    docOrder: [],
    activeDocId: null,
    imageCounter: 0,
    lang: 'en',
    lastMouseX: 0,
    lastMouseY: 0,
    mode: 'smooth',
    shadeOn: false,
    spaceDown: false,
    defaultSolveMode: 'auto_guide',
    defaultWorkSize: 1400,
    defaultShowKeypointUI: true,
    defaultShowBezierUI: true,

    getActiveDoc() { return this.activeDocId ? this.docs.get(this.activeDocId) || null : null; },
    setActiveDoc(id) { if (!this.docs.has(id)) return; this.activeDocId = id; this.syncPanelsFromActiveDoc(); },
    updateMousePos(x, y) {
        this.lastMouseX = x; this.lastMouseY = y;
        const prefix = I18N[this.lang]?.mouse_pos_prefix || 'Mouse Pos';
        mousePosEl.textContent = `${prefix} ${x.toFixed(2)} ${y.toFixed(2)}`;
    },

    renderHelpModalContent() {
        const dict = I18N[this.lang] || I18N.en;
        helpBodyEl.textContent = '';
        helpBodyEl.appendChild(renderMarkdownToDOM(dict.help_markdown));
    },

    setLanguage(lang) {
        this.lang = I18N[lang] ? lang : 'en';
        const dict = I18N[this.lang];
        document.documentElement.lang = this.lang === 'zh' ? 'zh-CN' : 'en';
        document.querySelectorAll('[data-i18n]').forEach(el => {
            const key = el.getAttribute('data-i18n');
            if (dict[key] != null) el.textContent = dict[key];
        });
        helpCloseBtn.title = dict.close_tip;
        dock.setPanelLabel('properties', dict.panel_properties);
        dock.setPanelLabel('svg_output', dict.panel_svg_output);
        langCheckEn.textContent = this.lang === 'en' ? '✓' : '';
        langCheckZh.textContent = this.lang === 'zh' ? '✓' : '';
        this.updateMousePos(this.lastMouseX, this.lastMouseY);
        this.renderHelpModalContent();
        for (const doc of this.docs.values()) doc.updateOverlayChrome();
    },

    setMode(m) {
        this.mode = m;
        btnModeSmooth.classList.toggle('active-tool', m === 'smooth');
        btnModeCorner.classList.toggle('active-tool', m === 'corner');
        btnModeBreak.classList.toggle('active-tool', m === 'break');
        const doc = this.getActiveDoc();
        if (doc && doc.showKeypointUI) doc.render();
    },

    setShade(on) {
        this.shadeOn = !!on;
        btnPressHairline.classList.toggle('active-tool', !this.shadeOn);
        btnPressShade.classList.toggle('active-tool', this.shadeOn);
        const doc = this.getActiveDoc();
        if (doc && doc.activeStroke >= 0 && doc.showKeypointUI) doc.render();
    },

    syncOutputAreaFromActiveDoc() {
        const doc = this.getActiveDoc();
        if (!doc) {
            svgTextarea.classList.remove('is-computing');
            svgTextarea.value = '';
            return;
        }
        if (doc.computing || doc.lastError) {
            svgTextarea.classList.add('is-computing');
            svgTextarea.value = doc.progressLogs.join('\n');
            svgTextarea.scrollTop = svgTextarea.scrollHeight;
        } else {
            svgTextarea.classList.remove('is-computing');
            svgTextarea.value = doc.svgText;
        }
    },

    syncPanelsFromActiveDoc() {
        const doc = this.getActiveDoc();
        for (const s of SLIDER_SPECS) {
            const v = doc ? doc[s.key] : s.def;
            s.el.value = String(v);
            s.valEl.textContent = s.fmt(v);
            paintSliderTrack(s.el);
        }
        const solveMode = doc ? doc.solveMode : this.defaultSolveMode;
        btnSolveAutoGuide.classList.toggle('active-tool', solveMode === 'auto_guide');
        btnSolveGuideOnly.classList.toggle('active-tool', solveMode === 'guide_only');

        const workSize = doc ? doc.workSize : this.defaultWorkSize;
        for (const b of btnWorkBtns) b.classList.toggle('active-tool', Number(b.dataset.workSize) === workSize);

        const showKp = doc ? !!doc.showKeypointUI : this.defaultShowKeypointUI;
        btnKpUiShow.classList.toggle('active-tool', showKp);
        btnKpUiHide.classList.toggle('active-tool', !showKp);

        const showBez = doc ? !!doc.showBezierUI : this.defaultShowBezierUI;
        btnBezUiShow.classList.toggle('active-tool', showBez);
        btnBezUiHide.classList.toggle('active-tool', !showBez);

        this.syncOutputAreaFromActiveDoc();
    },

    openImageFile(file) {
        if (!file || !file.type.startsWith('image/')) return;
        const reader = new FileReader();
        reader.onload = (ev) => {
            const dataUrl = ev.target.result;
            const img = new Image();
            img.onload = () => {
                const id = `img_${++this.imageCounter}`;
                const doc = new ImageDocument(id, file.name, img, this, dataUrl, null);
                this.docs.set(id, doc);
                this.docOrder.push(id);
                dock.addImageTab(id, file.name, doc.el, this.docOrder);
                this.setActiveDoc(id);
                requestAnimationFrame(() => doc.resize());
            };
            img.src = dataUrl;
        };
        reader.readAsDataURL(file);
    },

    async importProjectSvgText(svgText, options = {}) {
        const silent = !!options.silent;
        const skipIfNotEmpty = !!options.skipIfNotEmpty;
        const layers = parseProjectSvgText(String(svgText || ''));
        const dict = I18N[this.lang] || I18N.en;
        if (layers === null) { if (!silent) window.alert(dict.msg_import_invalid); return 'invalid'; }
        if (layers.length === 0) { if (!silent) window.alert(dict.msg_import_no_project); return 'empty'; }
        const loadLayerImage = (layer) => new Promise((resolve) => {
            const img = new Image();
            img.onload = () => resolve({ layer, img });
            img.onerror = () => resolve(null);
            img.src = layer.imageDataUrl;
        });
        const loaded = (await Promise.all(layers.map(loadLayerImage))).filter(Boolean);
        if (loaded.length === 0) { if (!silent) window.alert(dict.msg_import_invalid); return 'invalid'; }
        if (skipIfNotEmpty && this.docs.size > 0) return 'skipped';
        let firstId = null;
        for (const { layer, img } of loaded) {
            const id = `img_${++this.imageCounter}`;
            if (!firstId) firstId = id;
            const doc = new ImageDocument(id, layer.filename, img, this, layer.imageDataUrl, layer);
            this.docs.set(id, doc);
            this.docOrder.push(id);
            dock.addImageTab(id, layer.filename, doc.el, this.docOrder);
        }
        if (firstId) {
            dock.activatePanel(firstId);
            this.setActiveDoc(firstId);
            requestAnimationFrame(() => { for (const id of this.docOrder) this.docs.get(id)?.resize(); });
        }
        return 'ok';
    },

    async loadProjectFromUrl(url, options = {}) {
        const targetUrl = typeof url === 'string' ? url.trim() : '';
        if (!targetUrl) return false;
        const silent = options.silent !== false;
        const skipIfNotEmpty = !!options.skipIfNotEmpty;
        try {
            const resp = await fetch(targetUrl);
            if (!resp || !resp.ok) return false;
            const text = await resp.text();
            if (!text) return false;
            return (await this.importProjectSvgText(text, { silent, skipIfNotEmpty })) === 'ok';
        } catch (_) { return false; }
    },

    importProjectSvgFile(file, fallbackToImage = false) {
        if (!file) return;
        const reader = new FileReader();
        reader.onload = async (ev) => {
            const status = await this.importProjectSvgText(String(ev.target.result || ''), { silent: fallbackToImage });
            if (status !== 'ok' && fallbackToImage) this.openImageFile(file);
        };
        reader.readAsText(file);
    },

    closeImageTab(id) {
        const doc = this.docs.get(id); if (!doc) return;
        doc.destroy(); this.docs.delete(id);
        const idx = this.docOrder.indexOf(id); if (idx >= 0) this.docOrder.splice(idx, 1);
        const hasMore = this.docOrder.length > 0;
        dock.removeImageTab(id, hasMore);
        if (this.activeDocId === id) {
            this.activeDocId = hasMore ? this.docOrder[Math.max(0, idx - 1)] : null;
            if (this.activeDocId) dock.activatePanel(this.activeDocId);
        }
        this.syncPanelsFromActiveDoc();
    },

    exportAllImagesSvg(includeProjectData = true) {
        if (this.docs.size === 0) return;
        const orderedIds = dock.getOrderedImageIds(new Set(this.docs.keys()));
        const orderedDocs = orderedIds.map(id => this.docs.get(id)).filter(Boolean);
        if (orderedDocs.length === 0) return;
        const svgContent = buildCombinedMultiLayerSvg(orderedDocs, includeProjectData);
        const blob = new Blob([svgContent], { type: 'image/svg+xml;charset=utf-8' });
        const a = document.createElement('a');
        a.href = URL.createObjectURL(blob);
        if (orderedDocs.length === 1) {
            const base = orderedDocs[0].filename.replace(/\.[^.]+$/, '') || 'vectorized';
            a.download = includeProjectData ? `${base}_project.svg` : `${base}.svg`;
        } else {
            a.download = includeProjectData ? 'InkShader_project.svg' : 'InkShader_vectorized_layers.svg';
        }
        a.click();
        URL.revokeObjectURL(a.href);
    },

    closeAllMenus() { this.closeExportMenu(); this.closeLangMenu(); },
    openExportMenu() {
        this.closeLangMenu();
        const r = menuExportBtn.getBoundingClientRect();
        exportDropdown.style.left = `${Math.round(r.left)}px`;
        exportDropdown.style.top = `${Math.round(r.bottom + 2)}px`;
        exportDropdown.classList.add('show'); menuExportBtn.classList.add('active');
    },
    closeExportMenu() { exportDropdown.classList.remove('show'); menuExportBtn.classList.remove('active'); },
    toggleExportMenu() { if (exportDropdown.classList.contains('show')) this.closeExportMenu(); else this.openExportMenu(); },
    openLangMenu() {
        this.closeExportMenu();
        const r = menuLangBtn.getBoundingClientRect();
        langDropdown.style.left = `${Math.round(r.left)}px`;
        langDropdown.style.top = `${Math.round(r.bottom + 2)}px`;
        langDropdown.classList.add('show'); menuLangBtn.classList.add('active');
    },
    closeLangMenu() { langDropdown.classList.remove('show'); menuLangBtn.classList.remove('active'); },
    toggleLangMenu() { if (langDropdown.classList.contains('show')) this.closeLangMenu(); else this.openLangMenu(); },
    openHelp() { this.closeAllMenus(); helpOverlay.classList.add('active'); helpOverlay.setAttribute('aria-hidden', 'false'); },
    closeHelp() { helpOverlay.classList.remove('active'); helpOverlay.setAttribute('aria-hidden', 'true'); }
};

const dock = new DockLayout(dockContainer, {
    onTabActivate(panelId) {
        if (app.docs.has(panelId)) {
            app.setActiveDoc(panelId);
            requestAnimationFrame(() => app.docs.get(panelId)?.resize());
        }
    },
    onPanelClose(panelId) { if (app.docs.has(panelId)) app.closeImageTab(panelId); },
    onLayoutChange() { for (const doc of app.docs.values()) doc.resize(); }
});

dock.registerPanel('properties', { label: 'Properties', closable: false }, propPanelEl);
dock.registerPanel('svg_output', { label: 'SVG Output', closable: false }, svgPanelEl);
dock.registerPanel('workspace_empty', { label: '', closable: false }, emptyPanelEl);
dock.initializeDefault();
app.setLanguage('en');
app.syncPanelsFromActiveDoc();

const DEFAULT_SAMPLE_PROJECT_URL = './IHV_example_project.svg';
function resolveStartupSampleUrl() {
    try {
        const params = new URLSearchParams(window.location.search);
        const paramUrl = params.get('sample') || params.get('project');
        if (paramUrl && paramUrl.trim()) return paramUrl.trim();
    } catch (_) {}
    if (typeof window.INKSHADER_SAMPLE_PROJECT_URL === 'string' && window.INKSHADER_SAMPLE_PROJECT_URL.trim()) {
        return window.INKSHADER_SAMPLE_PROJECT_URL.trim();
    }
    return DEFAULT_SAMPLE_PROJECT_URL;
}

window.InkShaderVectorizer = {
    loadProjectFromUrl: (url, options = {}) => app.loadProjectFromUrl(url, options),
    importProjectSvgText: (svgText, options = {}) => app.importProjectSvgText(svgText, options)
};

{
    const startupUrl = resolveStartupSampleUrl();
    if (startupUrl) app.loadProjectFromUrl(startupUrl, { silent: true, skipIfNotEmpty: true });
}

function isSvgProjectCandidate(file) { return !!file && (file.type === 'image/svg+xml' || /\.svg$/i.test(file.name || '')); }

document.getElementById('menu_upload').addEventListener('click', () => { app.closeAllMenus(); fileInput.value = ''; fileInput.click(); });
document.getElementById('menu_import_svg').addEventListener('click', () => { app.closeAllMenus(); svgImportInput.value = ''; svgImportInput.click(); });
menuExportBtn.addEventListener('click', (e) => { e.stopPropagation(); app.toggleExportMenu(); });
document.getElementById('menu_export_project').addEventListener('click', (e) => { e.stopPropagation(); app.closeExportMenu(); app.exportAllImagesSvg(true); });
document.getElementById('menu_export_clean').addEventListener('click', (e) => { e.stopPropagation(); app.closeExportMenu(); app.exportAllImagesSvg(false); });
menuLangBtn.addEventListener('click', (e) => { e.stopPropagation(); app.toggleLangMenu(); });
langDropdown.querySelectorAll('.save-dropdown-item[data-lang]').forEach(item => {
    item.addEventListener('click', (e) => { e.stopPropagation(); app.setLanguage(item.dataset.lang); app.closeLangMenu(); });
});
document.addEventListener('mousedown', (e) => {
    if (exportDropdown.classList.contains('show') && !exportDropdown.contains(e.target) && !menuExportBtn.contains(e.target)) app.closeExportMenu();
    if (langDropdown.classList.contains('show') && !langDropdown.contains(e.target) && !menuLangBtn.contains(e.target)) app.closeLangMenu();
});
document.getElementById('menu_help').addEventListener('click', () => app.openHelp());
helpCloseBtn.addEventListener('click', () => app.closeHelp());
helpOverlay.addEventListener('click', (e) => { if (e.target === helpOverlay) app.closeHelp(); });
fileInput.addEventListener('change', (e) => { Array.from(e.target.files || []).forEach(f => app.openImageFile(f)); });
svgImportInput.addEventListener('change', (e) => { Array.from(e.target.files || []).forEach(f => app.importProjectSvgFile(f, false)); });

const middleEl = document.querySelector('.middle');
middleEl.addEventListener('dragover', (e) => { if (e.dataTransfer?.types?.includes('Files')) { e.preventDefault(); middleEl.classList.add('vec-drop-active'); } });
middleEl.addEventListener('dragleave', (e) => { if (!middleEl.contains(e.relatedTarget)) middleEl.classList.remove('vec-drop-active'); });
middleEl.addEventListener('drop', (e) => {
    middleEl.classList.remove('vec-drop-active');
    const files = Array.from(e.dataTransfer?.files || []);
    const handled = files.filter(f => isSvgProjectCandidate(f) || f.type.startsWith('image/'));
    if (handled.length > 0) {
        e.preventDefault();
        for (const f of handled) { if (isSvgProjectCandidate(f)) app.importProjectSvgFile(f, true); else app.openImageFile(f); }
    }
});

let pasteCounter = 0;
window.addEventListener('paste', (e) => {
    const items = e.clipboardData?.items;
    if (!items || items.length === 0) return;
    let handledAny = false;
    for (const item of items) {
        if (item.kind === 'file' && item.type.startsWith('image/')) {
            const blob = item.getAsFile();
            if (!blob) continue;
            const ext = (item.type.split('/')[1] || 'png').replace(/[^a-z0-9]/gi, '') || 'png';
            const fname = (blob.name && blob.name !== 'image.png') ? blob.name : `pasted_${++pasteCounter}.${ext}`;
            const file = new File([blob], fname, { type: blob.type || 'image/png' });
            app.openImageFile(file);
            handledAny = true;
        }
    }
    if (handledAny) e.preventDefault();
});

btnModeSmooth.addEventListener('click', () => app.setMode('smooth'));
btnModeCorner.addEventListener('click', () => app.setMode('corner'));
btnModeBreak.addEventListener('click', () => app.setMode('break'));
btnPressHairline.addEventListener('click', () => app.setShade(false));
btnPressShade.addEventListener('click', () => app.setShade(true));

function setSolveMode(mode) {
    app.defaultSolveMode = mode;
    const doc = app.getActiveDoc();
    if (!doc) { app.syncPanelsFromActiveDoc(); return; }
    if (doc.solveMode === mode) return;
    doc.history.execute(new ChangeDocSettingsCommand(doc, { solveMode: doc.solveMode }, { solveMode: mode }));
    app.syncPanelsFromActiveDoc();
    doc.recompute(false);
}
btnSolveAutoGuide.addEventListener('click', () => setSolveMode('auto_guide'));
btnSolveGuideOnly.addEventListener('click', () => setSolveMode('guide_only'));

function setWorkSize(size) {
    app.defaultWorkSize = size;
    const doc = app.getActiveDoc();
    if (!doc) { app.syncPanelsFromActiveDoc(); return; }
    if (doc.workSize === size) return;
    doc.history.execute(new ChangeDocSettingsCommand(doc, { workSize: doc.workSize }, { workSize: size }));
    app.syncPanelsFromActiveDoc();
    doc.reextract(false);
}
for (const b of btnWorkBtns) {
    b.addEventListener('click', () => setWorkSize(Number(b.dataset.workSize)));
}

function setKeypointUIVisible(visible) {
    app.defaultShowKeypointUI = visible;
    const doc = app.getActiveDoc();
    if (!doc) { app.syncPanelsFromActiveDoc(); return; }
    if (doc.showKeypointUI === visible) return;
    doc.history.execute(new ChangeDocSettingsCommand(doc, { showKeypointUI: doc.showKeypointUI }, { showKeypointUI: visible }));
    if (!visible) { doc.hoverPt = null; doc.hoverBreak = -1; doc.hoverSeg = null; doc.draggingPt = null; doc.draggingBreak = null; doc.canvas.style.cursor = app.spaceDown ? 'grab' : 'default'; }
    doc.render();
    app.syncPanelsFromActiveDoc();
}
btnKpUiShow.addEventListener('click', () => setKeypointUIVisible(true));
btnKpUiHide.addEventListener('click', () => setKeypointUIVisible(false));

function setBezierUIVisible(visible) {
    app.defaultShowBezierUI = visible;
    const doc = app.getActiveDoc();
    if (!doc) { app.syncPanelsFromActiveDoc(); return; }
    if (doc.showBezierUI === visible) return;
    doc.history.execute(new ChangeDocSettingsCommand(doc, { showBezierUI: doc.showBezierUI }, { showBezierUI: visible }));
    doc.render();
    app.syncPanelsFromActiveDoc();
}
btnBezUiShow.addEventListener('click', () => setBezierUIVisible(true));
btnBezUiHide.addEventListener('click', () => setBezierUIVisible(false));

for (const spec of SLIDER_SPECS) {
    let startVal = null;
    spec.el.addEventListener('pointerdown', () => {
        const doc = app.getActiveDoc();
        startVal = doc ? doc[spec.key] : Number(spec.el.value);
    });
    spec.el.addEventListener('input', () => {
        const v = Number(spec.el.value);
        spec.valEl.textContent = spec.fmt(v);
        paintSliderTrack(spec.el);
        const doc = app.getActiveDoc();
        if (!doc) return;
        doc[spec.key] = v;
        if (spec.mode === 'recompute') doc.recompute(true);
        else if (spec.mode === 'reextract') doc.reextract(true);
        else if (spec.mode === 'svg') doc.refreshSvgAndRender();
        else doc.render();
    });
    spec.el.addEventListener('change', () => {
        const v = Number(spec.el.value);
        spec.valEl.textContent = spec.fmt(v);
        paintSliderTrack(spec.el);
        const doc = app.getActiveDoc();
        if (doc) {
            if (startVal !== null && v !== startVal) {
                doc.history.pushExecuted(new ChangeDocSettingsCommand(doc, { [spec.key]: startVal }, { [spec.key]: v }));
            }
            if (spec.mode === 'recompute') doc.recompute(false);
            else if (spec.mode === 'reextract') doc.reextract(false);
        }
        startVal = v;
    });
}

window.addEventListener('keydown', (e) => {
    const tag = e.target?.tagName;
    if (tag === 'TEXTAREA' || (tag === 'INPUT' && e.target.type !== 'range')) return;
    if (e.key === 'Escape') {
        if (exportDropdown.classList.contains('show') || langDropdown.classList.contains('show')) { app.closeAllMenus(); return; }
        if (helpOverlay.classList.contains('active')) { app.closeHelp(); return; }
        const doc = app.getActiveDoc();
        if (doc && doc.showKeypointUI && doc.activeStroke >= 0) { doc.activeStroke = -1; doc.render(); }
        return;
    }
    const mod = e.ctrlKey || e.metaKey;
    if (mod && e.key.toLowerCase() === 'z') {
        e.preventDefault();
        const doc = app.getActiveDoc(); if (!doc) return;
        const ok = e.shiftKey ? doc.history.redo() : doc.history.undo();
        if (ok) {
            doc.hoverPt = null; doc.hoverBreak = -1; doc.hoverSeg = null; doc.draggingPt = null; doc.draggingBreak = null;
            if (doc.activeStroke >= doc.strokes.length) doc.activeStroke = -1;
            app.syncPanelsFromActiveDoc();
            doc.recompute(false);
        }
        return;
    }
    if (mod && e.key.toLowerCase() === 'y') {
        e.preventDefault();
        const doc = app.getActiveDoc();
        if (doc && doc.history.redo()) {
            doc.hoverPt = null; doc.hoverBreak = -1; doc.hoverSeg = null; doc.draggingPt = null; doc.draggingBreak = null;
            if (doc.activeStroke >= doc.strokes.length) doc.activeStroke = -1;
            app.syncPanelsFromActiveDoc();
            doc.recompute(false);
        }
        return;
    }
    if (e.code === 'Space') { app.spaceDown = true; return; }
    if (e.key === 'a' || e.key === 'A') app.setMode(app.mode === 'smooth' ? 'corner' : (app.mode === 'corner' ? 'break' : 'smooth'));
    else if (e.key === 's' || e.key === 'S') app.setShade(!app.shadeOn);
});

window.addEventListener('keyup', (e) => { if (e.code === 'Space') app.spaceDown = false; });
window.addEventListener('resize', () => { app.closeAllMenus(); for (const doc of app.docs.values()) doc.resize(); });

})();

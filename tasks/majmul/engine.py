"""Evaluators for one input pair (a, b).

1. TREE (rigorous bounds).  Exact fault-sequence enumeration with probability pruning.
   Items (gates, or groups = blocks evaluated recursively and cached by structure and input
   values) are visited in topological order.  A node is a sequence of deviations
   (item j1 < j2 < ... with the output pattern each produced); its weight is
       W = prod_i [ prod_{j_{i-1} < k < j_i} Pnom_k(S) ] * P_{j_i}(pattern_i | S)
   where every probability is evaluated in the state S produced by the earlier deviations
   (margin-dependent noise is exact).  A node contributes its leaf
       W * prod_{k > j_last} Pnom_k(S)      (no further deviation)
   with the deterministic outputs of S, and spawns one child per later item and pattern.
   Children lighter than delta are not expanded: their whole weight is the RESIDUAL.
   Then, for every input pair,
       LB = sum of failing leaf weights  <=  P(fail)  <=  LB + residual = UB
       MSE in [mse_LB, mse_LB + residual * (2^(2N)-1)^2].
   A group's residual (pattern mass below delta inside the block) is added to the parent's
   residual, so the bounds stay rigorous through the hierarchy.

2. MC: plain Monte Carlo with the exact margin-dependent model (binomial fault placement per
   (gate, margin) class; gates with p < 1e-300 never fault).  Wilson intervals.

3. STRAT: stratified estimate for designs mixing rare (p < eta) and frequent gates:
   stratum 0 = no rare gate faults (MC, rare gates held correct), stratum 1 = exactly one
   rare gate g faults (MC with g forced, weight p_g at the fault-free margin), the rest
   bounded by (sum p_rare)^2 / 2.  Semi-analytic: the stratum weights use fault-free margins.
"""
import math
import numpy as np


class Dist:
    __slots__ = ('nominal', 'devs', 'resid', 'devmass')

    def __init__(self, nominal, devs, resid):
        self.nominal = nominal            # np.int8 array of output values (no fault)
        self.devs = devs                  # list of (np.int8 pattern, prob), pattern != nominal
        self.resid = resid                # unaccounted mass
        self.devmass = sum(p for _, p in devs) + resid


class TreeEval:
    def __init__(self, top, tlist, variant, delta=1e-13, delta_sub=1e-15, bmax=4096,
                 max_nodes=3_000_000):
        self.top, self.tl, self.var = top, tlist, variant
        self.delta, self.delta_sub = delta, delta_sub
        self.bmax, self.max_nodes = bmax, max_nodes
        self.ptab = {k: variant.table(k) for k in variant.kinds}
        self.cache = {}
        self.stats = {'nodes': 0, 'sub_evals': 0}

    # ------------------------------------------------------------------ propagation
    def _propagate(self, T, invals, forced, B):
        """forced: dict item -> (cols, patterns or None).  Returns V, logpn (items x B), devinfo
        devinfo[j] for sub items: (inv_index (B,), list of Dist per unique pattern)."""
        V = np.zeros((T.n_wires, B), np.int8)
        V[1] = 1
        if T.n_in:
            V[2:2 + T.n_in] = invals[:, None] if invals.ndim == 1 else invals
        nI = len(T.items)
        logpn = np.zeros((nI, B))
        pdev = np.zeros((nI, B))
        subinfo = {}
        for j, it in enumerate(T.items):
            if it[0] == 'g':
                _, kind, n, idx, cnt, o = it
                if len(idx) == 1:
                    ones = cnt[0] * V[idx[0]].astype(np.int16)
                else:
                    ones = (cnt[:, None] * V[idx]).sum(0)
                d = 2 * ones - n
                out = (d > 0).astype(np.int8)
                p = self.ptab[kind][np.abs(d)]
                pdev[j] = p
                logpn[j] = np.log1p(-p)
                f = forced.get(j)
                if f is not None:
                    out[f[0]] ^= 1
                V[o] = out
            else:
                _, tid, in_ids, out_ids = it
                S = self.tl[tid]
                X = V[in_ids]                                   # (k_in, B)
                if X.shape[0] == 0:
                    keys = np.zeros(B, np.int64)
                    uniq = [np.zeros(0, np.int8)]
                    inv = keys
                else:
                    u, inv = np.unique(X.T, axis=0, return_inverse=True)
                    inv = inv.reshape(-1)
                    uniq = [u[r] for r in range(u.shape[0])]
                dists = [self.evaluate(S, x) for x in uniq]
                nom = np.stack([d.nominal for d in dists], axis=1)  # (k_out, U)
                V[out_ids] = nom[:, inv]
                dm = np.array([d.devmass for d in dists])[inv]
                dm = np.minimum(dm, 1.0)
                pdev[j] = dm
                logpn[j] = np.log1p(-np.minimum(dm, 1 - 1e-300))
                subinfo[j] = (inv, dists)
                f = forced.get(j)
                if f is not None:
                    cols, pats = f
                    V[np.ix_(out_ids, cols)] = pats
        return V, logpn, pdev, subinfo

    # ------------------------------------------------------------------ core BFS
    def _run(self, T, invals, delta, leaf_cb):
        """Enumerate.  leaf_cb(V, weights) is called per batch with the leaf weight per column.
        Returns residual mass (unexpanded children + sub-block residuals + node-cap overflow)."""
        nodes = [((), 1.0)]                 # (tuple of (item, pattern-bytes|None), weight)
        resid = 0.0
        nI = len(T.items)
        count = 0
        while nodes:
            batch, nodes = nodes[:self.bmax], nodes[self.bmax:]
            B = len(batch)
            count += B
            self.stats['nodes'] += B
            forced = {}
            last = np.full(B, -1, np.int64)
            W = np.empty(B)
            for c, (fs, w) in enumerate(batch):
                W[c] = w
                if fs:
                    last[c] = fs[-1][0]
                for (j, pat) in fs:
                    forced.setdefault(j, ([], []))
                    forced[j][0].append(c)
                    forced[j][1].append(pat)
            fz = {}
            for j, (cols, pats) in forced.items():
                cols = np.array(cols, dtype=np.int64)
                if pats[0] is None:
                    fz[j] = (cols, None)
                else:
                    fz[j] = (cols, np.stack([np.frombuffer(p, np.int8) for p in pats], axis=1))
            V, logpn, pdev, subinfo = self._propagate(T, invals, fz, B)
            after = np.arange(nI)[:, None] > last[None, :]          # items after last deviation
            lp = np.where(after, logpn, 0.0)
            cum = np.cumsum(lp, axis=0)
            excl = cum - lp                                          # prefix before item j
            leafw = W * np.exp(cum[-1]) if nI else W.copy()
            leaf_cb(V, leafw)
            if nI == 0:
                continue
            pref = W[None, :] * np.exp(excl)                         # (nI, B)
            cap_hit = count + len(nodes) >= self.max_nodes
            # gate children
            gmask = np.array([it[0] == 'g' for it in T.items])
            wg = np.where(after & gmask[:, None], pref * pdev, 0.0)
            if cap_hit:
                resid += float(wg.sum())
            else:
                big = wg >= delta
                resid += float(wg[~big].sum())
                jj, cc = np.nonzero(big)
                for j, c in zip(jj.tolist(), cc.tolist()):
                    nodes.append((batch[c][0] + ((j, None),), float(wg[j, c])))
            # sub-block children
            for j, (inv, dists) in subinfo.items():
                aj = after[j]
                for u, d in enumerate(dists):
                    if d.devmass == 0.0:
                        continue
                    cols = np.nonzero(aj & (inv == u))[0]
                    if cols.size == 0:
                        continue
                    pw = pref[j, cols]
                    resid += float(pw.sum()) * d.resid
                    if cap_hit:
                        resid += float(pw.sum()) * (d.devmass - d.resid)
                        continue
                    for pat, pr in d.devs:
                        w = pw * pr
                        big = w >= delta
                        resid += float(w[~big].sum())
                        if big.any():
                            pb = pat.tobytes()
                            for c, wc in zip(cols[big].tolist(), w[big].tolist()):
                                nodes.append((batch[c][0] + ((j, pb),), wc))
            if count >= self.max_nodes and nodes:
                resid += sum(w for _, w in nodes)
                nodes = []
        return resid

    # ------------------------------------------------------------------ sub-block distribution
    def evaluate(self, S, x):
        key = (S.tid, x.tobytes())
        d = self.cache.get(key)
        if d is not None:
            return d
        self.stats['sub_evals'] += 1
        acc = {}

        def cb(V, w):
            P = V[S.outputs]
            if P.shape[0] == 0:
                acc[b''] = acc.get(b'', 0.0) + float(w.sum())
                return
            u, inv = np.unique(P.T, axis=0, return_inverse=True)
            sums = np.bincount(inv.reshape(-1), weights=w, minlength=u.shape[0])
            for r in range(u.shape[0]):
                kb = u[r].tobytes()
                acc[kb] = acc.get(kb, 0.0) + float(sums[r])
        # nominal = fault-free outputs
        V0, _, _, _ = self._propagate(S, x, {}, 1)
        nominal = V0[S.outputs, 0].copy()
        resid = self._run(S, x, self.delta_sub, cb)
        nb = nominal.tobytes()
        devs = [(np.frombuffer(k, np.int8).copy(), p) for k, p in acc.items()
                if k != nb and p > 0]
        small = [(pt, p) for pt, p in devs if p < self.delta_sub * 1e-2]
        devs = [(pt, p) for pt, p in devs if p >= self.delta_sub * 1e-2]
        resid += sum(p for _, p in small)
        d = Dist(nominal, devs, resid)
        self.cache[key] = d
        return d

    # ------------------------------------------------------------------ top level
    def top_eval(self, flat, a, b):
        """Returns dict(fail_lb, fail_ub, mse_lb, mse_ub, silent_lb, silent_ub, flag_lb, flag_ub,
        resid, nodes).  silent = product wrong AND flag not raised; flag = flag raised."""
        from .netlist import flag_raised
        T = self.top
        n = flat.width
        x = flat.prim_values(np.array([a]), np.array([b]))[2:, 0].copy()
        sizes = [len(bd) for bd in flat.bundles]
        offs = np.cumsum([0] + sizes)
        nflag = 0 if flat.flag is None else len(flat.flag)
        truth = a * b
        acc = {'fail': 0.0, 'mse': 0.0, 'mass': 0.0, 'silent': 0.0, 'flag': 0.0}

        def cb(V, w):
            P = V[T.outputs]
            val = np.zeros(P.shape[1], np.int64)
            for i in range(len(sizes)):
                s = P[offs[i]:offs[i + 1]].sum(0, dtype=np.int32)
                val |= (2 * s > sizes[i]).astype(np.int64) << i
            err = (val - truth).astype(np.float64)
            rz = flag_raised(P[offs[-1]:offs[-1] + nflag] if nflag else None, P.shape[1])
            acc['fail'] += float(w[err != 0].sum())
            acc['silent'] += float(w[(err != 0) & ~rz].sum())
            acc['flag'] += float(w[rz].sum())
            acc['mse'] += float((w * err * err).sum())
            acc['mass'] += float(w.sum())
        n0 = self.stats['nodes']
        resid = self._run(T, x, self.delta, cb)
        maxe = float((1 << (2 * n)) - 1)
        return {'fail_lb': acc['fail'], 'fail_ub': acc['fail'] + resid,
                'mse_lb': acc['mse'], 'mse_ub': acc['mse'] + resid * maxe * maxe,
                'silent_lb': acc['silent'], 'silent_ub': acc['silent'] + resid,
                'flag_lb': acc['flag'], 'flag_ub': acc['flag'] + resid,
                'resid': resid, 'leafmass': acc['mass'], 'nodes': self.stats['nodes'] - n0}


# ====================================================================== Monte Carlo (flat)
def mc_run(flat, variant, a, b, T, rng, rare_eta=None, forced=None, with_flag=False):
    """Monte Carlo of T trials at input (a, b).  rare_eta: gates whose p at their fault-free
    margin is < rare_eta never fault (stratum 0).  forced: int array (T,) of gate index forced
    to fault in that trial (-1: none).  Returns per-trial product values (int64)."""
    tabs = {k: variant.table(k) for k in variant.kinds}
    V = np.zeros((flat.n_wires, T), np.int8)
    V[:flat.n_prim] = flat.prim_values(np.array([a]), np.array([b]))
    rare = None
    if rare_eta is not None:
        _, M0, _ = flat.ideal(np.array([a]), np.array([b]))
        rare = np.array([tabs[flat.kinds[g]][M0[g, 0]] < rare_eta for g in range(flat.G)])
    fidx = None
    if forced is not None:
        order = np.argsort(forced, kind='stable')
        fs = forced[order]
        fidx = {}
        u, st = np.unique(fs, return_index=True)
        ends = list(st[1:]) + [len(fs)]
        for g, s0, e0 in zip(u.tolist(), st.tolist(), ends):
            if g >= 0:
                fidx[g] = order[s0:e0]
    for g in range(flat.G):
        idx, cnt, n = flat.idx[g], flat.cnt[g], flat.ns[g]
        if len(idx) == 1:
            ones = cnt[0] * V[idx[0]].astype(np.int16)
        else:
            ones = (cnt[:, None] * V[idx]).sum(0)
        d = 2 * ones - n
        out = (d > 0).astype(np.int8)
        if rare is None or not rare[g]:
            m = np.abs(d)
            hist = np.bincount(m, minlength=n + 1)
            tab = tabs[flat.kinds[g]]
            for mv in np.nonzero(hist)[0].tolist():
                p = tab[mv]
                if p < 1e-300:
                    continue
                k = rng.binomial(hist[mv], p)
                if k:
                    pos = np.flatnonzero(m == mv)
                    sel = rng.choice(pos, size=k, replace=False)
                    out[sel] ^= 1
        if fidx is not None and g in fidx:
            out[fidx[g]] ^= 1
        V[flat.out[g]] = out
    if with_flag:
        return flat.decode(V), flat.raised(V)
    return flat.decode(V)


def wilson(k, n, z=1.96):
    if n == 0:
        return (0.0, 1.0)
    ph = k / n
    den = 1 + z * z / n
    c = (ph + z * z / (2 * n)) / den
    h = z * math.sqrt(ph * (1 - ph) / n + z * z / (4 * n * n)) / den
    return (max(0.0, c - h), min(1.0, c + h))


def mc_eval(flat, variant, a, b, trials, rng, batch=1 << 16):
    nf, se, se2, done = 0, 0.0, 0.0, 0
    ns = nr = 0
    truth = a * b
    while done < trials:
        t = min(batch, trials - done)
        val, rz = mc_run(flat, variant, a, b, t, rng, with_flag=True)
        err = (val - truth).astype(np.float64)
        nf += int((err != 0).sum())
        ns += int(((err != 0) & ~rz).sum())
        nr += int(rz.sum())
        se += float((err * err).sum())
        se2 += float((err ** 4).sum())
        done += t
    mse = se / done
    var = max(se2 / done - mse * mse, 0.0)
    return {'fail': nf / done, 'fail_ci': wilson(nf, done), 'mse': mse,
            'mse_se': math.sqrt(var / done), 'trials': done, 'nfail': nf,
            'silent': ns / done, 'silent_ci': wilson(ns, done), 'nsilent': ns,
            'flag': nr / done, 'flag_ci': wilson(nr, done), 'nflag': nr}


def strat_eval(flat, variant, a, b, trials0, trials1, rng, eta=1e-6):
    """Stratified estimate (see module docstring).  trials1 = trials per rare sensitive gate."""
    tabs = {k: variant.table(k) for k in variant.kinds}
    _, M0, _ = flat.ideal(np.array([a]), np.array([b]))
    p0 = np.array([tabs[flat.kinds[g]][M0[g, 0]] for g in range(flat.G)])
    rare = p0 < eta
    pr = p0[rare]
    w0 = float(np.prod(1 - pr))
    truth = a * b
    val = mc_run(flat, variant, a, b, trials0, rng, rare_eta=eta)
    err = (val - truth).astype(np.float64)
    f0, m0 = float((err != 0).mean()), float((err * err).mean())
    f0_se = math.sqrt(max(f0 * (1 - f0), 1.0 / trials0) / trials0)
    m0_se = float((err * err).std()) / math.sqrt(trials0)
    rg = np.nonzero(rare & (p0 > 1e-30))[0]
    f1 = m1 = 0.0
    f1_var = m1_var = 0.0
    if rg.size:
        forced = np.repeat(rg, trials1)
        for s in range(0, forced.size, 1 << 16):
            fz = forced[s:s + (1 << 16)]
            v = mc_run(flat, variant, a, b, fz.size, rng, rare_eta=eta, forced=fz)
            e = (v - truth).astype(np.float64)
            w = p0[fz] / trials1
            f1 += float((w * (e != 0)).sum())
            m1 += float((w * e * e).sum())
            f1_var += float((w * w * (e != 0)).sum())
            m1_var += float((w * w * (e * e) ** 2).sum())
    tail = 0.5 * float(pr.sum()) ** 2
    maxe = float((1 << (2 * flat.width)) - 1)
    return {'fail': w0 * f0 + f1, 'fail_se': math.sqrt((w0 * f0_se) ** 2 + f1_var),
            'mse': w0 * m0 + m1, 'mse_se': math.sqrt((w0 * m0_se) ** 2 + m1_var),
            'tail_fail': tail, 'tail_mse': tail * maxe * maxe, 'rare_gates': int(rare.sum()),
            'rare_sum': float(pr.sum())}


# ====================================================================== replicated structure
def find_copies(T):
    """Top-level items that are >= 3 sub-blocks of one template whose outputs are read only by
    the output bundles, and come after every other item.  Returns (copies, shared) or None."""
    from collections import Counter
    subs = [j for j, it in enumerate(T.items) if it[0] == 's']
    cnt = Counter(T.items[j][1] for j in subs)
    read = set()
    for ins in T.item_ins:
        read |= set(ins.tolist())
    best = None
    for tid, k in cnt.items():
        if k < 3:
            continue
        copies = [j for j in subs if T.items[j][1] == tid]
        outs = set()
        for j in copies:
            outs |= set(T.items[j][3].tolist())
        if outs & read:
            continue
        shared = [j for j in range(len(T.items)) if j not in copies]
        if any(sj > min(copies) for sj in shared):
            continue
        if best is None or len(copies) > len(best[0]):
            best = (copies, shared)
    return best


def rep_eval(te, flat, a, b):
    """Rigorous bounds for 'shared part + r independent copies + output vote' designs.
      P(fail) <= D + sum_b P(Bin(c_b, q_b^UB) >= h_b),   D = 1 - prod_j (1 - dev_j) over the
      shared items at the fault-free state (= P(some shared item deviates)), q_b = P(copy's
      bundle wire for bit b deviates | shared fault-free) from the copy's exact distribution
      (plus its residual for the upper bound), h_b = votes needed to flip bundle b.
      P(fail) >= (1 - D) * max_b P(Bin(c_b, q_b^LB) >= h_b).
      MSE <= D * maxerr^2 + (sum_b 2^b sqrt(P_b))^2  (Minkowski)."""
    T = te.top
    if flat.flag is not None:              # copies read by a checker: not this structure
        return None
    fc = find_copies(T)
    if fc is None:
        return None
    copies, shared = fc
    x = flat.prim_values(np.array([a]), np.array([b]))[2:, 0].copy()
    V, logpn, pdev, subinfo = te._propagate(T, x, {}, 1)
    D = float(1 - np.exp(logpn[shared, 0].sum())) if shared else 0.0
    sizes = [len(bd) for bd in flat.bundles]
    offs = np.cumsum([0] + sizes)
    outw = T.outputs
    # per bit: copy wires in its bundle, q per copy (LB, UB)
    pos = {}
    for j in copies:
        for k, w in enumerate(T.items[j][3].tolist()):
            pos[w] = (j, k)
    qlb = {}
    qub = {}
    for j in copies:
        inv, dists = subinfo[j]
        d = dists[inv[0]]
        nout = len(T.items[j][3])
        lb = np.zeros(nout)
        for pat, pr in d.devs:
            lb += pr * (pat != d.nominal)
        qlb[j], qub[j] = lb, lb + d.resid
    import math as _m
    Pub, Plb = [], []
    for i in range(len(sizes)):
        ws = outw[offs[i]:offs[i + 1]].tolist()
        h = sizes[i] // 2 + 1
        cw = [pos[w] for w in ws if w in pos]
        nonc = [w for w in ws if w not in pos]
        # shared/primary wires in the bundle are correct when shared is fault-free
        ql = [qlb[j][k] for j, k in cw]
        qu = [qub[j][k] for j, k in cw]

        def tail(qs):
            # P(at least h of the independent copy wires are wrong); correct wires = nonc
            dp = np.zeros(len(qs) + 1)
            dp[0] = 1.0
            for q in qs:
                dp[1:] = dp[1:] * (1 - q) + dp[:-1] * q
                dp[0] *= (1 - q)
            return float(dp[h:].sum()) if h <= len(qs) else 0.0
        Pub.append(min(1.0, tail(qu)))
        Plb.append(tail(ql))
    maxe = float((1 << (2 * flat.width)) - 1)
    ub = min(1.0, D + sum(Pub))
    lb = (1 - D) * max(Plb) if Plb else 0.0
    mse_ub = D * maxe * maxe + sum((2.0 ** i) * _m.sqrt(p) for i, p in enumerate(Pub)) ** 2
    return {'fail_lb': lb, 'fail_ub': ub, 'mse_lb': 0.0, 'mse_ub': mse_ub, 'shared_dev': D,
            'copies': len(copies)}


# ====================================================================== PAIR (flat, depth 2, rigorous)
def pair_eval(flat, variant, a, b, eps1=1e-18, eps2=1e-16, batch=16384, batch1=2048,
              max_pairs=4_000_000):
    """Rigorous bounds for a FLAT netlist by exact enumeration of the fault sets of size <= 2.

    For a set F of faulting gates (topological order) the run with exactly F forced gives every
    gate's margin in that history, so
        W(F) = prod_{g < max F, g not in F} (1 - p_g) * prod_{g in F} p_g     (node weight)
        L(F) = W(F) * prod_{g > max F} (1 - p_g)                               (P(exactly F))
    are exact.  Enumerated: F = {}, {g}, {g, h}; a single (pair) lighter than eps1 (eps2) is not
    simulated and its whole node weight W goes to the residual; every enumerated pair adds
    W - L = P(it happens and some later gate also faults) to the residual.  Hence
        LB = sum of enumerated leaves with the event  <=  P(event)  <=  LB + residual,
    for event = product wrong, silent (wrong and flag not raised), flag raised.
    Returns the same keys as TreeEval.top_eval plus 'pairs', 'singles'.  Cost: one full run per
    single and per pair (the pairs of gates that can both be at margin 1 dominate)."""
    from .netlist import flag_raised
    tabs = {k: variant.table(k) for k in variant.kinds}
    G, NW, NP = flat.G, flat.n_wires, flat.n_prim
    truth = a * b
    maxe = float((1 << (2 * flat.width)) - 1)
    x0 = flat.prim_values(np.array([a]), np.array([b]))[:, 0]
    acc = {'fail': 0.0, 'silent': 0.0, 'flag': 0.0, 'mse': 0.0, 'mass': 0.0}
    resid = 0.0

    def run(fa, fb, start, V0, full=True):
        """Columns with forced flips fa (and fb, -1 = none).  Gates < start are fault-free in
        every column (copied from V0).  full: returns V, LP (G, B) = log1p(-p), P (G, B);
        else V, sl (B,) = sum over gates k > fb of log1p(-p_k)."""
        B = fa.size
        V = np.empty((NW, B), np.int8)
        V[:] = V0[:, None]
        if full:
            LP = np.zeros((G, B))
            P = np.zeros((G, B))
        else:
            sl = np.zeros(B)
        for g in range(start, G):
            idx, cnt, n = flat.idx[g], flat.cnt[g], flat.ns[g]
            if len(idx) == 1:
                ones = cnt[0] * V[idx[0]].astype(np.int16)
            else:
                ones = (cnt[:, None] * V[idx]).sum(0)
            d = 2 * ones - n
            out = (d > 0).astype(np.int8)
            p = tabs[flat.kinds[g]][np.abs(d)]
            if full:
                P[g] = p
                LP[g] = np.log1p(-p)
            else:
                sl += np.where(g > fb, np.log1p(-p), 0.0)
            f = (fa == g) | (fb == g)
            if f.any():
                out[f] ^= 1
            V[flat.out[g]] = out
        return (V, LP, P) if full else (V, sl)

    def outcome(V):
        val = flat.decode(V)
        err = (val - truth).astype(np.float64)
        rz = flat.raised(V)
        return err, rz

    def add_leaves(L, err, rz):
        wr = err != 0
        acc['fail'] += float(L[wr].sum())
        acc['silent'] += float(L[wr & ~rz].sum())
        acc['flag'] += float(L[rz].sum())
        acc['mse'] += float((L * err * err).sum())
        acc['mass'] += float(L.sum())

    # fault-free run (compute V0 by a 1-column run with no flips)
    Vz = np.zeros(NW, np.int8)
    Vz[:NP] = x0
    V, LP0, P0 = run(np.array([-1]), np.array([-1]), 0, Vz)
    V0 = V[:, 0].copy()
    lp0, p0 = LP0[:, 0], P0[:, 0]
    pre0 = np.concatenate([[0.0], np.cumsum(lp0)])           # pre0[g] = sum_{k<g} log1p(-p0_k)
    err, rz = outcome(V)
    add_leaves(np.array([math.exp(pre0[-1])]), err, rz)
    W1 = np.exp(pre0[:-1]) * p0
    sel = np.nonzero(W1 >= eps1)[0]
    resid += float(W1[W1 < eps1].sum())
    npairs = 0
    pairs_g, pairs_h, pairs_w = [], [], []
    for s0 in range(0, sel.size, batch1):
        gs = sel[s0:s0 + batch1]
        V, LP, P = run(gs, np.full(gs.size, -1), int(gs.min()), V0)
        # rows < g of column c are fault-free values: LP rows below start are 0 -> fill from lp0
        st = int(gs.min())
        LP[:st] = lp0[:st, None]
        P[:st] = p0[:st, None]
        after = np.arange(G)[:, None] > gs[None, :]
        lpa = np.where(after, LP, 0.0)
        L = W1[gs] * np.exp(lpa.sum(0))
        err, rz = outcome(V)
        add_leaves(L, err, rz)
        # children: W2[h, c] = W1[g_c] * exp(sum_{g_c < k < h} LP[k, c]) * P[h, c]
        cum = np.cumsum(lpa, axis=0) - lpa
        W2 = np.where(after, W1[gs][None, :] * np.exp(cum) * P, 0.0)
        big = W2 >= eps2
        resid += float(W2[~big].sum())
        hh, cc = np.nonzero(big)
        pairs_g.append(gs[cc])
        pairs_h.append(hh)
        pairs_w.append(W2[hh, cc])
    if pairs_g:
        pg = np.concatenate(pairs_g)
        ph = np.concatenate(pairs_h)
        pw = np.concatenate(pairs_w)
    else:
        pg = ph = np.zeros(0, np.int64)
        pw = np.zeros(0)
    if pg.size > max_pairs:                 # keep the heaviest, rest to the residual
        keep = np.argsort(-pw)[:max_pairs]
        mask = np.ones(pg.size, bool)
        mask[keep] = False
        resid += float(pw[mask].sum())
        pg, ph, pw = pg[keep], ph[keep], pw[keep]
    order = np.argsort(pg, kind='stable')
    pg, ph, pw = pg[order], ph[order], pw[order]
    npairs = int(pg.size)
    for s0 in range(0, pg.size, batch):
        ga, hb, w2 = pg[s0:s0 + batch], ph[s0:s0 + batch], pw[s0:s0 + batch]
        V, sl = run(ga, hb, int(ga.min()), V0, full=False)
        L = w2 * np.exp(sl)
        resid += float((w2 * -np.expm1(sl)).sum())
        err, rz = outcome(V)
        add_leaves(L, err, rz)
    return {'fail_lb': acc['fail'], 'fail_ub': acc['fail'] + resid,
            'silent_lb': acc['silent'], 'silent_ub': acc['silent'] + resid,
            'flag_lb': acc['flag'], 'flag_ub': acc['flag'] + resid,
            'mse_lb': acc['mse'], 'mse_ub': acc['mse'] + resid * maxe * maxe,
            'resid': resid, 'leafmass': acc['mass'], 'singles': int(sel.size), 'pairs': npairs,
            'nodes': 1 + int(sel.size) + npairs}

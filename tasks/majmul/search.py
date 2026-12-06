"""Parameter search on the analytic unit model (fast), for the design families.

UnitData: for a skeleton and a set of inputs, every needed unit's fault-free margin, and the
effect of flipping it alone (fail indicator, signed error), from UnitModel.simulate.
For a style s the unit's first-order contributions at input x are
    F[u,x] = q_s(m0) * fail,  M[u,x] = q_s(m0) * err^2,  Bv[u,x] = q_s(m0) * err
and the model is  P(fail|x) ~ sum_u F,  MSE(x) ~ sum_u M + (sum_u Bv)^2.
(first order in units; the bias square approximates the cross terms of independent faults)
"""
import math
import numpy as np
from .impl import UnitModel, unit_q, unit_cost
from .skel import ideal

MENU_OK5 = ('P', 'B', 'T3', 'T5', 'T7', 'T9', 'T15', 'BT3', 'BTB', 'N1', 'N2', 'N3', 'N4', 'N5', 'NB1')


def valid(style, tot):
    if tot == 5:
        return style in MENU_OK5 or (style.startswith('M') and 'x' in style)
    return True


class UnitData:
    def __init__(self, S, inputs):
        self.S = S
        self.um = UnitModel(S, None)
        self.inputs = list(inputs)
        U = len(self.um.order)
        X = len(self.inputs)
        self.M0 = np.zeros((U, X), np.int16)
        self.FAIL = np.zeros((U, X), bool)
        self.ERR = np.zeros((U, X))          # error of a single flip relative to the fault-free run
        self.E0 = np.zeros(X)                # fault-free error (nonzero only for truncation)
        for k, (a, b) in enumerate(self.inputs):
            V, m0 = self.um.simulate(a, b)
            val = self.um.voted(V)
            self.E0[k] = val[0] - a * b
            self.M0[:, k] = m0
            self.FAIL[:, k] = (val[1:] != a * b)
            self.ERR[:, k] = (val[1:] - val[0]).astype(float)
        self.tot = np.array([S.fns[f].tot() for f, _, _ in self.um.order])
        self.col = np.array([S.fns[f].col for f, _, _ in self.um.order])
        self.role = [S.fns[f].role for f, _, _ in self.um.order]
        self.U, self.X = U, X
        self._qc = {}

    def q(self, style, var):
        key = (style, var.name, id(var))
        if key not in self._qc:
            Q = np.zeros((self.U, self.X))
            for t in np.unique(self.tot):
                rows = self.tot == t
                if not valid(style, int(t)):
                    Q[rows] = np.nan
                    continue
                ms = self.M0[rows]
                lut = {int(m): unit_q(style, int(t), int(m), var) for m in np.unique(ms)}
                Q[rows] = np.vectorize(lambda m: lut[int(m)])(ms)
            self._qc[key] = Q
        return self._qc[key]

    def cost(self, style, var):
        return np.array([unit_cost(style, int(t), var) if valid(style, int(t)) else np.inf
                         for t in self.tot])

    def eval_assign(self, styles, var):
        """styles: list per unit.  Returns (F per x, MSE per x, cost)."""
        F = np.zeros(self.X)
        Mm = np.zeros(self.X)
        Bb = np.zeros(self.X)
        cost = 0.0
        for s in set(styles):
            rows = np.array([st == s for st in styles])
            Q = self.q(s, var)[rows]
            F += (Q * self.FAIL[rows]).sum(0)
            Mm += (Q * self.ERR[rows] ** 2).sum(0)
            Bb += (Q * self.ERR[rows]).sum(0)
            cost += self.cost(s, var)[rows].sum()
        Bb += self.E0
        return F, Mm + Bb ** 2, cost


def objective(F, Mse, req):
    kind, target = req
    if kind == 'E':
        return F.max()
    if kind == 'Eavg':
        return F.mean()
    return Mse.max()


def allocate(ud, var, menu, req, start=None, max_steps=20000):
    """Greedy per-unit upgrade until the requirement holds, then a downgrade pass.
    Returns (styles, cost, value) or (None, inf, value) if the menu cannot meet it."""
    kind, target = req
    menu = [s for s in menu]
    U, X = ud.U, ud.X
    S = len(menu)
    C = np.stack([ud.cost(s, var) for s in menu])                 # (S, U)
    Q = np.stack([ud.q(s, var) for s in menu])                    # (S, U, X)
    Q = np.where(np.isnan(Q), 1.0, Q)
    Fc = Q * ud.FAIL[None]
    Mc = Q * ud.ERR[None] ** 2
    Bc = Q * ud.ERR[None]
    cur = np.array([int(np.argmin(np.where(np.isfinite(C[:, u]), C[:, u], np.inf))) for u in range(U)]) \
        if start is None else np.array([menu.index(s) for s in start])
    ar = np.arange(U)

    def totals(c):
        F = Fc[c, ar].sum(0)
        B = Bc[c, ar].sum(0) + ud.E0
        M = Mc[c, ar].sum(0) + B ** 2
        return F, M, B

    F, M, B = totals(cur)
    Ms = Mc[cur, ar].sum(0)                       # M = Ms + B^2
    val = objective(F, M, req)
    steps = 0

    def apply(u, s):
        nonlocal F, B, Ms
        F = F - Fc[cur[u], u] + Fc[s, u]
        B = B - Bc[cur[u], u] + Bc[s, u]
        Ms = Ms - Mc[cur[u], u] + Mc[s, u]
        cur[u] = s

    while val > target and steps < max_steps:
        steps += 1
        if kind == 'E':
            x = int(np.argmax(F))
            gain = Fc[cur, ar, x][None, :] - Fc[:, :, x]                       # (S, U)
        elif kind == 'Eavg':
            gain = Fc[cur, ar].mean(1)[None, :] - Fc.mean(2)
        else:
            M = Ms + B ** 2
            x = int(np.argmax(M))
            dB = Bc[:, :, x] - Bc[cur, ar, x][None, :]
            gain = (Mc[cur, ar, x][None, :] - Mc[:, :, x]) + (B[x] ** 2 - (B[x] + dB) ** 2)
        dc = C - C[cur, ar][None, :]
        ok = (dc > 0) & (gain > 0) & np.isfinite(dc)
        if not ok.any():
            return None, math.inf, val
        ratio = np.where(ok, gain / np.where(ok, dc, 1), -1)
        s, u = np.unravel_index(int(np.argmax(ratio)), ratio.shape)
        apply(u, s)
        val = objective(F, Ms + B ** 2, req)
    if val > target:
        return None, math.inf, val
    # downgrade pass: most expensive units first, try cheaper styles that keep the requirement
    order = np.argsort(-C[cur, ar])
    for u in order:
        cands = sorted(range(S), key=lambda s: C[s, u])
        for s in cands:
            if C[s, u] >= C[cur[u], u] or not np.isfinite(C[s, u]):
                continue
            F2 = F - Fc[cur[u], u] + Fc[s, u]
            B2 = B - Bc[cur[u], u] + Bc[s, u]
            M2 = Ms - Mc[cur[u], u] + Mc[s, u] + B2 ** 2
            if objective(F2, M2, req) <= target:
                apply(u, s)
                break
    styles = [menu[i] for i in cur]
    return styles, float(C[cur, ar].sum()), float(objective(F, Ms + B ** 2, req))


def uniform(ud, var, style, req):
    F, M, cost = ud.eval_assign([style] * ud.U, var)
    return cost, objective(F, M, req)


def by_column(ud, var, chain, req):
    """Column-granular allocation (family d): every unit of significance column c gets the same
    style; greedy upgrades of whole columns along `chain` (ordered cheap -> reliable)."""
    kind, target = req
    cols = sorted(set(ud.col.tolist()))
    agg = {}
    for s in chain:
        Q = np.nan_to_num(ud.q(s, var), nan=1.0)
        cs = ud.cost(s, var)
        for c in cols:
            rows = ud.col == c
            agg[(s, c)] = ((Q[rows] * ud.FAIL[rows]).sum(0), (Q[rows] * ud.ERR[rows] ** 2).sum(0),
                           (Q[rows] * ud.ERR[rows]).sum(0), float(cs[rows].sum()))
    lvl = {c: 0 for c in cols}

    def tot():
        F = sum(agg[(chain[lvl[c]], c)][0] for c in cols)
        Ms = sum(agg[(chain[lvl[c]], c)][1] for c in cols)
        B = sum(agg[(chain[lvl[c]], c)][2] for c in cols) + ud.E0
        cost = sum(agg[(chain[lvl[c]], c)][3] for c in cols)
        return F, Ms + B ** 2, cost
    F, M, cost = tot()
    val = objective(F, M, req)
    steps = 0
    while val > target and steps < 400:
        steps += 1
        best = None
        for c in cols:
            if lvl[c] + 1 >= len(chain):
                continue
            lvl[c] += 1
            F2, M2, c2 = tot()
            lvl[c] -= 1
            v2 = objective(F2, M2, req)
            if not np.isfinite(c2):
                continue
            r = (val - v2) / max(c2 - cost, 1e-9)
            if best is None or r > best[0]:
                best = (r, c)
        if best is None or best[0] <= 0:
            return None, math.inf, val
        lvl[best[1]] += 1
        F, M, cost = tot()
        val = objective(F, M, req)
    if val > target:
        return None, math.inf, val
    return {c: chain[lvl[c]] for c in cols}, cost, val


# ---------------------------------------------------------------------- input sets
def near_pow2(n, per=4, slack=3):
    """Input pairs whose product is within `slack` of 2^k, k = n .. 2n-1 (long carry chains: the
    worst inputs for rail-inconsistency errors), `per` pairs per k with balanced operands."""
    m = (1 << n) - 1
    out = []
    for k in range(n, 2 * n):
        t = 1 << k
        c = []
        for a in range(1, m + 1):
            for b in (t // a - 1, t // a, t // a + 1):
                if 1 <= b <= m and abs(a * b - t) <= slack:
                    c.append((abs(a - b), a, b))
        for _, a, b in sorted(set(c))[:per]:
            out.append((a, b))
            out.append((b, a))
    return out


def candidate_inputs(S, k=24, seed=0, n_random=16):
    """Worst-case candidates: structured patterns + top-k by split-unit count and by
    significance-weighted split count (vectorized fault-free run of the plain netlist)."""
    from .impl import build_netlist
    n = S.n
    m = (1 << n) - 1
    rng = np.random.default_rng(seed)
    alt1 = int('01' * n, 2) & m
    alt2 = int('10' * n, 2) & m
    base = {(0, 0), (1, 1), (m, m), (m, 1), (1, m), (alt1, alt2), (alt2, alt1), (alt1, alt1),
            (alt2, alt2), (m, alt1), (alt1, m), (1 << (n - 1), 1 << (n - 1)), (m >> 1, m),
            (m, m >> 1), (m - 1, m)}
    for _ in range(n_random):
        base.add((int(rng.integers(0, m + 1)), int(rng.integers(0, m + 1))))
    base |= set(near_pow2(n))
    if n <= 4:
        return [(a, b) for a in range(m + 1) for b in range(m + 1)]
    nl = build_netlist(S, lambda f, r, c: 'P')
    fl = nl.flat()
    um = UnitModel(S, None)
    cols = np.array([S.fns[f].col for f, _, _ in um.order], dtype=float)
    if n <= 8:
        x = np.arange(1 << (2 * n))
        A, Bv = x & m, x >> n
    else:
        A, Bv = rng.integers(0, m + 1, 1 << 15), rng.integers(0, m + 1, 1 << 15)
    pf = np.zeros(A.size)
    pm = np.zeros(A.size)
    w = 4.0 ** cols
    for s in range(0, A.size, 4096):
        _, Mg, _ = fl.ideal(A[s:s + 4096], Bv[s:s + 4096])
        split = (Mg == 1)
        pf[s:s + 4096] = split.sum(0)
        pm[s:s + 4096] = (split * w[:, None]).sum(0)
    for arr in (pf, pm):
        for i in np.argsort(-arr, kind='stable')[:k]:
            base.add((int(A[i]), int(Bv[i])))
    return sorted(base)


def random_inputs(n, k=256, seed=5):
    if n <= 4:
        m = (1 << n) - 1
        return [(a, b) for a in range(m + 1) for b in range(m + 1)]
    rng = np.random.default_rng(seed)
    m = (1 << n) - 1
    return [(int(rng.integers(0, m + 1)), int(rng.integers(0, m + 1))) for _ in range(k)]


class RepData:
    """Replication family: r copies of the cells of column >= c0, shared cells below, output
    bundles of r.  Per input: shared units' single-flip effect after the vote, copy-0 units'
    output-bit masks (the copies are identical, so copy 0 stands for each).
      P(fail) ~ sum_shared q*fail + P_rep,  P_rep = 3 sum_{u,v} q_u q_v [mask_u & mask_v != 0]
      (r = 3, exact second order) or sum_b P(Bin(r, q_b) >= (r+1)/2) (r >= 5, union over bits).
      MSE ~ sum_shared q*err^2 + (sum q*err)^2 + sum over the same pairs / bits of err^2."""

    def __init__(self, S, inputs, r, c0):
        self.S, self.r, self.c0 = S, r, c0
        um = UnitModel(S, (r, c0))
        self.um = um
        self.inputs = list(inputs)
        cps = np.array([c for (_, _, c) in um.order])
        self.sh = np.nonzero(cps < 0)[0]
        self.c0u = np.nonzero(cps == 0)[0]
        self.tot = np.array([S.fns[f].tot() for f, _, _ in um.order])
        n2 = 2 * S.n
        self.n2 = n2
        X = len(self.inputs)
        U = len(um.order)
        self.M0 = np.zeros((U, X), np.int16)
        self.FAILs = np.zeros((self.sh.size, X), bool)
        self.ERRs = np.zeros((self.sh.size, X))
        self.MASK = np.zeros((self.c0u.size, X), np.int64)
        self.SW = np.zeros((n2, X))                       # signed weight of each output bit
        flips = np.concatenate([self.sh, self.c0u])
        for k, (a, b) in enumerate(self.inputs):
            V, m0 = um.simulate(a, b, flips)
            self.M0[:, k] = m0
            val = um.voted(V)
            assert val[0] == a * b, 'replication of a truncated design is not supported'
            e = (val[1:1 + self.sh.size] - a * b).astype(float)
            self.FAILs[:, k] = e != 0
            self.ERRs[:, k] = e
            bits0 = um.copy_bits(V, 0)
            ok0 = bits0[:, 0]
            wts = (1 << np.arange(n2)).astype(np.int64)
            cols = 1 + self.sh.size + np.arange(self.c0u.size)
            self.MASK[:, k] = ((bits0[:, cols] != ok0[:, None]).astype(np.int64) * wts[:, None]).sum(0)
            truth = a * b
            self.SW[:, k] = [(1 - 2 * ((truth >> w) & 1)) * float(1 << w) for w in range(n2)]
        self.cnt = {}

    def q(self, rows, style, var):
        key = (id(rows), style, var.name, id(var))
        if key in self.cnt:
            return self.cnt[key]
        tots = self.tot[rows]
        if not all(valid(style, int(t)) for t in np.unique(tots)):
            self.cnt[key] = None
            return None
        M = self.M0[rows]
        Q = np.zeros(M.shape)
        for t in np.unique(tots):
            rr = tots == t
            ms = M[rr]
            u, inv = np.unique(ms, return_inverse=True)
            lut = np.array([unit_q(style, int(t), int(m), var) for m in u])
            Q[rr] = lut[inv.reshape(ms.shape)]
        self.cnt[key] = Q
        return Q

    def evaluate(self, s_copy, s_shared, var, req):
        Qs = self.q(self.sh, s_shared, var) if self.sh.size else np.zeros((0, len(self.inputs)))
        Qc = self.q(self.c0u, s_copy, var)
        if Qs is None or Qc is None:
            return math.inf, math.inf
        F = (Qs * self.FAILs).sum(0)
        Bv = (Qs * self.ERRs).sum(0)
        M = (Qs * self.ERRs ** 2).sum(0) + Bv ** 2
        r = self.r
        if not hasattr(self, 'pc'):
            self.pc = {}
        for k in range(len(self.inputs)):
            if k not in self.pc:
                m = self.MASK[:, k]
                nz = m != 0
                if not nz.any():
                    self.pc[k] = None
                else:
                    u, inv = np.unique(m[nz], return_inverse=True)
                    NZ = E2 = None
                    if r == 3 and u.size <= 600:
                        Xo = u[:, None] & u[None, :]
                        e = np.zeros(Xo.shape)
                        for w in range(self.n2):
                            e += ((Xo >> w) & 1) * self.SW[w, k]
                        NZ, E2 = (Xo != 0), (e * e).astype(np.float32)
                    self.pc[k] = (nz, u, inv.reshape(-1), NZ, E2)
            if self.pc[k] is None:
                continue
            nz, u, inv, NZ, E2 = self.pc[k]
            Qm = np.bincount(inv, weights=Qc[nz, k], minlength=u.size)
            if r == 3 and NZ is not None:
                F[k] += 3 * float(Qm @ (NZ @ Qm))
                M[k] += 3 * float(Qm @ (E2 @ Qm))
            else:                          # r >= 5, or r = 3 with too many masks: union over bits
                h = (r + 1) // 2
                for w in range(self.n2):
                    qb = float(Qm[((u >> w) & 1) == 1].sum())
                    if qb == 0:
                        continue
                    pb = sum(math.comb(r, j) * qb ** j * (1 - qb) ** (r - j) for j in range(h, r + 1))
                    F[k] += pb
                    M[k] += pb * self.SW[w, k] ** 2
        cost = sum(unit_cost(s_shared, int(self.tot[u]), var) for u in self.sh) + \
            r * sum(unit_cost(s_copy, int(self.tot[u]), var) for u in self.c0u)
        return cost, objective(F, M, req)


def frontier(menu, var, tot=3):
    """Styles on the (cost, q at margin 1) Pareto frontier, cheapest first."""
    pts = []
    for s in menu:
        if not valid(s, tot):
            continue
        pts.append((unit_cost(s, tot, var), unit_q(s, tot, 1, var), s))
    pts.sort()
    out, best = [], 2.0
    for c, q, s in pts:
        if q < best * 0.999:
            out.append(s)
            best = q
    return out

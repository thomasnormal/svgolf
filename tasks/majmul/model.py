"""Technology model: gate menus, failure probability p(kind, margin), costs, per rule variant.

A gate of kind K with n inputs reads its inputs (repeats and constants count as votes),
margin m = |#ones - #zeros| (odd, 1..n), outputs the majority, and independently outputs the
wrong bit with probability p(K, m).

First-study variants (majrules1 REPORT.txt section A), unchanged:
  primary  MAJ3/5/7/15, p = Phi(-25 m/(n+8)), cost n
  v1       MAJ3 only, p(m) = Phi(-25 m/11) (1.15e-2 at m=1), cost 1 per gate (gate count)
  v1e3     MAJ3 only, p(1) = 1e-3, p(3) = Phi(-3 z), Phi(-z) = 1e-3, cost 1
  v1e5     MAJ3 only, p(1) = 1e-5, likewise, cost 1
  v2       primary + RMAJ3 ("rested" MAJ3): cost 9, p(1) = 3e-6, p(3) = Phi(-3 z)
  v3       primary gates, costs 3 : 5.2 : 5.2 : 9.5
  p37      primary without MAJ15 (MAJ3/5/7, formula, cost n)
Second-study variants (majrules2), cost n, p = Phi(-K m/(n+8)):
  R0       K = 45 (hardware calibration H1), gates MAJ3/5/7/9/15
  R1       R0 without MAJ9          R2  R0 without MAJ15          R3  MAJ3/5/7 only
  R0k25 .. R3k25                    the same gate sets under the uncalibrated K = 25
  hK:n1,n2,...                      any K and gate set, e.g. h45:3,5,7,9,15 (= R0)
`scale` (K in Phi(-K m/(n+8))) inflates every probability for Monte Carlo validation; for the
eps-specified kinds the z of the margin-1 point is scaled by K/25 likewise.  For the h/R
variants an explicit scale != 25 replaces their own K.
scipy is optional: without it Phi is computed with math.erfc and its inverse by bisection.
"""
import math

def _Phi_erfc(x):
    """Phi via math.erfc (the fallback; exact to double precision deep in the tail)."""
    return 0.5 * math.erfc(-x / math.sqrt(2.0))


def _Phi_inv_bisect(q):
    lo, hi = -40.0, 40.0
    for _ in range(200):
        mid = 0.5 * (lo + hi)
        if _Phi_erfc(mid) < q:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


# The task deliberately has no optional numerical dependency.  ``erfc`` is the
# correctly rounded libm implementation available in Python's standard library.
Phi, Phi_inv = _Phi_erfc, _Phi_inv_bisect
HAVE_SCIPY = False

KINDS = {'MAJ3': 3, 'MAJ5': 5, 'MAJ7': 7, 'MAJ9': 9, 'MAJ15': 15, 'RMAJ3': 3}


def _formula(n, K):
    return {m: Phi(-K * m / (n + 8)) for m in range(1, n + 1, 2)}


def _eps_kind(n, eps, K):
    z = -Phi_inv(eps) * K / 25.0
    return {m: Phi(-z * m) for m in range(1, n + 1, 2)}


class Variant:
    def __init__(self, name, kinds, costs, ptab, K=None):
        self.name = name
        self.kinds = kinds          # allowed gate kinds
        self.costs = costs          # kind -> cost
        self.ptab = ptab            # kind -> {margin: p}
        self.K = K

    def p(self, kind, m):
        return self.ptab[kind].get(m, 0.0) if m > 0 else 0.5

    def table(self, kind):
        """numpy lookup array indexed by margin 0..n (index 0 unused: margins are odd)."""
        import numpy as np
        n = KINDS[kind]
        t = np.zeros(n + 1)
        for m, v in self.ptab[kind].items():
            t[m] = v
        return t

    def table_all(self):
        """kind -> table, for every kind the netlist format knows (0 for kinds not allowed)."""
        return {k: (self.table(k) if k in self.ptab else None) for k in KINDS}


RSETS = {'R0': (3, 5, 7, 9, 15), 'R1': (3, 5, 7, 15), 'R2': (3, 5, 7, 9), 'R3': (3, 5, 7)}


def _hvariant(name, K, sizes):
    kinds = [f'MAJ{n}' for n in sizes]
    return Variant(name, kinds, {k: KINDS[k] for k in kinds},
                   {k: _formula(KINDS[k], K) for k in kinds}, K)


def make_variant(name, scale=25.0):
    K = float(scale)
    if name.startswith('h') and ':' in name:
        kk, sz = name[1:].split(':')
        return _hvariant(name, K if scale != 25.0 else float(kk), tuple(int(s) for s in sz.split(',')))
    if name[:2] in RSETS and (len(name) == 2 or name[2:] == 'k25'):
        own = 25.0 if name.endswith('k25') else 45.0
        return _hvariant(name, K if scale != 25.0 else own, RSETS[name[:2]])
    if name == 'p37':                 # the primary table without MAJ15
        kinds = ['MAJ3', 'MAJ5', 'MAJ7']
        return Variant(name, kinds, {'MAJ3': 3, 'MAJ5': 5, 'MAJ7': 7},
                       {k: _formula(KINDS[k], K) for k in kinds}, K)
    if name in ('primary', 'v3', 'v2'):
        kinds = ['MAJ3', 'MAJ5', 'MAJ7', 'MAJ15']
        ptab = {k: _formula(KINDS[k], K) for k in kinds}
        costs = {'MAJ3': 3, 'MAJ5': 5, 'MAJ7': 7, 'MAJ15': 15}
        if name == 'v3':
            costs = {'MAJ3': 3, 'MAJ5': 5.2, 'MAJ7': 5.2, 'MAJ15': 9.5}
        if name == 'v2':
            kinds = kinds + ['RMAJ3']
            costs['RMAJ3'] = 9
            ptab['RMAJ3'] = _eps_kind(3, 3e-6, K)
        return Variant(name, kinds, costs, ptab, K)
    if name == 'v1':
        return Variant(name, ['MAJ3'], {'MAJ3': 1}, {'MAJ3': _formula(3, K)}, K)
    if name in ('v1e3', 'v1e5'):
        eps = {'v1e3': 1e-3, 'v1e5': 1e-5}[name]
        return Variant(name, ['MAJ3'], {'MAJ3': 1}, {'MAJ3': _eps_kind(3, eps, K)}, K)
    raise ValueError(name)


VARIANTS = ['primary', 'v1', 'v1e3', 'v1e5', 'v2', 'v3', 'p37']
VARIANTS2 = ['R0', 'R1', 'R2', 'R3', 'R0k25', 'R1k25', 'R2k25', 'R3k25']

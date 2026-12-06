"""Plain-text majority netlist: format, parser, writer, flat compilation, evaluation templates.

FORMAT (one statement per line, '#' starts a comment):
    width N                     operand width (a, b are N-bit unsigned); product has 2N bits
    variant NAME                optional: R0 | R1 | R2 | R3 | R0k25 .. | primary | v1 | ... (see
                                mr/model.py; score.py --variant overrides)
    W = KIND in1 in2 ...        a gate, in topological order.  KIND in MAJ3 MAJ5 MAJ7 MAJ9 MAJ15
                                RMAJ3 (the variant decides which are allowed).
                                Exactly n inputs for MAJn (x*k counts as k inputs).  An input is
                                  a0..a{N-1}, b0..b{N-1}     primary input bits
                                  ~a0.., ~b0..               their complements (free, dual rail)
                                  0, 1                       constants (they count as votes)
                                  an earlier gate's output name
                                and may carry a repeat count, x*k (k copies = k votes).
                                There is no NOT: '~' is allowed on primary inputs only.
    group NAME ... end          optional, nestable evaluation hint around a contiguous run of
                                gates.  No semantic effect: it only lets the scorer evaluate the
                                run as one block (cached by structure).
    out I = w1 w2 ...           product bit I (0 = LSB) is the PERFECT majority of an odd bundle of
                                wires (gate outputs, primary inputs or constants).  All 2N bits
                                must be given.
    flag = F                    optional FLAG output, single wire: raised iff F = 1.
    flag = F G                  optional FLAG output, dual rail: all clear iff (F, G) = (0, 1);
                                (1, 0) and the non-codewords (0, 0), (1, 1) all count as RAISED.
                                (A two-rail code checker built from MAJ gates is monotone, so with
                                no NOT a single wire cannot detect both kinds of rail inconsistency;
                                the dual-rail flag can, and a checker fault that produces a
                                non-codeword raises the flag rather than hiding.)  Flag wires are
                                read noiselessly, like the product bundles (no vote).
                                Without a flag line the flag is never raised.
Gate output names: any token of [A-Za-z0-9_.:] not starting with '~' and not 0, 1, a<i>, b<i>.
Cost: sum over gates of the variant's kind cost.  Depth: longest gate path.
"""
import re
import numpy as np
from .model import KINDS

TOKEN = re.compile(r'^[A-Za-z0-9_.:\[\]]+$')


class Gate:
    __slots__ = ('out', 'kind', 'ins')

    def __init__(self, out, kind, ins):
        self.out, self.kind, self.ins = out, kind, ins     # ins: list of (name, count)


class Group:
    __slots__ = ('name', 'items')

    def __init__(self, name, items=None):
        self.name, self.items = name, items if items is not None else []


class Netlist:
    def __init__(self, width, items=None, outputs=None, variant=None, flag=None):
        self.width = width
        self.items = items if items is not None else []
        self.outputs = outputs if outputs is not None else [None] * (2 * width)
        self.variant = variant
        self.flag = flag            # None, [F] or [F, G]

    # ---------------------------------------------------------------- primary wires
    def primary_names(self):
        n = self.width
        return (['0', '1'] + [f'a{i}' for i in range(n)] + [f'b{i}' for i in range(n)]
                + [f'~a{i}' for i in range(n)] + [f'~b{i}' for i in range(n)])

    def gates(self):
        out = []

        def walk(items):
            for it in items:
                if isinstance(it, Gate):
                    out.append(it)
                else:
                    walk(it.items)
        walk(self.items)
        return out

    # ---------------------------------------------------------------- text I/O
    def to_text(self, header=''):
        L = []
        for h in header.splitlines():
            L.append('# ' + h if h else '#')
        L.append(f'width {self.width}')
        if self.variant:
            L.append(f'variant {self.variant}')

        def fmt_in(nm, c):
            return nm if c == 1 else f'{nm}*{c}'

        def walk(items, ind):
            for it in items:
                if isinstance(it, Gate):
                    L.append(ind + f'{it.out} = {it.kind} ' + ' '.join(fmt_in(a, c) for a, c in it.ins))
                else:
                    L.append(ind + f'group {it.name}')
                    walk(it.items, ind + '  ')
                    L.append(ind + 'end')
        walk(self.items, '')
        for i, b in enumerate(self.outputs):
            L.append(f'out {i} = ' + ' '.join(b))
        if self.flag:
            L.append('flag = ' + ' '.join(self.flag))
        return '\n'.join(L) + '\n'

    @staticmethod
    def parse(text):
        width, variant, flag = None, None, None
        stack = [Group('<top>')]
        outputs = {}
        for ln, raw in enumerate(text.splitlines(), 1):
            line = raw.split('#', 1)[0].strip()
            if not line:
                continue
            tok = line.split()
            try:
                if tok[0] == 'width':
                    width = int(tok[1])
                elif tok[0] == 'variant':
                    variant = tok[1]
                elif tok[0] == 'group':
                    g = Group(tok[1] if len(tok) > 1 else f'g{ln}')
                    stack[-1].items.append(g)
                    stack.append(g)
                elif tok[0] == 'end':
                    if len(stack) == 1:
                        raise ValueError('end without group')
                    stack.pop()
                elif tok[0] == 'flag':
                    assert tok[1] == '=' and len(tok) in (3, 4), 'flag = F  or  flag = F G'
                    flag = tok[2:]
                elif tok[0] == 'out':
                    assert tok[2] == '='
                    outputs[int(tok[1])] = tok[3:]
                else:
                    assert tok[1] == '=', 'expected "W = KIND ..."'
                    ins = []
                    for t in tok[3:]:
                        if '*' in t:
                            nm, c = t.rsplit('*', 1)
                            ins.append((nm, int(c)))
                        else:
                            ins.append((t, 1))
                    stack[-1].items.append(Gate(tok[0], tok[2], ins))
            except Exception as e:
                raise ValueError(f'line {ln}: {raw!r}: {e}')
        if len(stack) != 1:
            raise ValueError('unterminated group')
        if width is None:
            raise ValueError('missing width')
        nl = Netlist(width, stack[0].items, [outputs.get(i) for i in range(2 * width)], variant, flag)
        return nl

    # ---------------------------------------------------------------- checks, cost, depth
    def validate(self, variant=None):
        prim = set(self.primary_names())
        defined = set(prim)
        for g in self.gates():
            if g.kind not in KINDS:
                raise ValueError(f'{g.out}: unknown kind {g.kind}')
            if variant is not None and g.kind not in variant.kinds:
                raise ValueError(f'{g.out}: kind {g.kind} not allowed in variant {variant.name}')
            if g.out in defined or g.out.startswith('~') or not TOKEN.match(g.out):
                raise ValueError(f'bad or duplicate gate name {g.out}')
            tot = 0
            for a, c in g.ins:
                if a not in defined:
                    raise ValueError(f'{g.out}: input {a} undefined (topological order; no ~ on gates)')
                if c < 1:
                    raise ValueError(f'{g.out}: repeat count {c}')
                tot += c
            if tot != KINDS[g.kind]:
                raise ValueError(f'{g.out}: {g.kind} needs {KINDS[g.kind]} inputs, got {tot}')
            defined.add(g.out)
        for i, b in enumerate(self.outputs):
            if not b:
                raise ValueError(f'output bit {i} missing')
            if len(b) % 2 == 0:
                raise ValueError(f'output bit {i}: bundle size {len(b)} is even')
            for w in b:
                if w not in defined:
                    raise ValueError(f'output bit {i}: wire {w} undefined')
        if self.flag is not None:
            if len(self.flag) not in (1, 2):
                raise ValueError('flag needs 1 or 2 wires')
            for w in self.flag:
                if w not in defined:
                    raise ValueError(f'flag wire {w} undefined')
        return True

    def cost(self, variant):
        return sum(variant.costs[g.kind] for g in self.gates())

    def census(self):
        c = {}
        for g in self.gates():
            c[g.kind] = c.get(g.kind, 0) + 1
        return c

    def depth(self):
        d = {nm: 0 for nm in self.primary_names()}
        for g in self.gates():
            d[g.out] = 1 + max(d[a] for a, _ in g.ins)
        return max(max(d[w] for w in b) for b in self.outputs + ([self.flag] if self.flag else []))

    # ---------------------------------------------------------------- flat compilation
    def flat(self):
        return FlatNet(self)

    def templates(self):
        return build_templates(self)


class FlatNet:
    """All gates in global order with integer wire ids.  Wire 0 = const 0, 1 = const 1, then the
    4N primary literals in primary_names() order, then gate outputs."""

    def __init__(self, nl):
        self.width = nl.width
        names = nl.primary_names()
        self.index = {nm: i for i, nm in enumerate(names)}
        self.n_prim = len(names)
        gl = nl.gates()
        self.kinds, self.ns, self.idx, self.cnt, self.out = [], [], [], [], []
        for g in gl:
            o = len(self.index)
            self.index[g.out] = o
            agg = {}
            for a, c in g.ins:
                agg[self.index[a]] = agg.get(self.index[a], 0) + c
            self.kinds.append(g.kind)
            self.ns.append(KINDS[g.kind])
            self.idx.append(np.array(list(agg.keys()), dtype=np.int64))
            self.cnt.append(np.array(list(agg.values()), dtype=np.int16))
            self.out.append(o)
        self.n_wires = len(self.index)
        self.G = len(gl)
        self.bundles = [np.array([self.index[w] for w in b], dtype=np.int64) for b in nl.outputs]
        self.flag = None if not nl.flag else np.array([self.index[w] for w in nl.flag], dtype=np.int64)

    def prim_values(self, a, b):
        """a, b: int arrays (B,) -> (n_prim, B) int8 literal values."""
        n = self.width
        a = np.asarray(a, dtype=np.int64)
        b = np.asarray(b, dtype=np.int64)
        sh = np.arange(n)
        A = ((a[None, :] >> sh[:, None]) & 1).astype(np.int8)
        Bv = ((b[None, :] >> sh[:, None]) & 1).astype(np.int8)
        z = np.zeros((1, a.size), np.int8)
        return np.concatenate([z, 1 - z, A, Bv, 1 - A, 1 - Bv], axis=0)

    def ideal(self, a, b, keep=False):
        """Fault-free run.  Returns (values (n_wires,B) if keep else None, margins (G,B), outputs value)."""
        Bn = np.asarray(a).size
        V = np.zeros((self.n_wires, Bn), np.int8)
        V[:self.n_prim] = self.prim_values(a, b)
        M = np.zeros((self.G, Bn), np.int16)
        for g in range(self.G):
            ones = (self.cnt[g][:, None] * V[self.idx[g]]).sum(0)
            d = 2 * ones - self.ns[g]
            V[self.out[g]] = d > 0
            M[g] = np.abs(d)
        val = self.decode(V)
        return (V if keep else None), M, val

    def raised(self, V):
        """Flag raised per column (bool array); all False without a flag."""
        return flag_raised(V[self.flag] if self.flag is not None else None, V.shape[1])

    def decode(self, V):
        val = np.zeros(V.shape[1], np.int64)
        for i, bi in enumerate(self.bundles):
            s = V[bi].sum(0, dtype=np.int32)
            val |= (2 * s > len(bi)).astype(np.int64) << i
        return val


def flag_raised(Fv, B):
    """Fv: (k, B) values of the k = 1 or 2 flag wires (or None).  Single wire: raised iff 1.
    Dual rail: all clear iff (0, 1)."""
    if Fv is None:
        return np.zeros(B, bool)
    if Fv.shape[0] == 1:
        return Fv[0] != 0
    return ~((Fv[0] == 0) & (Fv[1] == 1))


# ====================================================================== evaluation templates
class Template:
    """A block for the hierarchical evaluator.  Local wire ids: 0,1 constants, 2..2+n_in-1 inputs,
    then item outputs.  items: ('g', kind, n, idx, cnt, out) or ('s', tid, in_ids, out_ids)."""
    __slots__ = ('tid', 'n_in', 'items', 'outputs', 'n_wires', 'sig', 'name', 'flat_only',
                 'item_ins')

    def __init__(self):
        self.tid = None


def build_templates(nl):
    """Returns (top Template, list of all Templates).  The top template's inputs are the 4N
    primary literals; its outputs are the bundle wires (in bundle order, repeats allowed),
    followed by the flag wires, if any."""
    prim = nl.primary_names()
    gates_all = nl.gates()
    reads_global = {}
    for g in gates_all:
        for a, _ in g.ins:
            reads_global[a] = reads_global.get(a, 0) + 1
    bundle_wires = set(w for b in nl.outputs for w in b) | set(nl.flag or [])
    registry = {}
    tlist = []

    def reads_in(items):
        r = {}

        def walk(its):
            for it in its:
                if isinstance(it, Gate):
                    for a, _ in it.ins:
                        r[a] = r.get(a, 0) + 1
                else:
                    walk(it.items)
        walk(items)
        return r

    def defined_in(items):
        d = []

        def walk(its):
            for it in its:
                if isinstance(it, Gate):
                    d.append(it.out)
                else:
                    walk(it.items)
        walk(items)
        return d

    def make(items, in_names, out_names, name):
        T = Template()
        T.name = name
        loc = {'0': 0, '1': 1}
        for i, nm in enumerate(in_names):
            loc[nm] = 2 + i
        T.n_in = len(in_names)
        sig = [len(in_names)]
        T.items = []
        T.item_ins = []
        flat_only = True
        nxt = 2 + len(in_names)
        for it in items:
            if isinstance(it, Gate):
                agg = {}
                for a, c in it.ins:
                    agg[loc[a]] = agg.get(loc[a], 0) + c
                idx = np.array(list(agg.keys()), dtype=np.int64)
                cnt = np.array(list(agg.values()), dtype=np.int16)
                loc[it.out] = nxt
                T.items.append(('g', it.kind, KINDS[it.kind], idx, cnt, nxt))
                T.item_ins.append(idx)
                sig.append(('g', it.kind, tuple(agg.items())))
                nxt += 1
            else:
                flat_only = False
                sub_reads = reads_in(it.items)
                sub_def = defined_in(it.items)
                sub_def_set = set(sub_def)
                sub_in = []
                seen = set()

                def walk_in(its):
                    for x in its:
                        if isinstance(x, Gate):
                            for a, _ in x.ins:
                                if a not in sub_def_set and a not in ('0', '1') and a not in seen:
                                    seen.add(a)
                                    sub_in.append(a)
                        else:
                            walk_in(x.items)
                walk_in(it.items)
                sub_out = [w for w in sub_def
                           if reads_global.get(w, 0) > sub_reads.get(w, 0) or w in bundle_wires]
                S = make(it.items, sub_in, sub_out, it.name)
                in_ids = np.array([loc[a] for a in sub_in], dtype=np.int64)
                out_ids = np.arange(nxt, nxt + len(sub_out), dtype=np.int64)
                for k, w in enumerate(sub_out):
                    loc[w] = nxt + k
                nxt += len(sub_out)
                T.items.append(('s', S.tid, in_ids, out_ids))
                T.item_ins.append(in_ids)
                sig.append(('s', S.tid, tuple(in_ids.tolist())))
        T.outputs = np.array([loc[w] for w in out_names], dtype=np.int64)
        sig.append(('o', tuple(T.outputs.tolist())))
        T.n_wires = nxt
        T.flat_only = flat_only
        key = repr(sig)
        if key in registry:
            return registry[key]
        T.sig = key
        T.tid = len(tlist)
        registry[key] = T
        tlist.append(T)
        return T

    top_outs = [w for b in nl.outputs for w in b] + list(nl.flag or [])
    top = make(nl.items, [p for p in prim if p not in ('0', '1')], top_outs, '<top>')
    return top, tlist

"""The add task's figures: the carry network of each adder on the board, drawn in one language (a prefix graph:
bit positions across, levels down, a dot per combining node), the carry-select adder's blocks, the three-part adders'
carry chain cut into parts, and, for the task page, par's ripple-carry adder as full-adder cells with its ports.

Every model below restates its design's generate conditions and index formulas (quoted beside it); the drawing is
made from the model only, and tests/site/test_figures.py compares the model with the netlist Yosys elaborates
from the design itself (which signal bit each node's gates read).
"""

from . import register
from .svg import Drawing

SCORED = "N = 16"                 # task add's scoring point (tasks/add/task.json; a test checks every record's)


def clog2(x):
    """SystemVerilog's $clog2 for x >= 1."""
    return (x - 1).bit_length()


# ---- the models: [(level, position, partner)] of the combining nodes over positions 0..N (0: the carry in,
# k + 1: bit k), and the number of levels

def kogge_stone(n):
    """add_n_kogge_stone.sv: L = $clog2(N + 1) levels; `if (i >= (1 << l))` position i combines with
    i - (1 << l), every other position passes."""
    levels = clog2(n + 1)
    return levels, [(l, i, i - (1 << l)) for l in range(levels) for i in range(n + 1) if i >= (1 << l)]


def sklansky(n):
    """add_n_sklansky.sv: L = $clog2(N + 1) levels; `if (((i >> l) & 1) == 1)` position i combines with
    ((i >> l) << l) - 1, every other position passes."""
    levels = clog2(n + 1)
    return levels, [(l, i, ((i >> l) << l) - 1) for l in range(levels) for i in range(n + 1) if (i >> l) & 1]


def ripple(n):
    """The ripple-carry adders (add_n, add_n_byhand.sv, add_proc.sv, add_proc_m.sv, add_mux.sv): `c[i+1]` is
    computed from `c[i]` and bit i's operands, one cell per bit; as a prefix graph, level l combines position l + 1
    with position l."""
    return n, [(l, l + 1, l) for l in range(n)]


def carries(n, levels, nodes, a, b, cin):
    """The value at each position after the last level, evaluating the model on operands a, b and the carry in:
    (g, p) pairs combined as g | (p & g_low), p & p_low (the tests check that position k ends as the carry into bit
    k for every input at the drawn size)."""
    g = [cin] + [(a >> k) & (b >> k) & 1 for k in range(n)]
    p = [0] + [((a ^ b) >> k) & 1 for k in range(n)]
    by_level = {}
    for l, i, j in nodes:
        by_level.setdefault(l, []).append((i, j))
    for l in range(levels):
        g2, p2 = g[:], p[:]
        for i, j in by_level.get(l, []):
            g2[i] = g[i] | (p[i] & g[j])
            p2[i] = p[i] & p[j]
        g, p = g2, p2
    return g


# ---- the drawing

DX, DY, LEFT, TOP = 36, 30, 46, 40


def prefix_graph(n, levels, nodes, *, name, cell, fan_out=None):
    """The prefix graph: positions 0..n across (the carry in on the right, as an adder is drawn, its top bit on the
    left), a row per level; a dot is a combining node, its diagonal edge comes from its partner one level up; a
    column with no dot on a row passes its value down. `fan_out`: (level, source position) whose edges are drawn in
    the accent (the fan-out the writeup names)."""
    w = LEFT + n * DX + 30
    rows = levels
    h = TOP + (rows + 1) * DY + 44
    d = Drawing(w, h)
    x = lambda i: LEFT + (n - i) * DX + 12         # noqa: E731
    y_in = TOP
    y = lambda l: TOP + (l + 1) * DY               # noqa: E731
    y_out = TOP + (rows + 1) * DY
    for i in range(n + 1):
        d.line(x(i), y_in + 6, x(i), y_out - 4, "w")
        d.text(x(i), y_in - 6, "cin" if i == 0 else str(i - 1), "t-mono", "middle")
        d.text(x(i), y_out + 12, "cout" if i == n else f"c{i}", "t-mono", "middle")
    d.text(4, y_in - 6, "bit", "t-note")
    d.text(4, y_out + 12, "carry", "t-note")
    for l in range(rows):
        d.text(4, y(l) + 4, f"L{l}", "t-note")
    for l, i, j in nodes:
        hot = fan_out is not None and (l, j) == fan_out
        y0 = y_in + 6 if l == 0 else y(l - 1)
        d.line(x(j), y0, x(i), y(l), "e-hot" if hot else "e")
    for l, i, j in nodes:
        d.circle(x(i), y(l), 5.5, "n-hot" if fan_out is not None and (l, j) == fan_out else "n")
    per = [sum(1 for l2, _, _ in nodes if l2 == l) for l in range(levels)]
    d.text(4, h - 8, f"{len(nodes)} combining nodes in {levels} levels ({', '.join(map(str, per))})", "t-note")
    desc = (f"The {name} prefix graph of the {n}-bit adder: positions 0 (the carry in) to {n} (bit {n - 1}) across, "
            f"the top bit on the left, {levels} levels down. A dot at level l and position i combines position i "
            f"with the position its edge comes from, one level up: {cell}. "
            f"There are {len(nodes)} dots ({', '.join(map(str, per))} per level). After the last level position k "
            f"holds the carry into bit k (c0 to c{n - 1}) and position {n} the carry out.")
    return d, desc


def _prefix(model, n, name, **kw):
    def make():
        levels, nodes = model(n)
        d, desc = prefix_graph(n, levels, nodes, name=name, **kw)
        return d, desc, 300
    return make




# ---- the carry-select adder (solution.sv of record 9e0b4286): Q = N / 6 blocks of six bits and an R = N % 6 bit tail

def carry_select(n):
    """solution.sv: `localparam integer Q = N / 6; R = N % 6`; block j (j < Q) covers bits 6j .. 6j+5 with the two
    ripple chains c0[j] (carry in 0) and c1[j] (carry in 1), the row cs[j] of multiplexers picking the carry into
    each bit by the block carry cb[j], and `cb[j+1] = cb[j] ? c1[j][6] : c0[j][6]`; the tail ripples bits
    6Q .. 6Q+R-1 from `c[6*Q] = cb[Q]`. Returns ([(j, first bit, last bit)], (first, last) of the tail or None)."""
    q, r = n // 6, n % 6
    return [(j, 6 * j, 6 * j + 5) for j in range(q)], ((6 * q, 6 * q + r - 1) if r else None)


def carry_select_figure(n):
    """The blocks low bits on the right (as an adder is drawn): in each block the two chains of six cells, the row
    of multiplexers that picks each bit's carry, and the block's multiplexer on the block-carry line, which runs
    from the carry in through one multiplexer per block to the tail's ripple cells (the accent)."""
    blocks, tail = carry_select(n)
    cw, pad, gap = 22, 8, 46
    bw = 6 * cw + pad + 18                         # a block: six cells, the constants' room on its right
    tw = (tail[1] - tail[0] + 1) * cw + 2 * pad if tail else 0
    left = 40
    w = left + tw + 30 + len(blocks) * (gap + bw) + 34
    y_t, y1, y0, yb0, yb1, y_s, y_r = 18, 50, 78, 98, 120, 138, 166
    h = y_r + 40
    d = Drawing(w, h)

    def cells(x_right, y, k, cls, arrow_cls):
        """k cells right to left from x_right; returns the x of the chain's left end and each cell's centre."""
        xs = []
        x = x_right
        for _ in range(k):
            d.arrow(x, y, x - 6, y, arrow_cls, head=4)
            d.rect(x - 6 - 14, y - 7, 14, 14, cls)
            xs.append(x - 13)
            x -= cw
        return x + 2, xs

    xr = w - 34                                    # the carry in enters here
    d.text(xr + 4, y_r + 4, "cin", "t-mono")
    for j, lo, hi in blocks:
        bx1 = xr - 10 if j == 0 else xr - gap / 2 - 4
        bx0 = bx1 - bw
        d.rect(bx0, y_t + 12, bw, y_s - y_t - 2, "b-soft")
        d.text((bx0 + bx1) / 2, y_t, f"block {j}: bits {lo}–{hi}", "t-head", "middle")
        x_in = bx1 - 18
        d.text(x_in + 4, y1 + 4, "1", "t-mono")
        d.text(x_in + 4, y0 + 4, "0", "t-mono")
        e1, xs1 = cells(x_in, y1, 6, "b", "e")
        e0, xs0 = cells(x_in, y0, 6, "b", "e")
        # every bit's carry into it, from both chains, into the row of multiplexers
        for xa in xs1:
            d.line(xa + 9, y1 + 2, xa + 9, yb0, "w-faint")
        for xa in xs0:
            d.line(xa + 9, y0 + 7, xa + 9, yb0, "w-faint")
        d.rect(bx0 + pad, yb0, bw - 2 * pad, yb1 - yb0, "b")
        d.text((bx0 + bx1) / 2, yb1 - 6, "6 carry muxes", "t-note", "middle")
        d.text((bx0 + bx1) / 2, y_s - 2, f"s{lo}–s{hi}", "t-note", "middle")
        # the block carry: the select of the six multiplexers, and of the block's own multiplexer on its left
        mx = bx0 - gap / 2
        d.line(e1, y1, mx - 6, y1, "w")
        d.line(mx - 6, y1, mx - 6, y_r - 11, "w")
        d.line(e0, y0, mx + 6, y0, "w")
        d.line(mx + 6, y0, mx + 6, y_r - 11, "w")
        d.line(bx1 - 12, y_r, bx1 - 12, yb1, "w")
        d.circle(bx1 - 12, y_r, 3, "n-hot")
        d.line(xr, y_r, mx + 13, y_r, "e-hot")
        d.text(bx1 - 16, y_r + 18, f"cb[{j}]", "t-mono", "end")
        d.rect(mx - 13, y_r - 11, 26, 22, "b-hot")
        d.text(mx, y_r + 4, "mux", "t-note", "middle")
        xr = mx - 13
    if tail:
        lo, hi = tail
        tx1 = xr - 30
        d.line(xr, y_r, tx1, y_r, "e-hot")
        d.text(xr - 2, y_r + 18, f"cb[{len(blocks)}]", "t-mono", "end")
        d.text(tx1 - tw / 2, y_t, f"tail: bits {lo}–{hi}", "t-head", "middle")
        e, xs = cells(tx1, y_r, hi - lo + 1, "b-hot", "e-hot")
        for xa in xs:
            d.line(xa + 7, y_r - 7, xa + 7, y_s + 4, "w-faint")
        d.text(tx1 - tw / 2, y_s - 2, f"s{lo}–s{hi}", "t-note", "middle")
        d.arrow(e, y_r, left - 4, y_r, "e-hot", head=5)
        d.text(left - 6, y_r - 10, "cout", "t-mono", "middle")
    d.text(6, h - 6, "Accent: the block carry, one mux per block, then the tail's cells.", "t-note")
    nt = tail[1] - tail[0] + 1 if tail else 0
    desc = (f"The carry-select adder at N = {n}: {len(blocks)} blocks of six bits and a {nt}-bit tail, the low bits "
            "on the right. Each block holds two chains of six ripple cells, one started from carry 1 and one from "
            "carry 0, and a row of six multiplexers that picks each bit's carry by the block carry. The block carry "
            "runs from the carry in through one multiplexer per block, which picks the block's carry out from the "
            "two chains, and then through the tail's ripple cells to the carry out.")
    return d, desc


def _cs(n):
    def make():
        d, desc = carry_select_figure(n)
        return d, desc, 420
    return make


# ---- the three-part adders (solution.sv of records eb29d6416518 and eb45cd8183a4): a carry-select head, carry-
# lookahead blocks, a ripple tail; and the drawing of a carry chain cut into such parts (also the mul record
# 9dbe4c4918e1's final adder, figs/multipliers.py)

def hybrid(n, head_div, k, tap=None):
    """solution.sv of both records: `H = N / head_div` (5 in eb29d6416518, 4 in eb45cd8183a4), `Q = (N - H) / K`
    and `R = (N - H) % K`, the block size K (8, then 9). The head, bits 0 .. H-1: the chains `c0[t+1] = g[t] | (p[t]
    & c0[t])` from `c0[0] = 0` and `c1` the same from 1, `ch[t] = cin ? c1[t] : c0[t]`, `s[t] = p[t] ^ ch[t]`, and
    `cb[0] = cin ? c1[H] : c0[H]`. Block j < Q, its bits from `b = H + K*j`: the generate chain `bg[j][t+1]` from
    `g[b+t]`, `p[b+t]` and `bg[j][t]` (eb29d6416518 `g | (p & bg)`, eb45cd8183a4 `p ? bg : g`), the propagate chain
    `bp[j][t+1] = bp[j][t] & p[b+t]`, the block carry `cb[j+1] = bg[j][K] | (bp[j][K] & cb[j])`, `cm[j][0] = cb[j]`
    and `cm[j][t+1] = g[b+t] | (p[b+t] & cm[j][t])` for t < K-1, but for the tap (eb45cd8183a4: 5) `cm[j][tap] =
    bp[j][tap] ? cb[j] : bg[j][tap]`; `s[b+t] = p[b+t] ^ cm[j][t]`. The tail, from `b = H + K*Q`: `ct[0] = cb[Q]`,
    `ct[t+1] = g[b+t] | (p[b+t] & ct[t])`, `s[b+t] = p[b+t] ^ ct[t]`, `cout = ct[R]`.
    Returns (H, Q, R, reads): reads[(signal, index)] the (signal, index) its assign reads, a 2-D index as (j, t);
    a pass-through assign reads one ("=", (signal, index)); a constant is never named."""
    h = n // head_div
    q, r = (n - h) // k, (n - h) % k
    rd = {}
    for t in range(h):
        for c in ("c0", "c1"):
            rd[(c, t + 1)] = [("g", t), ("p", t)] + ([(c, t)] if t else [])
        rd[("ch", t)] = [("cin", 0), ("c1", t), ("c0", t)] if t else [("cin", 0)]
        rd[("s", t)] = [("p", t), ("ch", t)]
    rd[("cb", 0)] = [("cin", 0), ("c1", h), ("c0", h)] if h else [("cin", 0)]
    for j in range(q):
        b = h + k * j
        for t in range(k):
            rd[("bg", (j, t + 1))] = [("g", b + t), ("p", b + t)] + ([("bg", (j, t))] if t else [])
            rd[("bp", (j, t + 1))] = [("p", b + t)] + ([("bp", (j, t))] if t else [])
            rd[("s", b + t)] = [("p", b + t), ("cm", (j, t))]
        rd[("cb", j + 1)] = [("bg", (j, k)), ("bp", (j, k)), ("cb", j)]
        rd[("cm", (j, 0))] = [("=", ("cb", j))]
        for t in range(k - 1):
            rd[("cm", (j, t + 1))] = ([("bp", (j, tap)), ("cb", j), ("bg", (j, tap))] if t + 1 == tap else
                                      [("g", b + t), ("p", b + t), ("cm", (j, t))])
    b = h + k * q
    rd[("ct", 0)] = [("=", ("cb", q))]
    for t in range(r):
        rd[("ct", t + 1)] = [("g", b + t), ("p", b + t), ("ct", t)]
        rd[("s", b + t)] = [("p", b + t), ("ct", t)]
    rd[("cout", 0)] = [("=", ("ct", r))]
    return h, q, r, rd


def hybrid_parts(n, head_div, k, tap=None):
    """The drawing's parts of `hybrid`: the head (carry select), the Q blocks (lookahead), the tail (ripple)."""
    h, q, r, _ = hybrid(n, head_div, k, tap)
    parts = [{"kind": "select", "lo": 0, "hi": h - 1}] if h else []
    parts += [{"kind": "block", "lo": h + k * j, "hi": h + k * j + k - 1, "j": j, "tap": tap, "prop": "chain",
               "skip": "and-or"} for j in range(q)]
    if r:
        parts.append({"kind": "ripple", "lo": h + k * q, "hi": n - 1, "late": True})
    return parts


def segments_figure(n, parts, *, cin, cout, out, notes):
    """A carry chain cut into parts, the low bits on the right (as an adder is drawn), one column per bit. In each
    part's box: row A, the carry chain from 1 of a carry-select part, a lookahead block's generate chain; row B, the
    chain from 0, the block's propagate chain (or the AND of its bits, one gate); row C, the carry into each bit: the
    select part's multiplexers, picked by the carry in, a block's inner ripple from its block carry (a tap
    multiplexer where it has one: it reads both chains after `tap` bits), a ripple part's cells. Under the boxes the
    line of the block carries (the accent), through one multiplexer or skip cell a part, to the tail. `cin`: the
    carry into bit 0, a port name or "0"; `cout`: the carry out's name, or None (dropped); `out`: the sum's name."""
    cw, cs = (30, 13) if n <= 16 else (17, 11)
    gap, pad, left, right = 30, 12, 44, 34         # pad: room inside a part's box on the right, for what enters it
    w = left + n * cw + (gap + pad) * len(parts) - gap + right
    y_a, y_b, y_c, y_d = 60, 84, 110, 140
    top, bot = 38, 124
    h_px = y_d + 58 + 16 * len(notes)
    d = Drawing(w, h_px)
    x, xr = {}, w - right
    for k, part in enumerate(parts):
        if k:
            xr -= gap
        part["x1"] = xr
        xr -= pad
        for i in range(part["lo"], part["hi"] + 1):
            x[i] = xr - cw / 2
            xr -= cw
        part["x0"] = xr
    gx = lambda part: part["x0"] - gap / 2                     # noqa: E731  (the gap left of a part: its carry out)

    def chain(lo, hi, y, cls="b", acls="e", start=None, xe=None):
        """Cells of bits lo..hi on row y, the carry entering from the right (at xe, else its part's right edge, a
        constant `start` written there); returns the x of its left end."""
        if xe is None:
            xe = x[lo] + cw / 2 + pad - 2
            if start is not None:
                d.text(xe, y + 4, start, "t-mono", "end")
                xe -= 9
        for i in range(lo, hi + 1):
            d.arrow(xe, y, x[i] + cs / 2, y, acls, head=4)
            d.rect(x[i] - cs / 2, y - cs / 2, cs, cs, cls)
            xe = x[i] - cs / 2
        return xe

    def down(xa, xb, sx):
        """Row A's and row B's left ends (xa, xb) down to the cell on the carry line at sx."""
        d.path([("M", xa, y_a), ("H", sx - 4), ("V", y_d - 9)], "w")
        d.path([("M", xb, y_b), ("H", sx + 4), ("V", y_d - 9)], "w")

    d.text(4, y_d + 4, "carry", "t-note")
    line = []                                             # the block-carry line's stops, right to left
    src = None
    if cin != "0":
        d.text(w - right + 4, y_d + 4, cin, "t-mono")
        src = w - right
    for part in parts:
        lo, hi, kind = part["lo"], part["hi"], part["kind"]
        x0, x1 = part["x0"], part["x1"]
        d.rect(x0 + 2, top, x1 - x0 - 4, bot - top, "b-soft")
        cx = (x0 + x1) / 2
        d.text(cx, 14, {"select": "select", "block": "lookahead", "ripple": "ripple"}[kind], "t-head", "middle")
        d.text(cx, 30, f"bits {lo}–{hi}" if hi > lo else f"bit {lo}", "t-note", "middle")
        d.text(cx, y_d + 40, f"{out}{lo}–{out}{hi}" if hi > lo else f"{out}{lo}", "t-note", "middle")
        if kind == "select":
            ea = chain(lo, hi, y_a, start="1")
            eb = chain(lo, hi, y_b, start="0")
            for i in range(lo, hi + 1):                   # the carry into bit i from both chains, to its mux
                xt = x[i] + cs / 2 + 3
                d.line(xt, y_a, xt, y_c - cs / 2, "w-faint")
                d.circle(xt, y_a, 1.8, "n")
                d.circle(xt, y_b, 1.8, "n")
                d.rect(x[i] - cs / 2, y_c - cs / 2, cs, cs, "b-blue")
            xs = x1 - 5                                       # the selects: the carry in, under the muxes
            d.path([("M", xs, y_d), ("V", y_c + cs / 2 + 4), ("H", x[hi] - cs / 2)], "e")
            down(ea, eb, gx(part))
            line.append(("mux", gx(part)))
        elif kind == "block":
            ea = chain(lo, hi, y_a, start="0")
            if part["prop"] == "chain":
                eb = chain(lo, hi, y_b, start="1")
            else:                                          # the AND of the block's propagates, one gate
                d.rect(x[hi] - cs / 2, y_b - cs / 2, x[lo] - x[hi] + cs, cs, "b")
                d.text(cx, y_b + 4, f"AND of {hi - lo + 1}", "t-note", "middle")
                eb = x[hi] - cs / 2
            tap = part.get("tap")
            xe = x1 - 5
            d.line(xe, y_d, xe, y_c, "e-hot")                 # the block carry in, up to the inner ripple
            for t in range(hi - lo):                           # the cell of column lo+t makes the carry into lo+t+1
                i = lo + t
                if tap is not None and t + 1 == tap:           # the tap: the chains after `tap` bits, and the block
                    d.line(xe, y_c, x[i] + cs / 2 + 2, y_c, "e")   # carry; the ripple's carry into bit i ends here
                    d.circle(x[i] + cs / 2 + 2, y_c, 2.2, "n")
                    xt = x[i] - cs / 2 - 3
                    d.circle(xt, y_a, 1.8, "n")
                    d.circle(xt, y_b, 1.8, "n")
                    d.path([("M", xt, y_a), ("V", y_c - cs / 2 - 5), ("H", x[i]), ("V", y_c - cs / 2)], "w")
                    d.line(x[i], y_c + cs / 2, x[i], y_d, "e")
                    d.rect(x[i] - cs / 2, y_c - cs / 2, cs, cs, "b-blue")
                else:
                    d.arrow(xe, y_c, x[i] + cs / 2, y_c, "e", head=4)
                    d.rect(x[i] - cs / 2, y_c - cs / 2, cs, cs, "b")
                xe = x[i] - cs / 2
            d.line(xe, y_c, x[hi] + cs / 2 + 2, y_c, "e")
            d.circle(x[hi] + cs / 2 + 2, y_c, 2.2, "n")        # the carry into the block's top bit
            down(ea, eb, gx(part))
            line.append(("skip", gx(part)))
        elif part.get("late"):                             # the tail: from the block-carry line
            xe = x1 - 5
            d.line(xe, y_d, xe, y_c, "e-hot")
            ce = chain(lo, hi, y_c, "b-hot", "e-hot", xe=xe)
            if cout:
                d.arrow(ce, y_c, ce - 12, y_c, "e-hot", head=5)
                d.text(ce - 14, y_c + 4, cout, "t-mono", "end")
            line.append(("end", xe))
        else:                                              # a low ripple part: its carry out starts the line
            ce = chain(lo, hi, y_c, start=cin)
            d.path([("M", ce, y_c), ("H", gx(part)), ("V", y_d)], "e-hot")
            line.append(("start", gx(part)))
    # the block-carry line: from its source through each part's multiplexer or skip cell; each names the carry it
    # makes, cb[j]
    k = 0
    for what, px in line:
        if what == "start":
            d.text(px, y_d + 22, "cb[0]", "t-mono", "middle")
            src, k = px, 1
            continue
        stop = px + 10 if what in ("mux", "skip") else px
        if src is not None:
            d.line(src, y_d, stop, y_d, "e-hot")
        if what in ("mux", "skip"):
            d.rect(px - 10, y_d - 9, 20, 18, "b-hot")
            name = 0 if what == "mux" else k
            d.text(px, y_d + 22, f"cb[{name}]", "t-mono", "middle")
            k = name + 1
            src = px - 10
    for i, s in enumerate(notes):
        d.text(4, h_px - 8 - 16 * (len(notes) - 1 - i), s, "t-note")
    return d


def hybrid_figure(n, head_div, k, tap=None):
    h, q, r, _ = hybrid(n, head_div, k, tap)
    parts = hybrid_parts(n, head_div, k, tap)
    tap_note = ("; the tap multiplexer (blue) restarts the block's inner ripple at its bit "
                f"{tap} from the two chains" if tap else "")
    d = segments_figure(n, parts, cin="cin", cout="cout", out="s", notes=[
        "Rows: the head's chains from carry 1 and from 0, a block's generate and propagate chains; the carry into",
        "each bit. Box: a gate cell; blue: a multiplexer. Accent: the block carries cb[j], then the tail."])
    desc = (f"The adder at N = {n}, the low bits on the right: a carry-select head of H = {h} bits, {q} carry-lookahead "
            f"block{'s' if q != 1 else ''} of {k} bits and a ripple tail of R = {r} bits. In the head two chains of "
            "carry cells start from carry 0 and carry 1, and a multiplexer per bit picks the carry into it by the "
            "carry in; a multiplexer on the block-carry line picks the head's carry out the same way. Each block "
            f"computes its generate and propagate chains over its {k} bits without waiting for a carry; one skip "
            "cell, generate OR (propagate AND block carry), passes the carry over the whole block, while the "
            f"block's inner ripple makes the carry into each of its bits from the block carry{tap_note}. The tail "
            "ripples from the last block carry to the carry out.")
    return d, desc


def _hybrid(n, head_div, k, tap=None):
    def make():
        d, desc = hybrid_figure(n, head_div, k, tap)
        return d, desc, 440
    return make


# ---- par's ripple-carry adder as full-adder cells, with its ports (the task page's figure)

def ripple_cells(n):
    """add_n.sv (par; add_n_byhand.sv is the same file): `c[0] = cin`; for i < N, `s[i] = a[i] ^ b[i] ^ c[i]` and
    `c[i+1] = (a[i] & b[i]) | (c[i] & (a[i] ^ b[i]))`; `cout = c[N]`. Returns reads[(signal, index)] as `hybrid`."""
    rd = {("c", 0): [("=", ("cin", 0))], ("cout", 0): [("=", ("c", n))]}
    for i in range(n):
        rd[("s", i)] = [("a", i), ("b", i), ("c", i)]
        rd[("c", i + 1)] = [("a", i), ("b", i), ("c", i)]
    return rd


def ripple_cells_figure(n):
    """One full-adder cell per bit, the top bit on the left: a[i] and b[i] in from above, s[i] out below, the carry
    from cin (right) through every cell to cout (left); the accent is the longest path, from bit 0's operands
    through the carry chain to the top bit's sum and the carry out."""
    rd = ripple_cells(n)
    cw, bw, bh = 66, 40, 34
    left, right = 44, 40
    w = left + n * cw + right
    y_in, y_c, y_out = 24, 74, 126
    h = y_out + 66
    d = Drawing(w, h)
    x = lambda i: left + (n - 1 - i) * cw + cw / 2       # noqa: E731
    for i in range(n):
        assert {sig for sig, _ in rd[("s", i)]} == {sig for sig, _ in rd[("c", i + 1)]} == {"a", "b", "c"}
        for k, port in enumerate(("a", "b")):
            xp = x(i) - 9 + 18 * k
            d.text(xp, y_in - 6, f"{port}{i}", "t-mono", "middle")
            d.arrow(xp, y_in, xp, y_c - bh / 2, "e-hot" if i == 0 else "e", head=4)
        d.rect(x(i) - bw / 2, y_c - bh / 2, bw, bh, "b-hot")
        d.text(x(i), y_c + 4, "FA", "t-head", "middle")
        top = i == n - 1
        d.arrow(x(i), y_c + bh / 2, x(i), y_out - 6, "e-hot" if top else "e", head=4)
        d.text(x(i), y_out + 8, f"s{i}", "t-mono", "middle")
    # the carries, right to left: cin into bit 0, c[i] between the cells, cout out of the top
    xr = w - right
    d.text(xr + 4, y_c + 4, "cin", "t-mono")
    d.arrow(xr, y_c, x(0) + bw / 2, y_c, "e-hot", head=5)
    for i in range(1, n):
        d.arrow(x(i - 1) - bw / 2, y_c, x(i) + bw / 2, y_c, "e-hot", head=5)
        d.text((x(i - 1) + x(i)) / 2, y_c - 8, f"c{i}", "t-mono", "middle")
    d.arrow(x(n - 1) - bw / 2, y_c, left - 6, y_c, "e-hot", head=5)
    d.text(left - 8, y_c - 8, "cout", "t-mono", "middle")
    d.text(4, h - 24, "FA: a full adder, sum a ^ b ^ c, carry the majority.", "t-note")
    d.text(4, h - 8, f"Accent: the longest path, bit 0's inputs to s{n - 1} and cout.", "t-note")
    desc = (f"Par's ripple-carry adder at N = {n}: one full-adder cell per bit, the top bit on the left. Cell i reads "
            "a[i], b[i] and the carry c[i] into it and makes the sum bit s[i] and the carry c[i+1] into the next "
            f"cell; c[0] is the carry in cin and the last carry, c[{n}], is the carry out cout. The accent marks the "
            f"longest path through the cells: from bit 0's inputs a[0], b[0] and cin through every carry to "
            f"s[{n - 1}] and cout.")
    return d, desc


def _cells(n):
    def make():
        d, desc = ripple_cells_figure(n)
        return d, desc, 300
    return make


# ---- the registrations: each names the design file it is drawn from (files.sv.sha256 of the record)

DRAWN = 8
KOGGE_STONE = "c69f27263a9122680a53e711956c20d415259ce22d0699e2d2257f0e946ed062"     # add_n_kogge_stone.sv, 2140324c
SKLANSKY = "f274cc954edcb1179025cfac2df267c4458a4c24e60757d4cdfbff057aee96c9"        # add_n_sklansky.sv, 2387ec60
RIPPLE_BYHAND = "6579283e86a83926c68dbaa616514d26e83f7ede393aad333cafb7af3cc47ec5"   # add_n_byhand.sv (par), 710c4589
RIPPLE_PROC = "e7a066631b417e4a58179a26e8c1596b823a9e3ab7ffb1f416307b7a1789346e"     # add_proc.sv, b1a6c9b7
RIPPLE_PROC_M = "dfd98e1517ef5a0dd364dfcf108bf474615061c851ecca801ffc5f753a098ddb"   # add_proc_m.sv, 19562fe5
RIPPLE_MUX = "824073f06b1ce4600e10ec7cbe8606ad3defda46d2d59a56ea153b37643f9d54"      # add_mux.sv, e30d319a
CARRY_SELECT = "52e1d40feb1823cf5a143674deb33d6d77ea611f898ee83b81fa3725abbebee9"    # solution.sv, 9e0b4286
HYBRID_8 = "1a5ca6ffc05a5ea633be4c0ed77694502107f349bb9ad78a8010fc4d44a3ffd8"        # solution.sv, eb29d641
HYBRID_9_TAP = "6db2f9f1f23fc8af0a41d1823986bce9e78548a3b4605dbaf293a29064940a7f"    # solution.sv, eb45cd81

PG = "generate g | (p & g_low) and propagate p & p_low"
CARRY_CELL = "the carry cell of bit l, which makes the carry out of bit l from the carry into it and the bit's two operands"
register("add-kogge-stone", task="add", designs=[KOGGE_STONE], drawn_at=f"N = {DRAWN}", scored_at=SCORED,
         make=_prefix(kogge_stone, DRAWN, "Kogge-Stone", cell=PG))
register("add-sklansky", task="add", designs=[SKLANSKY], drawn_at=f"N = {DRAWN}", scored_at=SCORED,
         make=_prefix(sklansky, DRAWN, "Sklansky", cell=PG, fan_out=(2, 3)))
register("add-ripple", task="add", designs=[RIPPLE_BYHAND, RIPPLE_PROC, RIPPLE_PROC_M, RIPPLE_MUX],
         drawn_at=f"N = {DRAWN}", scored_at=SCORED, make=_prefix(ripple, DRAWN, "ripple-carry", cell=CARRY_CELL))
register("add-carry-select", task="add", designs=[CARRY_SELECT], drawn_at=SCORED, scored_at=SCORED,
         make=_cs(16))
register("add-hybrid", task="add", designs=[HYBRID_8], drawn_at=SCORED, scored_at=SCORED, make=_hybrid(16, 5, 8))
register("add-hybrid-tap", task="add", designs=[HYBRID_9_TAP], drawn_at=SCORED, scored_at=SCORED,
         make=_hybrid(16, 4, 9, 5))
# the task page's figure (content/tasks/add.json `figure`): par's design
register("add-ripple-cells", task="add", designs=[RIPPLE_BYHAND], drawn_at="N = 4", scored_at=SCORED, make=_cells(4))

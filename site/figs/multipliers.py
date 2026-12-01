"""The mul task's figures: the heap of 4:2 compressors with two rows per leaf (two records), the one-row-leaf heap
with its pairing nodes, par's array of ripple-carry rows, the Dadda tree's reduction stage by stage, the Wallace tree
as a tape of rows, a record's final adder cut into a ripple, lookahead blocks and a tail, and the Wallace tree of row
adders Yosys's maccmap builds for the baseline `assign p = a * b;`.

Each model restates its design's index formulas (quoted beside it); tests/site/test_figures.py compares it with the
netlist Yosys elaborates from the design (which signal bits each cell reads).
"""

from . import register
from .adders import segments_figure
from .svg import Drawing

SCORED = "N = 16"


# ---- the two-row-leaf 4:2 heap (solution.sv of record 7d6d9bd9; the layout of mul_tree_h.sv)

def heap(n):
    """solution.sv: `H = (N + 1) / 2` leaves in binary-heap numbering: leaf j is node H-1+j and holds the
    partial-product rows 2j and 2j+1 (`S[H-1+j][c] = bb[2*j] & ...`, `C[H-1+j][c] = ... & bb[2*j+1]`); internal
    node k < H-1 is a 4:2 compressor on its children 2k+1 and 2k+2; node 0's two rows go to the ripple final adder.
    Returns (H, {leaf node: (row, row)}, {internal node: (child, child)})."""
    h = (n + 1) // 2
    leaves = {h - 1 + j: (2 * j, 2 * j + 1) for j in range(h)}
    inner = {k: (2 * k + 1, 2 * k + 2) for k in range(h - 1)}
    return h, leaves, inner


def depth_of(k):
    """A heap node's depth (the root's is 0)."""
    return (k + 1).bit_length() - 1


def heap_figure(n):
    h, leaves, inner = heap(n)
    depth = max(depth_of(k) for k in leaves)
    bw, bh, sx, sy = 54, 26, 64, 62
    left, top = 16, 22
    w = left + h * sx + 128
    h_px = top + (depth + 1) * sy + 74
    d = Drawing(w, h_px)
    pos = {}
    for idx, k in enumerate(sorted(leaves)):
        pos[k] = (left + idx * sx + bw / 2, top + 14)
    for k in sorted(inner, reverse=True):
        a, b = inner[k]
        pos[k] = ((pos[a][0] + pos[b][0]) / 2, top + 14 + (depth - depth_of(k)) * sy)
    for k, (a, b) in inner.items():
        for c in (a, b):
            d.line(pos[c][0], pos[c][1] + bh / 2, pos[k][0], pos[k][1] - bh / 2, "e")
    for k, rows in leaves.items():
        x, y = pos[k]
        d.rect(x - bw / 2, y - bh / 2, bw, bh, "b")
        d.text(x, y + 4, f"pp {rows[0]},{rows[1]}", "t-mono", "middle")
    for k in inner:
        x, y = pos[k]
        d.rect(x - bw / 2, y - bh / 2, bw, bh, "b-hot")
        d.text(x, y + 4, "4:2", "t-head", "middle")
    rx, ry = pos[0]
    fy = ry + sy - 6
    d.line(rx, ry + bh / 2, rx, fy - bh / 2, "e")
    d.rect(rx - 70, fy - bh / 2, 140, bh, "b-blue")
    d.text(rx, fy + 4, "ripple adder", "t-head", "middle")
    d.arrow(rx, fy + bh / 2, rx, fy + bh / 2 + 18, "e", head=5)
    d.text(rx + 8, fy + bh / 2 + 16, f"p (2N = {2 * n} bits)", "t-mono")
    # the rows per level, on the right
    xr = left + h * sx + 8
    count = 2 * h
    for lev in range(depth, -1, -1):
        y = top + 14 + (depth - lev) * sy + 4
        nodes = sum(1 for k in list(leaves) + list(inner) if depth_of(k) == lev)
        what = "leaves" if lev == depth else ("root" if lev == 0 else "nodes")
        d.text(xr, y, f"{nodes} {what}: {count} rows" if lev else f"root: {count} rows", "t-note")
        count //= 2
    d.text(xr, fy + 4, "1 row", "t-note")
    desc = (f"The heap of 4:2 compressors at N = {n}: the {n} partial-product rows enter in pairs at {h} leaves "
            f"(rows 0 and 1, rows 2 and 3, and so on); each 4:2 node, two stacked rows of full adders, turns its two "
            f"children's pairs of rows into one pair, so {depth} levels of nodes ({h - 1} nodes) bring the {2 * h} "
            "rows down to two, which a ripple-carry adder adds into the product.")
    return d, desc


# ---- par's array multiplier (mul_n_byhand.sv of record cc95273d: par's design, byte for byte)

def array(n):
    """mul_n_byhand.sv: row 0 is pp[0]; row i = 1..N-1 is N full adders, cell (i, j) adding `s[i-1][j+1]` (the
    previous row's sum one place up, `s[i-1][N]` its carry out) and `pp[i][j] = a[j] & b[i]` to the ripple carry
    `c[i][j]`, giving `s[i][j]` and `c[i][j+1]`; p[i] = s[i][0], the top half s[N-1][N:1]. Returns the cells'
    inputs from other cells: {(i, j): [(i', j'), ...]} (the carry from (i, j-1), the sum or carry out from row i-1)."""
    ins = {}
    for i in range(1, n):
        for j in range(n):
            src = []
            if j > 0:
                src.append((i, j - 1))                 # c[i][j], the carry of the cell before
            if i > 1:
                src.append((i - 1, j + 1) if j + 1 < n else (i - 1, n - 1))   # s[i-1][j+1]; s[i-1][N] = c[i-1][N]
            ins[(i, j)] = src
    return ins


def longest_path(ins):
    """The longest chain of cells (one of them, the first found in a fixed order), as a list of cells."""
    best = {}
    for cell in sorted(ins):                           # rows in order, cells in order: inputs come first
        prev = max(ins[cell], key=lambda c: (best[c][0], c), default=None)
        best[cell] = (1 + (best[prev][0] if prev else 0), prev)
    end = max(best, key=lambda c: (best[c][0], c))
    path = []
    while end is not None:
        path.append(end)
        end = best[end][1]
    return path[::-1]


def path_words(path):
    """The chain in words, row by row: "2 in each of rows 1 to 6, then 8 along row 7"."""
    per = {}
    for i, _ in path:
        per[i] = per.get(i, 0) + 1
    rows = sorted(per)
    head = [r for r in rows[:-1] if per[r] == per[rows[0]]]
    if len(head) == len(rows) - 1 and head:
        return (f"{per[rows[0]]} in each of rows {rows[0]} to {head[-1]}, then {per[rows[-1]]} along row "
                f"{rows[-1]}")
    return ", ".join(f"{per[r]} in row {r}" for r in rows)


def array_figure(n):
    ins = array(n)
    path = longest_path(ins)
    on = set(path)
    dx, dy, sq = 30, 34, 16
    left, top = 34, 40
    cols = 2 * n - 1
    w = left + cols * dx + 52
    h = top + n * dy + 80
    d = Drawing(w, h)
    x = lambda wt: left + (cols - 1 - wt) * dx + dx / 2      # noqa: E731  (weight wt; the top bit on the left)
    y = lambda i: top + i * dy                               # noqa: E731
    for wt in range(cols):
        d.text(x(wt), top - 22, str(wt), "t-note", "middle")
    d.text(x(0) + 12, top - 22, "weight", "t-note")
    for j in range(1, n):                                    # row 0's bits j >= 1 go down into row 1
        d.line(x(j), y(0), x(j), y(1), "e")
    for j in range(n):                                       # row 0: pp[0], no adder
        d.circle(x(j), y(0), 3.5, "n")
    d.text(4, y(0) + 4, "pp0", "t-note")
    edges = []
    for (i, j), src in ins.items():
        for c in src:
            hot = c in on and (i, j) in on and path.index((i, j)) == path.index(c) + 1
            edges.append((hot, c, (i, j)))
    for hot, (i0, j0), (i1, j1) in sorted(edges):
        d.line(x(i0 + j0), y(i0), x(i1 + j1), y(i1), "e-hot" if hot else "e")
    for (i, j) in sorted(ins):
        d.rect(x(i + j) - sq / 2, y(i) - sq / 2, sq, sq, "b-hot" if (i, j) in on else "b")
    for i in range(1, n):
        d.text(4, y(i) + 4, f"row {i}", "t-note")
    shape = path_words(path)
    d.text(4, h - 40, f"{len(ins)} full adders. Across: the carry to the next weight; down: the sum to the next row.",
           "t-note")
    d.text(4, h - 24, f"The accent marks a longest chain of adders, {len(path)} long:", "t-note")
    d.text(4, h - 8, f"{shape}.", "t-note")
    desc = (f"The array multiplier at N = {n}, drawn by weight (the top bit on the left): row 0 is the partial "
            f"product a & b[0]; each row below is {n} full adders that add the next partial-product row to the "
            f"previous row's sum, the carry rippling along the row. Product bit i leaves at row i's rightmost cell, "
            f"the top half at the last row. A longest chain of adders, {len(path)} long, is marked: {shape}.")
    return d, desc


# ---- the Dadda tree (dadda_rc.sv of record 707464b7)

def dadda_heights(limit):
    """The Dadda heights d(0) = 2, d(r+1) = floor(3 d(r) / 2): 2, 3, 4, 6, 9, 13, ... up to the first >= limit."""
    d = [2]
    while d[-1] < limit:
        d.append(3 * d[-1] // 2)
    return d


def dadda(n):
    """dadda_rc.sv: columns k = 0 .. 2N-1; before stage 0 column k holds min(k + 1, 2N - 1 - k) partial products;
    there are S stages, S = the number of Dadda heights below N; stage s brings every column down to t = d(S-1-s)
    bits (u = N at s = 0, else floor(3t / 2), the height before it), with, in column k (m = min(k, 2N - k)):
    f = max(0, min(m, u) - t) full adders (one fewer at s = 0, k = N) on bits 3q .. 3q+2, then h half adders (1 for
    t <= k < u and at s = 0, k = N) on bits 3f, 3f+1; the height after it is min(k + 1, t) for k <= 2N - t, else
    2N - 1 - k. Returns (the heights before stage 0, [{"t", "before", "adders": [(f, h) per column], "after"}])."""
    d = dadda_heights(n)
    stages_n = sum(1 for x in d if x < n)
    h0 = [min(k + 1, 2 * n - 1 - k) if k < 2 * n - 1 else 0 for k in range(2 * n)]
    stages, before = [], h0
    for s in range(stages_n):
        t = d[stages_n - 1 - s]
        u = n if s == 0 else 3 * t // 2
        adders = []
        for k in range(2 * n):
            m = min(k, 2 * n - k)
            f = max(0, min(m, u) - t) - (1 if s == 0 and k == n else 0)
            h = 1 if (t <= k < u) or (s == 0 and k == n) else 0
            adders.append((f, h))
        after = [min(k + 1, t) if k <= 2 * n - t else 2 * n - 1 - k for k in range(2 * n)]
        stages.append({"t": t, "before": before, "adders": adders, "after": after})
        before = after
    return h0, stages


def dadda_figure(n):
    h0, stages = dadda(n)
    cols = 2 * n
    dx, dy, r = 16, 11, 3.5
    left, top, gap = 104, 16, 26
    panels = [(("partial products" if i == 0 else f"after stage {i}"), s["before"], s["adders"], s["t"])
              for i, s in enumerate(stages)] + [(f"after stage {len(stages)}", stages[-1]["after"], None, None)]
    heights = [max(p[1]) for p in panels]
    w = left + cols * dx + 12
    h = top + sum(hh * dy + gap for hh in heights) + 56
    d = Drawing(w, h)
    x = lambda k: left + (cols - 1 - k) * dx + dx / 2      # noqa: E731
    y0 = top
    nfa = nha = 0
    for s, ((label, hs, adders, t), hh) in enumerate(zip(panels, heights)):
        d.text(4, y0 + 9, label, "t-note")
        if t is not None:
            d.text(4, y0 + 23, f"stage {s + 1}: to {t} rows", "t-note")
        if adders:                                  # the adders first, the dots over them
            for k, (f, ha) in enumerate(adders):
                for q in range(f):
                    d.rect(x(k) - 6, y0 + 3 * q * dy + 1, 12, 3 * dy - 2, "b-hot")
                    nfa += 1
                for q in range(ha):
                    d.rect(x(k) - 6, y0 + 3 * f * dy + 1, 12, 2 * dy - 2, "b-blue")
                    nha += 1
        for k in range(cols):
            for i in range(hs[k]):
                d.circle(x(k), y0 + i * dy + dy / 2, r, "n")
        y0 += hh * dy + gap
    d.text(4, y0 + 4, "then a ripple-carry adder on the two rows", "t-note")
    d.text(4, h - 24, "Accent: a full adder, three bits to a sum here and a carry into the next", "t-note")
    d.text(4, h - 8, "column on the left; blue: a half adder, two bits.", "t-note")
    desc = (f"The Dadda reduction at N = {n}, one dot diagram per stage, columns of weight 0 on the right to "
            f"{cols - 1} on the left: the partial products, then {len(stages)} stages that bring every column down to "
            + ", ".join(str(s["t"]) for s in stages)
            + f" bits. Each stage puts full adders (3 bits to a sum in the column and a carry into the next) and "
            f"half adders only where a column is over the stage's height: {nfa} full and {nha} half adders in all. "
            "The two rows left go to a ripple-carry adder.")
    return d, desc


# ---- the one-row-leaf heap (mul_tree.sv of record 8e466b8510da)

def heap_rows(n):
    """mul_tree.sv: N leaves in heap numbering, leaf j is node N-1+j and holds partial-product row j (`S[N-1+j][c] =
    ae[c + 2*N - 1 - j] & b[j]`, its carry row `C[N-1+j][c] = 1'b0`); internal node k < N-1 reads its children 2k+1
    and 2k+2 and is selected by the constant `th[2*k+1]` (`th[x] = 1` for x >= N-1, the left child a leaf): a pairing
    node (`S[k] = S[2k+1]`, `C[k] = S[2k+2]`, the two leaf rows as one carry-save pair) when it is 1, else a 4:2
    compressor; node 0's two rows go to the ripple final adder. Returns ({leaf node: row}, {internal node: (child,
    child)}, the set of pairing nodes)."""
    leaves = {n - 1 + j: j for j in range(n)}
    inner = {k: (2 * k + 1, 2 * k + 2) for k in range(n - 1)}
    return leaves, inner, {k for k in inner if 2 * k + 1 >= n - 1}


def heap_rows_figure(n):
    leaves, inner, pairing = heap_rows(n)
    depth = max(depth_of(k) for k in leaves)
    bw, bh, sx, sy = 32, 24, 38, 56
    left, top = 16, 34
    w = left + len(leaves) * sx + 112
    h_px = top + (depth + 1) * sy + 64
    d = Drawing(w, h_px)
    pos = {}
    for idx, k in enumerate(sorted(leaves)):
        pos[k] = (left + idx * sx + sx / 2, top + 12)
    for k in sorted(inner, reverse=True):
        a, b = inner[k]
        pos[k] = ((pos[a][0] + pos[b][0]) / 2, top + 12 + (depth - depth_of(k)) * sy)
    for k, (a, b) in inner.items():
        for c in (a, b):
            d.line(pos[c][0], pos[c][1] + bh / 2, pos[k][0], pos[k][1] - bh / 2, "e")
    d.text(left, top - 12, "partial-product rows, one per leaf", "t-note")
    for k, row in leaves.items():
        x, y = pos[k]
        d.rect(x - bw / 2, y - bh / 2, bw, bh, "b")
        d.text(x, y + 4, str(row), "t-mono", "middle")
    for k in inner:
        x, y = pos[k]
        hot = k not in pairing
        d.rect(x - bw / 2 - 4, y - bh / 2, bw + 8, bh, "b-hot" if hot else "b-blue")
        d.text(x, y + 4, "4:2" if hot else "pair", "t-head" if hot else "t-note", "middle")
    rx, ry = pos[0]
    fy = ry + sy - 8
    d.line(rx, ry + bh / 2, rx, fy - bh / 2, "e")
    d.rect(rx - 64, fy - bh / 2, 128, bh, "b-blue")
    d.text(rx, fy + 4, "ripple adder", "t-head", "middle")
    d.arrow(rx, fy + bh / 2, rx, fy + bh / 2 + 16, "e", head=5)
    d.text(rx + 8, fy + bh / 2 + 14, f"p ({2 * n} bits)", "t-mono")
    xr = left + len(leaves) * sx + 8
    for lev in range(depth, -1, -1):
        y = top + 12 + (depth - lev) * sy + 4
        ks = [k for k in list(leaves) + list(inner) if depth_of(k) == lev]
        what = ("leaves" if lev == depth else "root" if lev == 0 else
                "pairs" if all(k in pairing for k in ks) else "compressors")
        d.text(xr, y, f"{len(ks)} {what}" if lev else "root", "t-note")
    desc = (f"The one-row-leaf heap at N = {n}: the {n} partial-product rows are the {n} leaves, row j at heap node "
            f"{n - 1} + j. The {len(pairing)} internal nodes whose children are both leaves only pair their two rows "
            f"into one carry-save pair; the other {len(inner) - len(pairing)}, 4:2 compressors (two stacked rows of "
            "full adders), turn their children's two pairs of rows into one pair, level by level, down to the root, "
            "whose two rows a ripple-carry adder adds into the product. Which node pairs and which compresses is a "
            "constant select per node in the design, which synthesis removes.")
    return d, desc


# ---- the Wallace tree as a tape of rows (mul_wallace.sv of record 855fdbeec80d)

def tape(n):
    """mul_wallace.sv: rows 0 .. N-1 of the tape T are the partial products (`T[j][c] = ae[c + 2*N - 1 - j] &
    b[j]`), row N is zero; carry-save adder g < N-1 reads rows 3g, 3g+1, 3g+2 and writes their sum at row N+1+2g
    (`T[N+1+2*g][c]`, the XOR) and their carry at row N+2+2g (`T[N+2+2*g][c+1]`, the majority, one column up); the
    final adder adds rows 3N-3 and 3N-2. Returns {g: ((row, row, row), (sum row, carry row))}."""
    return {g: ((3 * g, 3 * g + 1, 3 * g + 2), (n + 1 + 2 * g, n + 2 + 2 * g)) for g in range(n - 1)}


def tape_levels(n):
    """The level of each row (0 for the partial products and the zero row) and adder (one more than its deepest
    input), and the number of live rows after each level."""
    adders = tape(n)
    lev = {r: 0 for r in range(n + 1)}
    alev = {}
    for g, (ins, outs) in sorted(adders.items()):
        alev[g] = 1 + max(lev[r] for r in ins)
        for r in outs:
            lev[r] = alev[g]
    live = []
    for L in range(max(alev.values()) + 1):
        made = {r for r, l in lev.items() if l <= L}
        used = {r for g, (ins, _) in adders.items() if alev[g] <= L for r in ins}
        live.append(len(made - used))
    return lev, alev, live


def tape_figure(n):
    adders = tape(n)
    lev, alev, live = tape_levels(n)
    top_lev = max(alev.values())
    sx, sy, rw, rh, aw, ah = 52, 74, 26, 18, 40, 20
    left, top = 16, 30
    w = left + (n + 1) * sx + 122
    h_px = top + top_lev * sy + 104
    d = Drawing(w, h_px)
    pos = {r: (left + r * sx + sx / 2, top) for r in range(n + 1)}
    apos = {}
    for g, (ins, outs) in sorted(adders.items()):
        x = sum(pos[r][0] for r in ins) / 3
        y = top + alev[g] * sy - 28
        apos[g] = (x, y)
        pos[outs[0]], pos[outs[1]] = (x - 14, y + 28), (x + 14, y + 28)
    for g, (ins, outs) in adders.items():
        x, y = apos[g]
        for r in ins:
            d.line(pos[r][0], pos[r][1] + rh / 2, x, y - ah / 2, "e")
        for r in outs:
            d.line(x, y + ah / 2, pos[r][0], pos[r][1] - rh / 2, "e")
    fin = (3 * n - 3, 3 * n - 2)
    fx = (pos[fin[0]][0] + pos[fin[1]][0]) / 2
    fy = pos[fin[0]][1] + 42
    for r in fin:
        d.line(pos[r][0], pos[r][1] + rh / 2, fx, fy - 11, "e")
    for r, (x, y) in pos.items():
        d.rect(x - rw / 2, y - rh / 2, rw, rh, "b")
        d.text(x, y + 4, f"pp{r}" if r < n else ("0" if r == n else str(r)), "t-mono", "middle")
    for g, (x, y) in apos.items():
        d.rect(x - aw / 2, y - ah / 2, aw, ah, "b-hot")
        d.text(x, y + 4, "3:2", "t-head", "middle")
    d.rect(fx - 56, fy - 11, 112, 22, "b-blue")
    d.text(fx, fy + 4, "ripple adder", "t-head", "middle")
    xr = left + (n + 1) * sx + 6
    d.text(xr, top + 4, f"{live[0]} rows", "t-note")
    for L in range(1, top_lev + 1):
        d.text(xr, top + L * sy + 4, f"level {L}: {live[L]} rows", "t-note")
    d.text(4, h_px - 24, "Box: a row of the tape, by its index (the zero row after the partial products);", "t-note")
    d.text(4, h_px - 8, "accent: a carry-save adder, three rows in, a sum row and a carry row out.", "t-note")
    desc = (f"The Wallace tape at N = {n}: rows 0 to {n - 1} are the partial products and row {n} is zero, so "
            f"{n + 1} rows are live. Carry-save adder g reads the three oldest live rows, 3g to 3g + 2, and appends its "
            f"sum row and its carry row at the end of the tape; the {n - 1} adders form {top_lev} levels, the live "
            "rows going " + " to ".join(str(x) for x in live) + f", and the last two rows, {fin[0]} and {fin[1]}, "
            "go to a ripple-carry adder.")
    return d, desc


# ---- the hybrid final adder of record 9dbe4c4918e1 (its tree is record 10dcb2412c66's: mul-heap-42)

def final_hybrid(n):
    """solution.sv of record 9dbe4c4918e1, the final adder of the root's rows S[0], C[0] (2N columns): `L = N - N /
    16`, `Q = (2 * N - L - 1) / 6`, `T = 2 * N - L - 6 * Q`; `fp[c] = S[0][c] ^ C[0][c]`; for c < L `p[c] = S[0][c] ^
    (C[0][c] ^ R[c])` and `R[c+1] = (C[0][c] ^ S[0][c]) ? R[c] : S[0][c]` from `R[0] = 0`; `cb[0] = R[L]`; block j < Q
    over the columns from `b = L + 6*j`: `bp[j]`, the AND of `fp[b]` .. `fp[b+5]`, `bg[j][t+1] = fp[b+t] ? bg[j][t] :
    S[0][b+t]` from 0, `cb[j+1] = bp[j] ? cb[j] : bg[j][6]`, `cm[j][0] = cb[j]`, `cm[j][t+1] = fp[b+t] ? cm[j][t] :
    S[0][b+t]` for t < 5, `p[b+t] = S[0][b+t] ^ (C[0][b+t] ^ cm[j][t])`; the tail from `b = L + 6*Q`: `ct[0] = cb[Q]`,
    `p[b+t] = S[0][b+t] ^ (C[0][b+t] ^ ct[t])`, `ct[t+1] = (C[0][b+t] ^ S[0][b+t]) ? ct[t] : S[0][b+t]`. Returns (L,
    Q, T, reads) as figs.adders.hybrid's, S[0][c] and C[0][c] as ("S", (0, c)) and ("C", (0, c)); `fp` only where a
    block reads it and no top carry `ct[T]`: synthesis keeps neither of the others, and the figure draws neither."""
    lo = n - n // 16
    q = (2 * n - lo - 1) // 6
    t_ = 2 * n - lo - 6 * q
    S = lambda c: ("S", (0, c))                       # noqa: E731
    C = lambda c: ("C", (0, c))                       # noqa: E731
    rd = {("fp", c): [S(c), C(c)] for c in range(lo, lo + 6 * q)}
    for c in range(lo):
        rd[("p", c)] = [S(c), C(c), ("R", c)]
        rd[("R", c + 1)] = [C(c), S(c), ("R", c)]
    rd[("cb", 0)] = [("=", ("R", lo))]
    for j in range(q):
        b = lo + 6 * j
        rd[("bp", j)] = [("fp", b + t) for t in range(6)]
        for t in range(6):
            rd[("bg", (j, t + 1))] = [("fp", b + t), S(b + t)] + ([("bg", (j, t))] if t else [])
            rd[("p", b + t)] = [S(b + t), C(b + t), ("cm", (j, t))]
        rd[("cb", j + 1)] = [("bp", j), ("cb", j), ("bg", (j, 6))]
        rd[("cm", (j, 0))] = [("=", ("cb", j))]
        for t in range(5):
            rd[("cm", (j, t + 1))] = [("fp", b + t), ("cm", (j, t)), S(b + t)]
    b = lo + 6 * q
    rd[("ct", 0)] = [("=", ("cb", q))]
    for t in range(t_):
        rd[("p", b + t)] = [S(b + t), C(b + t), ("ct", t)]
        if t + 1 < t_:
            rd[("ct", t + 1)] = [C(b + t), S(b + t), ("ct", t)]
    return lo, q, t_, rd


def final_hybrid_figure(n):
    lo, q, t_, _ = final_hybrid(n)
    parts = ([{"kind": "ripple", "lo": 0, "hi": lo - 1}]
             + [{"kind": "block", "lo": lo + 6 * j, "hi": lo + 6 * j + 5, "j": j, "tap": None, "prop": "and"}
                for j in range(q)]
             + [{"kind": "ripple", "lo": lo + 6 * q, "hi": 2 * n - 1, "late": True}])
    d = segments_figure(2 * n, parts, cin="0", cout=None, out="p", notes=[
        "Rows: a block's generate chain and the AND of its propagates; the carry into each column. Box: a gate cell,",
        "a carry cell as a multiplexer on its column's propagate. Accent: the block carries cb[j], then the tail."])
    desc = (f"The final adder at N = {n}, the {2 * n} columns of the tree's last two rows, the low columns on the "
            f"right: the low L = {lo} columns ripple from carry 0; then {q} blocks of 6 columns, each with a "
            "generate chain and the AND of its six propagates, so that one multiplexer passes the carry over the "
            "block while the block's inner ripple makes the carry into each of its columns from the block carry; "
            f"then a ripple tail of T = {t_} columns. The block carries run from the low ripple's carry out over one "
            "multiplexer a block to the tail; the carry out of the top column is not used.")
    return d, desc


# ---- Yosys's own multiplier (tests/mul/baselines/yosys_mul.sv, a baseline: `assign p = a * b;`)

def maccmap_tree(n):
    """The reduction Yosys 0.53 builds for the unsigned N x N product (`alumacc` makes it one $macc_v2 cell, and the
    technology map hands that cell to `maccmap`, passes/techmap/maccmap.cc): the N partial-product rows pp_i, the word
    a & b[i] shifted by i (columns i .. i+N-1 of 2N, a full-width word); then, while more than two rows are left, the
    rows taken three at a time in their order (i, i+1, i+2) into one row adder ($fa), whose sum row has a bit in every
    column one of the three has and whose carry row is one column up (cut at 2N), the one or two rows left over passed
    on after the new ones. In a column a row adder is a full adder where all three rows have a bit, a half adder where
    two do (the constant zeros of the rows propagated) and a wire where one does. Returns ([per level: [(the three input
    rows, (its sum row, its carry row), full adders, half adders)]], the two rows left, {row: its columns})."""
    w = 2 * n
    cols = {f"pp{i}": frozenset(range(i, i + n)) for i in range(n)}
    rows, levels, k = [f"pp{i}" for i in range(n)], [], 0
    while len(rows) > 2:
        new, adders, i = [], [], 0
        while i < len(rows):
            if i + 2 < len(rows):
                ins = tuple(rows[i:i + 3])
                cnt = [sum(c in cols[r] for r in ins) for c in range(w)]
                k += 1
                s, cy = f"s{k}", f"c{k}"
                cols[s] = frozenset(c for c in range(w) if cnt[c] >= 1)
                cols[cy] = frozenset(c + 1 for c in range(w) if cnt[c] >= 2 and c + 1 < w)
                adders.append((ins, (s, cy), cnt.count(3), cnt.count(2)))
                new += [s, cy]
                i += 3
            else:
                new.append(rows[i])
                i += 1
        levels.append(adders)
        rows = new
    return levels, rows, cols


def maccmap_figure(n):
    levels, final, cols = maccmap_tree(n)
    sx, sy, rw, rh, aw, ah = 52, 74, 26, 18, 40, 20
    left, top = 16, 30
    w = left + n * sx + 128
    h_px = top + len(levels) * sy + 104
    d = Drawing(w, h_px)
    pos = {f"pp{i}": (left + i * sx + sx / 2, top) for i in range(n)}
    apos, live = {}, [n]
    for lv, adders in enumerate(levels, 1):
        for ins, outs, _, _ in adders:
            x = sum(pos[r][0] for r in ins) / 3
            y = top + lv * sy - 28
            apos[outs] = (x, y, ins)
            pos[outs[0]], pos[outs[1]] = (x - 14, y + 28), (x + 14, y + 28)
        live.append(live[-1] - len(adders))
    for outs, (x, y, ins) in apos.items():
        for r in ins:
            d.line(pos[r][0], pos[r][1] + rh / 2, x, y - ah / 2, "e")
        for r in outs:
            d.line(x, y + ah / 2, pos[r][0], pos[r][1] - rh / 2, "e")
    fx = (pos[final[0]][0] + pos[final[1]][0]) / 2
    fy = pos[final[0]][1] + 42
    for r in final:
        d.line(pos[r][0], pos[r][1] + rh / 2, fx, fy - 11, "e")
    for r, (x, y) in pos.items():
        d.rect(x - rw / 2, y - rh / 2, rw, rh, "b")
        d.text(x, y + 4, r, "t-mono", "middle")
    for outs, (x, y, _) in apos.items():
        d.rect(x - aw / 2, y - ah / 2, aw, ah, "b-hot")
        d.text(x, y + 4, "3:2", "t-head", "middle")
    d.rect(fx - 62, fy - 11, 124, 22, "b-blue")
    d.text(fx, fy + 4, "final adder", "t-head", "middle")
    xr = left + n * sx + 6
    d.text(xr, top + 4, f"{live[0]} rows", "t-note")
    for lv in range(1, len(levels) + 1):
        d.text(xr, top + lv * sy + 4, f"level {lv}: {live[lv]} rows", "t-note")
    d.text(4, h_px - 24, "Box: a row (pp: a partial product; s, c: an adder's sum and carry rows);", "t-note")
    d.text(4, h_px - 8, "accent: a row adder, three rows in, a sum row and a carry row out.", "t-note")
    fa = sum(a[2] for adders in levels for a in adders)
    ha = sum(a[3] for adders in levels for a in adders)
    desc = (f"Yosys's own multiplier at N = {n}, the reduction its maccmap pass builds: the {n} partial-product rows "
            f"pp0 to pp{n - 1}, then at every level the rows taken three at a time, in order, into a row adder (a sum "
            "row and a carry row out), the rows left over passed on: "
            + ", ".join(f"level {lv} {len(a)} row adder{'' if len(a) == 1 else 's'}" for lv, a in
                        enumerate(levels, 1))
            + ", the live rows going " + " to ".join(str(x) for x in live) + f". In the columns these are {fa} full "
            f"adders and {ha} half adders. The last two rows, {final[0]} and {final[1]}, go to the final adder.")
    return d, desc


def _make(fn, n, min_w):
    def make():
        d, desc = fn(n)
        return d, desc, min_w
    return make


DADDA = "e4d405a7efe7dc72a192166bf3409d033b90a673f52ed3cf581032c38d78a4bb"       # dadda_rc.sv, 707464b7
HEAP_42 = "9f7eb149ac237cd89d414f5de7f9e021bae46f339b13f5db8726e6f5a635bab5"     # solution.sv, 7d6d9bd9
HEAP_H = "8253e553b95f7c6b71a07452cd0b0039c6b8b27ddc275bba492de643334f3d49"      # mul_tree_h.sv, 1995ebdb
HEAP_ROWS = "e961fdd999526406384d937f8803a44d710c3167f8c273aa8b6dcfeb5519b01d"   # mul_tree.sv, 8e466b85
TAPE = "1cff6478a2a02e3709085f6717a6511780509c8cee3365864873725cf8f57883"        # mul_wallace.sv, 855fdbee
FINAL_HYBRID = "15422a89d5e8db808208a1373b5bced78a89b69315ba673130d4578631dd7485"  # solution.sv, 9dbe4c49
ARRAY_BYHAND = "66686a9d4c60cc9484a7fc673c5a8e2b73f30e25f9f6ddaccccbf3d51bf3bd23"  # mul_n_byhand.sv (par), cc95273d
YOSYS_MUL = "1fa5b249500ea248c3b022ac475fb4b7d7bdc707cc6ba0ed489c65c70ba18ce9"     # yosys_mul.sv, a baseline

register("mul-heap-42", task="mul", designs=[HEAP_42, HEAP_H], drawn_at=SCORED, scored_at=SCORED,
         make=_make(heap_figure, 16, 520))
register("mul-heap-rows", task="mul", designs=[HEAP_ROWS], drawn_at=SCORED, scored_at=SCORED,
         make=_make(heap_rows_figure, 16, 520))
register("mul-wallace-tape", task="mul", designs=[TAPE], drawn_at="N = 8", scored_at=SCORED,
         make=_make(tape_figure, 8, 420))
register("mul-final-hybrid", task="mul", designs=[FINAL_HYBRID], drawn_at=SCORED, scored_at=SCORED,
         make=_make(final_hybrid_figure, 16, 520))
register("mul-array", task="mul", designs=[ARRAY_BYHAND], drawn_at="N = 8", scored_at=SCORED,
         make=_make(array_figure, 8, 420))
register("mul-dadda", task="mul", designs=[DADDA], drawn_at="N = 8", scored_at=SCORED,
         make=_make(dadda_figure, 8, 330))
register("mul-yosys-wallace", task="mul", designs=[YOSYS_MUL], drawn_at="N = 8", scored_at=SCORED,
         make=_make(maccmap_figure, 8, 420), subject="the baseline")

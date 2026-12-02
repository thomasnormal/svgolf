"""The matmul task's figures: each frontier design's schedule at the scoring point, cycle by cycle, and the spatial
pipeline's items in flight.

C = A·B with C[i][j] = sum over k of A[i][k]·B[k][j]: "step k" is the k-th term of every dot product. The models
restate the designs' always_ff bodies (the counter, the shifts, when `done` rises); tests/site/test_figures.py
simulates each design (Icarus Verilog, at the scoring point N = 4, W = 8, AccW = 32, on random matrices) and checks,
after every edge the figure shows, each entry of C (and P) against the steps the figure says it holds, and `done`.
"""

from . import register
from .svg import Drawing

N = 4
SCORED = "N = 4, W = 8, AccW = 32"


def schedule(variant, n=N):
    """[{"edge": t, "read": [steps whose products are formed in the cycle ending at edge t], "P": [steps the product
    register holds after edge t] or None, "C": [steps every C entry holds after edge t], "done": bool}] for the edges
    the figure shows, edge 0 being the start edge (A, B captured, C cleared).
      g1    matmul_g1.sv (par): one step per busy cycle, `k == N - 1` ends it; C holds afterwards.
      two   solution2.sv: two steps per cycle (`k + 2 >= N` ends it).
      four  solution.sv: four steps per cycle (`k + 4 >= N` ends it).
      free  f10.sv: one step per cycle with no hold multiplexer: after N steps b_sh is all zeros, so C keeps adding 0.
      reg   g2.sv: the product register P takes step t - 1 at edge t, C adds P; `k == N` ends it, one edge later."""
    per = {"g1": 1, "two": 2, "four": 4, "free": 1, "reg": 1}[variant]
    cycles = -(-n // per)                                  # busy cycles: ceil(N / steps per cycle)
    out = []
    if variant == "reg":
        for t in range(1, n + 2):
            step = t - 1
            out.append({"edge": t, "read": [step] if step < n else [], "P": [step] if step < n else [],
                        "C": list(range(min(t - 1, n))), "done": t >= n + 1, "zeros": step >= n})
        return out
    last = cycles + (1 if variant == "free" else 0)
    for t in range(1, last + 1):
        busy = t <= cycles
        read = [k for k in range(per * (t - 1), per * t) if k < n] if (busy or variant == "free") else []
        out.append({"edge": t, "read": read, "P": None, "C": list(range(min(per * t, n))) if busy else
                    list(range(n)), "done": t >= cycles, "zeros": variant == "free" and not busy})
    return out


def _grid(d, x, y, n, on, by_col, cls_on, sq=7):
    """A mini n x n matrix, the columns (by_col) or rows in `on` filled."""
    for r in range(n):
        for c in range(n):
            hit = (c if by_col else r) in on
            d.rect(x + c * (sq + 1), y + r * (sq + 1), sq, sq, cls_on if hit else "b")


def _steps(ks):
    if not ks:
        return "0"
    return f"k {ks[0]}" if len(ks) == 1 else f"k {ks[0]}–{ks[-1]}"


def schedule_figure(variant):
    rows = schedule(variant)
    has_p = variant == "reg"
    colw, left, top = 84, 92, 40
    w = left + (len(rows) + 1) * colw + 12
    labels = [("A columns,", "B rows read")] + ([("P holds",)] if has_p else []) + [("C holds",), ("done",)]
    rh = [40] + ([24] if has_p else []) + [24, 22]
    h = top + sum(rh) + 64
    d = Drawing(w, h)
    d.text(4, top - 18, "edge", "t-note")
    y = top
    for lab, hh in zip(labels, rh):
        for k, line in enumerate(lab):
            d.text(4, y + 16 + 14 * k, line, "t-note")
        y += hh
    x = left
    d.text(x + colw / 2 - 6, top - 18, "0", "t-mono", "middle")
    d.text(x, top + 22, "start:", "t-note")
    d.text(x, top + 36, "load A, B", "t-note")
    yc = top + rh[0] + (rh[1] if has_p else 0)
    if has_p:
        d.text(x, top + rh[0] + 16, "0", "t-mono")
    d.text(x, yc + 16, "0", "t-mono")
    d.text(x, yc + rh[-2] + 15, "0", "t-note")
    for c, s in enumerate(rows, 1):
        x = left + c * colw
        d.text(x + colw / 2 - 6, top - 18, str(s["edge"]), "t-mono", "middle")
        y = top + 4
        if s["read"]:
            _grid(d, x, y, N, s["read"], True, "b-hot")
            _grid(d, x + 36, y, N, s["read"], False, "b-blue")
        elif s.get("zeros"):
            d.text(x, y + 18, "b_sh = 0:", "t-note")
            d.text(x, y + 32, "product 0", "t-note")
        else:
            d.text(x, y + 18, "idle", "t-note")
        y = top + rh[0]
        if has_p:
            d.text(x, y + 16, _steps(s["P"]) if s["P"] else "0", "t-mono")
            y += rh[1]
        full = len(s["C"]) == N
        d.text(x, y + 16, "A·B" if full else _steps(s["C"]), "t-hot" if full else "t-mono")
        y += rh[-2]
        d.text(x, y + 15, "1" if s["done"] else "0", "t-hot" if s["done"] else "t-note")
    d.text(4, h - 40, "Left grid: A, its columns k read (accent); right grid: B, its rows k read (blue).",
           "t-note")
    d.text(4, h - 24, "\"k 0–1\": every C[i][j] holds the terms k = 0 and 1 of its dot product;",
           "t-note")
    d.text(4, h - 8, "\"A·B\": the whole product.", "t-note")
    lat = next(s["edge"] for s in rows if s["done"])
    steps = {"g1": "one step", "two": "two steps", "four": "four steps", "free": "one step", "reg": "one step"}
    desc = (f"The schedule at N = {N}, edge by edge after the start edge: in each busy cycle all {N * N} "
            f"multiply-accumulate units take {steps[variant]} of their dot products, reading column k of A and row k "
            f"of B. done rises on edge {lat}, so the product takes {lat} cycles."
            + (" The product register P holds step t - 1 after edge t and C adds it one edge later, so C is one step "
               "behind P." if variant == "reg" else "")
            + (" With no hold multiplexer the units keep adding after the last step, but B's shift register has "
               "shifted out to zeros, so they add 0." if variant == "free" else ""))
    return d, desc


# ---- the spatial pipeline (spatial_pipeline.sv of record d8a9cc68)

def pipeline(n=N):
    """spatial_pipeline.sv: the counter chain issues item m = (i, j) = divmod(m, N) after edge m (m < N², row-major;
    cc_run ends after the last); the stages are registered one after another: the operand registers pcu_va/pcu_vb
    (stage 0), the N lane products in the tree's leaves (stage 1), the L = $clog2(N) levels of the adder tree
    (stages 2 .. L+1, the root last), and the output shift of C when the root's valid bit is set. So after edge t
    stage s holds item t - 1 - s, and item m enters C on edge m + L + 3; done rises with the last. Returns (L,
    [stage names], {edge: [item per stage or None]}, {edge: item entering C}, the edge done rises)."""
    levels = (n - 1).bit_length()
    names = ["counter (i, j)", "operands"] + ["products"] + [f"tree level {k}" for k in range(1, levels)] + ["root"]
    items = n * n
    last = items - 1 + levels + 3
    table, into_c = {}, {}
    for t in range(0, last + 1):
        row = [t if t < items else None]                   # the counter's item after edge t
        for s in range(levels + 2):
            m = t - 1 - s
            row.append(m if 0 <= m < items else None)
        table[t] = row
        m = t - (levels + 3)
        if 0 <= m < items:
            into_c[t] = m
    return levels, names, table, into_c, last


def pipeline_figure():
    levels, names, table, into_c, done = pipeline()
    cw, rh = 21, 22
    left, top = 104, 40
    edges = sorted(table)
    w = left + len(edges) * cw + 12
    nrows = len(names) + 1
    h = top + nrows * rh + 58
    d = Drawing(w, h)
    d.text(4, top - 16, "edge", "t-note")
    for c, t in enumerate(edges):
        if t % 2 == 0 or t == done:
            d.text(left + c * cw + cw / 2, top - 16, str(t), "t-note", "middle")
    for r, name in enumerate(names + ["into C"]):
        d.text(4, top + r * rh + 15, name, "t-note")
    for c, t in enumerate(edges):
        x = left + c * cw
        for r in range(len(names)):
            m = table[t][r]
            if m is not None:
                d.rect(x + 1, top + r * rh + 2, cw - 2, rh - 4, "b-hot" if m == N * N - 1 else "b")
                d.text(x + cw / 2, top + r * rh + 15, f"{m // N}{m % N}", "t-mono", "middle")
        if t in into_c:
            m = into_c[t]
            r = len(names)
            d.rect(x + 1, top + r * rh + 2, cw - 2, rh - 4, "b-blue")
            d.text(x + cw / 2, top + r * rh + 15, f"{m // N}{m % N}", "t-mono", "middle")
    x = left + edges.index(done) * cw
    d.text(x + cw / 2, top + nrows * rh + 14, "done", "t-hot", "middle")
    d.text(4, h - 24, "\"ij\": the item C[i][j], issued one per cycle, row-major; the accent follows the last one.",
           "t-note")
    d.text(4, h - 8, f"Each result shifts into C {levels + 3} edges after its item is issued.", "t-note")
    desc = (f"The spatial pipeline at N = {N}: the counter issues one item (i, j) per cycle, row-major, and each "
            f"item moves one stage per edge: the operand registers, the {N} lane products, the adder tree's "
            f"{levels} levels, then into C. Up to {levels + 3} items are in flight at once; the {N * N}th result "
            f"enters C on edge {done}, when done rises.")
    return d, desc


# ---- the operands of the output-stationary designs (one multiply-accumulate cell per entry of C, one step k per
# cycle): which register words hold which entries of A and B after edge 1, and which two words each cell multiplies
# in the next cycle, step k = 1. A word's label: ("a", r, c) is A[r][c], ("b", r, c) is B[r][c], None is 0.

def _fa(m, n=N):
    """Word m of A's flat row-major vector (entry (r, c) is word r*N + c): ("a", r, c), or None past the end (a right
    shift brings in zeros)."""
    return ("a", m // n, m % n) if 0 <= m < n * n else None


def _fb(m, n=N):
    return ("b", m // n, m % n) if 0 <= m < n * n else None


def _sa(x, n=N):
    """Word x of a stream vector holding, cell after cell (i, j) = divmod(cell, N), the cell's row i of A."""
    cell, q = divmod(x, n)
    return ("a", cell // n, q) if cell < n * n else None


def _sb(x, n=N):
    """... the cell's column j of B."""
    cell, q = divmod(x, n)
    return ("b", q, cell % n) if cell < n * n else None


def operands(variant, t=1, n=N):
    """The operand registers after edge t >= 1 (edge 0 is the start edge), as each design's always_ff bodies load and
    shift them. Returns (banks, cell registers, picks):
      banks: [(key, side "A" or "B", rows, cols, [word labels, row-major], {(i, j): the word cell (i, j) reads})];
      cell registers: [(key, length, {(i, j): [word labels]}, {(i, j): the word it reads, or None})];
      picks: the cell selects its words from fixed banks by the counter k (a multiplexer per cell).
    The variants:
      shift    matmul_g1.sv (par): a_sh <= a_sh >> W and b_sh <= b_sh >> (N*W) per step; cell (i, j) reads entry 0
               of row i of a_sh and entry j of b_sh.
      bus      0ac23825's solution.sv: start loads a_next <= A >> W, b_next <= B >> (N*W) and the buses with column 0
               of A and row 0 of B; each step a_bus[i] <= a_next's entry (i, 0), b_bus[j] <= b_next's entry (0, j),
               and the shift registers shift; the cells read the buses.
      weight   431ce19a's and f58633cf's solution.sv: a_sh as par's; b_next <= B >> (N*W), one row ahead; every
               cell's w_cur takes b_next's entry (0, j) each step (B[0][j] at start); the cell reads a_sh and w_cur.
      pair     21069d1e's solution.sv: as `weight`, with b_cur for w_cur and a second register a_cur per cell
               (A[i][0] at start, then a_sh's entry (i, 0)); the cell reads a_cur and b_cur at k = 0, a_sh and b_cur
               after.
      fixed    78a6d7c3's solution.sv: a_mem and b_mem hold A and B from start and never move; cell (i, j) picks
               a_mem >> (i*N*W + k*W) and b_mem >> (k*N*W + j*W).
      streams  82e70e4a's and e6ea15dd's solution.sv: every cell has two N-word streams, its row i of A and its column
               j of B, and each step shifts the whole stream vector right by one word (so a stream's last word takes
               the next cell's first); the cell reads word 0 of each."""
    cells = [(i, j) for i in range(n) for j in range(n)]
    sq = n * n
    if variant == "shift":
        return ([("a_sh", "A", n, n, [_fa(m + t) for m in range(sq)], {c: c[0] * n for c in cells}),
                 ("b_sh", "B", n, n, [_fb(m + t * n) for m in range(sq)], {c: c[1] for c in cells})], [], False)
    if variant == "bus":
        return ([("a_next", "A", n, n, [_fa(m + t + 1) for m in range(sq)], {}),
                 ("a_bus", "A", n, 1, [_fa(i * n + t) for i in range(n)], {c: c[0] for c in cells}),
                 ("b_next", "B", n, n, [_fb(m + (t + 1) * n) for m in range(sq)], {}),
                 ("b_bus", "B", 1, n, [_fb(t * n + j) for j in range(n)], {c: c[1] for c in cells})], [], False)
    if variant in ("weight", "pair"):
        banks = [("a_sh", "A", n, n, [_fa(m + t) for m in range(sq)], {c: c[0] * n for c in cells}),
                 ("b_next", "B", n, n, [_fb(m + (t + 1) * n) for m in range(sq)], {})]
        regs = [("b_cur" if variant == "pair" else "w_cur", 1, {c: [_fb(t * n + c[1])] for c in cells},
                 {c: 0 for c in cells})]
        if variant == "pair":
            regs.insert(0, ("a_cur", 1, {c: [_fa(c[0] * n + t - 1)] for c in cells}, {c: None for c in cells}))
        return banks, regs, False
    if variant == "fixed":
        return ([("a_mem", "A", n, n, [_fa(m) for m in range(sq)], {c: c[0] * n + t for c in cells}),
                 ("b_mem", "B", n, n, [_fb(m) for m in range(sq)], {c: t * n + c[1] for c in cells})], [], True)
    if variant == "streams":
        def window(f, c):
            return [f((c[0] * n + c[1]) * n + q + t) for q in range(n)]
        return ([], [("a_stream", n, {c: window(_sa, c) for c in cells}, {c: 0 for c in cells}),
                     ("b_stream", n, {c: window(_sb, c) for c in cells}, {c: 0 for c in cells})], False)
    raise ValueError(variant)


def _label(w):
    return "0" if w is None else f"{w[0]}{w[1]}{w[2]}"


OPERAND_WORDS = {
    "shift": "the shift registers move one entry of A and one row of B per step, and every cell reads the heads",
    "bus": "two registered buses, a column of A and a row of B, are loaded each step from shift registers one step "
           "ahead, and every cell reads the buses",
    "weight": "every cell keeps its own weight register, loaded each step from a B register one row ahead; the A "
              "operand is the head of A's shift register",
    "pair": "every cell keeps its own registers for both operands; the A one is read only at k = 0, then the cell "
            "reads the head of A's shift register",
    "fixed": "A and B never move after start: each cell selects its two words by the step counter k",
    "streams": "every cell holds its own copy of its row of A and its column of B, N words each, shifted one word "
               "per step",
}


def operands_figure(variant, names):
    """The operand registers after edge 1, word by word, in the design's own names (`names`: key -> name); the
    words each cell multiplies in the next cycle in the accent."""
    banks, regs, picks = operands(variant)
    n = N
    ww, wh, g = 26, 16, 2                                   # a word's box, the gap between words
    reg_w = max([ln * (ww + g) - g for _, ln, _, _ in regs] + [44])
    cw = reg_w + 10                                         # a cell
    ch = 6 + 16 + sum(6 + wh for _ in regs) + 6
    px, py = cw + 10, ch + 10                               # the cells' pitch
    a_banks = [b for b in banks if b[1] == "A"]
    b_banks = [b for b in banks if b[1] == "B"]
    a_w = sum(b[3] * (ww + g) - g + 16 for b in a_banks)
    b_h = sum(b[2] * (wh + g) - g + 12 for b in b_banks)
    x0 = 8 + a_w + (8 if a_banks else 0)                    # the cells' left edge
    y0 = 28 + b_h + (6 if b_banks else 0)                   # the cells' top edge
    w = max(x0 + n * px, 560)
    notes = 4 + (1 if regs else 0) + (1 if picks else 0)
    h = y0 + n * py + 16 * notes + 10
    d = Drawing(w, h)
    d.text(4, 14, "After edge 1 (edge 0 is the start); the next cycle is step k = 1.", "t-note")

    def word(x, y, lab, hot):
        d.rect(x, y, ww, wh, "b-hot" if hot else "b")
        d.text(x + ww / 2, y + 12, _label(lab), "t-mono" if hot else "t-note", "middle")

    x = 8
    for key, _, rows, cols, words, rd in a_banks:           # A's banks, left of the cells, row i beside cell row i
        d.text(x, y0 - 6, names[key], "t-mono")
        for r in range(rows):
            for c in range(cols):
                m = r * cols + c
                word(x + c * (ww + g), y0 + r * py + (ch - wh) / 2, words[m], m in set(rd.values()))
        x += cols * (ww + g) - g + 16
    y = 28
    for key, _, rows, cols, words, rd in b_banks:           # B's banks, above the cells, entry j above cell column j
        d.text(x0 - 6, y + 12, names[key], "t-mono", "end")
        for r in range(rows):
            for c in range(cols):
                m = r * cols + c
                word(x0 + c * px + (cw - ww) / 2, y + r * (wh + g), words[m], m in set(rd.values()))
        y += rows * (wh + g) - g + 12
    for i in range(n):                                      # the cells
        for j in range(n):
            cx, cy = x0 + j * px, y0 + i * py
            d.rect(cx, cy, cw, ch, "b-soft")
            d.text(cx + 5, cy + 17, f"C{i}{j}", "t-mono")
            yy = cy + 6 + 16 + 6
            for key, ln, words, rd in regs:
                for q in range(ln):
                    word(cx + 5 + q * (ww + g), yy, words[(i, j)][q], rd[(i, j)] == q)
                yy += wh + 6
    ly = y0 + n * py + 6
    d.rect(4, ly, 14, 12, "b-hot")
    d.text(24, ly + 10, "the two words cell (i, j) multiplies in the next cycle: A[i][1] and B[1][j]", "t-note")
    d.text(4, ly + 28, "aij: entry (i, j) of A; bij: of B; 0: a zero shifted in; grey: a word no cell reads now.",
           "t-note")
    d.text(4, ly + 44, "Every C holds term k = 0 of its dot product. A register's entry 0 is on the left (a right",
           "t-note")
    d.text(4, ly + 60, "shift moves every label one place to the left).", "t-note")
    yy = ly + 76
    if regs:
        each = " and ".join(names[key] for key, _, _, _ in regs)
        ln = regs[0][1]
        d.text(4, yy, f"In each cell, below C: {each}, {ln} word{'s' if ln > 1 else ''} each.", "t-note")
        yy += 16
    if picks:
        d.text(4, yy, "Each cell selects its two words by k (a_pick, b_pick: a multiplexer per cell).", "t-note")
    cnt = sum(rows * cols for _, _, rows, cols, _, _ in banks) + sum(ln for _, ln, _, _ in regs) * n * n
    desc = (f"The operand registers at N = {n} after the first busy edge: {OPERAND_WORDS[variant]}. Each word is "
            f"labelled with the entry of A or B it holds; the {n * n} cells each multiply the two words marked in the "
            f"accent in the next cycle, step k = 1, and every accumulator already holds term k = 0. The registers "
            f"drawn hold {cnt} operand words in all.")
    return d, desc


# ---- a space-time table: what each register (row) holds after each edge (column)

def _spacetime(rows, edges, cells, done, notes, *, cw=24, left=118, rh=20):
    """rows: [label]; cells: {(row index, edge): (text, class)}; `done`: the edge done rises on; notes: lines under
    the table."""
    top = 36
    w = max(left + len(edges) * cw + 12, max(len(s) for s in notes) * 6 + 8)
    h = top + (len(rows) + 1) * rh + 16 * len(notes) + 16
    d = Drawing(w, h)
    d.text(4, top - 14, "edge", "t-note")
    for c, e in enumerate(edges):
        d.text(left + c * cw + cw / 2, top - 14, str(e), "t-note", "middle")
    for r, label in enumerate(rows + ["done"]):
        y = top + r * rh
        d.text(4, y + 14, label, "t-note")
        if r % 2 == 0:
            d.line(left, y + rh - 0.5, left + len(edges) * cw, y + rh - 0.5, "w-faint")
    for c, e in enumerate(edges):
        x = left + c * cw
        for r in range(len(rows)):
            hit = cells.get((r, e))
            if hit:
                text, cls = hit
                d.rect(x + 1, top + r * rh + 2, cw - 2, rh - 4, cls)
                d.text(x + cw / 2, top + r * rh + 14, text, "t-mono", "middle")
        on = e >= done
        d.text(x + cw / 2, top + len(rows) * rh + 14, "1" if on else "0", "t-hot" if on else "t-note", "middle")
    for k, line in enumerate(notes):
        d.text(4, top + (len(rows) + 1) * rh + 18 + 16 * k, line, "t-note")
    return d


def _terms(lo, hi):
    return str(lo) if lo == hi else f"{lo}–{hi}"


# the broadcast weight-stationary array (ws_broadcast.sv, ws_broadcast_en.sv)

def ws_broadcast(n=N):
    """After edge t: PE (k, j) holds terms 0..k of entry (u, j) of C for u = t - 1 - k (0 <= u < N): the head of delay
    line k, A[u][k], broadcast across array row k, times the stationary weight B[k][j], plus PE (k - 1, j)'s sum;
    C's row i holds row u = i + t - 2N of the product (once 0 <= u; C shifts up one row per edge while t >= N, so
    from edge 2N on row i holds row i). done rises on edge 2N. Returns ({(k, t): u}, {(i, t): u}, done)."""
    done = 2 * n
    pe = {(k, t): t - 1 - k for k in range(n) for t in range(done + 2) if 0 <= t - 1 - k < n}
    c = {(i, t): min(i + t - done, i) for i in range(n) for t in range(done + 2) if i + t - done >= 0}
    return pe, c, done


def ws_broadcast_figure():
    pe, c, done = ws_broadcast()
    rows = [f"PE row {k}" for k in range(N)] + [f"C row {i}" for i in range(N)]
    cells = {(k, t): (str(u), "b-hot" if k == N - 1 else "b") for (k, t), u in pe.items()}
    cells.update({(N + i, t): (str(u), "b-blue" if u == i else "b") for (i, t), u in c.items()})
    d = _spacetime(rows, list(range(done + 2)), cells, done, [
        "A number u: the PEs of that array row hold row u of C's sums; PE row k holds terms 0 to k,",
        "so PE row 3 (accent) holds finished entries. C shifts them up one row per edge (blue: in place)."])
    desc = (f"The broadcast weight-stationary array at N = {N}, edge by edge after the start edge: row u of A enters "
            f"array row k on edge u + k + 1, so the rows of A move down the array one PE row per edge, each PE adding "
            f"its term to the sum from above; the bottom row finishes row u of C on edge u + {N}, C shifts the rows "
            f"up, and done rises on edge {done}.")
    return d, desc


# the weight-FIFO systolic array (ws_fifo_array.sv, ws_fifo_array_clear.sv)

def tpu(n=N):
    """After edge t (1 <= t <= N) the shadow weights' top row holds B's row N - t (the FIFO sends the last row first)
    and the rows below the ones before it, so after edge N shadow weight (k, j) is B[k][j]; edge N + 1 copies them
    into the active weights. PE (k, j) holds terms 0..k of entry (i, j) of C after edge N + 2 + i + k + j: the
    wavefront, row k of the array k edges behind row 0, column j j edges behind column 0. Column j's accumulators add
    the bottom PE's sums on edges 2N + 2 + j + i (i = 0..N-1), the rotating file holding C's column j from edge
    3N + 1 + j; done rises on edge 4N."""
    pe = {(k, j, i): n + 2 + i + k + j for k in range(n) for j in range(n) for i in range(n)}
    acc = {(j, i): 2 * n + 2 + j + i for j in range(n) for i in range(n)}
    return pe, acc, 4 * n


def tpu_figure():
    pe, acc, done = tpu()
    rows = ["B row in"] + [f"PEs k + j = {s}" for s in range(2 * N - 1)] + [f"acc column {j}" for j in range(N)]
    cells = {(0, t): (str(N - t), "b-blue") for t in range(1, N + 1)}
    for (k, j, i), t in pe.items():
        cells[(1 + k + j, t)] = (str(i), "b")
    for (j, i), t in acc.items():
        cells[(2 * N + j, t)] = (str(i), "b-blue")
    d = _spacetime(rows, list(range(done + 1)), cells, done, [
        f"Edges 1 to {N}: the FIFO sends B into the shadow weights, last row first (blue); edge {N + 1}: every",
        "PE copies its shadow weight into its active one. A number i: the PEs on that anti-diagonal of the",
        "array add their term of row i of A; acc column j: its one adder takes the column's finished sum",
        "of row i."], cw=22, left=104)
    desc = (f"The weight-FIFO systolic array at N = {N}, edge by edge after the start edge: on edges 1 to {N} the "
            f"rows of B move into the shadow weights, last row first, and edge {N + 1} swaps them into the active "
            f"weights; then the rows of A cross the array as a diagonal wavefront, PE (k, j) handling row i on edge "
            f"{N + 2} + i + k + j, and each column's accumulators collect the bottom row's sums, the last column on "
            f"edges {3 * N + 1} to {4 * N}; done rises on edge {done}, with the last add.")
    return d, desc


# the core mesh (core_mesh_late.sv, core_mesh.sv)

def mesh(early, n=N):
    """Core (i, j) adds message k (B[k][j], arriving down column j) times A[i][k] from its own memory on edge
    i + j + k + 2, or i + j + k + 1 in core_mesh.sv, whose column 0 takes its first message at the start edge; so
    after edge t its accumulator holds the terms 0..m-1 for m = min(max(t - (i + j) - c + 1, 0), N), c the offset.
    done rises with the far core's last message: on edge 3N - 1, or 3N - 2."""
    c = 1 if early else 2
    return c, 3 * n - 3 + c


def mesh_figure(early):
    c, done = mesh(early)
    rows = [f"cores i + j = {s}" for s in range(2 * N - 1)]
    cells = {(s, s + k + c): (str(k), "b-hot" if s == 2 * N - 2 else "b") for s in range(2 * N - 1) for k in range(N)}
    d = _spacetime(rows, list(range(done + 2)), cells, done, [
        "A number k: every core on that anti-diagonal of the mesh multiplies message k, B[k][j], by A[i][k]",
        "from its own memory and adds it to its accumulator; a message moves one core south per edge.",
        f"The far core (accent) adds the last term on edge {done}, and raises done."], cw=22, left=104)
    desc = (f"The core mesh at N = {N}, edge by edge after the start edge: column j of B enters core (0, j) as a "
            f"stream of messages, one per edge, skewed by j, and every message moves one core south per edge, so core "
            f"(i, j) adds term k on edge i + j + k + {c}: the cores on one anti-diagonal work in step. The far core "
            f"({N - 1}, {N - 1}) adds its last term on edge {done}, the latency.")
    return d, desc


# the static timetable (timetable.sv)

def timetable(n=N):
    """timetable.sv's stages after edge t (its counter is t - 1 then; the windows are its localparams): the streams
    sa, sb hold column and row k = t - 1 of A and B (1 <= t <= N), the product stream sp the products of step t - 2
    (2 <= t <= N + 1), the accumulators acc the terms 0..t-3 (3 <= t, all N from N + 2 on), the result stream sc
    acc's value one edge later, and C the product from edge N + 4, when done rises."""
    return {"stream": {t: t - 1 for t in range(1, n + 1)}, "prod": {t: t - 2 for t in range(2, n + 2)},
            "acc": {t: min(t - 3, n - 1) for t in range(3, n + 6)}, "res": {t: min(t - 4, n - 1) for t in
                                                                           range(4, n + 6)}, "done": n + 4}


def timetable_figure():
    tt = timetable()
    done = tt["done"]
    rows = ["sa, sb: k", "sp: k", "acc: terms", "sc: terms", "C"]
    cells = {(0, t): (str(k), "b") for t, k in tt["stream"].items()}
    cells.update({(1, t): (str(k), "b") for t, k in tt["prod"].items()})
    cells.update({(2, t): (_terms(0, k), "b-hot" if k == N - 1 else "b") for t, k in tt["acc"].items()})
    cells.update({(3, t): (_terms(0, k), "b-hot" if k == N - 1 else "b") for t, k in tt["res"].items()})
    cells.update({(4, t): ("A·B", "b-blue") for t in range(done, done + 2)})
    d = _spacetime(rows, list(range(done + 2)), cells, done, [
        "sa, sb: column k of A and row k of B; sp: the N² products of step k; acc: the sums of the terms",
        "shown; sc: acc one edge later; C is written from sc once, at the timetable's last slot."], cw=34, left=82)
    desc = (f"The timetable at N = {N}, edge by edge after the start edge: one stage per register, so step k is on "
            f"the operand streams after edge k + 1, its products on the product stream after edge k + 2, and in the "
            f"accumulators after edge k + 3; the result stream copies them one edge later and C is written on edge "
            f"{done}, when done rises. No register holds both a multiply and an add of one step.")
    return d, desc


# Gemmini's weight-stationary array (ws_translated.sv)

def gemmini(n=N):
    """ws_translated.sv, tile (r, c): in the preload pass its weight register takes B's rows N-1, N-2, .., r (they
    pass down column c, the last row first) on edges 3 + 2r + c + (N - 1 - q), keeping B[r][c] from edge N + 2 + r + c;
    in the compute pass its a register holds A[u][r] after edge N + 2 + u + r + c and its b register (r >= 1) the terms
    0..r-1 of entry (u, c) of C; row u of C is written on edge 3N + 2 + u; done rises on edge 4N + 1."""
    w = {(r, c, q): 3 + 2 * r + c + (n - 1 - q) for r in range(n) for c in range(n) for q in range(r, n)}
    a = {(r, c, u): n + 2 + u + r + c for r in range(n) for c in range(n) for u in range(n)}
    out = {u: 3 * n + 2 + u for u in range(n)}
    return w, a, out, 4 * n + 1


def gemmini_figure():
    w, a, out, done = gemmini()
    rows = []
    cells = {}
    for r in range(N):
        rows += [f"tile {r},0 weight", f"tile {r},0 a"]
        for (rr, c, q), t in w.items():
            if rr == r and c == 0:
                cells[(2 * r, t)] = (str(q), "b-hot" if q == r else "b-blue")
        for (rr, c, u), t in a.items():
            if rr == r and c == 0:
                cells[(2 * r + 1, t)] = (str(u), "b")
    rows += [f"C row {u}" for u in range(N)]
    for u, t in out.items():
        cells[(2 * N + u, t)] = ("C", "b-blue")
    d = _spacetime(rows, list(range(done + 2)), cells, done, [
        "Column 0 of the array is drawn; tile (r, c) runs c edges after tile (r, 0). Weight: the row of B",
        "passing through the tile's weight register in the preload pass (accent: its own row, which stays);",
        "a: the row u of A it multiplies in the compute pass; C row u: written once from the output skew."],
        cw=22, left=104)
    desc = (f"Gemmini's weight-stationary array at N = {N}, edge by edge after the start edge, column 0 of the array: "
            f"the preload pass sends B down the columns, last row first, so tile (r, 0) keeps B[r][0] from edge "
            f"{N + 2} + r; the compute pass follows, row u of A reaching tile (r, 0) on edge {N + 2} + u + r, just as "
            f"the weight settles; the results leave through the reverse skew and row u of C is written on edge "
            f"{3 * N + 2} + u; done rises on edge {done}.")
    return d, desc


# ---- the cube: one entry's N products, summed by a tree (cube.sv) or by a chain of layers (the 3D cube)

def cube(variant, n=N):
    """For one entry (i, j): [(row label, {edge t: (lo, hi)})], the done edge. `tree` (cube.sv): heap node x of
    2N - 1 (leaves N - 1 + k hold product k from the start edge; node x adds 2x + 1 and 2x + 2 on every edge) holds
    the sum of its leaves from edge height(x) on; C copies the root one edge later; done on edge clog2(N) + 1.
    `chain` (the registered 3D cube): layer d is product d at the start edge and then layer d - 1 plus product d, so
    after edge t it holds the terms max(0, d - t)..d; C takes layer N - 1 on edge N, with done."""
    rows = []
    if variant == "tree":
        levels = (n - 1).bit_length()

        def span(x):
            lo = hi = x
            while lo < n - 1:
                lo, hi = 2 * lo + 1, 2 * hi + 2
            return lo - (n - 1), hi - (n - 1)

        def height(x):
            h = 0
            while x < n - 1:
                x, h = 2 * x + 1, h + 1
            return h
        last = levels + 1
        for x in sorted(range(2 * n - 1), key=lambda x: (height(x), x)):       # the leaves first, the root last
            lo, hi = span(x)
            label = f"leaf {lo}" if x >= n - 1 else ("root" if x == 0 else f"node {x}")
            rows.append((label, {t: (lo, hi) for t in range(height(x), last + 2)}))
        rows.append(("C", {t: (0, n - 1) for t in range(levels + 1, last + 2)}))
        return rows, last
    for dd in range(n):
        rows.append((f"layer {dd}", {t: (max(0, dd - t), dd) for t in range(n + 2)}))
    rows.append(("C", {t: (0, n - 1) for t in range(n, n + 2)}))
    return rows, n


def cube_figure(variant):
    rows, done = cube(variant)
    cells = {}
    for r, (_, held) in enumerate(rows):
        for t, (lo, hi) in held.items():
            full = (lo, hi) == (0, N - 1)
            cells[(r, t)] = (_terms(lo, hi), "b-hot" if full else "b")
    d = _spacetime([lab for lab, _ in rows], list(range(done + 2)), cells, done, [
        "One entry (i, j) of C: the terms k of its dot product each register holds (\"0–1\": the sum of",
        f"terms 0 and 1). Accent: all {N} terms. Every one of the {N * N} entries has its own copy."], cw=34, left=82)
    if variant == "tree":
        desc = (f"One entry of the multiplier cube at N = {N}, edge by edge from the start edge: the start edge writes "
                f"the {N} products into the leaves of a binary tree, every tree level adds on every edge, so the "
                f"root holds the whole dot product after edge {done - 1} and C one edge later, when done rises on edge "
                f"{done}.")
    else:
        desc = (f"One entry of the registered 3D cube at N = {N}, edge by edge from the start edge: layer d holds "
                f"product d after the start edge and then layer d - 1 plus product d, so the partial sums move one "
                f"layer deeper per edge and the last layer holds all {N} terms after edge {N - 1}; C takes it on "
                f"edge {done}, when done rises.")
    return d, desc


# ---- the processing-in-memory program (bank_mac.sv, bank_mac_mul.sv): one command per cycle, to every bank

PIM_CODES = {"ACT0": 0, "FILL": 1, "RD": 2, "LAST": 3, "ACT1": 4, "WR": 5, "PRE": 6, "READ": 7}


def pim(n=N):
    """The sequencer's program, the command of cycle c (the cycle that ends with edge c, c >= 1) at index c - 1: ACT0;
    for each column j of B, FILL and N times RD; then LAST, ACT1, WR, PRE, READ. done rises on the edge that ends
    READ: N² + N + 6. Each entry: (command, j, k)."""
    prog = [("ACT0", 0, 0)]
    for j in range(n):
        prog.append(("FILL", j, 0))
        prog += [("RD", j, k) for k in range(n)]
    prog += [(c, n - 1, 0) for c in ("LAST", "ACT1", "WR", "PRE", "READ")]
    return prog


def pim_figure():
    prog = pim()
    bw, bh, gx, gy = 44, 30, 4, 10
    left, top = 92, 24
    lines = [("open row 0", [0])]
    c = 1
    for j in range(N):
        lines.append((f"column j = {j}", list(range(c, c + N + 1))))
        c += N + 1
    lines.append(("write back", list(range(c, c + 5))))
    w = max(left + max(len(cs) for _, cs in lines) * (bw + gx) + 12, 452)
    h = top + len(lines) * (bh + gy) + 72
    d = Drawing(w, h)
    d.text(4, top - 8, "cycles, one command each", "t-note")
    for r, (label, cs) in enumerate(lines):
        y = top + r * (bh + gy)
        d.text(4, y + 19, label, "t-note")
        for q, idx in enumerate(cs):
            cmd, _, k = prog[idx]
            x = left + q * (bw + gx)
            d.rect(x, y, bw, bh, "b-hot" if cmd == "RD" else "b-blue" if cmd in ("FILL", "READ") else "b")
            d.text(x + bw / 2, y + 13, cmd if cmd != "RD" else f"RD {k}", "t-mono", "middle")
            d.text(x + bw / 2, y + 25, str(idx + 1), "t-note", "middle")
    y = top + len(lines) * (bh + gy) + 8
    d.text(4, y, "The small number: the cycle, counted from the start edge; done rises on", "t-note")
    d.text(4, y + 16, f"the edge that ends cycle {len(prog)}. FILL broadcasts column j of B to every", "t-note")
    d.text(4, y + 32, "bank's unit and clears its accumulator; RD k (accent) adds A[r][k]·B[k][j]", "t-note")
    d.text(4, y + 48, "in every bank r at once.", "t-note")
    desc = (f"The processing-in-memory sequencer's program at N = {N}, one command per cycle to all {N} banks: ACT0 "
            f"opens the array row that holds A; then, for each of the {N} columns of B, FILL broadcasts the column and "
            f"{N} RD commands each add one product in every bank; LAST, ACT1, WR and PRE store the results in array "
            f"row 1, and READ copies it to C. {len(prog)} cycles, N² + N + 6.")
    return d, desc


# ---- the task's handshake, on the reference design (matmul_g1.sv, lat = N)

HS_ENTRIES = 17                  # the entries (cycles) drawn
HS_RST = (0, 1)                  # rst = 1 in these entries
HS_STARTS = (2, 9)               # start = 1 in these entries: the first after the release, then after two idle ones


def handshake(n=N):
    """The environment's side, entry by entry (entry c is the inputs of the cycle that ends with edge c), and the
    reference's side, snapshot by snapshot (the state after edge c): [{"rst", "start", "ops": transaction index or
    None (held, or free), "done", "C": transaction index or None}]. The first start is the first entry after the
    release, the second two idle entries after the snapshot that first shows done; a transaction's operands are
    held from its start entry through the entry whose edge first shows done; matmul_g1.sv shows done N snapshots after
    the start's and holds it, with C = A·B, until the next start."""
    out = []
    fin = {s: s + n for s in HS_STARTS}
    for c in range(HS_ENTRIES):
        ops = next((q for q, s in enumerate(HS_STARTS) if s <= c <= fin[s]), None)
        live = [q for q, s in enumerate(HS_STARTS) if c >= fin[s]]
        cur = max(live) if live else None
        nxt = [s for s in HS_STARTS if s > (HS_STARTS[cur] if cur is not None else -1)]
        done = cur is not None and (not nxt or c < nxt[0])
        out.append({"rst": c in HS_RST, "start": c in HS_STARTS, "ops": ops, "done": done,
                    "C": cur if done else None})
    return out


def handshake_figure():
    rows = handshake()
    n = len(rows)
    cw, left, top, rh = 30, 64, 30, 30
    w = left + n * cw + 16
    h = top + 7 * rh + 74
    d = Drawing(w, h)
    x = lambda c: left + c * cw                              # noqa: E731  (entry c spans x(c) .. x(c + 1))
    names = ["clk", "rst", "start", "A, B", "done", "C"]
    for r, name in enumerate(names):
        d.text(4, top + r * rh + 18, name, "t-mono")
    # the clock: one rising edge at the end of every entry, numbered
    y = top
    pts = [(x(0), y + 6)]
    for c in range(n):                                      # high, falling half way, rising at the entry's end
        pts += [(x(c) + cw / 2, y + 6), (x(c) + cw / 2, y + 22), (x(c + 1), y + 22), (x(c + 1), y + 6)]
    d.poly(pts, "w")
    for c in range(n):
        d.line(x(c + 1), top + rh, x(c + 1), top + 6 * rh, "w-faint")
        d.text(x(c + 1), top - 6, str(c), "t-note", "middle")

    def bit(r, values, cls="e"):
        y0 = top + r * rh
        pts = []
        for c, v in enumerate(values):
            yy = y0 + (6 if v else 22)
            pts += [(x(c), yy), (x(c + 1), yy)]
        d.poly(pts, cls)
    bit(1, [s["rst"] for s in rows])
    bit(2, [s["start"] for s in rows], "e-hot")
    # done and C are snapshots: the value after edge c, drawn from that edge to the next
    bit(4, [False] + [s["done"] for s in rows[:-1]], "e-hot")

    def bus(r, spans):
        y0 = top + r * rh
        for c0, c1, label, cls in spans:
            d.rect(x(c0) + 1, y0 + 5, x(c1) - x(c0) - 2, 18, cls)
            d.text((x(c0) + x(c1)) / 2, y0 + 18, label, "t-mono" if cls != "b-soft" else "t-note", "middle")

    def runs(values):
        out, c0 = [], 0
        for c in range(1, len(values) + 1):
            if c == len(values) or values[c] != values[c0]:
                out.append((c0, c, values[c0]))
                c0 = c
        return out
    bus(3, [(c0, c1, f"A{v + 1}, B{v + 1}" if v is not None else "free", "b-hot" if v is not None else "b-soft")
            for c0, c1, v in runs([s["ops"] for s in rows])])
    cvals = [None] + [s["C"] for s in rows[:-1]]
    bus(5, [(c0, c1, f"A{v + 1}·B{v + 1}" if v is not None else "free", "b-blue" if v is not None else "b-soft")
            for c0, c1, v in runs(cvals)])
    # the latency: from the start edge's snapshot to the one that first shows done
    s0, f0 = HS_STARTS[0], HS_STARTS[0] + N
    ya = top + 6 * rh + 10
    d.arrow(x(s0 + 1), ya, x(f0 + 1), ya, "e")
    d.arrow(x(f0 + 1), ya, x(s0 + 1), ya, "e")
    d.text((x(s0 + 1) + x(f0 + 1)) / 2, ya + 16, f"d = {N} cycles: lat = N", "t-mono", "middle")
    d.text(4, h - 34, "Edges are numbered above clk. An input is drawn over its entry, the cycle that ends with the",
           "t-note")
    d.text(4, h - 18, "edge; done and C over the snapshot after each edge. Free: any known value.", "t-note")
    desc = (f"The handshake on the reference at N = {N}: two cycles of reset, then a start in the first entry after "
            f"the release; A and B are held through the entry whose edge first shows done, {N} snapshots after the "
            f"start edge's; done and C = A·B hold until the next start, here two cycles later (it may come in the "
            f"entry right after), and done falls at once and rises again {N} edges later. Outside those windows the "
            f"operands and C are free.")
    return d, desc


# ---- the exploration task gemm: the inner-product machine (fip and the entries built on it) beside its memory

GEMM_LGE = 7
GEMM_SCORED = "LGE = 7"          # LAT follows each entry's period (the memory timed in picoseconds, 2026-11-30)
# the entries drawn: their design's sha256, the entry each is built on, the modules whose text differs from that
# entry's (tests/site/test_figures.py checks the last against the two files), and the result FIFO's log2 depth at
# the scored LGE (the FIFO_LGD of fip_row_off17_fifo8hi_add44_csa3_fix1000.sv, 4 in the others' text)
GEMM_ENTRIES = {
    # fip_sign's top differs from fip's since 2026-12-02: fip's loader requests a tile late (the memory buffers nothing),
    # fip_sign's is fip's as it was when the entry was made
    "fip_sign": ("9c5b8296376826d98954eba1da332348203a7510b7c13fedd2ea52bc15702a9b",
        "fip", ('gemm', 'gemm_cellf'), 4),
    "fip_row_csa": ("ec663a1c634a2f05d53930971181aaa9a62c11cb51cdc023e85990723474a3bb",
        "fip_sign", ('gemm_rowf', 'gemm_wcorr'), 4),
    "fip_row_csa4": ("e1512359e3b6ce5394c694884d7d755aa495f988e4cbd5cfa880d99e16284608",
        "fip_row_csa", ('gemm_rowf',), 4),
    "fip_row_csa4_off17": ("0b77059d37671f8f45ef89dd63bad6c01bfe3058c3ab3c3508d9c5453405a13b",
        "fip_row_csa4", ('gemm_cellf',), 4),
    "fip_row_off17_csa3": ("3fb0787ff55c5a32583402bace158be6a990c2ed3c18ea869d929657eb9b1679",
        "fip_row_csa4_off17", ('gemm_rowf',), 4),
    "fip_row_off17_fifo8hi_add44_csa3_fix1000": ("1390d91ef5b084f311db6bd45d3ac6a665089629e6ed5c5d629129b535162334",
        "fip_row_off17_csa3", ('gemm', 'gemm_rowf', 'gemm_skewp', 'gemm_wcorr'), 3),
}
# the machine of fip.sv, drawn with nothing marked: the figure under the task's statement (site/content/tasks/gemm.json
# `figures`, 2026-11-30); since the stores (2026-12-02) fip as made again, its activations read from the activation
# store and its results written to the result store, both outside it (`gemm_figure`, `stores`)
GEMM_MACHINE = "92b723669538dbfaae3c8eeb5b285dba80dd676352711ef8bd35e4329cbb888e"
# fip as it was under the streamed interface, with its activation buffer and result FIFO: the design the six
# inner-product entries were built on (their figures mark what each changes from it); no longer on the board
GEMM_STREAMED_FIP = "0e372693407cbddab89c0af1c6440e55878a3e0951045fda2c7ed7a2fb2ac9c6"


def gemm_system(lge=GEMM_LGE, fifo_lgd=4):
    """The block counts of the fip machine at E = 2^LGE (the generate bounds of fip.sv and the entries built on it):
    gemm_arrayf's E rows gemm_rowf, each with H = E/2 cells gemm_cellf, two accumulator SRAM blocks and one output
    stage gemm_scale; gemm_xbuf's 2^max(LGE - 4, 0) banks of 16E/64 SRAM blocks; gemm_wcorr's and gemm_skewp's H
    products and columns; the FIFO's 2^LGD entries."""
    e = 1 << lge
    h = e // 2
    return {"E": e, "rows": e, "cells_per_row": h, "cells": e * h, "row_srams": 2, "wcorr": h, "skew": h,
            "xbuf_banks": 1 << max(lge - 4, 0), "xbuf_blocks_per_bank": 16 * e // 64, "fifo": 1 << fifo_lgd}


def gemm_figure(entry):
    """The machine of `entry` with what it changes from the entry it is built on in the accent; of "fip", the machine
    as fip is now, with nothing marked: its activations from the activation store and its results to the result
    store, both outside it (`stores`, since 2026-12-02); the entries built on the streamed fip keep their buffer and
    FIFO."""
    _, base, changed, lgd = (GEMM_MACHINE, None, (), 4) if entry == "fip" else GEMM_ENTRIES[entry]
    stores = entry == "fip"
    m = gemm_system(fifo_lgd=lgd)
    w, h = 704, 392
    d = Drawing(w, h)
    hot = lambda *mods: "b-hot" if set(mods) & set(changed) else "b"           # noqa: E731

    def box(x, y, bw, bh, lines, cls="b", head=None):
        d.rect(x, y, bw, bh, cls)
        yy = y + 16
        if head:
            d.text(x + 6, yy, head, "t-head")
            yy += 15
        for ln in lines:
            d.text(x + 6, yy, ln, "t-note")
            yy += 14
    ax = 368                                                # the array's left edge
    d.rect(200, 34, 440, 348, "b-soft")                     # the accelerator, under everything else
    d.text(632, 52, "gemm", "t-head", "end")
    # outside: the weight memory, the job, the streams
    box(6, 56, 112, 96, ["read-only;", "the job's weights", "in bursts of beats"], "b-soft", "weight memory")
    d.arrow(210, 72, 120, 72, "e")
    d.text(163, 66, "rq", "t-mono", "middle")
    d.arrow(120, 100, ax + 46, 100, "e-hot")                 # the weight beats: into the cells' shadow registers
    d.text(163, 94, "rd beats", "t-mono", "middle")
    d.arrow(290, 100, 290, 112, "e-hot")                     # ... and into the weight correction
    d.arrow(285, 8, 285, 40, "e")
    d.text(293, 22, "job", "t-mono")
    if stores:                                              # the activation store, outside: read straight into the skew
        box(6, 286, 112, 70, ["read only;", "one segment a", "cycle, any order"], "b-soft", "activation store")
        d.arrow(120, 330, 210, 330, "e-blue")
        d.text(163, 324, "x", "t-mono", "middle")
    else:
        d.arrow(120, 259, 210, 259, "e-blue")
        d.text(10, 255, "x: activations", "t-mono")
        d.text(10, 271, f"{m['E']} entries a beat", "t-note")
    box(210, 40, 150, 46, ["job, bursts, the schedule"], hot("gemm"), "control")
    box(210, 112, 150, 62, [f"{m['wcorr']} products of weight", "pairs: the weight term"], hot("gemm_wcorr"),
        "weight correction")
    d.arrow(360, 168, ax + 46, 168, "e")                     # the weight term into the rows
    if not stores:
        box(210, 236, 150, 46, [f"{m['xbuf_banks'] * m['xbuf_blocks_per_bank']} SRAM blocks"], hot("gemm_xbuf"),
            "activation buffer")
        d.arrow(285, 282, 285, 300, "e-blue")
    box(210, 300, 150, 60, [f"{m['skew']} columns:", "the activation term"], hot("gemm_skewp"), "skew")
    d.arrow(360, 330, ax + 46, 244, "e-blue")
    # the array: three row strips stand for its rows
    d.text(ax, 58, f"array: {m['rows']} rows", "t-head")
    for r, label in enumerate(["row 0", "row 1", f"row {m['rows'] - 1}"]):
        y = 66 + r * 62 + (14 if r == 2 else 0)
        d.text(ax, y + 16, label, "t-note")
        box(ax + 46, y, 66, 50, [f"{m['cells_per_row']} cells"], hot("gemm_cellf"), "cells")
        box(ax + 116, y, 84, 50, ["add, 2 SRAM", "blocks"], hot("gemm_rowf"), "sums")
        box(ax + 204, y, 52, 50, ["output", "stage"], hot("gemm_scale"))
    d.text(ax + 158, 196, "⋮", "t-lab", "middle")
    if stores:                                              # the result store, outside: written straight from the rows
        d.arrow(ax + 230, 254, ax + 230, 300, "e")
        d.arrow(ax + 230, 300, 700, 300, "e-blue")
        d.text(700, 292, "y: results", "t-mono", "end")
        d.text(700, 318, "to the result store,", "t-note", "end")
        d.text(700, 332, "write only", "t-note", "end")
    else:
        box(ax + 140, 292, 116, 40, [f"{m['fifo']} entries"], hot("gemm", "gemm_fifo") if lgd != 4 else "b",
            "result FIFO")
        d.arrow(ax + 230, 254, ax + 230, 292, "e")
        d.arrow(ax + 256, 312, 700, 312, "e-blue")
        d.text(700, 304, "y: results", "t-mono", "end")
    if changed:
        d.text(10, 360, "Accent: what this entry changes", "t-note")
        d.text(10, 374, f"from {base}.", "t-note")
    names = {"gemm": "the top module (control, the FIFO's depth)", "gemm_cellf": "the cell",
             "gemm_rowf": "the row", "gemm_wcorr": "the weight correction", "gemm_skewp": "the skew",
             "gemm_xbuf": "the activation buffer", "gemm_scale": "the output stage"}
    if stores:
        desc = (f"The inner-product machine of {entry} at LGE = {GEMM_LGE}, E = {m['E']}: the weight memory outside, "
                f"read in bursts, and the activation store outside, read one segment a cycle into the skew; beside "
                f"them the accelerator with its control, a weight-correction unit of {m['wcorr']} products, the skew, "
                f"an array of {m['rows']} rows of {m['cells_per_row']} cells ({m['cells']} cells), each row with two "
                "accumulator SRAM blocks and an output stage, whose results are written to the result store outside.")
        return d, desc
    desc = (f"The inner-product machine of {entry} at LGE = {GEMM_LGE}, E = {m['E']}: the weight memory outside, read "
            f"in bursts; beside it the accelerator with its control, a weight-correction unit of {m['wcorr']} "
            f"products, an activation buffer of {m['xbuf_banks'] * m['xbuf_blocks_per_bank']} SRAM blocks feeding "
            f"the skew, an array of {m['rows']} rows of {m['cells_per_row']} cells ({m['cells']} cells), each row "
            f"with two accumulator SRAM blocks and an output stage, and a result FIFO of {m['fifo']} entries."
            + (f" Marked: what {entry} changes from {base}: " + ", ".join(names[c] for c in changed) + "."
               if changed else ""))
    return d, desc


def _fit(make):
    """(drawing, description, minimum width) of a figure: on a narrow screen it shrinks to 85 % of its width at most,
    so that its 11 px text stays above 9 px, and its box scrolls sideways beyond that."""
    d, desc = make()
    return d, desc, round(d.w * 0.85)


G1 = "8dbb8b29b4ba583cf4b0660c3b5cd14d497a4ec400a3956a6aa98a44e6514ca7"       # matmul_g1.sv (par), c7773627
FOUR = "b6357f45fe9705bc9c9fabfb23bc720837ad203ff17ccb91cdf0aca5e4e8378a"     # solution.sv, 0ac973a1
TWO = "46a27216877db9ed64f86d202e02b0dec7117ed48e87a574d1d4d3e0b7ae2f4e"      # solution2.sv, f0b6b743
FREE = "73385c65005d82ccb977d186be60dc1b7facf38d205672c688dbc4eef384cca4"     # f10.sv, 688b1fea
REG = "dcc9612256623d5588699cbd0c93c9331f02927e1c960ddabe3a9774b1683fa8"      # g2.sv, bade2c48
PIPE = "308cf75fcf3041cee37886277a811731ba37dc04e7fabf345e57f152f257067d"     # spatial_pipeline.sv, d8a9cc68
TWO_B = "c6f560d364ea31e9b2e32ac563f9f9bd7d32c4d10bccf8afb58e6b94669564d1"    # solution.sv, 6ecf6092 (two steps)
FOUR_8 = "7ceef87dd73cd0c71c6f4c9e8ef5cef4c5b0a14d847a6cb8ad290959f7c4a5ca"   # solution.sv, bb4dc85a (8-bit k)
BUS = "b1afb60033005720f4fd7e4b334e80196ff34c2289103054b9d80c87e94655f5"      # solution.sv, 0ac23825
WEIGHT = "ed7202e82a5d51d8b99a09ced978c1c82f2d94db4068fd919dd4617256ce5287"   # solution.sv, 431ce19a
WEIGHT_L = "b501d1fd7370903573b6304b665830b7feded4f6176938a14f6a012841ad5ade"  # solution.sv, f58633cf
PAIR = "1d45f22b01d61271759c5d4c20d700dc6e18eaf719a7e5d9595a36ecba77538f"     # solution.sv, 21069d1e
FIXED = "3d348c859e5372482cf3fdb0781d01af91fbe1f9e08e4f9d1d21b21a4a966da4"    # solution.sv, 78a6d7c3
STREAMS = "7fe42febfa33717d44947dc1eb9b0409959a89f74fc7e4a9e9486f093519105e"  # solution.sv, 82e70e4a
TIMETAB = "c883155f16fc0730b859dfebd49e103ad31f0c1e0c168c53e52a0bad2552b02d"  # solution.sv, e6ea15dd
WSB = "7e248385de85b83508c1f9ccbf644b3d997d79d1d405136acd4d6c9caa37db95"      # ws_broadcast.sv, eafb183d
WSB_EN = "255ebbe73022d0bccb8fe7e897bda7c4af12833bf3debe6493b8d3c8957fd529"   # ws_broadcast_en.sv, fa1aa002
TPU = "f569dbdbb58f9ed5e25d98c78cbd673e014096a496ac7c0dae21c969f81168f2"      # ws_fifo_array.sv, 1a794201
TPU_CLR = "88ab937c8c08bff9214b94ea226a66f9a269ee6b4c2499e28bc00ea3ffaab9b2"  # ws_fifo_array_clear.sv, bd1d47ca
MESH_LATE = "8daaae4ff81a7d662980ccdd01640fee06ef0eed8d3586dbb946bfaf00795d3a"  # core_mesh_late.sv, 1128394a
MESH = "2b079db414335c1107d763990919bf7e07bde8316b5d7035be1ddf745b660c75"     # core_mesh.sv, eaf74196
TTABLE = "40d2975699032e27dc5e116ab3dfe4c7d1119729f5be3222dedff6bf4e45d770"   # timetable.sv, c62ab1a6
GEMMINI = "6415575c0aff1e3a117139328b0ffecf284bb8d34752897170a3e95f61b55b10"  # ws_translated.sv, ea2562f8
CUBE = "fbfe5c86eb12738d0e5bfdccac0b451639ba7b93fd3bb12a3908d6584f64c6c3"     # cube.sv, c7f3db4c
CUBE3 = "f7f14f7ae346d92ecbb647095111aab0c5bc13b74023f90c52682f4010d2c90c"    # solution.sv, a06f2ff0
CUBE3_NL = "7e7440ebb31bc8ce83a8c2d2ced087315eb20d421a63d2f1c9eb4dbe59364284"  # solution.sv, 4f458ed4 (no latency line)
PIM = "498e9704dada58e76e8393dd49202737b46807f8ebe0960009d572aaef5b7aef"      # bank_mac.sv, 589fb44b
PIM_MUL = "d93150d8b008b62fb8e08564f4cd30827dac896ca5140031d663c2d5a1e23c52"  # bank_mac_mul.sv, dc87887c

# the operand figures: (name, variant, designs, the design's register names for the model's keys)
OPERAND_FIGURES = (
    ("matmul-operands-shift", "shift", [G1], {"a_sh": "a_sh", "b_sh": "b_sh"}),
    ("matmul-operands-bus", "bus", [BUS], {"a_next": "a_next", "a_bus": "a_bus", "b_next": "b_next",
                                           "b_bus": "b_bus"}),
    ("matmul-operands-weight", "weight", [WEIGHT, WEIGHT_L], {"a_sh": "a_sh", "b_next": "b_next", "w_cur": "w_cur"}),
    ("matmul-operands-pair", "pair", [PAIR], {"a_sh": "a_sh", "b_next": "b_next", "a_cur": "a_cur",
                                              "b_cur": "b_cur"}),
    ("matmul-operands-fixed", "fixed", [FIXED], {"a_mem": "a_mem", "b_mem": "b_mem"}),
    ("matmul-operands-streams", "streams", [STREAMS], {"a_stream": "a_skew_bank", "b_stream": "b_skew_bank"}),
    ("matmul-operands-timetable", "streams", [TIMETAB], {"a_stream": "a_stream", "b_stream": "b_stream"}),
)

for _name, _variant, _sha in (("matmul-schedule-g1", "g1", [G1]), ("matmul-schedule-four", "four", [FOUR, FOUR_8]),
                              ("matmul-schedule-two", "two", [TWO, TWO_B]), ("matmul-schedule-free", "free", [FREE]),
                              ("matmul-schedule-reg", "reg", [REG])):
    register(_name, task="matmul", designs=_sha, drawn_at=SCORED, scored_at=SCORED,
             make=(lambda v: lambda: (*schedule_figure(v), 300))(_variant))
register("matmul-pipeline", task="matmul", designs=[PIPE], drawn_at=SCORED, scored_at=SCORED,
         make=lambda: (*pipeline_figure(), 440))
for _name, _variant, _shas, _names in OPERAND_FIGURES:
    register(_name, task="matmul", designs=_shas, drawn_at=SCORED, scored_at=SCORED,
             make=(lambda v, nm: lambda: _fit(lambda: operands_figure(v, nm)))(_variant, _names))
for _name, _shas, _make in (
        ("matmul-spacetime-broadcast", [WSB, WSB_EN], ws_broadcast_figure),
        ("matmul-spacetime-fifo", [TPU, TPU_CLR], tpu_figure),
        ("matmul-spacetime-mesh-late", [MESH_LATE], lambda: mesh_figure(False)),
        ("matmul-spacetime-mesh", [MESH], lambda: mesh_figure(True)),
        ("matmul-spacetime-timetable", [TTABLE], timetable_figure),
        ("matmul-spacetime-gemmini", [GEMMINI], gemmini_figure),
        ("matmul-cube-tree", [CUBE], lambda: cube_figure("tree")),
        ("matmul-cube-chain", [CUBE3, CUBE3_NL], lambda: cube_figure("chain")),
        ("matmul-pim-program", [PIM, PIM_MUL], pim_figure),
        ("matmul-handshake", [G1], handshake_figure)):
    register(_name, task="matmul", designs=_shas, drawn_at=SCORED, scored_at=SCORED,
             make=(lambda m: lambda: _fit(m))(_make))
for _entry, (_sha, _base, _changed, _lgd) in GEMM_ENTRIES.items():
    register(f"gemm-{_entry.replace('_', '-')}", task="gemm", designs=[_sha], drawn_at=GEMM_SCORED,
             scored_at=GEMM_SCORED, make=(lambda e: lambda: _fit(lambda: gemm_figure(e)))(_entry))
register("gemm-machine", task="gemm", designs=[GEMM_MACHINE], drawn_at=GEMM_SCORED, scored_at=GEMM_SCORED,
         make=lambda: _fit(lambda: gemm_figure("fip")))

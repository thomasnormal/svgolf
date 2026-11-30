"""The clocked tasks' figures beside matmul's: the sorter's insertion cells at work, and the arbiter's grant rotation;
the two task pages' timing diagrams (one transaction of the sorter's handshake, the arbiter's grant one cycle after
its request), both drawn from par's design; and the worked runs of two records that change par's state (the sorter
with one comparator per cell and unregistered outputs, the arbiter with no grant register).

Each figure is a cycle-by-cycle table or waveform from a model that restates the design's always_ff bodies on the
figure's own inputs; tests/site/test_figures.py simulates the design itself (Icarus Verilog) on the same inputs and
compares every value the figure shows.
"""

from . import register
from .svg import Drawing


# ---- the sorter's insertion-cell array (sorter_ins.sv of par's record 7b878f6d; sol1.sv of record 3b1ec4b1 has the
# same behaviour, its conditions tested in the other order, and is simulated against the same table)

SORTER_N, SORTER_W = 4, 4
SORTER_INPUTS = (5, 2, 9, 2)        # one duplicate: duplicates are kept
SORTER_EDGES = 9


def sorter_run(n, inputs, edges):
    """The registers after each clock edge after reset, the inputs on consecutive in_valid edges: sorter_ins.sv's
    cells (`if (in_valid) { if (in_data > data[k+1]) data[k] <= data[k+1]; else if (in_data > data[k]) data[k] <=
    in_data; } else data[k] <= data[k+1]`, the top cell taking in_data when it beats it and 0 when the input stops),
    the tokens (`tok[k] <= tok[k+1]; tok[N-1] <= in_valid`) and the registered output (`out_valid <= tok[0];
    out_data <= data[0]`). Returns [{"in": value or None, "cells": [cell 0 .. N-1], "how": ["in" | "down" | "hold"],
    "tok", "ov", "od"}] for edges 1..edges."""
    cells, tok, ov, od = [0] * n, [0] * n, 0, 0
    out = []
    for e in range(edges):
        x = inputs[e] if e < len(inputs) else None
        nc, how = cells[:], ["hold"] * n
        for k in range(n):
            up = cells[k + 1] if k + 1 < n else None
            if x is not None:
                if up is not None and x > up:
                    nc[k], how[k] = up, "down"
                elif x > cells[k]:
                    nc[k], how[k] = x, "in"
            else:
                nc[k], how[k] = (up if up is not None else 0), "down"
        ov, od = tok[0], cells[0]
        tok = tok[1:] + [1 if x is not None else 0]
        cells = nc
        out.append({"in": x, "cells": cells[:], "how": how, "tok": tok[:], "ov": ov, "od": od})
    return out


def sorter_figure():
    n = SORTER_N
    rows = sorter_run(n, SORTER_INPUTS, SORTER_EDGES)
    cw, ch, gap = 34, 22, 6
    x_in, x0 = 70, 120
    x_out = x0 + n * (cw + gap) + 22
    top = 46
    w = x_out + 70
    h = top + (len(rows) + 1) * (ch + gap) + 52
    d = Drawing(w, h)
    d.text(4, top - 14, "edge", "t-note")
    d.text(x_in, top - 14, "input", "t-note", "middle")
    d.text(x0 + (n * (cw + gap) - gap) / 2, top - 30, "cells (the top on the left)", "t-note", "middle")
    for k in range(n):
        d.text(x0 + (n - 1 - k) * (cw + gap) + cw / 2, top - 14, str(k), "t-note", "middle")
    d.text(x_out + 20, top - 14, "output", "t-note", "middle")

    def row(r, label, inp, cells, how, out):
        y = top + r * (ch + gap)
        d.text(4, y + 15, label, "t-mono")
        d.text(x_in, y + 15, "–" if inp is None else str(inp), "t-mono", "middle")
        for k in range(n):
            x = x0 + (n - 1 - k) * (cw + gap)
            cls = {"in": "b-hot", "down": "b-blue", "hold": "b"}[how[k]]
            d.rect(x, y, cw, ch, cls)
            d.text(x + cw / 2, y + 15, str(cells[k]), "t-mono" if cells[k] else "t-note", "middle")
        d.text(x_out + 20, y + 15, "–" if out is None else str(out), "t-hot" if out is not None else "t-mono",
               "middle")
    row(0, "reset", None, [0] * n, ["hold"] * n, None)
    for e, s in enumerate(rows, 1):
        row(e, str(e), s["in"], s["cells"], s["how"], s["od"] if s["ov"] else None)
    ly = h - 30
    d.rect(4, ly - 10, 12, 12, "b-hot")
    d.text(20, ly, "took the input", "t-note")
    d.rect(124, ly - 10, 12, 12, "b-blue")
    d.text(140, ly, "took the cell above (or 0 at the top)", "t-note")
    d.text(4, ly + 18, "A cell keeps its value when the input beats neither it nor the cell above.", "t-note")
    outs = [s["od"] for s in rows if s["ov"]]
    desc = (f"The insertion-cell sorter at N = {n}, W = {SORTER_W}, edge by edge after reset: the inputs "
            f"{', '.join(map(str, SORTER_INPUTS))} arrive on four consecutive edges. Each input goes to the cell where "
            "it belongs: the cells below that point take the value of the cell above them, the cells above it hold; "
            "so the cells stay in order, the largest at the top, the zeros of padding at the bottom. When the input "
            f"stops every cell takes the one above and the top takes 0, so the values leave through cell 0, "
            f"smallest first: the registered output shows {', '.join(map(str, outs))} on edges "
            f"{', '.join(str(e) for e, s in enumerate(rows, 1) if s['ov'])}.")
    return d, desc


# ---- the arbiter (rr_mask.sv of par's record d354b82f)

ARB_N = 4
ARB_REQS = (0b1111, 0b1111, 0b1111, 0b1111, 0b1111, 0b1011, 0b1011, 0b1011, 0b0100, 0b0000, 0b0101)


def arbiter_run(n, reqs):
    """rr_mask.sv after reset (gnt = 0, mask = all ones), one request vector per edge: `mreq = req & mask; pick =
    mreq != 0 ? lowest set bit of mreq : lowest set bit of req`; on the edge `gnt <= pick` and, when pick != 0,
    `mask <= ~((pick << 1) - 1)` (N bits). Returns [{"req", "mask" (before the edge), "gnt", "mask_after",
    "wrap"}]."""
    full = (1 << n) - 1
    mask = full
    out = []
    for r in reqs:
        mreq = r & mask
        x = mreq if mreq else r
        pick = x & (-x) & full
        nm = (~(((pick << 1) - 1) & full)) & full if pick else mask
        out.append({"req": r, "mask": mask, "gnt": pick, "mask_after": nm, "wrap": bool(r) and not mreq})
        mask = nm
    return out


def arbiter_figure():
    n = ARB_N
    rows = arbiter_run(n, ARB_REQS)
    sq, gap, rh = 16, 4, 24
    groups = (("requests", "req"), ("mask before", "mask"), ("grant after", "gnt"))
    gw = n * (sq + gap)
    x0 = 52
    xs = [x0 + k * (gw + 34) for k in range(len(groups))]
    top = 58
    w = xs[-1] + gw + 110
    h = top + len(rows) * rh + 64
    d = Drawing(w, h)
    d.text(4, top - 32, "edge", "t-note")
    for (title, _), x in zip(groups, xs):
        d.text(x, top - 32, title, "t-note")
        for c in range(n):
            d.text(x + (n - 1 - c) * (sq + gap) + sq / 2, top - 14, str(c), "t-note", "middle")
    for r, s in enumerate(rows):
        y = top + r * rh
        d.text(4, y + 12, str(r + 1), "t-mono")
        for (_, key), x in zip(groups, xs):
            v = s[key]
            for c in range(n):
                bx = x + (n - 1 - c) * (sq + gap)
                on = (v >> c) & 1
                cls = ("b-hot" if key == "gnt" else "b-blue" if key == "mask" else "b-soft") if on else "b"
                if key == "req" and on:
                    cls = "n"
                d.rect(bx, y, sq, sq, cls)
        g = s["gnt"]
        note = (f"client {g.bit_length() - 1}" if g else "none") + (" (wrap)" if s["wrap"] else "")
        d.text(xs[-1] + gw + 8, y + 12, note, "t-hot" if g else "t-note")
    d.text(4, h - 40, "Filled: a requesting client. Blue: the mask, the clients above the last grant.", "t-note")
    d.text(4, h - 24, "Accent: the grant. The lowest masked requester wins; with none, the lowest", "t-note")
    d.text(4, h - 8, "requester (the wrap).", "t-note")
    desc = (f"The round-robin arbiter at N = {n}, edge by edge after reset, clients 3 to 0 from left to right: the "
            "requests, the mask before the edge (the clients above the last grant) and the grant registered on the "
            "edge. With all four requesting the grant rotates 0, 1, 2, 3 and wraps to 0; when client 2 stops asking "
            "it is skipped; an edge with no request grants nothing and leaves the mask as it was.")
    return d, desc


# ---- timing diagrams (the task pages): one row per signal, one column per clock period

def wave_figure(rows, first, *, head="entry", notes=(), spans=(), label_w=78, cw=32, rh=24):
    """A timing diagram. `rows`: [(label, kind, values)], kind "clk", "bit" (each value 0, 1, or None: unknown or
    not claimed, drawn as a quiet band), "hot" (a bit row drawn in the accent) or "bus" (a value, or None).
    values[k] is what the signal shows in column k, the clock period of entry `first + k`: an input's value is that
    entry's, sampled by the rising edge that ends the column; an output's is the snapshot of the rising edge that
    starts it. `spans`: [(entry_a, entry_b, text)], a bracket under the rows from the edge that samples entry_a to
    the edge that samples entry_b. `notes`: lines of small text at the bottom."""
    cycles = len(rows[0][2]) if rows[0][1] != "clk" else len(rows[1][2])
    top = 30
    w = label_w + cycles * cw + 12
    h = top + len(rows) * rh + 8 + len(spans) * 30 + len(notes) * 16 + 6
    d = Drawing(w, h)
    x = lambda k: label_w + k * cw                                 # noqa: E731  (the left edge of column k)
    edge = lambda c: x(c - first + 1)                              # noqa: E731  (the edge that samples entry c)
    d.text(4, top - 10, head, "t-note")
    for k in range(cycles):
        d.text(x(k) + cw / 2, top - 10, str(first + k), "t-note", "middle")
    bottom = top + len(rows) * rh
    for k in range(cycles + 1):
        d.line(x(k), top - 4, x(k), bottom, "w-faint")
    for r, (label, kind, values) in enumerate(rows):
        y = top + r * rh
        d.text(4, y + rh / 2 + 4, label, "t-mono")
        hi, lo = y + 5, y + rh - 5
        if kind == "clk":
            pts = [(x(0), lo)]
            for k in range(cycles):
                pts += [(x(k), hi), (x(k) + cw / 2, hi), (x(k) + cw / 2, lo), (x(k + 1), lo)]
            d.poly(pts, "e")
            continue
        cls = "e-hot" if kind == "hot" else "e"
        prev = None
        for k, v in enumerate(values):
            if v is None:
                d.rect(x(k) + 1, hi, cw - 2, lo - hi, "b-soft")
                prev = None
                continue
            if kind == "bus":
                d.rect(x(k) + 2, hi, cw - 4, lo - hi, "b")
                d.text(x(k) + cw / 2, y + rh / 2 + 4, str(v), "t-mono", "middle")
                continue
            level = hi if v else lo
            if prev is not None and prev != level:
                d.line(x(k), hi, x(k), lo, cls)
            d.line(x(k), level, x(k + 1), level, cls)
            prev = level
    for i, (a, b, text) in enumerate(spans):
        y = bottom + 14 + i * 30
        xa, xb = edge(a), edge(b)
        d.line(xa, y - 6, xa, y + 4, "e-hot")
        d.line(xb, y - 6, xb, y + 4, "e-hot")
        d.line(xa, y, xb, y, "e-hot")
        d.text((xa + xb) / 2, y + 16, text, "t-hot", "middle")
    ny = bottom + 8 + len(spans) * 30
    for i, line in enumerate(notes):
        d.text(4, ny + 12 + i * 16, line, "t-note")
    return d


# the sorter's handshake at N = 4, W = 4, par's design: a reset entry, the start at entry 0, the values at entries 1
# to N; columns for the entries -1 .. 10 (the outputs through snapshot 9)
HS_FIRST, HS_LAST = -1, 10


def handshake_run(n, inputs):
    """par's sorter (`sorter_run`'s model) over one transaction: {entry c: (rst, start, in_valid, in_data)} for c in
    HS_FIRST .. HS_LAST and {snapshot c: (out_valid, out_data)} for c in HS_FIRST .. HS_LAST - 1 (None for a value
    no reset sets: out_data before the first output; every register but out_data is reset)."""
    ins = {c: (1 if c == HS_FIRST else 0, 1 if c == 0 else 0, 1 if 1 <= c <= n else 0,
               inputs[c - 1] if 1 <= c <= n else None) for c in range(HS_FIRST, HS_LAST + 1)}
    run = sorter_run(n, (None,) + tuple(inputs), HS_LAST)          # run[c]: after the edge that samples entry c
    outs = {HS_FIRST: (0, None)}
    seen = False
    for c in range(0, HS_LAST):
        s = run[c]
        seen = seen or bool(s["ov"])
        outs[c] = (s["ov"], s["od"] if seen else None)
    return ins, outs


def handshake_figure():
    n, w = SORTER_N, SORTER_W
    ins, outs = handshake_run(n, SORTER_INPUTS)
    entries = range(HS_FIRST, HS_LAST + 1)

    def out(c, i):                                    # column of entry c shows snapshot c - 1
        return outs[c - 1][i] if c - 1 in outs else None
    rows = [("clk", "clk", None),
            ("rst", "bit", [ins[c][0] for c in entries]),
            ("start", "bit", [ins[c][1] for c in entries]),
            ("in_valid", "bit", [ins[c][2] for c in entries]),
            ("in_data", "bus", [ins[c][3] for c in entries]),
            ("out_valid", "hot", [out(c, 0) for c in entries]),
            ("out_data", "bus", [out(c, 1) if out(c, 0) else None for c in entries])]
    last = max(c for c, (v, _) in outs.items() if v)
    lat = last
    d = wave_figure(rows, HS_FIRST, spans=[(0, last, f"2N = {lat} cycles to the last value")],
                    notes=["Column c: entry c, sampled by the rising edge at its right; an output column",
                           "shows the state after the edge at its left. Grey: not claimed (in_data off the",
                           "N valid entries, out_data while out_valid = 0) or before the reset."])
    vals = [v for c, (ov, v) in sorted(outs.items()) if ov]
    desc = (f"One transaction of the sorter's stream handshake, simulated on par's design at N = {n}, W = {w}: a "
            f"reset entry; start at entry 0; in_valid at entries 1 to {n} with the values "
            f"{', '.join(map(str, SORTER_INPUTS))} on in_data; out_valid at snapshots "
            f"{min(c for c, (v, _) in outs.items() if v)} to {last}, showing {', '.join(map(str, vals))} on out_data. "
            f"The last value is shown {lat} cycles after the edge that samples start: par's latency, 2N.")
    return d, desc


# the arbiter's timing at N = 4, par's design: a reset entry, then one request vector per entry
ARB_T_REQS = (0b0101, 0b0101, 0b0101, 0b1111, 0b1111, 0b0000, 0b0010, 0b0110)


def arbiter_timing_rows(n, reqs):
    """{entry c: req or None} for c = -1 (the reset entry, req not claimed) .. len(reqs), and {snapshot c: gnt} for
    c = -1 (the reset's 0) .. len(reqs) - 1, from `arbiter_run` (the grant decided at the edge that samples entry
    c)."""
    run = arbiter_run(n, reqs)
    req = {c: (reqs[c] if 0 <= c < len(reqs) else None) for c in range(-1, len(reqs) + 1)}
    gnt = {-1: 0, **{c: s["gnt"] for c, s in enumerate(run)}}
    return req, gnt


def arbiter_timing_figure():
    n = ARB_N
    req, gnt = arbiter_timing_rows(n, ARB_T_REQS)
    entries = sorted(req)
    rows = [("clk", "clk", None),
            ("rst", "bit", [1 if c == -1 else 0 for c in entries])]
    for i in range(n):
        rows.append((f"req[{i}]", "bit", [None if req[c] is None else (req[c] >> i) & 1 for c in entries]))
    for i in range(n):
        rows.append((f"gnt[{i}]", "hot", [None if c - 1 not in gnt else (gnt[c - 1] >> i) & 1 for c in entries]))
    d = wave_figure(rows, entries[0],
                    notes=["Column c: entry c, sampled by the rising edge at its right; gnt shows the",
                           "grant that edge decided for the whole next column. Grey: before the reset."])
    desc = (f"The arbiter's timing, simulated on par's design at N = {n}: a reset entry, then the requests "
            + ", ".join(format(r, f"0{n}b") for r in ARB_T_REQS) + " (client 3 first). Each request vector is "
            "sampled by a rising edge, and the grant that edge decides is on gnt for the whole next period: one "
            "client that asked, the lowest above the last grant, else the lowest that asked; nothing when no one "
            "asks.")
    return d, desc


# ---- a sorter with one comparator per cell and unregistered outputs (solution.sv of ember-stoat's record e23da644)

def onecmp_run(n, inputs, edges):
    """solution.sv of record e23da644 after a reset entry (in_valid = 0, in_data = 0), from power-up: the data flops
    have no reset (None: an unknown value), the tokens do. Per edge, inputs on consecutive in_valid edges and in_data
    = 0 on the others: `g[k] = in_valid && tok[k] && (in_data < data[k])`; cell k < N-1 takes
    `({W{!g[k+1]}} & data[k+1]) | ({W{g[k+1] && !g[k]}} & in_data) | ({W{g[k]}} & data[k])` and `tok[k+1]`; the top
    cell takes in_data unless g[N-1], its token in_valid; `out_valid = tok[0]`, `out_data = data[0]` (no register).
    Returns [{"in", "cells", "how" ("in" | "down" | "hold"), "tok", "ov", "od"}] for the reset edge then edges
    1..edges."""
    data, tok = [None] * n, [None] * n
    out = []
    for e in range(edges + 1):
        x = None if e == 0 else (inputs[e - 1] if e - 1 < len(inputs) else None)
        valid = x is not None and e > 0
        xin = x if valid else 0
        g = [bool(valid and tok[k] and data[k] is not None and xin < data[k]) for k in range(n)]
        nd, how = data[:], ["hold"] * n
        for k in range(n - 1):
            terms = [(not g[k + 1], data[k + 1], "down"), (g[k + 1] and not g[k], xin, "in"), (g[k], data[k], "hold")]
            picked = [(v, h) for on, v, h in terms if on]       # a term whose select is 0 adds 0, unknown or not
            if any(v is None for v, _ in picked):
                nd[k] = None
            else:
                nd[k] = 0
                for v, _ in picked:
                    nd[k] |= v
            how[k] = picked[0][1] if picked else "hold"
        if not g[n - 1]:
            nd[n - 1], how[n - 1] = xin, "in"
        ntok = [0] * n if e == 0 else tok[1:] + [1 if valid else 0]
        data, tok = nd, ntok
        out.append({"in": x if valid else None, "cells": data[:], "how": how, "tok": tok[:], "ov": tok[0],
                    "od": data[0]})
    return out


ONECMP_EDGES = 8


def onecmp_figure():
    n = SORTER_N
    rows = onecmp_run(n, SORTER_INPUTS, ONECMP_EDGES)
    cw, ch, gap = 34, 22, 6
    x_in, x0 = 70, 120
    x_out = x0 + n * (cw + gap) + 22
    top = 46
    w = x_out + 70
    h = top + len(rows) * (ch + gap) + 70
    d = Drawing(w, h)
    d.text(4, top - 14, "edge", "t-note")
    d.text(x_in, top - 14, "input", "t-note", "middle")
    d.text(x0 + (n * (cw + gap) - gap) / 2, top - 30, "cells (the top on the left)", "t-note", "middle")
    for k in range(n):
        d.text(x0 + (n - 1 - k) * (cw + gap) + cw / 2, top - 14, str(k), "t-note", "middle")
    d.text(x_out + 20, top - 14, "output", "t-note", "middle")
    for r, s in enumerate(rows):
        y = top + r * (ch + gap)
        d.text(4, y + 15, "reset" if r == 0 else str(r), "t-mono")
        d.text(x_in, y + 15, "–" if s["in"] is None else str(s["in"]), "t-mono", "middle")
        for k in range(n):
            x = x0 + (n - 1 - k) * (cw + gap)
            if not s["tok"][k]:
                d.rect(x, y, cw, ch, "b-soft")
                d.text(x + cw / 2, y + 15, "·", "t-note", "middle")
                continue
            d.rect(x, y, cw, ch, {"in": "b-hot", "down": "b-blue", "hold": "b"}[s["how"][k]])
            d.text(x + cw / 2, y + 15, str(s["cells"][k]), "t-mono", "middle")
        d.text(x_out + 20, y + 15, str(s["od"]) if s["ov"] else "–", "t-hot" if s["ov"] else "t-mono", "middle")
    ly = h - 48
    d.rect(4, ly - 10, 12, 12, "b-hot")
    d.text(20, ly, "took the input", "t-note")
    d.rect(124, ly - 10, 12, 12, "b-blue")
    d.text(140, ly, "took the cell above", "t-note")
    d.rect(4, ly + 8, 12, 12, "b-soft")
    d.text(20, ly + 18, "token 0: the cell's value is never read (its flops have no reset)", "t-note")
    d.text(4, ly + 36, "The output is cell 0 itself: no output register.", "t-note")
    outs = [(e, s["od"]) for e, s in enumerate(rows) if s["ov"]]
    desc = (f"The sorter with one comparator per cell at N = {n}, W = {SORTER_W}, edge by edge after a reset: the "
            f"inputs {', '.join(map(str, SORTER_INPUTS))} arrive on edges 1 to {len(SORTER_INPUTS)}. A token per "
            "cell marks the cells that hold a value; the others are shown empty, whatever their flops hold. Each "
            "input lands where it belongs, the cells below it taking the value above them; when the input stops "
            "every cell takes the one above, and cell 0, which is the output, shows "
            f"{', '.join(str(v) for _, v in outs)} on edges {', '.join(str(e) for e, _ in outs)}: one edge earlier "
            "than par's registered output.")
    return d, desc


# ---- an arbiter with no grant register (solution.sv of ember-stoat's record dab1abfe)

ARB_NG_REQS = (0b1111, 0b1111, 0b0000, 0b1111, 0b0110, 0b0110, 0b0110, 0b1001)


def nogrant_run(n, reqs):
    """solution.sv of record dab1abfe after reset (valid = 0, mask = 0): on the edge `valid <= req != 0` and
    `mask <= (req & mask) != 0 ? ~((req & mask) ^ ((req & mask) - 1)) : ~(req ^ (req - 1))` (N bits); the grant is
    decoded from the state, `gnt = ext[N:1] & ~ext[N-1:0]` with `ext = {valid, mask}`. Returns [{"req", "mask"
    (before the edge), "gnt" (decoded after it), "mask_after", "valid_after", "par" (par's grant on the same
    requests, `arbiter_run`)}]."""
    full = (1 << n) - 1
    valid, mask = 0, 0
    par = arbiter_run(n, reqs)
    out = []
    for r, p in zip(reqs, par):
        mr = r & mask
        x = mr if mr else r
        nm = (~(x ^ ((x - 1) & full))) & full
        nv = 1 if r else 0
        ext = (nv << n) | nm
        g = (ext >> 1) & ~ext & full
        out.append({"req": r, "mask": mask, "gnt": g, "mask_after": nm, "valid_after": nv, "par": p["gnt"]})
        valid, mask = nv, nm
    return out


def nogrant_figure():
    n = ARB_N
    rows = nogrant_run(n, ARB_NG_REQS)
    sq, gap, rh = 16, 4, 24
    groups = (("requests", "req"), ("mask before", "mask"), ("grant after", "gnt"))
    gw = n * (sq + gap)
    x0 = 52
    xs = [x0 + k * (gw + 34) for k in range(len(groups))]
    top = 58
    w = xs[-1] + gw + 196
    h = top + len(rows) * rh + 64
    d = Drawing(w, h)
    d.text(4, top - 32, "edge", "t-note")
    for (title, _), x in zip(groups, xs):
        d.text(x, top - 32, title, "t-note")
        for c in range(n):
            d.text(x + (n - 1 - c) * (sq + gap) + sq / 2, top - 14, str(c), "t-note", "middle")
    for r, s in enumerate(rows):
        y = top + r * rh
        d.text(4, y + 12, str(r + 1), "t-mono")
        for (_, key), x in zip(groups, xs):
            v = s[key]
            for c in range(n):
                on = (v >> c) & 1
                cls = ("b-hot" if key == "gnt" else "b-blue" if key == "mask" else "n") if on else "b"
                d.rect(x + (n - 1 - c) * (sq + gap), y, sq, sq, cls)
        g = s["gnt"]
        note = f"client {g.bit_length() - 1}" if g else "none"
        if s["par"] != g:
            note += f" (par: client {s['par'].bit_length() - 1})" if s["par"] else " (par: none)"
        d.text(xs[-1] + gw + 8, y + 12, note, "t-hot" if g else "t-note")
    d.text(4, h - 40, "Filled: a requesting client. Blue: the mask, the clients above the last grant.", "t-note")
    d.text(4, h - 24, "Accent: the grant, decoded from the mask and a valid flag. After an entry with", "t-note")
    d.text(4, h - 8, "no request the mask is cleared, so the next pick starts again from client 0.", "t-note")
    diff = [e for e, s in enumerate(rows, 1) if s["par"] != s["gnt"]]
    desc = (f"The arbiter with no grant register at N = {n}, edge by edge after reset, clients 3 to 0 from left to "
            "right: the requests, the mask before the edge and the grant after it, decoded from the registered "
            "state. With every client asking the grant rotates as par's does; the edge with no request clears the "
            f"mask, so on edge {diff[0]} the grant goes to client {rows[diff[0] - 1]['gnt'].bit_length() - 1} where "
            f"par's would go to client {rows[diff[0] - 1]['par'].bit_length() - 1}; after that the two agree again.")
    return d, desc


SORTER_INS = "2f51939328bf61aa1ec44097e954bdf7616a9341555683dbddb1e6b9b439f8e2"   # sorter_ins.sv (par), 7b878f6d
SORTER_SOL1 = "bb75dc83f25a2cbe8a99720416520ee7e7ae2980fb9078dbce0d36db6a71c928"  # sol1.sv, 3b1ec4b1
SORTER_ONECMP = "e79c076ee73dd8f1d31bffe26d56813fd5a2f1a020db467a97343ac133494148"  # solution.sv, e23da644 (ember-stoat)
RR_MASK = "f8b02272b7f264d935673b0fa5522fbfb877bdf2985b5c1ad27b861b3a5de784"      # rr_mask.sv (par), d354b82f
ARB_NOGRANT = "c66e248d8d06b628d52d46edbb969ddfb6e406248d9755f980da975659e91e88" # solution.sv, dab1abfe (ember-stoat)

register("sorter-insertion", task="sorter", designs=[SORTER_INS, SORTER_SOL1], drawn_at="N = 4, W = 4",
         scored_at="N = 8, W = 8", make=lambda: (*sorter_figure(), 330))
register("sorter-handshake", task="sorter", designs=[SORTER_INS], drawn_at="N = 4, W = 4",
         scored_at="N = 8, W = 8", make=lambda: (*handshake_figure(), 360))
register("sorter-onecmp", task="sorter", designs=[SORTER_ONECMP], drawn_at="N = 4, W = 4",
         scored_at="N = 8, W = 8", make=lambda: (*onecmp_figure(), 330))
register("arbiter-rotation", task="arbiter", designs=[RR_MASK], drawn_at="N = 4", scored_at="N = 8",
         make=lambda: (*arbiter_figure(), 380))
register("arbiter-timing", task="arbiter", designs=[RR_MASK], drawn_at="N = 4", scored_at="N = 8",
         make=lambda: (*arbiter_timing_figure(), 360))
register("arbiter-nogrant", task="arbiter", designs=[ARB_NOGRANT], drawn_at="N = 4", scored_at="N = 8",
         make=lambda: (*nogrant_figure(), 380))

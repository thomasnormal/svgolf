"""The figure of task gemm2 (site/content/tasks/gemm2.json `figures`): the one memory with its three regions in rows
behind one port, and the box an entry builds, drawn as par builds it (tasks/gemm2/reference/par.sv): what par keeps
on the chip, at the scored size."""
from . import register
from .svg import Drawing

GEMM2_SCORED = "LGE = 7, LGR = 5"     # LAT follows each entry's period
GEMM2_LGE, GEMM2_LGR = 7, 5
# par.sv of gemm2 (tasks/gemm2/reference/par.sv, made by reference/gen.py): the figure is drawn from its structure
GEMM2_PAR = "8c8d126af80a942c6873cf4c4c46eff89faaf1756b96ca63937955964f0e5695"


def gemm2_par_system(lge=GEMM2_LGE, lgr=GEMM2_LGR, lgc=2):
    """par's on-chip parts at E = 2^LGE (the generate bounds of par.sv): the activation buffer of a chunk (2^LGC E
    vectors of up to 32 segments, catalogue blocks of 1,024 x 64), the array's E x E cells and E rows of two
    accumulator blocks and an output stage, the staging ring (E/4 catalogue blocks)."""
    e = 1 << lge
    c = e << lgc
    return {"E": e, "R": 1 << lgr, "chunk": c, "abuf_blocks": max(1, c // 32) * (e // 4),
            "abuf_mib": c * 32 * 16 * e / 8 / 2 ** 20, "cells": e * e, "rows": e, "ring_blocks": e // 4}


def gemm2_figure():
    m = gemm2_par_system()
    w, h = 704, 380
    d = Drawing(w, h)

    def box(x, y, bw, bh, lines, cls="b", head=None):
        d.rect(x, y, bw, bh, cls)
        yy = y + 16
        if head:
            d.text(x + 6, yy, head, "t-head")
            yy += 15
        for ln in lines:
            d.text(x + 6, yy, ln, "t-note")
            yy += 14
    # the memory: three regions, each in rows
    d.rect(6, 26, 214, 348, "b-soft")
    d.text(14, 44, "the memory, off the chip", "t-head")
    d.text(14, 58, "free: not in the score", "t-note")
    regions = [("region 0: weights W", "N × N, signed; read", 72),
               ("region 1: activations X", "N × batch; read", 168),
               ("region 2: results Y", "N × batch; read and write", 264)]
    for head, note, y in regions:
        d.rect(16, y, 194, 86, "b")
        d.text(22, y + 16, head, "t-head")
        d.text(22, y + 30, note, "t-note")
        for k in range(4):                                  # rows of 2^LGR beats
            d.rect(22, y + 38 + 11 * k, 182, 8, "b-soft")
        d.text(204, y + 82, f"rows of {m['R']} beats", "t-note", "end")
    # the entry's box, under its parts and the port's arrows
    d.rect(328, 26, 370, 348, "b-soft")
    d.text(690, 44, "the entry (its area is scored)", "t-head", "end")
    d.text(690, 58, "as par builds it", "t-note", "end")
    # the port
    d.text(272, 44, "one port", "t-head", "middle")
    d.text(272, 58, "one burst at a time", "t-note", "middle")
    d.arrow(338, 96, 222, 96, "e")
    d.text(272, 90, "rq: row, count", "t-mono", "middle")
    d.arrow(222, 182, 338, 182, "e-hot")                    # the read beats: activations into the buffer ...
    d.text(272, 176, "rd beats", "t-mono", "middle")
    d.path([("M", 318, 182), ("V", 137), ("H", 494)], "e-hot")   # ... and weight tiles into the cells
    d.arrow(494, 137, 500, 137, "e-hot")
    d.arrow(326, 300, 222, 300, "e-blue")
    d.text(272, 294, "wd beats", "t-mono", "middle")
    d.text(272, 214, "40,000 ps to", "t-note", "middle")
    d.text(272, 228, "the first beat,", "t-note", "middle")
    d.text(272, 242, "1,875 ps a beat;", "t-note", "middle")
    d.text(272, 256, "taken as it comes", "t-note", "middle")
    # the entry: par's machine
    box(338, 70, 150, 54, ["job, bursts, one port"], "b", "control")
    box(338, 152, 150, 70, [f"a chunk of {m['chunk']} vectors,", f"{m['abuf_mib']:g} MiB: {m['abuf_blocks']} SRAM", "blocks"],
        "b", "activation buffer")
    box(500, 70, 188, 70, [f"{m['E']} × {m['E']} cells; a weight", "tile double-buffered in them"], "b", "array")
    box(500, 150, 188, 70, [f"{m['rows']} rows: sums in 2 SRAM", "blocks, an output stage"], "b", "sums")
    box(500, 230, 188, 70, ["a row block's results and", f"a part row: {m['ring_blocks']} SRAM blocks"], "b",
        "staging ring")
    d.arrow(488, 170, 500, 122, "e-blue")                   # the buffer's segments stream through the array
    d.arrow(594, 140, 594, 150, "e")
    d.arrow(594, 220, 594, 230, "e")
    d.path([("M", 500, 280), ("H", 420), ("V", 300), ("H", 330)], "e-blue")   # the ring's whole rows to the memory
    d.text(338, 330, "Everything in this box counts in the", "t-note")
    d.text(338, 344, "area; any other design keeps more or", "t-note")
    d.text(338, 358, "less on the chip and reads more or less.", "t-note")
    desc = (f"Task gemm2 at LGE = {GEMM2_LGE}, LGR = {GEMM2_LGR}: on the left the one memory, off the chip and free, with "
            "three regions in rows (the weights and the activations read only, the results read and written); in the "
            "middle its one port, a burst at a time, 40,000 ps to the first beat and 1,875 ps a beat; on the right the "
            f"entry as par builds it: its control, an activation buffer for a chunk of {m['chunk']} vectors "
            f"({m['abuf_mib']:g} MiB in {m['abuf_blocks']} SRAM blocks), the array of {m['E']} x {m['E']} cells with "
            "their sums and output stages, and a staging ring whose whole rows go back to the memory.")
    return d, desc


def _fit(make):
    d, desc = make()
    return d, desc, round(d.w * 0.85)


register("gemm2-memory", task="gemm2", designs=[GEMM2_PAR], drawn_at=GEMM2_SCORED, scored_at=GEMM2_SCORED,
         make=lambda: _fit(gemm2_figure))

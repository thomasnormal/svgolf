"""The tutorial task's figure (`_example`): par's design, band.sv, `assign y = a & b;`, one AND gate per bit.

The model is the assign itself, bit by bit; tests/site/test_figures.py checks it against the netlist Yosys elaborates
from the design (output bit i reads exactly a[i] and b[i]).
"""

from . import register
from .svg import Drawing

SCORED = "N = 16"
DRAWN = 4


def band(n):
    """band.sv, `assign y = a & b;`: output bit i is the AND of a[i] and b[i], [(i, [(name, bit) read])]."""
    return [(i, [("a", i), ("b", i)]) for i in range(n)]


def band_figure(n):
    cw, x0, top = 92, 20, 28
    w = x0 + n * cw + 4
    h = top + 150
    d = Drawing(w, h)
    for col, (i, reads) in enumerate(reversed(band(n))):
        cx = x0 + col * cw + cw / 2
        for k, (name, bit) in enumerate(reads):
            px = cx - 18 + 36 * k
            d.text(px, top, f"{name}[{bit}]", "t-mono", "middle")
            d.line(px, top + 6, px, top + 40, "e")
        d.rect(cx - 26, top + 40, 52, 40, "b-hot")
        d.text(cx, top + 66, "&", "t-head", "middle")
        d.arrow(cx, top + 80, cx, top + 106, "e")
        d.text(cx, top + 122, f"y[{i}]", "t-mono", "middle")
    d.text(4, h - 8, f"N = {n}: {n} gates side by side; every path is one gate.", "t-note")
    desc = (f"Par's design for the tutorial task at N = {n}: one two-input AND gate per bit, y[i] = a[i] AND b[i] for "
            f"i from {n - 1} down to 0. The gates share no input and no output, so the area is N gates and the "
            "critical path is a single gate, from any input bit to its output bit.")
    return d, desc


BAND = "69299388b006f49d94180cdf29fad24c02995b1f727e5ce458910e60c09816ff"   # band.sv (par), 11e7e503

register("example-band", task="_example", designs=[BAND], drawn_at=f"N = {DRAWN}", scored_at=SCORED,
         make=lambda: (*band_figure(DRAWN), None))

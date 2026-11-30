"""The fdivp task's figures: the radix-4 SRT divider's digit selection, the two quotient cores side by side, and the whole
datapath of par's divider and of the two records that change one part of it (D2's denormalizer, the Newton core).

The models restate the designs' constants and generate loops (quoted beside them); tests/site/test_figures.py
checks them against the designs: the selection by Yosys `eval` of the SRT design's own threshold and comparison
nets, the cores by the arithmetic cells of the netlists Yosys elaborates at binary16 (W = 5, P = 11).
"""

from . import register
from .svg import Drawing

SCORED = "W = 5, P = 11"

# fdivp_srt.sv's selection constants (Wally's mks2/mks1/mks0/mksm1 + 64), by the divisor's 3 bits after its leading
# one, da = 0..7 (the design's comment and its four ?: trees t2, t1, t0, tm)
THRESHOLDS = {
    2: (76, 78, 80, 81, 82, 84, 86, 87),
    1: (68, 68, 70, 70, 70, 72, 72, 72),
    0: (60, 60, 58, 58, 58, 56, 56, 56),
    -1: (51, 50, 48, 47, 46, 44, 42, 41),
}


def digit(yb, da):
    """The digit fdivp_srt.sv selects for the 7-bit estimate `yb` (sign bit flipped: yb - 64 is the estimate in
    eighths of the divisor's leading one) and the divisor bits `da`: `g2 = yb >= t2`, ..., `gm = yb >= tm`, and the
    multiple's priority chain `g2 ? 2 : g1 ? 1 : g0 ? 0 : gm ? -1 : -2`."""
    for q in (2, 1, 0, -1):
        if yb >= THRESHOLDS[q][da]:
            return q
    return -2


def selection_figure():
    left, top, cw, unit = 64, 24, 44, 40
    lo, hi = -3.5, 3.5
    w = left + 8 * cw + 70
    h = top + (hi - lo) * unit + 96
    d = Drawing(w, h)
    ys = lambda v: top + (hi - v) * unit                   # noqa: E731
    # the regions, column by column, from the design's thresholds
    for da in range(8):
        x = left + da * cw
        bounds = [hi] + [(THRESHOLDS[q][da] - 64) / 8 for q in (2, 1, 0, -1)] + [lo]
        for q, (b_hi, b_lo) in zip((2, 1, 0, -1, -2), zip(bounds, bounds[1:])):
            cls = {2: "b-on", 1: "b-soft", 0: None, -1: "b-soft", -2: "b-on"}[q]
            top_v, bot_v = min(b_hi, hi), max(b_lo, lo)
            if cls:
                d.rect(x, ys(top_v), cw, ys(bot_v) - ys(top_v), cls)
    # the thresholds as staircases
    for q in (2, 1, 0, -1):
        pts = []
        for da in range(8):
            v = (THRESHOLDS[q][da] - 64) / 8
            pts += [(left + da * cw, ys(v)), (left + (da + 1) * cw, ys(v))]
        d.poly(pts, "e-hot")
    # the digit labels in the middle column
    for q, v in ((2, 2.9), (1, 1.35), (0, 0.0), (-1, -1.35), (-2, -2.9)):
        d.text(left + 8 * cw + 8, ys(v) + 4, f"q = {q}", "t-head")
    # axes
    d.line(left, ys(lo), left + 8 * cw, ys(lo), "w")
    d.line(left, ys(lo), left, ys(hi), "w")
    for v in range(-3, 4):
        d.text(left - 6, ys(v) + 4, f"{v:+d}" if v else "0", "t-note", "end")
        d.line(left - 3, ys(v), left, ys(v), "w")
    for k in range(9):
        if k % 2 == 0:
            d.text(left + k * cw, ys(lo) + 16, f"{1 + k / 8:g}", "t-note", "middle")
    d.text(left + 4 * cw, ys(lo) + 34, "divisor d (its 3 bits after the leading one: 8 columns)", "t-note", "middle")
    d.text(4, top - 8, "remainder estimate (units of d's leading one)", "t-note")
    d.text(4, h - 24, "Accent: the design's four staircases of constants. At or above the top one", "t-note")
    d.text(4, h - 8, "the digit is 2; below the lowest, -2.", "t-note")
    desc = ("The radix-4 SRT digit selection of the divider: across, the divisor in [1, 2) in eight columns, one per "
            "value of its three bits after the leading one; up, the estimate of the partial remainder from the top "
            "bits of its carry-save form, in units of the divisor's leading one. Four staircases of constants, one value per "
            "column, split each column into the five digits 2, 1, 0, -1 and -2: an estimate at or above the top "
            "staircase gives 2, below the lowest -2. Choosing a digit takes an 8-bit estimate and four 7-bit "
            "comparisons with constants, never a full-width subtraction.")
    return d, desc


# ---- the two quotient cores at binary16

def cores(p):
    """fdivp.sv (par): `for (k = 0; k < P + 2; ...)`: step k compares and subtracts `rr[k] - nbx` on P + 1 bits and
    makes one quotient bit. fdivp_srt.sv: N = (P + 2) / 2 + 1 stages, `for (k = 0; k < N; ...)`: stage k adds the
    top 8 bits of the carry-save remainder (`es[k] = ws[k][P+5:P-2] + wc[k][P+5:P-2]`), compares the 7-bit estimate
    with four constants and makes one carry-save row (`sm`, `cy`) and one radix-4 digit, two quotient bits; then one
    adder of RW = P + 6 bits sums the remainder (`rs = ws[N] + wc[N]`) for the final correction and the sticky bit.
    Returns {"restoring": (steps, subtract width), "srt": (stages, estimate width, final adder width)}."""
    return {"restoring": (p + 2, p + 1), "srt": ((p + 2) // 2 + 1, 8, p + 6)}


def cores_figure(p):
    c = cores(p)
    steps, sw = c["restoring"]
    stages, ew, fw = c["srt"]
    bit = 30
    left, top = 12, 30
    w = left + max(steps, 2 * stages + 2) * bit + 24
    h = 250
    d = Drawing(w, h)
    y1, y2 = top + 22, top + 110
    d.text(left, top, f"restoring (par): {steps} steps, one quotient bit each", "t-head")
    for k in range(steps):
        x = left + k * bit
        d.rect(x + 1, y1, bit - 2, 30, "b")
        d.text(x + bit / 2, y1 + 19, "1", "t-mono", "middle")
        if k:
            d.line(x - 1, y1 + 15, x + 1, y1 + 15, "e")
    d.text(left, y1 + 48, f"each step: a {sw}-bit compare and a {sw}-bit subtraction, whose borrow ripples through "
           f"all {sw} bits", "t-note")
    d.text(left, y2 - 8, f"radix-4 SRT (the record): {stages} stages, two quotient bits each", "t-head")
    for k in range(stages):
        x = left + 2 * k * bit
        d.rect(x + 1, y2 + 14, 2 * bit - 2, 30, "b-hot")
        d.text(x + bit, y2 + 33, "2", "t-mono", "middle")
    x = left + 2 * stages * bit + 6
    d.rect(x, y2 + 14, 2 * bit - 8, 30, "b-blue")
    d.text(x + bit - 4, y2 + 33, "+", "t-head", "middle")
    d.text(left, y2 + 62, f"each stage: an {ew}-bit estimate add, four compares with constants and a carry-save row",
           "t-note")
    d.text(left, y2 + 78, "(no carry chain across the remainder); blue: one adder at the end, "
           f"{fw} bits, sums the", "t-note")
    d.text(left, y2 + 94, "remainder for the last correction and the sticky bit", "t-note")
    desc = (f"The two quotient cores at W = 5, P = {p}, drawn by the quotient bits they make. Par's restoring core "
            f"is {steps} steps in series, each a {sw}-bit comparison and subtraction making one quotient bit. The "
            f"SRT core is {stages} stages in series, each making a radix-4 digit, two bits, from an {ew}-bit "
            f"estimate addition, four comparisons with constants and a carry-save row with no carry chain; one "
            f"{fw}-bit adder at the end sums the carry-save remainder.")
    return d, desc


# ---- the whole datapath of par's divider and of the two records that keep it but one part

def clog2(x):
    """SystemVerilog's $clog2 for x >= 1."""
    return (x - 1).bit_length()


def datapath(variant, w, p):
    """What each part of a divider's datapath is, from its generate loops and widths (quoted from the designs):
    `norm`: the normalizer's one-bit stages per operand, `for (i = 0; i < P - 1; ...) begin : norm` (all three);
    `core`: ("restoring", P + 2 steps, `for (k = 0; k < P + 2; ...) begin : div`: fdivp.sv, fdivp_d2.sv) or
    ("newton", NI steps, `NI = $clog2((P + 9) / 8) + 1`, `for (k = 0; k < NI; ...) begin : newton`:
    fdivp_newton.sv); `qq`: the quotient's P + 2 bits; `qm`: the normalized quotient's P + 1 bits; `ew`: the
    exponent's width EW = W + P + 1; `den`: ("shift", 1), one run-time shifter `qs = qm >> dsh` (fdivp.sv,
    fdivp_newton.sv), or ("chain", P + 1), `for (j = 0; j < P + 1; ...) begin : den`, one-bit stages
    (fdivp_d2.sv)."""
    core = ("newton", clog2((p + 9) // 8) + 1) if variant == "newton" else ("restoring", p + 2)
    den = ("chain", p + 1) if variant == "d2" else ("shift", 1)
    return {"norm": p - 1, "core": core, "qq": p + 2, "qm": p + 1, "ew": w + p + 1, "den": den}


def datapath_figure(variant, w, p):
    m = datapath(variant, w, p)
    W_ = 600
    lx, lw = 12, 380                       # the significand path
    rx = lx + lw + 44                      # the exponent path
    rw = W_ - 12 - rx
    d = Drawing(W_, 10)
    y = [14]

    def box(x, bw, lines, cls="b"):
        bh = 10 + 15 * len(lines)
        d.rect(x, y[0], bw, bh, cls)
        for i, text in enumerate(lines):
            d.text(x + 8, y[0] + 18 + 15 * i, text, "t-lab")
        return bh

    def stages(x, yy, n, cls, label, size=18, step=24):
        for k in range(n):
            d.rect(x + k * step, yy, size, size, cls)
            if label:
                d.text(x + k * step + size / 2, yy + 13, label, "t-mono", "middle")

    def down():
        d.arrow(lx + 40, y[0], lx + 40, y[0] + 14, "e")
        y[0] += 14

    # the inputs, then unpack and classify
    for dx, name in ((-60, "a"), (60, "b")):
        d.text(lx + lw / 2 + dx, y[0] + 4, f"{name} ({w + p} bits)", "t-mono", "middle")
        d.arrow(lx + lw / 2 + dx, y[0] + 10, lx + lw / 2 + dx, y[0] + 24, "e")
    y[0] += 24
    top_classify = y[0]
    y[0] += box(lx, W_ - 24, ["unpack and classify: the sign, and which operand is NaN, infinite or zero"])
    down()
    # the normalizers; their shift counts go right, into the exponent
    taps = []
    for k, name in enumerate(("a", "b")):
        bh = 46
        d.rect(lx, y[0], lw, bh, "b")
        d.text(lx + 8, y[0] + 16, f"normalize {name}: P − 1 = {m['norm']} one-bit stages, counting shifts", "t-lab")
        stages(lx + 8, y[0] + 22, m["norm"], "b", "")
        tx = rx + 24 + 40 * k
        d.line(lx + lw, y[0] + bh / 2, tx, y[0] + bh / 2, "e")
        taps.append((tx, y[0] + bh / 2, f"y{name}"))
        y[0] += bh + 6
    y[0] -= 6
    down()
    # the quotient core
    kind, steps = m["core"]
    core_y = y[0]
    if kind == "restoring":
        bh = 62
        d.rect(lx, y[0], lw, bh, "b-hot")
        d.text(lx + 8, y[0] + 16, f"divide: P + 2 = {steps} restoring steps in series, each", "t-lab")
        d.text(lx + 8, y[0] + 31, "a comparison and a subtraction making one quotient bit", "t-lab")
        stages(lx + 8, y[0] + 38, steps, "b", "1")
    else:
        bh = 92
        d.rect(lx, y[0], lw, bh, "b-hot")
        d.text(lx + 8, y[0] + 16, "reciprocal r0 = 45/32 − 15/32 · d (no table, no multiplier),", "t-lab")
        d.text(lx + 8, y[0] + 31, f"NI = {steps} Newton steps r ← r · (2 − d · r), two products each:", "t-lab")
        stages(lx + 8, y[0] + 38, steps, "b", "×2", size=26, step=34)
        d.text(lx + 8, y[0] + 80, "estimate qf = (ma · r) >> (F − 2), corrected by 0, 1 or 2", "t-lab")
    y[0] += bh
    d.text(lx + 48, y[0] + 11, f"the quotient qq ({m['qq']} bits) and a sticky bit", "t-note")
    down()
    # quotient normalization; adj goes right, into the exponent
    qn_y = y[0]
    h = box(lx, lw, [f"normalize the quotient: adj = ~qq[P+1], qm ({m['qm']} bits)"])
    y[0] += h
    down()
    # the exponent box, from the core's top to the denormalizer's bottom
    ex_top = core_y
    lines = ([f"exponent, {m['ew']} bits:", "E = ya − yb", "  + emax − adj;", "overflow ovf,", "shift dsh"]
             if variant != "d2" else
             [f"exponent, {m['ew']} bits,", "offset by 2^(W+P):", "ya − yb + emax", "  + offset − adj;", "ovf, nrm"])
    for tx, ty, label in taps:
        d.arrow(tx, ty, tx, ex_top, "e-blue")
        d.text(tx + 4, ty - 4, label, "t-mono")
    d.arrow(lx + lw, qn_y + h / 2, rx, qn_y + h / 2, "e")
    d.text(lx + lw + 4, qn_y + h / 2 - 5, "adj", "t-mono")
    # denormalize
    dk, dn = m["den"]
    den_y = y[0]
    if dk == "chain":
        bh = 62
        d.rect(lx, y[0], lw, bh, "b")
        d.text(lx + 8, y[0] + 16, f"denormalize: P + 1 = {dn} one-bit stages, each shifting right", "t-lab")
        d.text(lx + 8, y[0] + 31, "while the exponent is below 1; the sticky bit collects", "t-lab")
        stages(lx + 8, y[0] + 38, dn, "b-blue", "")
    else:
        bh = box(lx, lw, ["denormalize: qs = qm >> dsh, one shifter;", "sticky when (qs << dsh) != qm"])
    d.arrow(rx, den_y + bh / 2, lx + lw, den_y + bh / 2, "e")
    d.text(lx + lw + 4, den_y + bh / 2 - 5, "dsh" if variant != "d2" else "eoff", "t-mono")
    y[0] += bh
    ex_bottom = y[0]
    d.rect(rx, ex_top, rw, ex_bottom - ex_top, "b-blue")
    for i, t in enumerate(lines):
        d.text(rx + 8, ex_top + 18 + 15 * i, t, "t-lab")
    down()
    # round, with the exponent field from the exponent box
    h = box(lx, lw, ["round to nearest, ties to even: add the increment to",
                     "{exponent, fraction}, so a carry moves the exponent up"])
    d.line(rx + 24, ex_bottom, rx + 24, y[0] + h / 2, "e")
    d.arrow(rx + 24, y[0] + h / 2, lx + lw, y[0] + h / 2, "e")
    y[0] += h
    down()
    out = ("output: a priority multiplexer over four words, NaN, inf, zero, inf on overflow, else finite"
           if variant == "d2" else "output: the fields by case, NaN > inf > zero > overflow > finite")
    out_y = y[0]
    h = box(lx, W_ - 24, [out])
    d.line(W_ - 18, top_classify + 25, W_ - 18, out_y, "e-dash")
    d.text(W_ - 22, out_y - 6, "NaN, inf, zero", "t-note", "end")
    y[0] += h
    down()
    d.text(lx + 40, y[0] + 12, f"q ({w + p} bits)", "t-mono", "middle")
    y[0] += 22
    d.text(lx, y[0] + 12, "Accent: the quotient core. Blue: the exponent path. Dashed: the special cases.", "t-note")
    d.h = y[0] + 22
    core_words = (f"P + 2 = {steps} restoring steps in series, each a comparison and a subtraction making one "
                  "quotient bit" if kind == "restoring" else
                  f"a reciprocal estimate 45/32 − 15/32 · d, NI = {steps} Newton steps of two products each, the "
                  "quotient estimate and an exact correction by 0, 1 or 2")
    den_words = (f"a chain of P + 1 = {dn} one-bit right shifts that collects the sticky bit" if dk == "chain" else
                 "one run-time right shift by dsh with a sticky test")
    desc = (f"The divider's datapath at W = {w}, P = {p}, top to bottom: unpack and classify the operands; normalize "
            f"each significand in P − 1 = {m['norm']} one-bit stages, counting the shifts; the quotient core, "
            f"{core_words}, giving a {m['qq']}-bit quotient and a sticky bit; normalize the quotient to {m['qm']} "
            f"bits; beside them the {m['ew']}-bit exponent from the shift counts and the adjustment; denormalize "
            f"with {den_words}; round to nearest even by an increment on the exponent and fraction together; and "
            "choose the output by the special cases.")
    return d, desc


SRT = "8f051dea23f6ec7a652e104c8db81b2aac1ab5d803e79c40bfbc70bb15341c60"     # fdivp_srt.sv, 9aa52640
RESTORING = "6accce8480176a433638ac74ce597a3310aef2a72d2439f90f2abb7a16b72310"   # fdivp.sv (par), f5a6045c
D2 = "153248f45ba3bb7ef4b55e0bfe6c391cee0dd429f71e3c1500715775b06dae0e"      # fdivp_d2.sv, 3828e5cf (loamstep)
NEWTON = "c43cb22fa8ddedf799a46dab975e9d5759d2c9b8b43c320291a0015b9fc21128"  # fdivp_newton.sv, a96bea0f (tidereckon)

register("fdivp-srt-selection", task="fdivp", designs=[SRT], drawn_at=SCORED, scored_at=SCORED,
         make=lambda: (*selection_figure(), 360))
register("fdivp-cores", task="fdivp", designs=[SRT, RESTORING], drawn_at=SCORED, scored_at=SCORED,
         make=lambda: (*cores_figure(11), 420))
register("fdivp-datapath", task="fdivp", designs=[RESTORING], drawn_at=SCORED, scored_at=SCORED,
         make=lambda: (*datapath_figure("par", 5, 11), 440))
register("fdivp-datapath-d2", task="fdivp", designs=[D2], drawn_at=SCORED, scored_at=SCORED,
         make=lambda: (*datapath_figure("d2", 5, 11), 440))
register("fdivp-datapath-newton", task="fdivp", designs=[NEWTON], drawn_at=SCORED, scored_at=SCORED,
         make=lambda: (*datapath_figure("newton", 5, 11), 440))

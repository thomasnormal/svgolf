"""The aes_sbox task's figures: the layers of Boyar and Peralta's two S-box circuits, the 113-gate one (sbox_bp.sv, a
reference design of the task) and the depth-16 one of 125 gates (sbox_bp_d16.sv).

Both circuits are flat netlists of one-bit XOR, XNOR and AND assigns, and both have the same shape: a linear layer
of XORs over the input bits, a nonlinear middle, a layer of ANDs at the end of the nonlinear part, and a linear layer
of XORs into the outputs. The model below states, per circuit, how many gates of each kind each layer has and how
many signals cross between them; the layers are defined from the netlist alone (a gate is in the first layer when no
AND is in its fan-in cone, in the last AND layer when it is an AND with no AND in its fan-out cone, in the last
linear layer when it is not an AND, has an AND in its fan-in and none in its fan-out, and in the middle otherwise),
and tests/site/test_figures.py computes every number from the netlist Yosys elaborates from each design.
"""

from . import register
from .svg import Drawing

SCORED = "8 bits"           # the task has one fixed size (its records' scoring point is empty)

# per circuit: the gates of each layer by kind, and the signals that cross between layers: `top_mid` first-layer
# outputs read by the middle, `top_and` read by the last AND layer, `mid_and` middle outputs read by the AND layer,
# `x_direct` the input bits read past the first layer (by the middle and by the AND layer alike)
LAYERS = {
    "bp113": {"top": {"xor": 23}, "mid": {"and": 14, "xor": 30}, "and": {"and": 18},
              "bot": {"xor": 24, "xnor": 4}, "top_mid": 21, "top_and": 17, "mid_and": 9, "x_direct": ("x[0]",)},
    "bp_d16": {"top": {"xor": 27}, "mid": {"and": 16, "xor": 29}, "and": {"and": 18},
               "bot": {"xor": 31, "xnor": 4}, "top_mid": 21, "top_and": 17, "mid_and": 9, "x_direct": ("x[0]",)},
}
TITLES = {"bp113": "Boyar and Peralta's 113-gate circuit", "bp_d16": "Boyar and Peralta's depth-16 circuit"}


def gates(layer):
    return sum(layer.values())


def words(layer):
    """'14 AND, 30 XOR' in the order AND, XOR, XNOR."""
    return ", ".join(f"{layer[k]} {k.upper()}" for k in ("and", "xor", "xnor") if layer.get(k))


def layers_figure(name):
    m = LAYERS[name]
    W_, bx, bw = 500, 40, 290
    rx = bx + bw + 30                       # the side lane: the first layer's signals into the AND layer
    d = Drawing(W_, 10)
    y = 16
    total = sum(gates(m[k]) for k in ("top", "mid", "and", "bot"))
    d.text(bx + bw / 2, y, "x (8 bits)", "t-mono", "middle")
    xd = ", ".join(m["x_direct"])

    def block(y, title, sub, cls):
        d.rect(bx, y, bw, 44, cls)
        d.text(bx + bw / 2, y + 18, title, "t-head", "middle")
        d.text(bx + bw / 2, y + 35, sub, "t-lab", "middle")
        return y + 44

    def wire(y, label):
        d.arrow(bx + bw / 2, y, bx + bw / 2, y + 30, "e")
        d.text(bx + bw / 2 + 8, y + 19, label, "t-note")
        return y + 30

    d.arrow(bx + bw / 2, y + 6, bx + bw / 2, y + 30, "e")
    y += 30
    top_y = y
    y = block(y, "linear layer", words(m["top"]), "b-blue")
    y = wire(y, f"{m['top_mid']} signals and {xd}")
    y = block(y, "nonlinear middle", words(m["mid"]), "b")
    y = wire(y, f"{m['mid_and']} signals")
    and_y = y
    y = block(y, f"AND layer, {m['and']['and']} AND", f"a middle signal times a first-layer one or {xd}", "b-hot")
    y = wire(y, f"{m['and']['and']} products")
    y = block(y, "linear layer", words(m["bot"]), "b-blue")
    d.arrow(bx + bw / 2, y, bx + bw / 2, y + 24, "e")
    d.text(bx + bw / 2, y + 38, "y (8 bits)", "t-mono", "middle")
    y += 62
    # the side lane: first-layer signals straight into the AND layer
    d.line(bx + bw, top_y + 22, rx, top_y + 22, "e-hot")
    d.line(rx, top_y + 22, rx, and_y + 22, "e-hot")
    d.arrow(rx, and_y + 22, bx + bw, and_y + 22, "e-hot")
    d.text(rx + 8, (top_y + and_y) / 2 + 4, f"{m['top_and']} signals", "t-hot")
    d.text(rx + 8, (top_y + and_y) / 2 + 20, f"and {xd}", "t-hot")
    d.text(4, y + 4, f"{total} gates in all; XNOR is written a ^ b ^ 1'b1. Each AND of the last layer reads", "t-note")
    d.text(4, y + 20, "one middle signal and one signal of the first layer (accent), or an input bit.", "t-note")
    d.h = y + 30
    desc = (f"{TITLES[name]} drawn by layers, from the input x at the top to the output y at the bottom: a linear "
            f"layer of {words(m['top'])} gates over the eight input bits; a nonlinear middle of {words(m['mid'])} "
            f"gates reading {m['top_mid']} of its signals and {xd}; a layer of {m['and']['and']} AND gates, each "
            f"multiplying one of the middle's {m['mid_and']} output signals by one of {m['top_and']} first-layer "
            f"signals or {xd}; and a linear layer of {words(m['bot'])} gates that folds the {m['and']['and']} "
            "products into the eight outputs. All the nonlinear work sits between the two linear layers.")
    return d, desc


BP113 = "7296ab636b661b2a391fd69d059da0d337571d6b82b42f883f8389c2c02b11ac"   # sbox_bp.sv, 8fae1842 (tarnlattice)
BP_D16 = "dfe26b83d68a2d83eabe6a42568dbf3ffa3125730ae19cd49cfb4b8d66bcbc14"  # sbox_bp_d16.sv, 8c3af934 (gorsecipher)

register("aes-sbox-bp-layers", task="aes_sbox", designs=[BP113], drawn_at=SCORED, scored_at=SCORED,
         make=lambda: (*layers_figure("bp113"), 360))
register("aes-sbox-bp16-layers", task="aes_sbox", designs=[BP_D16], drawn_at=SCORED, scored_at=SCORED,
         make=lambda: (*layers_figure("bp_d16"), 360))

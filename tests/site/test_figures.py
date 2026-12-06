"""The figures of the writeups (decided 2026-11-16, site/figs): the figure block, the generators, and each figure
checked against its design.

    python3.12 svgolf/tests/site/test_figures.py

THE CHECKS AGAINST THE DESIGNS. A figure is drawn from a model that restates its design's index formulas; these
tests compare every model with the design itself:
  * combinational figures (add, mul, clmul): the design is elaborated by Yosys at the drawn size (read_verilog -sv,
    hierarchy -chparam, proc, opt_clean: no synthesis, so each assign is still its own cells), and for every signal
    bit the figure draws, the set of named signal bits its gates read (`Netlist.reads`) must be the model's, a
    pass-through the same net;
  * clocked figures (sorter, arbiter, matmul): the design is simulated by Icarus Verilog on the figure's own inputs
    (matmul: random matrices at the scoring point), and every value the figure shows, edge by edge, must be the
    simulation's;
  * fdivp: Yosys `eval` of the SRT design's own threshold and comparison nets for every divisor column and estimate,
    and the arithmetic cells of both cores' elaborated netlists; the datapaths (2026-11-30): each part's stage count
    and width counted in the netlists of par's, D2's and the Newton design;
  * aes_sbox (2026-11-30): the layers of both Boyar-Peralta netlists, every gate placed by the ANDs in its fan-in and
    fan-out cones, and the signals between the layers counted; the tutorial: which input bits each output bit reads.
Those tests skip without yosys, iverilog and vvp (as test_schematics.py does without its tools); the rest needs no
tool: the figure block, determinism, the registry against the records, and a property of each model.
"""

import contextlib
import hashlib
import io
import json
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
SVGOLF = os.path.dirname(os.path.dirname(HERE))
SITE = os.path.join(SVGOLF, "site")
DATA = os.path.join(SVGOLF, "leaderboard", "data")
WRITEUPS = os.path.join(SVGOLF, "leaderboard", "writeups")
sys.path.insert(0, SITE)
sys.dont_write_bytecode = True

import figs                                        # noqa: E402
import html                                        # noqa: E402
import md                                          # noqa: E402
import safehtml                                    # noqa: E402
import writeup                                     # noqa: E402
from figs import adders, clmul, clocked, divider, example, gemm, matmul, multipliers, sbox   # noqa: E402


def records():
    out = []
    for task in sorted(os.listdir(DATA)):
        d = os.path.join(DATA, task)
        if not os.path.isdir(d):
            continue
        for name in sorted(os.listdir(d)):
            if name.endswith(".json"):
                with open(os.path.join(d, name), encoding="utf-8") as fh:
                    out.append(json.load(fh))
    return out


RECORDS = records()


def explore_entries():
    """The entries of the exploration boards (leaderboard/explore/<task>.json): {sv sha256: (task, scoring point,
    the design file)}. A figure of an exploration task is drawn from an entry's design (2026-11-30, gemm)."""
    out = {}
    d = os.path.join(SVGOLF, "leaderboard", "explore")
    for name in sorted(os.listdir(d)):
        # (entered.json beside the boards: when each entry entered its board, exploreboard.py `dates_path`)
        if name.endswith(".json") and name != "entered.json":
            with open(os.path.join(d, name), encoding="utf-8") as fh:
                board = json.load(fh)
            with open(os.path.join(SVGOLF, "tasks", board["task"], "task.json"), encoding="utf-8") as fh:
                task = json.load(fh)
            params = (task.get("scoring") or {}).get("params")
            if params is None:
                continue
            for e in board["entries"]:
                out[e["sv_sha256"]] = (board["task"], params, os.path.join(SVGOLF, e["sv"]))
    return out


EXPLORE = explore_entries()


def baselines():
    """The baselines of tests/expected.json: {sv sha256: (task, scoring point, the design file, stem)}. A figure may be
    drawn from a baseline's design for its writeup (2026-12-01, site/content/baselines/<task>/<stem>.html)."""
    import hashlib
    with open(os.path.join(SVGOLF, "tests", "expected.json"), encoding="utf-8") as fh:
        tasks = json.load(fh)["tasks"]
    out = {}
    for t, e in sorted(tasks.items()):
        for stem, b in sorted((e.get("baselines") or {}).items()):
            path = os.path.join(SVGOLF, "tests", t, b.get("sv", f"baselines/{stem}.sv"))
            with open(path, "rb") as fh:
                sha = hashlib.sha256(fh.read()).hexdigest()
            with open(os.path.join(SVGOLF, "tasks", t, "task.json"), encoding="utf-8") as fh:
                params = json.load(fh)["scoring"]["params"]
            out[sha] = (t, params, path, stem)
    return out


BASELINES = baselines()
BASELINE_WRITEUPS = os.path.join(SITE, "content", "baselines")


def design_path(sha):
    """The design file (in leaderboard/data/) whose sha256 is `sha`."""
    for r in RECORDS:
        if r["files"]["sv"]["sha256"] == sha:
            return os.path.join(DATA, r["task"], r["record_hash"] + ".sv")
    raise KeyError(sha)


def point(text):
    """{"N": 16} of "N = 16"; {"N": 4, "W": 8, "AccW": 32} of "N = 4, W = 8, AccW = 32"."""
    return {k: int(v) for k, v in re.findall(r"(\w+) = (\d+)", text)}


def missing(*exes):
    gone = [e for e in exes if not (yosys_cmd() if e == "yosys" else shutil.which(e))]
    return f"needs {', '.join(gone)}" if gone else ""


_YOSYS = []


def yosys_cmd():
    """The flow's Yosys as score.py runs it (the rating build, score/yosys_wasm.py, unless $SVGOLF_YOSYS names
    another), or None where it cannot run."""
    if not _YOSYS:
        sys.path.insert(0, os.path.join(SVGOLF, "score"))
        import score
        _YOSYS.append(None if score.yosys_missing() else score.yosys_argv(score.yosys_bin()))
    return _YOSYS[0]


def block(name, alt="Alt text.", caption="A caption."):
    """A writeup's figure the site draws (HTML since 2026-11-16): `alt` plain text, `caption` HTML."""
    return f'<figure data-figure="{name}" data-alt="{html.escape(alt)}">\n<figcaption>{caption}</figcaption>\n</figure>'


FIGURE_NAME = re.compile(r'<figure data-figure="([^"]+)"')


# ---------------------------------------------------------------------------------------------------------------
# the figure block and the registry (no tools)

class FigureBlockTest(unittest.TestCase):
    def render(self, body, **kw):
        return writeup.render(f"<h1>T</h1>\n\n<p>Text.</p>\n\n{body}\n", source="w.html", **kw)[1]

    def test_a_block_is_a_figure_with_its_caption_and_credit(self):
        fig = figs.get("add-kogge-stone")
        h = self.render(block("add-kogge-stone", "The graph & its <nodes>.", 'Every carry, <code>g</code> and <a href='
                              '"https://example.org/x">a link</a>.'), design_sha256=fig.designs[0],
                        rules_href="../../../rules.html#f")
        self.assertRegex(h, r'<figure class="wfig" id="writeup-figure-1"><div class="wfig-box"><svg class="wfig-svg" ')
        self.assertIn('<title id="writeup-figure-1-t">The graph &amp; its &lt;nodes&gt;.</title>', h)
        self.assertIn('aria-labelledby="writeup-figure-1-t writeup-figure-1-d"', h)
        self.assertIn('<span class="wfig-n">Figure 1.</span> Every carry, <code>g</code> and '
                      '<a rel="nofollow ugc noopener" href="https://example.org/x">a link</a>.', h)
        self.assertIn("Drawn at N = 8; the record is scored at N = 16. Figure by the maintainers, generated from the "
                      'design (<a href="../../../rules.html#f">how</a>).</span></figcaption></figure>', h)

    def test_figures_are_numbered_and_ids_stay_unique(self):
        h = self.render("<h2>Figure 1</h2>\n\n" + block("add-ripple") + "\n\n" + block("add-ripple"))
        ids = re.findall(r'\bid="([^"]+)"', h)
        self.assertEqual(len(ids), len(set(ids)), ids)
        self.assertEqual(h.count('<span class="wfig-n">Figure 2.</span>'), 1)

    def test_what_a_block_refuses(self):
        good = figs.get("add-kogge-stone").designs[0]
        ks = "add-kogge-stone"
        for body, why in ((block("no-such-figure"), "no figure is named"),
                          (f'<figure data-figure="{ks}" data-alt="a"></figure>', "holds one <figcaption>"),
                          (f'<figure data-figure="{ks}"><figcaption>c</figcaption></figure>', "both data-figure"),
                          (f'<figure data-figure="{ks}" data-alt="a" src="x.svg"><figcaption>c</figcaption></figure>',
                           "the attribute src is not allowed"),
                          (f'<figure data-figure="{ks}" data-figure="{ks}" data-alt="a"><figcaption>c</figcaption>'
                           "</figure>", "twice"),
                          (f'<figure data-figure="{ks}" data-alt="a"><svg onload=alert(1)></svg><figcaption>c'
                           "</figcaption></figure>", "the attribute onload is not allowed"),
                          (block(ks, caption="x" * 301), "over 300"),
                          (block(ks, alt="x" * 301), "over 300"),
                          (block(ks, caption='<img src="https://example.org/i.png">'), "<img> is not allowed")):
            with self.subTest(why=why):
                with self.assertRaisesRegex(safehtml.HtmlError, re.escape(why)):
                    self.render(body, design_sha256=good)
        with self.assertRaisesRegex(safehtml.HtmlError, "another design"):
            self.render(block("add-ripple"), design_sha256=good)          # the Kogge-Stone record: not its figure

    def test_nothing_a_writer_types_becomes_markup(self):
        h = self.render(block("add-ripple", alt='"><script>alert(1)</script>', caption="&lt;img src=x onerror=y&gt; "
                              "[x](javascript:alert(1))"))
        self.assertNotIn("<script", h)
        self.assertNotIn("<img", h)
        self.assertIn("<title id=\"writeup-figure-1-t\">&quot;&gt;&lt;script&gt;alert(1)&lt;/script&gt;</title>", h)
        self.assertNotRegex(h, r"<[^>]*\son[a-z]+=")

    def test_outside_a_writeup_the_fence_is_code(self):
        h = md.render("```figure\nname: add-ripple\nalt: a\ncaption: c\n```").html
        self.assertIn('<pre class="code" data-lang="figure">', h)
        self.assertNotIn("<svg", h)

    def test_leaderboard_verify_reads_the_block(self):
        import importlib.util
        spec = importlib.util.spec_from_file_location("svgolf_leaderboard_figs",
                                                      os.path.join(SVGOLF, "leaderboard", "leaderboard.py"))
        lb = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(lb)
        render = lb.writeup_renderer()
        rec = RECORDS[0]["record_hash"]
        good = f"<h1>T</h1>\n\n{block('add-ripple')}\n".encode()
        bad = f"<h1>T</h1>\n\n{block('nope')}\n".encode()
        self.assertEqual(lb.writeup_problems(rec + ".html", good, {rec}, (), render), [])
        self.assertTrue(any("line 3: no figure is named" in p
                            for p in lb.writeup_problems(rec + ".html", bad, {rec}, (), render)))

    def test_a_drawn_and_a_generated_figure_in_one_writeup(self):
        """A writer's own drawing and a generated figure are numbered together; only the generated one carries the
        line "Figure by the maintainers, generated from the design"."""
        fig = figs.get("add-kogge-stone")
        own = ('<figure>\n<svg viewBox="0 0 100 40"><title>A box.</title><rect class="b" x="1" y="1" width="20" '
               'height="10"/></svg>\n<figcaption>Hand-drawn by the writer.</figcaption>\n</figure>')
        h = self.render(own + "\n\n" + block("add-kogge-stone"), design_sha256=fig.designs[0])
        first, second = h.split('<figure class="wfig"')[1:]
        self.assertIn('<span class="wfig-n">Figure 1.</span> Hand-drawn by the writer.</figcaption>', first)
        self.assertNotIn("generated from the design", first)
        self.assertIn('<span class="wfig-n">Figure 2.</span>', second)
        self.assertIn("Figure by the maintainers, generated from the design", second)


SAFE_TAGS = {"svg", "title", "desc", "g", "line", "path", "polyline", "polygon", "circle", "rect", "text"}


class RegistryTest(unittest.TestCase):
    def test_each_figure_names_record_designs_of_its_task_and_their_scoring_point(self):
        by_sha = {}
        for r in RECORDS:
            by_sha.setdefault(r["files"]["sv"]["sha256"], []).append(r)
        for name, fig in sorted(figs.REGISTRY.items()):
            with self.subTest(figure=name):
                self.assertTrue(fig.designs)
                if fig.files:                                   # a figure of the task (2026-12-03): its own files
                    tdir = os.path.join(SVGOLF, "tasks", fig.task)
                    shas = set()
                    for rel in fig.files:
                        with open(os.path.join(tdir, rel), "rb") as fh:
                            shas.add(hashlib.sha256(fh.read()).hexdigest())
                    self.assertLessEqual(set(fig.designs), shas)
                    self.assertEqual(fig.check(tdir), [])
                    with open(os.path.join(tdir, "task.json"), encoding="utf-8") as fh:
                        self.assertEqual(point(fig.scored_at), json.load(fh)["scoring"]["params"])
                    self.assertEqual(fig.subject, "the task")
                    self.assertEqual(fig.by, "the maintainers")
                    continue
                for sha in fig.designs:
                    if sha in EXPLORE:                          # an exploration task's entry: its task's point
                        self.assertEqual(EXPLORE[sha][:2], (fig.task, point(fig.scored_at)))
                        continue
                    if sha in BASELINES and sha not in by_sha:  # a baseline's design only: its task's point, said so
                        self.assertEqual(BASELINES[sha][:2], (fig.task, point(fig.scored_at)))
                        self.assertEqual(fig.subject, "the baseline")
                        continue
                    self.assertEqual(fig.subject, "the record")
                    self.assertIn(sha, by_sha, "a design of no record")
                    for r in by_sha[sha]:
                        self.assertEqual(r["task"], fig.task)
                        self.assertEqual(point(fig.scored_at), r["score"]["scoring_point"])
                self.assertEqual(fig.by, "the maintainers")

    def test_generators_are_deterministic_and_draw_only_plain_svg(self):
        for name, fig in sorted(figs.REGISTRY.items()):
            with self.subTest(figure=name):
                a = figs.svg_of(fig, alt="a", uid="u")
                b = figs.svg_of(fig, alt="a", uid="u")
                self.assertEqual(a, b)
                self.assertLessEqual(set(re.findall(r"<([a-zA-Z][a-zA-Z0-9]*)", a)), SAFE_TAGS)
                self.assertNotRegex(a, r"\s(on[a-z]+|href|xlink:href|src)=")
                self.assertEqual(re.findall(r'style="([^"]*)"', a)[0],
                                 re.match(r'.*?(max-width:[0-9.]+px;min-width:[0-9.]+px)', a).group(1))
                self.assertEqual(len(re.findall(r'style="', a)), 1)
                self.assertNotRegex(a, r"#[0-9a-fA-F]{3,6}\b|rgb\(")        # no colour: the classes carry them
                desc = re.search(r"<desc[^>]*>(.*?)</desc>", a).group(1)
                self.assertGreater(len(desc), 100)
                w = float(re.search(r'viewBox="0 0 ([0-9.]+) ', a).group(1))
                self.assertLessEqual(w, 760)

    def test_every_writeup_figure_is_its_records(self):
        by_hash = {r["record_hash"]: r for r in RECORDS}
        for name in sorted(os.listdir(WRITEUPS)):
            if not name.endswith(".html") or name == "TEMPLATE.html":
                continue
            with open(os.path.join(WRITEUPS, name), encoding="utf-8") as fh:
                text = fh.read()
            rec = by_hash[name[:-5]]
            for m in FIGURE_NAME.finditer(text):
                with self.subTest(writeup=name[:12], figure=m.group(1)):
                    self.assertIn(rec["files"]["sv"]["sha256"], figs.get(m.group(1)).designs)
            writeup.render(text, source=name, design_sha256=rec["files"]["sv"]["sha256"])

    def test_every_baseline_writeup_figure_is_its_baselines(self):
        """A baseline's writeup (site/content/baselines/<task>/<stem>.html) shows only figures drawn from that
        baseline's design file, and every figure drawn from a baseline's design is shown by its writeup."""
        by_key = {(t, stem): sha for sha, (t, _, _, stem) in BASELINES.items()}
        shown = set()
        for t in sorted(os.listdir(BASELINE_WRITEUPS)):
            for name in sorted(os.listdir(os.path.join(BASELINE_WRITEUPS, t))):
                sha = by_key[(t, name[:-5])]
                with open(os.path.join(BASELINE_WRITEUPS, t, name), encoding="utf-8") as fh:
                    text = fh.read()
                for m in FIGURE_NAME.finditer(text):
                    with self.subTest(writeup=f"{t}/{name}", figure=m.group(1)):
                        self.assertIn(sha, figs.get(m.group(1)).designs)
                        shown.add(m.group(1))
                writeup.render(text, source=name, design_sha256=sha)
        records_ = {r["files"]["sv"]["sha256"] for r in RECORDS}
        drawn = {f.name for f in figs.REGISTRY.values()
                 if any(sha in BASELINES and sha not in records_ for sha in f.designs)}
        self.assertEqual(drawn, shown)

    def test_every_record_of_a_drawn_design_shows_its_figure(self):
        """No figure is left unused: each record whose design a figure is drawn from shows one of that design's
        figures in its writeup (the coverage of this round: every frontier record and par of add, mul, clmul, fdivp,
        matmul, sorter and arbiter)."""
        shown = {}
        for name in sorted(os.listdir(WRITEUPS)):
            if name.endswith(".html") and name != "TEMPLATE.html":
                with open(os.path.join(WRITEUPS, name), encoding="utf-8") as fh:
                    shown[name[:-5]] = set(FIGURE_NAME.findall(fh.read()))
        drawn = {}
        for fig in figs.REGISTRY.values():
            for sha in fig.designs:
                drawn.setdefault(sha, set()).add(fig.name)
        covered = 0
        for r in RECORDS:
            sha = r["files"]["sv"]["sha256"]
            if sha in drawn:
                with self.subTest(record=r["record_hash"][:12]):
                    self.assertTrue(shown.get(r["record_hash"], set()) & drawn[sha])
                    covered += 1
        self.assertGreaterEqual(covered, 24)


# ---------------------------------------------------------------------------------------------------------------
# a property of each model (no tools)

def clmul_int(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a, b = a << 1, b >> 1
    return r


class ModelTest(unittest.TestCase):
    def test_prefix_graphs_compute_every_carry(self):
        rnd = random.Random(1)
        for model in (adders.kogge_stone, adders.sklansky, adders.ripple):
            for n in (1, 2, 5, 8, 16):
                levels, nodes = model(n)
                cases = ([(a, b, c) for a in range(1 << n) for b in range(1 << n) for c in (0, 1)] if n <= 5 else
                         [(rnd.getrandbits(n), rnd.getrandbits(n), rnd.getrandbits(1)) for _ in range(400)])
                for a, b, c in cases:
                    g = adders.carries(n, levels, nodes, a, b, c)
                    want = [((a & ((1 << k) - 1)) + (b & ((1 << k) - 1)) + c) >> k for k in range(n + 1)]
                    self.assertEqual(g, want, (model.__name__, n, a, b, c))

    def test_the_drawn_node_counts(self):
        self.assertEqual(len(adders.kogge_stone(8)[1]), 21)
        self.assertEqual(len(adders.sklansky(8)[1]), 13)
        self.assertEqual(adders.carry_select(16), ([(0, 0, 5), (1, 6, 11)], (12, 15)))

    def test_the_parts_of_the_three_part_adders(self):
        """The partitions the figures draw: the head, the blocks and the tail cover the bits once, every sum bit has
        one assign, and the drawn parts are the model's; the mul record's final adder covers the 2N columns."""
        self.assertEqual(adders.hybrid(16, 5, 8)[:3], (3, 1, 5))
        self.assertEqual(adders.hybrid(16, 4, 9, 5)[:3], (4, 1, 3))
        for n in range(1, 41):
            for args in ((5, 8, None), (4, 9, 5)):
                h, q, r, rd = adders.hybrid(n, *args)
                self.assertEqual(h + args[1] * q + r, n)
                self.assertEqual(sorted(i for sig, i in rd if sig == "s"), list(range(n)))
                parts = adders.hybrid_parts(n, *args)
                self.assertEqual([i for p in parts for i in range(p["lo"], p["hi"] + 1)], list(range(n)))
        self.assertEqual(multipliers.final_hybrid(16)[:3], (15, 2, 5))
        for n in range(1, 41):
            lo, q, t, rd = multipliers.final_hybrid(n)
            self.assertEqual(lo + 6 * q + t, 2 * n)
            self.assertEqual(sorted(i for sig, i in rd if sig == "p"), list(range(2 * n)))

    def test_the_ripple_cells(self):
        rd = adders.ripple_cells(4)
        self.assertEqual(rd[("cout", 0)], [("=", ("c", 4))])
        self.assertEqual(sorted(i for sig, i in rd if sig == "s"), [0, 1, 2, 3])

    def test_the_one_row_heap_and_the_tape(self):
        for n in (2, 3, 7, 8, 16):
            leaves, inner, pairing = multipliers.heap_rows(n)
            self.assertEqual(sorted(leaves.values()), list(range(n)))
            self.assertEqual(sorted(c for pair in inner.values() for c in pair), list(range(1, 2 * n - 1)))
            for k in pairing:                              # a pairing node's children are both leaves
                self.assertTrue(set(inner[k]) <= set(leaves))
            for k in set(inner) - pairing:                 # a compressor has an internal child
                self.assertTrue(inner[k][0] in inner)
        self.assertEqual(sorted(multipliers.heap_rows(16)[2]), list(range(7, 15)))
        for n in range(2, 21):
            adders_ = multipliers.tape(n)
            ins = sorted(r for i, _ in adders_.values() for r in i)
            outs = sorted(r for _, o in adders_.values() for r in o)
            self.assertEqual(ins, list(range(3 * n - 3)))            # every row but the last two read once
            self.assertEqual(outs, list(range(n + 1, 3 * n - 1)))    # and written once, after the leaves
            for g, (i, o) in adders_.items():
                self.assertTrue(max(i) < min(o))                     # an adder reads only rows written before
        self.assertEqual(multipliers.tape_levels(8)[2], [9, 6, 4, 3, 2])
        self.assertEqual(multipliers.tape_levels(16)[2][-1], 2)

    def test_the_heap_takes_every_row_once_and_is_a_binary_tree(self):
        for n in (2, 3, 7, 8, 16):
            h, leaves, inner = multipliers.heap(n)
            rows = sorted(r for pair in leaves.values() for r in pair)
            self.assertEqual(rows, list(range(2 * h)))
            kids = sorted(c for pair in inner.values() for c in pair)
            self.assertEqual(kids, list(range(1, 2 * h - 1)))

    def test_the_dadda_stages_add_up(self):
        for n in (2, 3, 5, 8, 16, 33):
            h0, stages = multipliers.dadda(n)
            for st in stages:
                for k in range(2 * n):
                    f, h = st["adders"][k]
                    cin = sum(st["adders"][k - 1]) if k else 0
                    self.assertEqual(st["after"][k], st["before"][k] - 2 * f - h + cin, (n, st["t"], k))
                    self.assertLessEqual(st["after"][k], st["t"])
                    self.assertLessEqual(3 * f + 2 * h, st["before"][k])
            self.assertLessEqual(max(stages[-1]["after"]) if stages else max(h0), 2)
        h0, stages = multipliers.dadda(8)
        self.assertEqual(([s["t"] for s in stages], sum(f for s in stages for f, _ in s["adders"]),
                          sum(h for s in stages for _, h in s["adders"])), ([6, 4, 3, 2], 35, 7))

    def test_the_maccmap_tree_reduces_every_row_once(self):
        """Yosys's reduction for the baseline yosys_mul: every row but the last two is read once, the live rows fall by
        one per row adder, and at N = 16 the counts are the writeup's (14 row adders in 6 levels, 5, 3, 2, 2, 1 and 1;
        200 full and 53 half adders; the tallest column 16, 11, 8, 6, 4, 3, 2), measured there on the scored flow."""
        for n in (2, 3, 4, 8, 16, 17):
            levels, final, cols = multipliers.maccmap_tree(n)
            read = [r for adders in levels for a in adders for r in a[0]]
            made = [f"pp{i}" for i in range(n)] + [r for adders in levels for a in adders for r in a[1]]
            self.assertEqual(len(read), len(set(read)))
            self.assertEqual(sorted(read + final), sorted(made))
            self.assertEqual(len(final), min(n, 2))
        levels, final, cols = multipliers.maccmap_tree(16)
        self.assertEqual([len(a) for a in levels], [5, 3, 2, 2, 1, 1])
        self.assertEqual((sum(a[2] for x in levels for a in x), sum(a[3] for x in levels for a in x)), (200, 53))
        live, heights = [f"pp{i}" for i in range(16)], []
        for adders in levels:
            gone = {r for a in adders for r in a[0]}
            live = [r for r in live if r not in gone] + [r for a in adders for r in a[1]]
            heights.append(max(sum(c in cols[r] for r in live) for c in range(32)))
        self.assertEqual(heights, [11, 8, 6, 4, 3, 2])

    def test_the_array_chain(self):
        for n in (3, 8, 16):
            path = multipliers.longest_path(multipliers.array(n))
            self.assertEqual(len(path), n + 2 * (n - 2))
            ins = multipliers.array(n)
            for a, b in zip(path, path[1:]):
                self.assertIn(a, ins[b])

    def test_the_clmul_trees_are_trees_on_their_leaves(self):
        for n in range(1, 21):
            nodes = clmul.tree(n)
            used = sorted(c for pair in nodes.values() for c in pair)
            self.assertEqual(used, list(range(2 * n - 2)))                   # every position but the root, once
            self.assertEqual(max(clmul.tree_depths(n).values()), (n - 1).bit_length())

    def test_the_karatsuba_figures_multiply(self):
        rnd = random.Random(2)
        n = 16
        h, terms = clmul.karatsuba1(n)
        for _ in range(200):
            a, b = rnd.getrandbits(n), rnd.getrandbits(n)
            al, ah, bl, bh = a & ((1 << h) - 1), a >> h, b & ((1 << h) - 1), b >> h
            prod = {"L": clmul_int(al, bl), "H": clmul_int(ah, bh), "M": clmul_int(al ^ ah, bl ^ bh)}
            got = 0
            for i, ts in terms.items():
                bit = 0
                for arr, c in ts:
                    bit ^= (prod[arr] >> c) & 1
                got |= bit << i
            self.assertEqual(got, clmul_int(a, b))
        levels, p, nodes = clmul.karatsuba_tree(n)
        self.assertEqual((levels, p, sum(1 for (l, _) in nodes if l == levels)), (2, 16, 9))

        def node_operands(l, t, a):
            if l == 0:
                return a
            half = p >> l
            parent = node_operands(l - 1, t // 3, a)
            lo, hi = parent & ((1 << half) - 1), parent >> half
            return (lo, hi, lo ^ hi)[t % 3]

        def product(l, t, a, b):
            if l == levels:
                return clmul_int(node_operands(l, t, a), node_operands(l, t, b))
            m = p >> (l + 1)
            lo, hi, mid = (product(l + 1, 3 * t + c, a, b) for c in range(3))
            return lo ^ ((mid ^ lo ^ hi) << m) ^ (hi << 2 * m)
        for _ in range(50):
            a, b = rnd.getrandbits(n), rnd.getrandbits(n)
            self.assertEqual(product(0, 0, a, b), clmul_int(a, b))

    def test_the_sorter_sorts_and_the_arbiter_is_fair(self):
        rows = clocked.sorter_run(clocked.SORTER_N, clocked.SORTER_INPUTS, clocked.SORTER_EDGES)
        self.assertEqual([s["od"] for s in rows if s["ov"]], sorted(clocked.SORTER_INPUTS))
        rows = clocked.arbiter_run(clocked.ARB_N, clocked.ARB_REQS)
        for s in rows:
            self.assertEqual(s["gnt"] & ~s["req"], 0)                        # only a requester
            self.assertLessEqual(bin(s["gnt"]).count("1"), 1)                 # at most one
            self.assertEqual(bool(s["gnt"]), bool(s["req"]))                 # someone, when anyone asks
        self.assertEqual([s["gnt"] for s in rows[:5]], [1, 2, 4, 8, 1])

    def test_what_the_tables_mark_follows_from_their_values(self):
        # the sorter: a cell marked "took the input" holds it, "took the cell above" the old value above (0 at the top)
        rows = clocked.sorter_run(clocked.SORTER_N, clocked.SORTER_INPUTS, clocked.SORTER_EDGES)
        old = [0] * clocked.SORTER_N
        for s in rows:
            for k, how in enumerate(s["how"]):
                above = old[k + 1] if k + 1 < len(old) else 0
                want = {"in": s["in"], "down": above, "hold": old[k]}[how]
                self.assertEqual(s["cells"][k], want)
            old = s["cells"]
        # matmul: the steps read in a cycle are the steps C (or P) gains on its edge
        for v in ("g1", "two", "four", "free", "reg"):
            prev = []
            for s in matmul.schedule(v):
                gained = sorted(set(s["P"] if v == "reg" else s["C"]) - (set() if v == "reg" else set(prev)))
                self.assertEqual(s["read"], gained, (v, s["edge"]))
                prev = s["C"]

    def test_the_matmul_schedules(self):
        lat = {"g1": 4, "two": 2, "four": 1, "free": 4, "reg": 5}
        for v, want in lat.items():
            rows = matmul.schedule(v)
            self.assertEqual(next(s["edge"] for s in rows if s["done"]), want, v)
            self.assertEqual(rows[-1]["C"], [0, 1, 2, 3], v)
        levels, names, table, into_c, done = matmul.pipeline()
        self.assertEqual(sorted(into_c.values()), list(range(16)))
        self.assertEqual((levels, done), (2, 20))

    def test_the_matmul_operand_figures(self):
        """In every variant, each cell multiplies exactly A[i][1] and B[1][j] in step k = 1 (the words in the accent),
        and the drawing names the registers of every design it is registered for."""
        n = matmul.N
        for name, variant, shas, names in matmul.OPERAND_FIGURES:
            with self.subTest(figure=name):
                banks, regs, picks = matmul.operands(variant)
                self.assertEqual(picks, variant == "fixed")
                self.assertEqual(set(names), {b[0] for b in banks} | {r[0] for r in regs})
                for i in range(n):
                    for j in range(n):
                        read = [b[4][b[5][(i, j)]] for b in banks if (i, j) in b[5]]
                        read += [r[2][(i, j)][r[3][(i, j)]] for r in regs if r[3][(i, j)] is not None]
                        self.assertEqual(sorted(read), [("a", i, 1), ("b", 1, j)])

    def test_the_matmul_space_time_tables(self):
        n = matmul.N
        pe, c, done = matmul.ws_broadcast()
        self.assertEqual(done, 2 * n)
        self.assertEqual(sorted(u for (k, t), u in pe.items() if k == n - 1), list(range(n)))   # each row finished once
        self.assertEqual({u for (i, t), u in c.items() if t >= done}, set(range(n)))
        pe, acc, done = matmul.tpu()
        self.assertEqual(done, 4 * n)
        self.assertEqual(max(acc.values()), done)                           # the last column's last add, with done
        for (k, j, i), t in pe.items():                                     # the sum reaches the accumulator after
            if k == n - 1:                                                  # it leaves the bottom PE
                self.assertEqual(acc[(j, i)], t + 1)
        for early, want in ((False, 3 * n - 1), (True, 3 * n - 2)):
            off, done = matmul.mesh(early)
            self.assertEqual(done, want)
            self.assertEqual(2 * (n - 1) + (n - 1) + off, done)            # the far core's last term
        tt = matmul.timetable()
        self.assertEqual(tt["done"], n + 4)
        self.assertEqual(max(t for t, k in tt["acc"].items() if k < n - 1), n + 1)   # the last add on edge N + 2
        w, a, out, done = matmul.gemmini()
        for r in range(n):
            for col in range(n):
                self.assertEqual(w[(r, col, r)], a[(r, col, 0)])              # the weight settles as row 0 arrives
        self.assertEqual((max(out.values()), done), (3 * n + 2 + n - 1, 4 * n + 1))
        rows, done = matmul.cube("tree")
        self.assertEqual(done, (n - 1).bit_length() + 1)
        self.assertEqual(rows[-1], ("C", {t: (0, n - 1) for t in range(done, done + 2)}))
        rows, done = matmul.cube("chain")
        self.assertEqual(rows[n - 1][1][n - 1], (0, n - 1))
        prog = matmul.pim()
        self.assertEqual(len(prog), n * n + n + 6)
        self.assertEqual(sorted((j, k) for cmd, j, k in prog if cmd == "RD"), [(j, k) for j in range(n)
                                                                               for k in range(n)])
        hs = matmul.handshake()
        for s in matmul.HS_STARTS:                                          # done first shows N snapshots after
            self.assertEqual([hs[t]["done"] for t in range(s, s + n + 1)], [False] * n + [True])
            self.assertEqual(hs[s + n]["ops"], hs[s]["ops"])                # the operands held through that entry

    def test_the_gemm_figures(self):
        """fip's machine (on fip's page since 2026-12-03), drawn with nothing marked, its counts at the scored LGE the
        ones its caption quotes (128 rows, 8,192 cells); the figures of the entries built on fip under the streamed
        interface went with those entries (withdrawn 2026-12-03): every gemm figure of a design is of an entry on the
        board."""
        by_name = {os.path.basename(path)[:-3]: sha for sha, (task, _, path) in EXPLORE.items() if task == "gemm"}
        self.assertEqual(by_name["fip"], matmul.GEMM_MACHINE)
        self.assertEqual(figs.get("gemm-machine").designs, (matmul.GEMM_MACHINE,))
        for fig in figs.REGISTRY.values():
            if fig.task == "gemm" and not fig.files:
                with self.subTest(figure=fig.name):
                    self.assertTrue(all(sha in EXPLORE for sha in fig.designs))
        plain = figs.svg_of(figs.get("gemm-machine"), alt="a", uid="u")
        self.assertNotIn("b-hot", plain)
        self.assertNotIn("Marked", plain)
        self.assertIn("activation store", plain)                       # since the stores (2026-12-02)
        self.assertNotIn("result FIFO", plain)
        m = matmul.gemm_system()
        self.assertEqual((m["rows"], m["cells_per_row"], m["cells"]), (128, 64, 8192))

    def test_the_gemm_task_figure(self):
        """The task's own figure (figs/gemm.py, 2026-12-03) restates three files of tasks/gemm/, and each is checked
        here: task.json's ports, each once, by name, direction, width at the scored LGE and package type (`problems`,
        which the build runs too, and which finds a port changed in a copy); the package's three structs, field by
        field in bit order (the file the figure is bound to by sha256); the module header's order in RULES.md; the
        groups of README.md's interface table; the memory's constants, the scored parameters and job. And what it
        draws: every port once, the environment dashed and outside the module, the module in the accent."""
        tdir = os.path.join(SVGOLF, "tasks", "gemm")
        with open(os.path.join(tdir, "task.json"), encoding="utf-8") as fh:
            task = json.load(fh)
        with open(os.path.join(tdir, "gemm_pkg.sv"), "rb") as fh:
            pkg = fh.read()
        self.assertEqual(gemm.GEMM_PKG, hashlib.sha256(pkg).hexdigest())
        self.assertEqual(gemm.problems(tdir), [])
        # the structs: each field's name and width, most significant first
        structs = {m.group(2): tuple((f, int(a) - int(b) + 1) for a, b, f in
                                     re.findall(r"logic \[(\d+):(\d+)\]\s+(\w+);", m.group(1)))
                   for m in re.finditer(r"typedef struct packed \{(.*?)\}\s*(\w+);", pkg.decode("utf-8"), re.S)}
        self.assertEqual(structs, gemm.STRUCTS)
        # the module header's order (RULES.md) and the README's groups
        with open(os.path.join(tdir, "RULES.md"), encoding="utf-8") as fh:
            rules = fh.read()
        header = re.search(r"```systemverilog\n(module gemm .*?\);)\n```", rules, re.S).group(1)
        order = [n.strip() for names in re.findall(r"^\s*(?:input|output)\s+(?:gemm_pkg::\w+|logic(?:\s*\[[^\]]+\])?)"
                                                   r"\s+([\w, ]+?),?\s*(?://.*)?$", header, re.M)
                 for n in names.split(",") if n.strip()]
        drawn = [p[0] for _, rows in gemm.GROUPS for p in rows]
        self.assertEqual(drawn, order)
        with open(os.path.join(tdir, "README.md"), encoding="utf-8") as fh:
            readme = fh.read()
        table = readme[readme.index("\n## The interface\n"):readme.index("\n## Scoring\n")]
        rows = {re.sub(r"\W+", " ", g).strip(): set(re.findall(r"`(\w+)`", ports)) - set(gemm.STRUCTS)
                for g, ports in re.findall(r"^\| ([^|]+) \| ([^|]+) \|", table, re.M)[1:]}
        groups = {g: {p[0] for p in rows_} for g, rows_ in gemm.GROUPS}
        self.assertEqual(groups["env"], rows["clock"] | rows["the job"] | rows["done"])
        self.assertEqual(groups["weights"], rows["the weights a request"] | rows["the weights a beat"])
        self.assertEqual(groups["x"], rows["the activation store"])
        self.assertEqual(groups["y"], rows["the result store"])
        self.assertEqual(task["scoring"]["memory"], {"tlat_ps": gemm.TLAT_PS, "tbeat_ps": gemm.TBEAT_PS})
        self.assertEqual(task["scoring"]["job"], gemm.JOB)
        self.assertEqual(task["scoring"]["params"], {"LGE": gemm.LGE})
        # a copy of the task with one port changed: the build's check finds it
        with tempfile.TemporaryDirectory() as tmp:
            for change in (("outputs", "y_data", "width", "16"), ("inputs", "x_data", "name", "x_dat"),
                           ("outputs", "rq", "type", "gemm_pkg::seg_t")):
                bad = json.loads(json.dumps(task))
                key, name, field, value = change
                next(p for p in bad["ports"][key] if p["name"] == name)[field] = value
                with open(os.path.join(tmp, "task.json"), "w", encoding="utf-8") as fh:
                    json.dump(bad, fh)
                with self.subTest(change=change):
                    self.assertTrue(gemm.problems(tmp))
            bad = json.loads(json.dumps(task))
            bad["scoring"]["memory"]["tbeat_ps"] = 1000
            with open(os.path.join(tmp, "task.json"), "w", encoding="utf-8") as fh:
                json.dump(bad, fh)
            self.assertTrue(any("scoring.memory" in p for p in gemm.problems(tmp)))
        # what it draws: every port's name once, the module in the accent, the four parts of the environment dashed
        svg = figs.svg_of(figs.get("gemm-task"), alt="a", uid="u")
        texts = re.findall(r"<text[^>]*>([^<]*)</text>", svg)
        for name in drawn:
            self.assertEqual(texts.count(name), 1, name)
        self.assertEqual(svg.count('class="b-hot"'), 2)                 # the module and its legend's swatch
        self.assertEqual(svg.count('<rect class="e-dash"'), 5)          # the four parts and the legend's swatch
        for t in ("weight memory, off chip", "activation store", "result store", "the environment",
                  "gemm #(LGE, LAT)", "beat k ≥ 40,000 + 1,875·k ps", "rq: burst_t, addr 32, len 24",
                  "x_addr: seg_t, vec 16, seg 5", "a beat: a segment, 2,048 bits",
                  "score = area × cycles × P, in mm²·ms per job; lower is better"):
            self.assertIn(html.escape(t, quote=True), svg)
        self.assertIn("N = 4,096 with a batch of 4,096", svg)

    def test_the_srt_regions_and_the_cores(self):
        for da in range(8):
            ts = [divider.THRESHOLDS[q][da] for q in (2, 1, 0, -1)]
            self.assertEqual(ts, sorted(ts, reverse=True))
            self.assertEqual(len(set(ts)), 4)
        self.assertEqual(divider.cores(11), {"restoring": (13, 12), "srt": (7, 8, 17)})

    def test_the_datapaths_and_the_layers(self):
        # binary16: P - 1 = 10 normalizer stages, P + 2 = 13 restoring steps or NI = 2 Newton steps, P + 1 = 12
        # denormalizer stages in D2; the Newton count by its rule, the least NI >= 1 with 2^(NI + 2) >= P + 2
        self.assertEqual(divider.datapath("par", 5, 11), {"norm": 10, "core": ("restoring", 13), "qq": 13, "qm": 12,
                                                           "ew": 17, "den": ("shift", 1)})
        self.assertEqual(divider.datapath("d2", 5, 11)["den"], ("chain", 12))
        for p in range(2, 130):
            ni = divider.datapath("newton", 5, p)["core"][1]
            self.assertEqual(ni, next(k for k in range(1, 99) if 2 ** (k + 2) >= p + 2), p)
        # the S-box layers add up to the circuits' published gate counts (the designs' headers)
        for name, (total, ands, xors, xnors) in (("bp113", (113, 32, 77, 4)), ("bp_d16", (125, 34, 87, 4))):
            m = sbox.LAYERS[name]
            ls = [m[k] for k in ("top", "mid", "and", "bot")]
            self.assertEqual(sum(sbox.gates(x) for x in ls), total)
            self.assertEqual([sum(x.get(k, 0) for x in ls) for k in ("and", "xor", "xnor")], [ands, xors, xnors])
            self.assertEqual(m["and"]["and"], 2 * m["mid_and"])              # each middle signal read twice
            self.assertEqual(m["top_and"] + len(m["x_direct"]), m["and"]["and"])

    def test_the_new_clocked_models(self):
        rows = clocked.onecmp_run(clocked.SORTER_N, clocked.SORTER_INPUTS, clocked.ONECMP_EDGES)
        self.assertEqual([s["od"] for s in rows if s["ov"]], sorted(clocked.SORTER_INPUTS))
        for s in rows:                          # a cell with a token holds a known value, in ascending order upward
            held = [v for v, t in zip(s["cells"], s["tok"]) if t]
            self.assertNotIn(None, held)
            self.assertEqual(held, sorted(held))
        for s in clocked.nogrant_run(clocked.ARB_N, clocked.ARB_NG_REQS):
            self.assertEqual(s["gnt"] & ~s["req"], 0)
            self.assertLessEqual(bin(s["gnt"]).count("1"), 1)
            self.assertEqual(bool(s["gnt"]), bool(s["req"]))
        ins, outs = clocked.handshake_run(clocked.SORTER_N, clocked.SORTER_INPUTS)
        self.assertEqual([c for c in sorted(ins) if ins[c][2]], list(range(1, clocked.SORTER_N + 1)))
        self.assertEqual(example.band(3), [(0, [("a", 0), ("b", 0)]), (1, [("a", 1), ("b", 1)]),
                                           (2, [("a", 2), ("b", 2)])])


# ---------------------------------------------------------------------------------------------------------------
# the checks against the designs: Yosys

@unittest.skipIf(missing("yosys"), missing("yosys"))
class GemmHierarchyTest(unittest.TestCase):
    """The gemm figures' blocks and counts, against each entry's design elaborated by Yosys at the scored LGE (the
    hierarchy only: every module and the instances in it, no synthesis)."""

    def test_the_machine_of_every_entry(self):
        sram = os.path.join(SVGOLF, "tasks", "gemm", "env", "sram_asap7.sv")
        with tempfile.TemporaryDirectory() as tmp:
            for entry, sha in (("fip", matmul.GEMM_MACHINE),):          # fip's page (2026-12-03)
                with self.subTest(entry=entry):
                    out = os.path.join(tmp, "h.json")
                    pkg = os.path.join(SVGOLF, "tasks", "gemm", "gemm_pkg.sv")      # the port types (2026-12-02)
                    subprocess.run(yosys_cmd() + ["-q", "-p", f"read_verilog -sv {pkg} {EXPLORE[sha][2]} {sram}; "
                                                  f"hierarchy -top gemm -chparam LGE {matmul.GEMM_LGE} -chparam LAT 32; "
                                                  f"proc -noopt; write_json {out}"], check=True, capture_output=True)
                    with open(out, encoding="utf-8") as fh:
                        mods = json.load(fh)["modules"]
                    base = lambda name: name.split("\\")[1] if name.startswith("$paramod") else name   # noqa: E731
                    inst, muls = {}, {}
                    for name, mod in mods.items():
                        counts = {}
                        for c in mod["cells"].values():
                            if not c["type"].startswith("$") or c["type"].startswith("$paramod"):
                                counts[base(c["type"])] = counts.get(base(c["type"]), 0) + 1
                        inst[base(name)] = counts
                        muls[base(name)] = sum(c["type"] == "$mul" for c in mod["cells"].values())
                    m = matmul.gemm_system()
                    # since the stores (2026-12-02): no activation buffer, no result FIFO
                    self.assertEqual(inst["gemm"], {"gemm_skewp": 1, "gemm_wcorr": 1, "gemm_arrayf": 1})
                    self.assertEqual(inst["gemm_arrayf"], {"gemm_rowf": m["rows"]})
                    self.assertEqual(inst["gemm_rowf"], {"gemm_cellf": m["cells_per_row"],
                                                         "srambank_64x4x48_6t122": m["row_srams"], "gemm_scale": 1})
                    self.assertEqual((muls["gemm_wcorr"], muls["gemm_skewp"]), (m["wcorr"], m["skew"]))


class Netlist:
    """A design elaborated by Yosys (no synthesis): which named signal bits each signal bit's gates read."""

    def __init__(self, path, top, params, tmp):
        out = os.path.join(tmp, "n.json")
        chp = " ".join(f"-chparam {k} {v}" for k, v in params.items())
        subprocess.run(yosys_cmd() + ["-q", "-p", f"read_verilog -sv {path}; hierarchy -top {top} {chp}; proc -noopt; "
                        f"opt_clean; write_json {out}"], check=True, capture_output=True)
        with open(out, encoding="utf-8") as fh:
            mod = json.load(fh)["modules"][top]
        self.names = {k: v["bits"] for k, v in mod["netnames"].items()}
        self.named = {b for k, v in mod["netnames"].items() if not v.get("hide_name") for b in v["bits"]
                      if isinstance(b, int)}
        self.driver = {}                            # net -> (cell, output port, bit position)
        for c in mod["cells"].values():
            for port, way in c["port_directions"].items():
                if way == "output":
                    for k, b in enumerate(c["connections"][port]):
                        self.driver[b] = (c, k)
        self.cells = list(mod["cells"].values())

    def net(self, name, i=0):
        return self.names[name][i]

    BITWISE = {"$and", "$or", "$xor", "$xnor", "$not", "$pos", "$buf"}

    @staticmethod
    def _bit(c, port, k):
        """Input `port`'s bit that output bit k of a bitwise cell reads (extended as Yosys extends it)."""
        bits = c["connections"][port]
        if k < len(bits):
            return [bits[k]]
        signed = int(c["parameters"].get(f"{port}_SIGNED", "0"), 2)
        return [bits[-1]] if signed and bits else []

    def inputs(self, x):
        """The input nets output net x's value depends on: bit by bit for a bitwise cell or a mux, else every
        input bit of the cell."""
        c, k = self.driver[x]
        t = c["type"]
        if t in self.BITWISE:
            return [y for p in ("A", "B") if p in c["connections"] for y in self._bit(c, p, k)]
        if t == "$mux":
            return [c["connections"]["A"][k], c["connections"]["B"][k]] + c["connections"]["S"]
        return [y for p, way in c["port_directions"].items() if way == "input" for y in c["connections"][p]]

    def reads(self, b, stop=None):
        """The nets (ints) at which the cone of net b stops: named nets (or `stop`), never constants."""
        stop = self.named if stop is None else stop
        out, seen, todo = set(), set(), [b]
        while todo:
            x = todo.pop()
            if x not in self.driver:
                out.add(x)
                continue
            for y in self.inputs(x):
                if not isinstance(y, int) or y in seen:
                    continue
                seen.add(y)
                (out.add if y in stop and y != b else todo.append)(y)
        return out

    def same(self, b, want):
        """True when net b is what `want` (a set of nets) says: the one net it names (an assign), or a cell reading
        exactly those nets."""
        return (len(want) == 1 and b in want) or self.reads(b) == want


def nets(nl, pairs):
    """The nets of [(name, bit)], constants dropped."""
    return {nl.net(n, i) for n, i in pairs if isinstance(nl.net(n, i), int)}


@unittest.skipIf(missing("yosys"), missing("yosys"))
class YosysTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)

    def elab(self, sha, top, **params):
        return Netlist(design_path(sha), top, params, self.tmp.name)

    def check_prefix(self, sha, model, n):
        nl = self.elab(sha, "add_n", N=n)
        levels, nodes = model(n)
        at = {(l, i): j for l, i, j in nodes}
        g = lambda l, i: ("g", l * (n + 1) + i)            # noqa: E731
        p = lambda l, i: ("p", l * (n + 1) + i)            # noqa: E731
        for l in range(levels):
            for i in range(n + 1):
                with self.subTest(level=l, position=i):
                    out = nl.net(*g(l + 1, i))
                    if (l, i) in at:
                        self.assertNotEqual(out, nl.net(*g(l, i)))
                        self.assertEqual(nl.reads(out), nets(nl, [g(l, i), p(l, i), g(l, at[(l, i)])]))
                    else:
                        self.assertEqual(out, nl.net(*g(l, i)))                # a pass: the same net
        for k in range(n):
            self.assertEqual(nl.reads(nl.net("s", k)), nets(nl, [("x", k), g(levels, k)]))
        self.assertEqual(nl.net("cout"), nl.net(*g(levels, n)))

    def test_kogge_stone(self):
        self.check_prefix(adders.KOGGE_STONE, adders.kogge_stone, 8)

    def test_sklansky(self):
        self.check_prefix(adders.SKLANSKY, adders.sklansky, 8)

    def test_the_ripple_designs(self):
        n = 8
        for sha in figs.get("add-ripple").designs:
            with self.subTest(design=os.path.basename(design_path(sha))[:12]):
                nl = self.elab(sha, "add_n", N=n)
                levels, nodes = adders.ripple(n)
                carries = [nl.net("c", i) for i in range(n + 1)]
                stop = set(carries) | {b for b in nl.names["a"] + nl.names["b"] + nl.names["cin"]}
                self.assertEqual(carries[0], nl.net("cin"))
                for l, i, j in nodes:              # node l: the carry into bit i = l + 1 from carry j = l and bit l
                    self.assertEqual(nl.reads(carries[i], stop),
                                     {carries[j], nl.net("a", l), nl.net("b", l)})
                self.assertEqual(nl.net("cout"), carries[n])

    def test_carry_select(self):
        n = 16
        nl = self.elab(adders.CARRY_SELECT, "add_n", N=n)
        blocks, tail = adders.carry_select(n)
        for j, lo, hi in blocks:
            for t in range(6):
                for row in ("c0", "c1"):
                    self.assertEqual(nl.reads(nl.net(row, j * 7 + t + 1)),
                                     nets(nl, [("g", lo + t), ("p", lo + t), (row, j * 7 + t)]))
                self.assertEqual(nl.reads(nl.net("cs", j * 6 + t)),
                                 nets(nl, [("cb", j), ("c1", j * 7 + t), ("c0", j * 7 + t)]))
                self.assertEqual(nl.reads(nl.net("s", lo + t)), nets(nl, [("p", lo + t), ("cs", j * 6 + t)]))
            self.assertEqual(nl.reads(nl.net("cb", j + 1)), nets(nl, [("cb", j), ("c1", j * 7 + 6),
                                                                       ("c0", j * 7 + 6)]))
        self.assertEqual(nl.net("cb", 0), nl.net("cin"))
        lo, hi = tail
        self.assertEqual(nl.net("c", lo), nl.net("cb", len(blocks)))
        for k in range(lo, hi + 1):
            self.assertEqual(nl.reads(nl.net("c", k + 1)), nets(nl, [("g", k), ("p", k), ("c", k)]))
        self.assertEqual(nl.net("cout"), nl.net("c", n))

    def test_the_heap(self):
        for sha in figs.get("mul-heap-42").designs:        # the record's design and mul_tree_h.sv: one dataflow
            with self.subTest(design=os.path.basename(design_path(sha))[:12]):
                self.check_heap(sha)

    def check_heap(self, sha):
        n = 16
        nl = self.elab(sha, "mul_n", N=n)
        h, leaves, inner = multipliers.heap(n)
        w = 2 * n
        S = lambda k, c: ("S", k * w + c)           # noqa: E731
        C = lambda k, c: ("C", k * w + c)           # noqa: E731
        X = lambda k, c: ("X", k * w + c)           # noqa: E731
        Y = lambda k, c: ("Y", k * w + c)           # noqa: E731
        for k, (a, b) in inner.items():
            for c in range(w):
                self.assertEqual(nl.reads(nl.net(*X(k, c))), nets(nl, [S(b, c), C(a, c), S(a, c)]))
                self.assertEqual(nl.reads(nl.net(*S(k, c))), nets(nl, [X(k, c), C(b, c), Y(k, c)]))
                if c + 1 < w:
                    self.assertEqual(nl.reads(nl.net(*Y(k, c + 1))), nets(nl, [S(b, c), C(a, c), S(a, c)]))
                    self.assertEqual(nl.reads(nl.net(*C(k, c + 1))), nets(nl, [Y(k, c), C(b, c), X(k, c)]))
        for k, (r0, r1) in leaves.items():          # leaf k holds partial-product rows r0 (S) and r1 (C): a << r & b[r]
            for c in range(w):
                for arr, r in ((S, r0), (C, r1)):
                    want = ([("b", r)] if r < n else []) + ([("a", c - r)] if 0 <= c - r < n else [])
                    self.assertEqual(nl.reads(nl.net(*arr(k, c))), nets(nl, want), (k, c, r))
        for c in range(w):
            self.assertEqual(nl.reads(nl.net("p", c)), nets(nl, [S(0, c), C(0, c), ("R", c)]))

    def check_reads(self, nl, rd, width):
        """Every signal bit of a model `rd` (figs.adders.hybrid's form) reads exactly the named bits the model says,
        or is the same net as the one a pass-through names; `width`: the row width of each 2-D signal."""
        def at(sig, i):
            return (sig, i[0] * width[sig] + i[1]) if isinstance(i, tuple) else (sig, i)
        for (sig, i), srcs in sorted(rd.items(), key=repr):
            with self.subTest(signal=sig, index=i):
                me = nl.net(*at(sig, i))
                if srcs and srcs[0][0] == "=":
                    self.assertEqual(me, nl.net(*at(*srcs[0][1])))
                else:
                    self.assertEqual(nl.reads(me), nets(nl, [at(*x) for x in srcs]))

    def test_the_three_part_adders(self):
        for sha, (head_div, k, tap) in ((adders.HYBRID_8, (5, 8, None)), (adders.HYBRID_9_TAP, (4, 9, 5))):
            with self.subTest(design=os.path.basename(design_path(sha))[:12]):
                nl = self.elab(sha, "add_n", N=16)
                self.check_reads(nl, adders.hybrid(16, head_div, k, tap)[3], {"bg": k + 1, "bp": k + 1, "cm": k})

    def test_the_final_hybrid_adder(self):
        n = 16
        nl = self.elab(multipliers.FINAL_HYBRID, "mul_n", N=n)
        self.check_reads(nl, multipliers.final_hybrid(n)[3], {"S": 2 * n, "C": 2 * n, "bg": 7, "cm": 6})

    def test_the_ripple_cells(self):
        nl = self.elab(adders.RIPPLE_BYHAND, "add_n", N=4)
        self.check_reads(nl, adders.ripple_cells(4), {})

    def test_the_one_row_heap(self):
        n, w = 16, 32
        nl = self.elab(multipliers.HEAP_ROWS, "mul_n", N=n)
        leaves, inner, pairing = multipliers.heap_rows(n)
        th = nl.names["th"]
        S = lambda k, c: ("S", k * w + c)           # noqa: E731
        C = lambda k, c: ("C", k * w + c)           # noqa: E731
        for k, (a, b) in inner.items():             # the constant select: 1 for a pairing node, 0 for a compressor
            self.assertEqual(th[2 * k + 1], "1" if k in pairing else "0", k)
            for c in range(w):
                self.assertEqual(nl.reads(nl.net("X", k * w + c)), nets(nl, [S(a, c), C(a, c), S(b, c)]), (k, c))
        for node, j in leaves.items():              # leaf N-1+j: row j, a << j gated by b[j]; its carry row zero
            for c in range(w):
                want = [("b", j)] + ([("a", c - j)] if 0 <= c - j < n else [])
                self.assertEqual(nl.reads(nl.net(*S(node, c))), nets(nl, want), (node, c))
                self.assertFalse(isinstance(nl.net(*C(node, c)), int))
        for c in range(w):
            self.assertEqual(nl.reads(nl.net("p", c)), nets(nl, [S(0, c), C(0, c), ("R", c)]))

    def test_the_wallace_tape(self):
        n = 8
        w = 2 * n
        nl = self.elab(multipliers.TAPE, "mul_n", N=n)
        T = lambda r, c: ("T", r * w + c)           # noqa: E731
        for g, (ins, (rs, rc)) in multipliers.tape(n).items():
            for c in range(w):
                self.assertEqual(nl.reads(nl.net(*T(rs, c))), nets(nl, [T(r, c) for r in ins]), (g, c))
                if c + 1 < w:
                    self.assertEqual(nl.reads(nl.net(*T(rc, c + 1))), nets(nl, [T(r, c) for r in ins]), (g, c))
            self.assertFalse(isinstance(nl.net(*T(rc, 0)), int))
        for j in range(n):
            for c in range(w):
                want = [("b", j)] + ([("a", c - j)] if 0 <= c - j < n else [])
                self.assertEqual(nl.reads(nl.net(*T(j, c))), nets(nl, want), (j, c))
        self.assertFalse(any(isinstance(nl.net(*T(n, c)), int) for c in range(w)))
        for c in range(w):
            self.assertEqual(nl.reads(nl.net("p", c)), nets(nl, [T(3 * n - 3, c), T(3 * n - 2, c), ("K", c)]))

    def test_the_yosys_wallace_tree(self):
        """The baseline yosys_mul (`assign p = a * b;`) has no structure of its own to elaborate: its reduction is what
        the flow's passes build, so the model is compared with the netlist after `synth`'s coarse stage, its fine
        stage's first passes and `maccmap` (what its technology map runs on the $macc cell), at N = 8 (the drawn size)
        and 16 (the writeup's counts): the partial-product rows (an AND of a with one bit of b each), every row adder's
        three input rows in port order, level by level, its full and half adders once the rows' constant zeros are
        propagated, and the two rows the final adder ($alu) adds."""
        # the order maccmap takes the rows in is the order Yosys keeps their names in, which depends on the names the
        # process has interned: so the flow's own two processes (score.py: the canonical RTLIL, then a fresh process
        # that reads it), whose canonical RTLIL at N = 16 is the baseline's recorded one under the rating build
        sys.path.insert(0, os.path.join(SVGOLF, "score"))
        import score
        try:
            import pyslang  # noqa: F401  (the source gate)
        except ImportError:
            self.skipTest("needs pyslang (the source gate)")
        path = BASELINES[multipliers.YOSYS_MUL][2]
        srcs, _ = score.gate_sources([path], self.tmp.name)
        with open(os.path.join(SVGOLF, "leaderboard", "asap7", "mul.json"), encoding="utf-8") as fh:
            (entry,) = [e for e in json.load(fh)["designs"] if "baseline:yosys_mul" in e["of"]]
        for n in (8, 16):
            with self.subTest(N=n):
                rtlil = os.path.join(self.tmp.name, f"canon{n}.il")
                ys = os.path.join(self.tmp.name, f"canon{n}.ys")
                with open(ys, "w", encoding="utf-8") as fh:
                    fh.write(score.render_canon(srcs, "mul_n", {"N": n}, rtlil))
                subprocess.run(yosys_cmd() + ["-q", "-s", ys], check=True, capture_output=True)
                if n == 16 and score.is_rating_build(score.yosys_bin()):
                    with open(rtlil, "rb") as fh:
                        self.assertEqual(hashlib.sha256(fh.read()).hexdigest(), entry["rtlil_sha256"])
                out = os.path.join(self.tmp.name, f"maccmap{n}.json")
                subprocess.run(yosys_cmd() + ["-q", "-p", f'read_rtlil "{rtlil}"; synth -flatten -top mul_n -run '
                                              "begin:fine; opt -fast -full; memory_map; opt -full; maccmap; "
                                              f"write_json {out}"], check=True, capture_output=True)
                with open(out, encoding="utf-8") as fh:
                    mod = json.load(fh)["modules"]["mul_n"]
                cells = list(mod["cells"].values())
                b_bits = mod["netnames"]["b"]["bits"]
                row, zero = {}, set()             # signal bit -> its row's signature; bits known to be 0
                for c in cells:
                    if c["type"] == "$and":
                        (i,) = {b_bits.index(x) for x in c["connections"]["B"]}
                        for x, y, z in zip(c["connections"]["A"], c["connections"]["B"], c["connections"]["Y"]):
                            row[z] = ("pp", i)
                            if x == "0" or y == "0":
                                zero.add(z)
                fas = [c for c in cells if c["type"] == "$fa"]
                got, left = [], list(fas)
                while left:                       # level by level: a row adder whose input rows are all known
                    level = [c for c in left if all(x in row or isinstance(x, str) for p in "ABC"
                                                    for x in c["connections"][p])]
                    self.assertTrue(level)
                    adders = []
                    for c in level:
                        ins = []
                        for p in "ABC":
                            (sig,) = {row[x] for x in c["connections"][p] if not isinstance(x, str)}
                            ins.append(sig)
                        fa = ha = 0
                        for k, (x, y, z) in enumerate(zip(*(c["connections"][p] for p in "ABC"))):
                            live = [v for v in (x, y, z) if v != "0" and v not in zero]
                            fa, ha = fa + (len(live) == 3), ha + (len(live) == 2)
                            if len(live) < 2:
                                zero.add(c["connections"]["X"][k])
                            if not live:
                                zero.add(c["connections"]["Y"][k])
                        for p, kind in (("Y", "s"), ("X", "c")):
                            for x in c["connections"][p]:
                                row[x] = (kind, tuple(ins))
                        adders.append((tuple(ins), fa, ha))
                    got.append(sorted(adders))
                    left = [c for c in left if c not in level]

                levels, final, _ = multipliers.maccmap_tree(n)
                sig = {f"pp{i}": ("pp", i) for i in range(n)}
                want = []
                for adders in levels:
                    lv = []
                    for ins, (s_, c_), fa, ha in adders:
                        t = tuple(sig[r] for r in ins)
                        sig[s_], sig[c_] = ("s", t), ("c", t)
                        lv.append((t, fa, ha))
                    want.append(sorted(lv))
                self.assertEqual(got, want)
                (alu,) = [c for c in cells if c["type"] == "$alu"]
                self.assertEqual([{row[x] for x in alu["connections"][p] if not isinstance(x, str)} for p in "AB"],
                                 [{sig[r]} for r in final])

    def test_the_dadda_stages(self):
        n = 8
        nl = self.elab(multipliers.DADDA, "mul_n", N=n)
        h0, stages = multipliers.dadda(n)
        cols, np_ = 2 * n, max(n, 2)
        at = lambda name, s, k, i: nl.net(name, (s * cols + k) * np_ + i)      # noqa: E731  ([S:0][2N-1:0][NP-1:0])
        for k in range(cols):                       # the partial products: column k's height
            self.assertEqual([isinstance(at("T", 0, k, i), int) for i in range(np_)],
                             [i < h0[k] for i in range(np_)], k)
        for s, st in enumerate(stages):
            for k in range(cols):
                f, h = st["adders"][k]
                for q in range(np_):                # adder q of column k: a full adder on bits 3q..3q+2, a half on two
                    want = 3 if q < f else 2 if q < f + h else 0
                    got = at("SM", s, k, q)
                    if want:
                        self.assertEqual(nl.reads(got), {at("T", s, k, 3 * q + b) for b in range(want)}, (s, k, q))
                    else:
                        self.assertFalse(isinstance(got, int), (s, k, q))      # no adder: a constant
                self.assertEqual([isinstance(at("T", s + 1, k, i), int) for i in range(np_)],
                                 [i < st["after"][k] for i in range(np_)], (s, k))

    def test_the_mul_array(self):
        for n in (8, 16):                           # drawn at 8; the caption's chain length is the one at 16
            with self.subTest(N=n):
                self.check_array(n)

    def check_array(self, n):
        nl = self.elab(multipliers.ARRAY_BYHAND, "mul_n", N=n)
        cell_of = {}
        for i in range(n):
            for j in range(n):
                if i:
                    cell_of[nl.net("s", i * (n + 1) + j)] = (i, j)
                    cell_of[nl.net("c", i * (n + 1) + j + 1)] = (i, j)
                else:
                    cell_of[nl.net("s", j)] = (0, j)                # row 0: pp[0] (no adder)
        stop = set(cell_of)
        for (i, j), src in multipliers.array(n).items():
            got = set()
            for out in (nl.net("s", i * (n + 1) + j), nl.net("c", i * (n + 1) + j + 1)):
                got |= {cell_of[x] for x in nl.reads(out, stop) if x in cell_of and cell_of[x] != (i, j)}
            want = set(src) | ({(0, j + 1)} if i == 1 and j + 1 < n else set())
            self.assertEqual(got, want, (i, j))

    def test_the_clmul_array(self):
        n = 8
        nl = self.elab(clmul.ARRAY, "clmul_n", N=n)
        r = lambda i, j: ("r", i * n + j)           # noqa: E731
        for (i, j), src in clmul.array(n).items():
            want = [("a", i), ("b", j)] + ([r(*src)] if src else [])
            self.assertEqual(nl.reads(nl.net(*r(i, j))), nets(nl, want), (i, j))
        chain = clmul.column_chain(n, n - 1)
        self.assertEqual(nl.net("p", n - 1), nl.net(*r(*chain[-1])))

    def test_the_clmul_column_trees(self):
        for n in (8, 6):
            nl = self.elab(clmul.TREE, "clmul_n", N=n)
            m = 2 * n - 1
            for k in range(m):
                for pos, (x, y) in clmul.tree(n).items():
                    self.assertEqual(nl.reads(nl.net("T", k * m + pos)), nets(nl, [("T", k * m + x), ("T", k * m + y)]),
                                     (n, k, pos))
                self.assertEqual(nl.net("p", k), nl.net("T", k * m + 2 * n - 2))

    def test_karatsuba_one_level(self):
        n = 16
        nl = self.elab(clmul.K1, "clmul_n", N=n)
        h, terms = clmul.karatsuba1(n)
        name = {"L": "rl", "M": "rm", "H": "rh"}

        def coeff(arr, c):                          # coefficient c of an array's product: its row c, else row H-1
            return (name[arr], c * h) if c < h else (name[arr], (h - 1) * h + c - h + 1)
        for i, ts in terms.items():
            want = nets(nl, [coeff(a, c) for a, c in ts])
            got = nl.net("pf", i)
            if not (len(want) == 1 and got in want):            # one term: pf[i] is an assign of it
                self.assertEqual(nl.reads(got), want, i)
            self.assertEqual(nl.net("p", i), nl.net("pf", i))
        for arr, lo_a, lo_b in (("rl", (0,), (0,)), ("rh", (h,), (h,)), ("rm", (0, h), (0, h))):
            for i in range(h):
                for j in range(h):
                    want = [("ap", i + o) for o in lo_a] + [("bp", j + o) for o in lo_b]
                    want += [(arr, (i - 1) * h + j + 1)] if i and j < h - 1 else []
                    self.assertEqual(nl.reads(nl.net(arr, i * h + j)), nets(nl, want), (arr, i, j))

    def test_karatsuba_levels(self):
        n = 16
        nl = self.elab(clmul.KLV, "clmul_n", N=n)
        levels, p, nodes = clmul.karatsuba_tree(n)
        t_all = 3 ** levels
        row = 4 * t_all
        for (l, t), (width, kind) in nodes.items():
            if l == 0:
                continue
            par = t // 3
            base = par * (p >> (l - 1))
            for v in ("av", "bv"):
                for b in range(width):
                    me = nl.net(v, l * row + t * width + b)
                    lo, hi = nl.net(v, (l - 1) * row + base + b), nl.net(v, (l - 1) * row + base + width + b)
                    if kind == "low":
                        self.assertEqual(me, lo)
                    elif kind == "high":
                        self.assertEqual(me, hi)
                    else:
                        self.assertEqual(nl.reads(me), {lo, hi})
        for t in range(t_all):                      # each leaf a 4 x 4 schoolbook product
            for c in range(7):
                want = [("av", levels * row + 4 * t + i) for i in range(4) if 0 <= c - i < 4]
                want += [("bv", levels * row + 4 * t + c - i) for i in range(4) if 0 <= c - i < 4]
                self.assertEqual(nl.reads(nl.net("rv", levels * 8 * t_all + 8 * t + c)), nets(nl, want))
        for l in range(levels):                     # each node's product reads its three children's, nothing else
            for t in range(3 ** l):
                slot = 2 * (p >> l)
                kids = {nl.net("rv", (l + 1) * 8 * t_all + (3 * t + c) * (p >> l) + b) for c in range(3)
                        for b in range(p >> l)}
                seen = set()
                for b in range(slot - 1):
                    me = nl.net("rv", l * 8 * t_all + t * slot + b)
                    got = {me} if me in kids else nl.reads(me)      # an assign of a child's bit, or XORs of them
                    self.assertTrue(got and got <= kids, (l, t, b))
                    seen |= got
                for c in range(3):                  # each child's product is read
                    child = {nl.net("rv", (l + 1) * 8 * t_all + (3 * t + c) * (p >> l) + b) for b in range(p >> l)}
                    self.assertTrue(seen & child, (l, t, c))

    def test_the_divider_cores(self):
        par = self.elab(divider.RESTORING, "fdiv", W=5, P=11)
        srt = self.elab(divider.SRT, "fdiv", W=5, P=11)
        steps, sw = divider.cores(11)["restoring"]
        stages, ew, fw = divider.cores(11)["srt"]

        def arith(nl):
            """{(cell type, output width, the named signal it drives)} of the add/sub cells."""
            out = []
            for c in nl.cells:
                if c["type"] in ("$add", "$sub"):
                    y = c["connections"]["Y"]
                    who = sorted({n for n, bits in nl.names.items() if not n.startswith("$") and y[0] in bits})
                    out.append((c["type"], len(y), tuple(who)))
            return out
        a_par, a_srt = arith(par), arith(srt)
        dd = [x for x in a_par if "dd" in x[2]]
        self.assertEqual(len(dd), steps)
        self.assertTrue(all(t == "$sub" and w == sw for t, w, _ in dd))
        es = [x for x in a_srt if "es" in x[2]]
        rs = [x for x in a_srt if "rs" in x[2]]
        self.assertEqual(len(es), stages)
        self.assertTrue(all(t == "$add" and w == ew for t, w, _ in es))
        self.assertEqual([(t, w) for t, w, _ in rs], [("$add", fw)])
        shared_par = sorted((t, w) for t, w, who in a_par if "dd" not in who)
        shared_srt = sorted((t, w) for t, w, who in a_srt if "es" not in who and "rs" not in who)
        self.assertEqual(shared_par, shared_srt)           # the rest of the datapath: the same adders in both
        ge_par = [c for c in par.cells if c["type"] == "$ge"]
        ge_srt = [c for c in srt.cells if c["type"] == "$ge"]
        self.assertEqual(len(ge_par), steps)
        self.assertTrue(all(len(c["connections"]["A"]) == sw for c in ge_par))
        self.assertEqual(len(ge_srt), 4 * stages)
        self.assertTrue(all(len(c["connections"]["A"]) == 7 for c in ge_srt))

    def test_the_srt_selection(self):
        n_stages = divider.cores(11)["srt"][0]
        script = ["read_verilog -sv " + design_path(divider.SRT), "hierarchy -top fdiv", "proc", "opt_clean"]
        for da in range(8):
            script.append(f"eval -set da {da} -show t2 -show t1 -show t0 -show tm")
        for da in range(8):
            for yb in range(128):
                rep = format(yb, "07b") * n_stages
                script.append(f"eval -set da {da} -set yb {7 * n_stages}'b{rep} -show g2 -show g1 -show g0 -show gm")
        path = os.path.join(self.tmp.name, "s.ys")
        with open(path, "w") as fh:
            fh.write("\n".join(script) + "\n")
        out = subprocess.run(yosys_cmd() + ["-s", path], check=True, capture_output=True, text=True).stdout
        vals = re.findall(r"Eval result: \\(\w+) = \d+'([01]+)\.", out)
        th, k = {}, 0
        for da in range(8):
            for q in (2, 1, 0, -1):
                name, bits = vals[k]
                k += 1
                th[(q, da)] = int(bits, 2)
        for (q, da), v in th.items():
            self.assertEqual(v, divider.THRESHOLDS[q][da], (q, da))
        for da in range(8):
            for yb in range(128):
                g = {}
                for name in ("g2", "g1", "g0", "gm"):
                    nm, bits = vals[k]
                    k += 1
                    self.assertEqual(nm, name)
                    self.assertIn(bits, ("0" * n_stages, "1" * n_stages))
                    g[name] = bits[0] == "1"
                got = 2 if g["g2"] else 1 if g["g1"] else 0 if g["g0"] else -1 if g["gm"] else -2
                self.assertEqual(got, divider.digit(yb, da), (da, yb))


# ---------------------------------------------------------------------------------------------------------------
# the checks against the designs: Icarus Verilog

def simulate(sv, tb, tmp):
    """Compile `sv` with the testbench text `tb` and run it: its standard output."""
    out = os.path.join(tmp, "sim")
    tbp = os.path.join(tmp, "tb.sv")
    with open(tbp, "w") as fh:
        fh.write(tb)
    subprocess.run(["iverilog", "-g2012", "-o", out, sv, tbp], check=True, capture_output=True)
    return subprocess.run(["vvp", "-n", out], check=True, capture_output=True, text=True).stdout


@unittest.skipIf(missing("iverilog", "vvp"), missing("iverilog", "vvp"))
class IcarusTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)

    def test_the_sorter_table_is_both_designs(self):
        n, w = clocked.SORTER_N, clocked.SORTER_W
        rows = clocked.sorter_run(n, clocked.SORTER_INPUTS, clocked.SORTER_EDGES)
        ins = list(clocked.SORTER_INPUTS)
        stim = "".join(f"    in_valid = {1 if e < len(ins) else 0}; in_data = {ins[e] if e < len(ins) else 0};\n"
                       "    @(posedge clk); #1;\n"
                       '    $display("%0d %0d %0d %0d", dut.data, dut.tok, out_valid, out_data);\n'
                       "    @(negedge clk);\n" for e in range(clocked.SORTER_EDGES))
        tb = (f"module tb; logic clk = 0, rst = 1, start = 0, in_valid = 0; logic [{w - 1}:0] in_data = 0;\n"
              f"  logic out_valid; logic [{w - 1}:0] out_data;\n"
              f"  sorter #(.N({n}), .W({w})) dut(.*);\n  always #5 clk = ~clk;\n"
              "  initial begin\n    @(negedge clk); @(negedge clk); rst = 0;\n"
              '    $display("%0d %0d", dut.data, dut.tok);\n' + stim + "    $finish;\n  end\nendmodule\n")
        for sha in figs.get("sorter-insertion").designs:
            with self.subTest(design=os.path.basename(design_path(sha))[:12]):
                lines = simulate(design_path(sha), tb, self.tmp.name).split("\n")
                self.assertEqual(lines[0], "0 0")                          # after reset: every cell and token 0
                for s, line in zip(rows, lines[1:]):
                    data, tok, ov, od = map(int, line.split())
                    self.assertEqual([(data >> (k * w)) & ((1 << w) - 1) for k in range(n)], s["cells"])
                    self.assertEqual([(tok >> k) & 1 for k in range(n)], s["tok"])
                    self.assertEqual((ov, od), (s["ov"], s["od"]))

    def test_the_arbiter_table(self):
        n = clocked.ARB_N
        rows = clocked.arbiter_run(n, clocked.ARB_REQS)
        stim = "".join(f"    req = {r};\n    @(posedge clk); #1;\n"
                       '    $display("%0d %0d", gnt, dut.mask);\n    @(negedge clk);\n' for r in clocked.ARB_REQS)
        tb = (f"module tb; logic clk = 0, rst = 1; logic [{n - 1}:0] req = 0, gnt;\n"
              f"  arbiter #(.N({n})) dut(.*);\n  always #5 clk = ~clk;\n"
              '  initial begin\n    @(negedge clk); @(negedge clk); rst = 0;\n    $display("%0d %0d", gnt, dut.mask);\n'
              + stim + "    $finish;\n  end\nendmodule\n")
        lines = simulate(design_path(clocked.RR_MASK), tb, self.tmp.name).split("\n")
        self.assertEqual(lines[0], f"0 {(1 << n) - 1}")
        for s, line in zip(rows, lines[1:]):
            gnt, mask = map(int, line.split())
            self.assertEqual((gnt, mask), (s["gnt"], s["mask_after"]))

    def matmul_tb(self, n, w, acc, a, b, edges, extra=""):
        def pack(m, width):
            v = 0
            for i in range(n):
                for j in range(n):
                    v |= (m[i][j] & ((1 << width) - 1)) << ((i * n + j) * width)
            return v
        return (f"module tb; logic clk = 0, rst = 1, start = 0; logic [{n * n * w - 1}:0] A = {n * n * w}'d"
                f"{pack(a, w)}, B = {n * n * w}'d{pack(b, w)};\n  logic done; logic [{n * n * acc - 1}:0] C;\n"
                f"  matmul #(.N({n}), .W({w}), .AccW({acc})) dut(.*);\n  always #5 clk = ~clk;\n"
                "  initial begin\n    @(negedge clk); @(negedge clk); rst = 0; start = 1;\n"
                "    @(posedge clk); #1; @(negedge clk); start = 0;\n"
                f"    repeat ({edges}) begin @(posedge clk); #1; $display(\"%0d %0d{' %0d' if extra else ''}\", "
                f"done, C{', ' + extra if extra else ''}); @(negedge clk); end\n    $finish;\n  end\nendmodule\n")

    def test_the_matmul_schedules(self):
        n, w, acc = 4, 8, 32
        rnd = random.Random(3)
        a = [[rnd.randrange(-128, 128) for _ in range(n)] for _ in range(n)]
        b = [[rnd.randrange(-128, 128) for _ in range(n)] for _ in range(n)]
        mask = (1 << acc) - 1

        def entries(v):
            return [[(v >> ((i * n + j) * acc)) & mask for j in range(n)] for i in range(n)]

        def partial(ks):
            return [[sum(a[i][k] * b[k][j] for k in ks) & mask for j in range(n)] for i in range(n)]
        figures = (("matmul-schedule-g1", "g1", (matmul.G1,)), ("matmul-schedule-four", "four", (matmul.FOUR,
                   matmul.FOUR_8)), ("matmul-schedule-two", "two", (matmul.TWO, matmul.TWO_B)),
                   ("matmul-schedule-free", "free", (matmul.FREE,)), ("matmul-schedule-reg", "reg", (matmul.REG,)))
        for name, v, sha in ((n_, v_, s_) for n_, v_, ss in figures for s_ in ss):
            with self.subTest(figure=name, design=sha[:12]):
                self.assertIn(sha, figs.get(name).designs)
                rows = matmul.schedule(v)
                lines = simulate(design_path(sha), self.matmul_tb(n, w, acc, a, b, len(rows) + 2,
                                                                  "dut.P" if v == "reg" else ""), self.tmp.name)
                lines = lines.split("\n")
                for s, line in zip(rows, lines):
                    vals = list(map(int, line.split()))
                    self.assertEqual(bool(vals[0]), s["done"], s["edge"])
                    self.assertEqual(entries(vals[1]), partial(s["C"]), s["edge"])
                    if v == "reg":
                        self.assertEqual(entries(vals[2]), partial(s["P"]), s["edge"])
                # after the figure's last edge nothing changes (the product stays in C, done stays up)
                for line in lines[len(rows):len(rows) + 2]:
                    vals = list(map(int, line.split()))
                    self.assertEqual((vals[0], entries(vals[1])), (1, partial(range(n))))

    def test_the_spatial_pipeline(self):
        n, w, acc = 4, 8, 32
        rnd = random.Random(4)
        a = [[rnd.randrange(-128, 128) for _ in range(n)] for _ in range(n)]
        b = [[rnd.randrange(-128, 128) for _ in range(n)] for _ in range(n)]
        mask = (1 << acc) - 1
        levels, names, table, into_c, done = matmul.pipeline(n)
        dot = lambda m: sum(a[m // n][k] * b[k][m % n] for k in range(n)) & mask        # noqa: E731
        # after each edge: done, C's top word (C is never cleared), and every stage the figure draws: the operand
        # registers' lane 0, the leaf of lane 0 (its product), tree node 1 (lanes 0 and 1) and the root (node 0)
        p_leaves = 1 << levels
        probes = (f"dut.pcu_va[{acc - 1}:0], dut.pcu_vb[{acc - 1}:0], dut.pcu_tr[{p_leaves * acc - 1}:"
                  f"{(p_leaves - 1) * acc}], dut.pcu_tr[{2 * acc - 1}:{acc}], dut.pcu_tr[{acc - 1}:0]")
        tb = self.matmul_tb(n, w, acc, a, b, done, probes).replace(
            ", done, C,", f", done, C[{n * n * acc - 1}:{(n * n - 1) * acc}],").replace(
            '"%0d %0d %0d"', '"%0d %0d %0d %0d %0d %0d %0d"')
        tb = tb.replace("    $finish;", '    $display("%0d", C);\n    $finish;')
        lines = simulate(design_path(matmul.PIPE), tb, self.tmp.name).split("\n")
        sx = lambda v: (v & mask) - ((v & mask) >> (acc - 1) << acc)            # noqa: E731  (AccW bits, signed)
        self.assertEqual(levels, 2)                 # the stages below: operands, products, tree level 1, root
        for t in range(1, done + 1):                # line t - 1 is after edge t
            dn, top, va, vb, leaf, node1, root = lines[t - 1].split()
            self.assertEqual(dn == "1", t >= done, t)
            row = table[t]
            if row[1] is not None:                  # operands: lane 0 holds A[i][0] and B[0][j] of its item
                i, j = divmod(row[1], n)
                self.assertEqual((sx(int(va)), sx(int(vb))), (a[i][0], b[0][j]), t)
            if row[2] is not None:                  # products: lane 0's leaf
                i, j = divmod(row[2], n)
                self.assertEqual(int(leaf), (a[i][0] * b[0][j]) & mask, t)
            if row[3] is not None:                  # tree level 1: node 1 = lanes 0 and 1
                i, j = divmod(row[3], n)
                self.assertEqual(int(node1), (a[i][0] * b[0][j] + a[i][1] * b[1][j]) & mask, t)
            m = row[levels + 2]                     # the root stage's item after edge t
            if m is not None:
                self.assertEqual(int(root), dot(m), t)
            if t in into_c:
                self.assertEqual(int(top), dot(into_c[t]), t)
        c = int(lines[done])
        self.assertEqual([(c >> (k * acc)) & mask for k in range(n * n)], [dot(m) for m in range(n * n)])

    # the task pages' timing diagrams and the two ember-stoat worked runs (2026-11-30): one reset entry (rst = 1, the
    # other inputs 0) from power-up, then the figure's entries; the state after each edge printed

    def one_reset_tb(self, module, params, decls, entries, show):
        """A testbench: `decls` the signals, one reset entry, then `entries` (a list of assignments, one string per
        entry), `show` the $display after each edge (the reset's first)."""
        stim = "".join(f"    {e}\n    @(posedge clk); #1;\n    {show}\n    @(negedge clk);\n" for e in entries)
        return (f"module tb; logic clk = 0; {decls}\n  {module} #({params}) dut(.*);\n  always #5 clk = ~clk;\n"
                f"  initial begin\n    @(posedge clk); #1;\n    {show}\n    @(negedge clk); rst = 0;\n"
                + stim + "    $finish;\n  end\nendmodule\n")

    def test_the_sorter_handshake(self):
        n, w = clocked.SORTER_N, clocked.SORTER_W
        ins, outs = clocked.handshake_run(n, clocked.SORTER_INPUTS)
        entries = [f"start = {ins[c][1]}; in_valid = {ins[c][2]}; in_data = {ins[c][3] or 0};"
                   for c in range(0, clocked.HS_LAST)]
        tb = self.one_reset_tb("sorter", f".N({n}), .W({w})",
                               f"logic rst = 1, start = 0, in_valid = 0; logic [{w - 1}:0] in_data = 0;\n"
                               f"  logic out_valid; logic [{w - 1}:0] out_data;", entries,
                               '$display("%b %b", out_valid, out_data);')
        lines = simulate(design_path(clocked.SORTER_INS), tb, self.tmp.name).split("\n")
        self.assertEqual(ins[clocked.HS_FIRST][:3], (1, 0, 0))
        for c, line in zip(range(clocked.HS_FIRST, clocked.HS_LAST), lines):
            ov, od = line.split()
            want_ov, want_od = outs[c]
            self.assertEqual(ov, str(want_ov), c)
            if want_ov:
                self.assertEqual(int(od, 2), want_od, c)
        last = max(c for c, (v, _) in outs.items() if v)
        self.assertEqual(last, 2 * n)                     # par's latency, from the edge that samples start
        self.assertEqual([v for c, (ov, v) in sorted(outs.items()) if ov], sorted(clocked.SORTER_INPUTS))

    def test_the_arbiter_timing(self):
        n = clocked.ARB_N
        req, gnt = clocked.arbiter_timing_rows(n, clocked.ARB_T_REQS)
        tb = self.one_reset_tb("arbiter", f".N({n})", f"logic rst = 1; logic [{n - 1}:0] req = 0, gnt;",
                               [f"req = {r};" for r in clocked.ARB_T_REQS], '$display("%b", gnt);')
        lines = simulate(design_path(clocked.RR_MASK), tb, self.tmp.name).split("\n")
        for c, line in zip(range(-1, len(clocked.ARB_T_REQS)), lines):
            self.assertEqual(int(line, 2), gnt[c], c)

    def test_the_onecmp_table(self):
        n, w = clocked.SORTER_N, clocked.SORTER_W
        rows = clocked.onecmp_run(n, clocked.SORTER_INPUTS, clocked.ONECMP_EDGES)
        ins = list(clocked.SORTER_INPUTS)
        entries = [f"in_valid = {1 if e < len(ins) else 0}; in_data = {ins[e] if e < len(ins) else 0};"
                   for e in range(clocked.ONECMP_EDGES)]
        tb = self.one_reset_tb("sorter", f".N({n}), .W({w})",
                               f"logic rst = 1, start = 0, in_valid = 0; logic [{w - 1}:0] in_data = 0;\n"
                               f"  logic out_valid; logic [{w - 1}:0] out_data;", entries,
                               '$display("%b %b %b %b", dut.data, dut.tok, out_valid, out_data);')
        lines = simulate(design_path(clocked.SORTER_ONECMP), tb, self.tmp.name).split("\n")
        self.assertEqual(len(rows), clocked.ONECMP_EDGES + 1)
        for e, (s, line) in enumerate(zip(rows, lines)):
            data, tok, ov, od = line.split()
            cells = [data[len(data) - (k + 1) * w: len(data) - k * w] for k in range(n)]
            self.assertEqual([None if set(c) - {"0", "1"} else int(c, 2) for c in cells], s["cells"], e)
            self.assertEqual([int(tok[n - 1 - k]) for k in range(n)], s["tok"], e)
            self.assertEqual(int(ov), s["ov"], e)
            if s["ov"]:
                self.assertEqual(int(od, 2), s["od"], e)
        outs = [(e, s["od"]) for e, s in enumerate(rows) if s["ov"]]
        self.assertEqual([v for _, v in outs], sorted(ins))
        self.assertEqual([e for e, _ in outs], list(range(n, 2 * n)))          # latency 2N - 1 after start (entry 0)

    def test_the_nogrant_table(self):
        n = clocked.ARB_N
        rows = clocked.nogrant_run(n, clocked.ARB_NG_REQS)
        entries = [f"req = {r};" for r in clocked.ARB_NG_REQS]
        tb = self.one_reset_tb("arbiter", f".N({n})", f"logic rst = 1; logic [{n - 1}:0] req = 0, gnt;", entries,
                               '$display("%b %b %b", gnt, dut.mask, dut.valid);')
        lines = simulate(design_path(clocked.ARB_NOGRANT), tb, self.tmp.name).split("\n")
        self.assertEqual(lines[0], "0" * n + " " + "0" * n + " 0")
        for s, line in zip(rows, lines[1:]):
            g, mask, valid = line.split()
            self.assertEqual((int(g, 2), int(mask, 2), int(valid)), (s["gnt"], s["mask_after"], s["valid_after"]))
        tb = self.one_reset_tb("arbiter", f".N({n})", f"logic rst = 1; logic [{n - 1}:0] req = 0, gnt;", entries,
                               '$display("%b", gnt);')
        par = simulate(design_path(clocked.RR_MASK), tb, self.tmp.name).split("\n")
        self.assertEqual([int(x, 2) for x in par[1:len(rows) + 1]], [s["par"] for s in rows])
        self.assertTrue(any(s["par"] != s["gnt"] for s in rows))           # the figure shows a difference

    # -- the figures of the matmul writeups beside the schedules (2026-11-30): each design run once on random matrices
    # at the scoring point, every register word the figure labels read after every edge it shows

    def probe(self, sha, edges, words, seed):
        """Simulate the design whose sha256 is `sha` after two reset cycles and a start (A, B random W-bit matrices)
        and read, after the start edge (edge 0) and each of the `edges` edges after it, `done` and each of `words`
        (expressions of the design's registers, one word each). Returns (A, B, [[done, word...] per edge]), a word
        that holds an x read as None."""
        n, w, acc = 4, 8, 32
        rnd = random.Random(seed)
        a = [[rnd.randrange(-128, 128) for _ in range(n)] for _ in range(n)]
        b = [[rnd.randrange(-128, 128) for _ in range(n)] for _ in range(n)]

        def pack(m):
            return sum((m[i][j] & 0xFF) << ((i * n + j) * w) for i in range(n) for j in range(n))
        fmt = " ".join(["%0d"] * (1 + len(words)))
        show = f'$display("{fmt}", done{"".join(", " + x for x in words)});'
        tb = (f"module tb; logic clk = 0, rst = 1, start = 0; logic [{n * n * w - 1}:0] A = {n * n * w}'d{pack(a)}, "
              f"B = {n * n * w}'d{pack(b)};\n  logic done; logic [{n * n * acc - 1}:0] C;\n"
              f"  matmul #(.N({n}), .W({w}), .AccW({acc})) dut(.*);\n  always #5 clk = ~clk;\n"
              "  initial begin\n    @(negedge clk); @(negedge clk); rst = 0; start = 1;\n"
              f"    @(posedge clk); #1; {show} @(negedge clk); start = 0;\n"
              f"    repeat ({edges}) begin @(posedge clk); #1; {show} @(negedge clk); end\n"
              "    $finish;\n  end\nendmodule\n")
        out = simulate(design_path(sha), tb, self.tmp.name)
        rows = [[int(v) if v.isdigit() else None for v in line.split()] for line in out.strip().split("\n")
                if re.match(r"[0-9xz]", line)]                              # (not vvp's "$finish called" line)
        self.assertEqual(len(rows), edges + 1)
        return a, b, rows

    @staticmethod
    def sums(a, b, width=32):
        """part(i, j, ks): the terms ks of entry (i, j) of A·B, modulo 2^width."""
        return lambda i, j, ks: sum(a[i][k] * b[k][j] for k in ks) & ((1 << width) - 1)

    def test_the_matmul_operand_figures(self):
        n, w, acc = 4, 8, 32
        mask = (1 << acc) - 1
        for name, variant, shas, names in matmul.OPERAND_FIGURES:
            banks, regs, _ = matmul.operands(variant)
            words, where = [], []                    # the expressions read, and what each one is
            for key, _, rows, cols, labels, _ in banks:
                for m in range(rows * cols):
                    words.append(f"dut.{names[key]}[{(m + 1) * w - 1}:{m * w}]")
                    where.append(("bank", key, m))
            for key, ln, labels, _ in regs:
                for i in range(n):
                    for j in range(n):
                        for q in range(ln):
                            m = (i * n + j) * ln + q
                            words.append(f"dut.{names[key]}[{(m + 1) * w - 1}:{m * w}]")
                            where.append(("reg", key, (i, j, q)))
            words += [f"dut.C[{(m + 1) * acc - 1}:{m * acc}]" for m in range(n * n)]
            for sha in shas:
                with self.subTest(figure=name, design=sha[:12]):
                    a, b, rows = self.probe(sha, 2, words, 5)
                    part = self.sums(a, b)

                    def value(lab):
                        if lab is None:
                            return 0
                        m = a if lab[0] == "a" else b
                        return m[lab[1]][lab[2]] & 0xFF
                    got = dict(zip(where, rows[1][1:]))     # after edge 1
                    bank = {bk[0]: bk for bk in banks}
                    reg = {r[0]: r for r in regs}
                    for (kind, key, at), v in got.items():
                        want = (bank[key][4][at] if kind == "bank" else reg[key][2][at[:2]][at[2]])
                        self.assertEqual(v, value(want), (key, at))
                    c1, c2 = rows[1][-n * n:], rows[2][-n * n:]
                    for i in range(n):
                        for j in range(n):
                            self.assertEqual(c1[i * n + j], part(i, j, [0]))
                            # the words in the accent are the ones the cell multiplies in the next cycle
                            read = [bk[4][bk[5][(i, j)]] for bk in banks if (i, j) in bk[5]]
                            read += [r[2][(i, j)][r[3][(i, j)]] for r in regs if r[3][(i, j)] is not None]
                            sx = [value(x) - ((value(x) >> 7) << 8) for x in read]
                            self.assertEqual(c2[i * n + j], (c1[i * n + j] + sx[0] * sx[1]) & mask)

    def test_the_broadcast_array(self):
        n, acc = 4, 32
        pe, c, done = matmul.ws_broadcast()
        words = [f"dut.ps[{(m + 1) * acc - 1}:{m * acc}]" for m in range(n * n)]
        words += [f"dut.C[{(m + 1) * acc - 1}:{m * acc}]" for m in range(n * n)]
        for sha in figs.get("matmul-spacetime-broadcast").designs:
            with self.subTest(design=sha[:12]):
                a, b, rows = self.probe(sha, done + 1, words, 6)
                part = self.sums(a, b)
                for (k, t), u in pe.items():
                    for j in range(n):
                        self.assertEqual(rows[t][1 + k * n + j], part(u, j, range(k + 1)), (k, t))
                for (i, t), u in c.items():
                    for j in range(n):
                        self.assertEqual(rows[t][1 + n * n + i * n + j], part(u, j, range(n)), (i, t))
                self.assertEqual([r[0] for r in rows], [int(t >= done) for t in range(done + 2)])

    def test_the_weight_fifo_array(self):
        n, w, acc = 4, 8, 32
        pe, accs, done = matmul.tpu()
        words = [f"dut.ps[{(m + 1) * acc - 1}:{m * acc}]" for m in range(n * n)]
        words += [f"dut.wsh[{(m + 1) * w - 1}:{m * w}]" for m in range(n * n)]
        words += [f"dut.C[{(m + 1) * acc - 1}:{m * acc}]" for m in range(n * n)]
        for sha in figs.get("matmul-spacetime-fifo").designs:
            with self.subTest(design=sha[:12]):
                a, b, rows = self.probe(sha, done + 1, words, 7)
                part = self.sums(a, b)
                for (k, j, i), t in pe.items():
                    self.assertEqual(rows[t][1 + k * n + j], part(i, j, range(k + 1)), (k, j, t))
                for t in range(1, n + 1):                   # the shadow weights: B's rows from the top, last first
                    for k in range(t):
                        for j in range(n):
                            self.assertEqual(rows[t][1 + n * n + k * n + j], b[n - t + k][j] & 0xFF, (t, k, j))
                cw = lambda t, j: [rows[t][1 + 2 * n * n + i * n + j] for i in range(n)]   # noqa: E731
                for j in range(n):
                    lo, hi = min(accs[(j, i)] for i in range(n)), max(accs[(j, i)] for i in range(n))
                    for t in range(1, done + 2):            # a column's words change only on its window's edges
                        if not lo <= t <= hi:
                            self.assertEqual(cw(t, j), cw(t - 1, j), (j, t))
                    self.assertEqual(cw(hi, j), [part(i, j, range(n)) for i in range(n)], j)
                self.assertEqual([r[0] for r in rows], [int(t >= done) for t in range(done + 2)])

    def test_the_core_meshes(self):
        n, acc = 4, 32
        words = [f"dut.C[{(m + 1) * acc - 1}:{m * acc}]" for m in range(n * n)]
        for name, early in (("matmul-spacetime-mesh-late", False), ("matmul-spacetime-mesh", True)):
            off, done = matmul.mesh(early)
            for sha in figs.get(name).designs:
                with self.subTest(figure=name):
                    a, b, rows = self.probe(sha, done + 1, words, 8)
                    part = self.sums(a, b)
                    for t in range(done + 2):
                        for i in range(n):
                            for j in range(n):
                                m = min(max(t - (i + j) - off + 1, 0), n)
                                self.assertEqual(rows[t][1 + i * n + j], part(i, j, range(m)), (i, j, t))
                    self.assertEqual([r[0] for r in rows], [int(t >= done) for t in range(done + 2)])

    def test_the_timetable(self):
        n, w, acc = 4, 8, 32
        tt = matmul.timetable()
        done = tt["done"]
        words = [f"dut.sa[{(i + 1) * w - 1}:{i * w}]" for i in range(n)]
        words += [f"dut.sb[{(j + 1) * w - 1}:{j * w}]" for j in range(n)]
        words += [f"dut.sp[{(m + 1) * 2 * w - 1}:{m * 2 * w}]" for m in range(n * n)]
        for reg in ("acc", "sc", "C"):
            words += [f"dut.{reg}[{(m + 1) * acc - 1}:{m * acc}]" for m in range(n * n)]
        (sha,) = figs.get("matmul-spacetime-timetable").designs
        a, b, rows = self.probe(sha, done + 1, words, 9)
        part = self.sums(a, b)
        for t, k in tt["stream"].items():
            self.assertEqual(rows[t][1:1 + n], [a[i][k] & 0xFF for i in range(n)], t)
            self.assertEqual(rows[t][1 + n:1 + 2 * n], [b[k][j] & 0xFF for j in range(n)], t)
        for t, k in tt["prod"].items():
            self.assertEqual(rows[t][1 + 2 * n:1 + 2 * n + n * n],
                             [(a[m // n][k] * b[k][m % n]) & 0xFFFF for m in range(n * n)], t)
        base = 1 + 2 * n + n * n
        for off, key in ((0, "acc"), (n * n, "res")):
            for t, k in tt[key].items():
                if t <= done + 1:
                    self.assertEqual(rows[t][base + off:base + off + n * n],
                                     [part(m // n, m % n, range(k + 1)) for m in range(n * n)], (key, t))
        self.assertEqual(rows[done][base + 2 * n * n:], [part(m // n, m % n, range(n)) for m in range(n * n)])
        self.assertEqual([r[0] for r in rows], [int(t >= done) for t in range(done + 2)])

    def test_gemminis_array(self):
        n, w, acc = 4, 8, 32
        wt, at, out, done = matmul.gemmini()
        words = [f"dut.c1[{(m + 1) * w - 1}:{m * w}]" for m in range(n * n)]
        words += [f"dut.m_a[{(m + 1) * w - 1}:{m * w}]" for m in range(n * n)]
        words += [f"dut.m_b[{(m + 1) * acc - 1}:{m * acc}]" for m in range(n * n)]
        words += [f"dut.C[{(m + 1) * acc - 1}:{m * acc}]" for m in range(n * n)]
        (sha,) = figs.get("matmul-spacetime-gemmini").designs
        a, b, rows = self.probe(sha, done + 1, words, 10)
        part = self.sums(a, b)
        for (r, c, q), t in wt.items():
            self.assertEqual(rows[t][1 + r * n + c], b[q][c] & 0xFF, (r, c, q))
        for (r, c, u), t in at.items():
            self.assertEqual(rows[t][1 + n * n + r * n + c], a[u][r] & 0xFF, (r, c, u))
            if r:                                           # the b register: the terms of the rows above
                self.assertEqual(rows[t][1 + 2 * n * n + r * n + c], part(u, c, range(r)), (r, c, u))
        for u, t in out.items():
            for tt in range(t, done + 2):
                self.assertEqual(rows[tt][1 + 3 * n * n + u * n:1 + 3 * n * n + u * n + n],
                                 [part(u, c, range(n)) for c in range(n)], (u, tt))
            self.assertIsNone(rows[t - 1][1 + 3 * n * n + u * n])      # written on that edge, never before
        self.assertEqual([r[0] for r in rows], [int(t >= done) for t in range(done + 2)])

    def test_the_cubes(self):
        n, acc = 4, 32
        rows, done = matmul.cube("tree")
        nodes = 2 * n - 1
        words = [f"dut.T[{((e * nodes + x) + 1) * acc - 1}:{(e * nodes + x) * acc}]" for e in range(n * n)
                 for x in range(nodes)]
        words += [f"dut.C[{(m + 1) * acc - 1}:{m * acc}]" for m in range(n * n)]
        (sha,) = figs.get("matmul-cube-tree").designs
        a, b, sim = self.probe(sha, done + 1, words, 11)
        part = self.sums(a, b)
        labels = {}
        for x in range(nodes):                       # heap node x: its leaves' terms, from the model's rows
            lo = hi = x
            while lo < n - 1:
                lo, hi = 2 * lo + 1, 2 * hi + 2
            labels[x] = (lo - (n - 1), hi - (n - 1))
        held = {lab: spans for lab, spans in rows}
        for x in range(nodes):
            name = "root" if x == 0 else (f"leaf {labels[x][0]}" if x >= n - 1 else f"node {x}")
            for t, (lo, hi) in held[name].items():
                if t <= done + 1:
                    self.assertEqual((lo, hi), labels[x])
                    for e in range(n * n):
                        self.assertEqual(sim[t][1 + e * nodes + x], part(e // n, e % n, range(lo, hi + 1)), (x, t))
        for t in held["C"]:
            if t <= done + 1:
                self.assertEqual(sim[t][1 + n * n * nodes:], [part(e // n, e % n, range(n)) for e in range(n * n)])
        self.assertEqual([r[0] for r in sim], [int(t >= done) for t in range(done + 2)])
        rows, done = matmul.cube("chain")
        words = [f"dut.cube_acc[{(m + 1) * acc - 1}:{m * acc}]" for m in range(n * n * n)]
        words += [f"dut.C[{(m + 1) * acc - 1}:{m * acc}]" for m in range(n * n)]
        for sha in figs.get("matmul-cube-chain").designs:
            with self.subTest(design=sha[:12]):
                a, b, sim = self.probe(sha, done + 1, words, 12)
                part = self.sums(a, b)
                for d_, (lab, spans) in enumerate(rows[:n]):
                    for t, (lo, hi) in spans.items():
                        for e in range(n * n):
                            self.assertEqual(sim[t][1 + d_ * n * n + e], part(e // n, e % n, range(lo, hi + 1)))
                for t in rows[n][1]:
                    self.assertEqual(sim[t][1 + n * n * n:], [part(e // n, e % n, range(n)) for e in range(n * n)])
                self.assertEqual([r[0] for r in sim], [int(t >= done) for t in range(done + 2)])

    def test_the_pim_program(self):
        n, acc = 4, 32
        prog = matmul.pim()
        done = len(prog)
        words = ["dut.ph", "dut.j", "dut.k"] + [f"dut.grfb[{(r + 1) * acc - 1}:{r * acc}]" for r in range(n)]
        for sha in figs.get("matmul-pim-program").designs:
            with self.subTest(design=sha[:12]):
                a, b, rows = self.probe(sha, done + 1, words, 13)
                part = self.sums(a, b)
                for c, (cmd, j, k) in enumerate(prog, 1):    # cycle c runs the command the state holds after edge c-1
                    self.assertEqual(rows[c - 1][1:4], [matmul.PIM_CODES[cmd], j, k], c)
                    if cmd == "RD":                          # and after its edge every bank r has the terms 0..k
                        self.assertEqual(rows[c][4:], [part(r, j, range(k + 1)) for r in range(n)], c)
                self.assertEqual([r[0] for r in rows], [int(t >= done) for t in range(done + 2)])

    def test_the_handshake(self):
        """matmul_g1.sv driven entry by entry as the figure draws it: done in every snapshot, and C = A·B wherever the
        figure shows a product; the operands outside their windows are random (free)."""
        n, w, acc = 4, 8, 32
        rnd = random.Random(14)
        hs = matmul.handshake()
        ops = [([[rnd.randrange(-128, 128) for _ in range(n)] for _ in range(n)],
                [[rnd.randrange(-128, 128) for _ in range(n)] for _ in range(n)]) for _ in matmul.HS_STARTS]

        def pack(m):
            return sum((m[i][j] & 0xFF) << ((i * n + j) * w) for i in range(n) for j in range(n))
        lines = []
        for s in hs:
            a, b = ops[s["ops"]] if s["ops"] is not None else (
                [[rnd.randrange(-128, 128) for _ in range(n)] for _ in range(n)] for _ in range(2))
            lines.append(f"    rst = {int(s['rst'])}; start = {int(s['start'])}; A = {n * n * w}'d{pack(a)}; "
                         f"B = {n * n * w}'d{pack(b)};\n    @(posedge clk); #1; $display(\"%0d %0d\", done, C);\n"
                         "    @(negedge clk);\n")
        tb = (f"module tb; logic clk = 0, rst, start; logic [{n * n * w - 1}:0] A, B;\n  logic done; "
              f"logic [{n * n * acc - 1}:0] C;\n  matmul #(.N({n}), .W({w}), .AccW({acc})) dut(.*);\n"
              "  always #5 clk = ~clk;\n  initial begin\n" + "".join(lines) + "    $finish;\n  end\nendmodule\n")
        out = [line for line in simulate(design_path(matmul.G1), tb, self.tmp.name).strip().split("\n")
               if re.match(r"[0-9xz]", line)]
        self.assertEqual(len(out), len(hs))
        mask = (1 << acc) - 1
        for e, (s, line) in enumerate(zip(hs, out)):
            dn, c = line.split()
            if e >= len(matmul.HS_RST):                     # from the first snapshot after the release on
                self.assertEqual(dn == "1", s["done"], e)
            if s["C"] is not None:
                a, b = ops[s["C"]]
                want = [sum(a[i][k] * b[k][j] for k in range(n)) & mask for i in range(n) for j in range(n)]
                self.assertEqual([(int(c) >> (m * acc)) & mask for m in range(n * n)], want, e)


@unittest.skipIf(missing("yosys"), missing("yosys"))
class YosysTest2(unittest.TestCase):
    """The figures of 2026-11-30 against the netlists Yosys elaborates: the divider datapaths, the S-box layers, the
    tutorial's gates."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)

    def elab(self, sha, top, **params):
        return Netlist(design_path(sha), top, params, self.tmp.name)

    def test_the_datapaths(self):
        w, p = 5, 11
        for variant, sha in (("par", divider.RESTORING), ("d2", divider.D2), ("newton", divider.NEWTON)):
            with self.subTest(variant=variant):
                m = divider.datapath(variant, w, p)
                nl = self.elab(sha, "fdiv", W=w, P=p)

                def driving(type_, name):
                    """The cells of `type_` whose output bits are bits of the named signal `name`."""
                    bits = set(nl.names[name])
                    return [c for c in nl.cells if c["type"] == type_ and set(c["connections"]["Y"]) & bits]
                self.assertEqual(len(driving("$mux", "na_r")), m["norm"])
                self.assertEqual(len(driving("$mux", "nb_r")), m["norm"])
                kind, steps = m["core"]
                if kind == "restoring":
                    self.assertEqual(len(driving("$sub", "dd")), steps)
                else:
                    self.assertEqual(len(driving("$mul", "dr")), steps)
                    self.assertEqual(len(driving("$mul", "ru")), steps)
                self.assertEqual(len(nl.names["qq"]), m["qq"])
                self.assertEqual(len(nl.names["qm"]), m["qm"])
                self.assertEqual(len(nl.names["eoff" if variant == "d2" else "E"]), m["ew"])
                dk, dn = m["den"]
                if dk == "chain":
                    self.assertEqual(len(driving("$lt", "act")), dn)
                    self.assertEqual(driving("$shr", "qs"), [])
                else:
                    self.assertEqual(len(driving("$shr", "qs")), 1)
                    self.assertNotIn("act", nl.names)

    def test_the_sbox_layers(self):
        for name, sha in (("bp113", sbox.BP113), ("bp_d16", sbox.BP_D16)):
            with self.subTest(circuit=name):
                nl = self.elab(sha, "aes_sbox")
                xs = {nl.net("x", i): f"x[{i}]" for i in range(8)}
                gates = {}                       # net -> (kind, the gate nets and input bits it reads)
                for gname, bits in nl.names.items():
                    if gname.startswith("$") or gname == "x":
                        continue
                    for b in bits:
                        if not isinstance(b, int) or b not in nl.driver:
                            continue
                        cells, seen, todo, consts = set(), set(), [b], False
                        while todo:              # the cells of this one assign, up to the named nets it reads
                            x = todo.pop()
                            c, _ = nl.driver[x]
                            cells.add(c["type"])
                            for y in nl.inputs(x):
                                if not isinstance(y, int):
                                    consts = consts or y == "1"
                                elif y not in nl.named and y not in seen and y in nl.driver:
                                    seen.add(y)
                                    todo.append(y)
                        kind = "and" if "$and" in cells else ("xnor" if consts or "$xnor" in cells or "$not" in cells
                                                              else "xor")
                        gates[b] = (kind, nl.reads(b))
                m = sbox.LAYERS[name]
                users = {}
                for g, (_, reads) in gates.items():
                    for r in reads:
                        users.setdefault(r, set()).add(g)
                memo_up, memo_down = {}, {}

                def and_up(g):
                    if g not in memo_up:
                        memo_up[g] = g in gates and (gates[g][0] == "and" or any(and_up(r) for r in gates[g][1]))
                    return memo_up[g]

                def and_down(g):
                    if g not in memo_down:
                        memo_down[g] = any(gates[u][0] == "and" or and_down(u) for u in users.get(g, ()))
                    return memo_down[g]
                layer = {}
                for g, (kind, _) in gates.items():
                    layer[g] = ("top" if not and_up(g) else "and" if kind == "and" and not and_down(g) else
                                "bot" if kind != "and" and not and_down(g) else "mid")
                for lay in ("top", "mid", "and", "bot"):
                    counts = {}
                    for g, L in layer.items():
                        if L == lay:
                            counts[gates[g][0]] = counts.get(gates[g][0], 0) + 1
                    self.assertEqual(counts, m[lay], lay)
                self.assertEqual(sum(sbox.gates(m[k]) for k in ("top", "mid", "and", "bot")), len(gates))

                def crossing(src, dst):
                    return {r for g, L in layer.items() if L == dst for r in gates[g][1] if layer.get(r) == src}
                self.assertEqual(len(crossing("top", "mid")), m["top_mid"])
                self.assertEqual(len(crossing("top", "and")), m["top_and"])
                self.assertEqual(len(crossing("mid", "and")), m["mid_and"])
                self.assertEqual(crossing("and", "bot"), {g for g, L in layer.items() if L == "and"})
                direct = {xs[r] for g, L in layer.items() if L != "top" for r in gates[g][1] if r in xs}
                self.assertEqual(sorted(direct), sorted(m["x_direct"]))
                for g, L in layer.items():       # each AND of the last layer: one middle signal, one first-layer one
                    if L == "and":
                        kinds = sorted("x" if r in xs else layer[r] for r in gates[g][1])
                        self.assertIn(kinds, (["mid", "top"], ["mid", "x"]), g)
                self.assertTrue(all(layer[nl.net("y", i)] == "bot" for i in range(8)))

    def test_the_tutorial_gates(self):
        n = example.DRAWN
        nl = self.elab(example.BAND, "band", N=n)
        for i, reads in example.band(n):
            self.assertEqual(nl.reads(nl.net("y", i)), nets(nl, reads), i)


if __name__ == "__main__":
    unittest.main()

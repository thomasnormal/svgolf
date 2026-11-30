"""Formulas on the site (decided 2026-11-30, the owner's request "can you support using latex/katex on sv-golf?"):
site/texmath.py finds TeX between dollar signs in the Markdown documents the site renders and in the text of a
writeup, and KaTeX (vendored, site/vendor/katex, run by node through site/texmath.cjs) typesets each one when the site
is built. These tests pin the syntax (what is a formula and what stays text, the dollar signs of SystemVerilog's
system tasks and of shell variables among them), that code is never typeset, that a formula that does not parse or
uses an untrusted command fails the build and a writeup's check, the second check of KaTeX's output, that only a page
with a formula links the stylesheet, the vendored files' hashes, and THE DOLLAR-SIGN SCAN: the formulas of the
repository's own documents and writeups are exactly the ones written on purpose (FORMULAS).

    python3.12 tests/site/test_math.py

The tests that typeset need node (as the site build does); without it they are skipped, and the build itself fails."""

import contextlib
import hashlib
import importlib.util
import io
import os
import re
import shutil
import sys
import tempfile
import unittest
from unittest import mock

HERE = os.path.dirname(os.path.abspath(__file__))
SVGOLF = os.path.dirname(os.path.dirname(HERE))
SITE = os.path.join(SVGOLF, "site")
sys.path.insert(0, SITE)
sys.path.insert(0, HERE)

import md          # noqa: E402
import safehtml    # noqa: E402
import texmath     # noqa: E402
import writeup     # noqa: E402

NODE = shutil.which("node")
needs_node = unittest.skipUnless(NODE, "needs node (the site build typesets formulas with KaTeX under node)")

# THE DOLLAR-SIGN SCAN (2026-11-30): every formula of the repository's own documents and writeups, counted per file.
# Before formulas were typeset the scan of every source the generator reads found 0 dollar signs in the prose of its
# Markdown documents and writeups (all 147 were in code) and 42 in the prose of short texts of JSON files (the
# refusal register's `$readmemh/$readmemb`, `$alu/$macc`, `$clog2(N)`, ...), which are never typeset and which the
# rule leaves text anyway (SV_PROSE below): 0 accidental formulas. A formula written on purpose adds its count here;
# a count that grows by itself is a dollar sign that became a formula by accident.
FORMULAS = {
    "svgolf/tasks/gemm/README.md": 24,
    "svgolf/site/content/tasks/add.md": 4,
    "svgolf/site/content/tasks/fdivp.md": 1,
    "svgolf/site/content/tasks/matmul.md": 5,
    "svgolf/site/content/tasks/mul.md": 3,
    "leaderboard/writeups/9dbe4c4918e14e756df0131e9ca964073143e0e7f32cbe259d6b62a9eb1a66f8.html": 14,
    "leaderboard/writeups/TEMPLATE.html": 2,
    # 2026-11-30, the writeups and task pages of fdivp, sorter, arbiter, aes_sbox and _example, and the rules page's
    # score formulas (README.md's Rules and Scoring sections)
    "svgolf/README.md": 14,
    "svgolf/site/content/tasks/_example.md": 1,
    "svgolf/site/content/tasks/aes_sbox.md": 3,
    "svgolf/site/content/tasks/arbiter.md": 4,
    "svgolf/site/content/tasks/sorter.md": 4,
    "svgolf/tasks/sorter/README.md": 7,
    "leaderboard/writeups/0184d719b6192105d28011e50f9879afd27935af02c78fe114ef002f0d05c58e.html": 4,
    "leaderboard/writeups/11e7e503f12a881ae8b3e9740925ce88f3219c1783c82267fdfd66340b26050e.html": 1,
    "leaderboard/writeups/1f8734567650d631f3cdb480698663c3d7df41b40c99ba1bfa322e2239ee4d99.html": 5,
    "leaderboard/writeups/3828e5cfd493b1940bb6a4eb621bb4ea9603cc7149dedc151e1c44f172256e90.html": 8,
    "leaderboard/writeups/767c523bfebf00c44632506d6b2bb9c298b3b6a46fc4dfa2b69bfb3b78271efb.html": 1,
    "leaderboard/writeups/89c9638eca4c8adcf62cd7a59c2daaf2b28afc4b4199e9c2bbb48548e29dff6a.html": 1,
    "leaderboard/writeups/999504da3683685b925d32c9b48d076ec1d70c6abe67ac47ca8b98e4eb747e0f.html": 1,
    "leaderboard/writeups/9a7a66c483fe8c8f0b9c9188606f5af37ffd73f2b3ecc1ab82d31ef962083e59.html": 1,
    "leaderboard/writeups/a96bea0f6b28d6a5f9761b842a1a177abe47b40364c84749ff33553deac63ab2.html": 11,
    "leaderboard/writeups/dab1abfecf51076af71d9ce1dc8c0eab7470004911a403a7c8c917809492d312.html": 4,
    "leaderboard/writeups/dd6381ab315c568c55db91d5cc7cb74702b6774658dee257967e8234e57d047b.html": 15,
    "leaderboard/writeups/e23da644c53ee5364df817d833e204682d34b9b69928d4d4184daeebcf1543f6.html": 8,
    "leaderboard/writeups/eaef556c295d7c214890217904914e0324c60cee4f7c4f4bd5ca1e652ac3db2a.html": 9,
    "leaderboard/writeups/f4c841c77f04f5fb637426ef479a8f1acc60aacd702356e51dcab9cbabe27932.html": 2,
    # 2026-11-30, the writeups and task pages of add, mul and clmul
    "svgolf/site/content/tasks/clmul.md": 5,
    "leaderboard/writeups/10dcb2412c665a40b2516e5f1abee8042a696c926874e67cdf5b8860b5f42ec3.html": 2,
    "leaderboard/writeups/15ca3004eb19d8ecc38241b5f11c6a9159c329261d446b44ebfd928f91d45584.html": 22,
    "leaderboard/writeups/1995ebdbe38ab6aeda453ab30f0b1a0f59527a9702b76f4af21ddba356003235.html": 17,
    "leaderboard/writeups/21247fbe04d2fe292ab793863053dcecea3997c14031310e1e9786f50bfa3848.html": 8,
    "leaderboard/writeups/2eceecded8d96ed8556d0e6c9184ebc14a4cea445d1db7a54e2006e987190645.html": 15,
    "leaderboard/writeups/59decb754e903016bc778acbecae3c5f8fc9bc64c24b4eb3bde64030970d6f8d.html": 12,
    "leaderboard/writeups/841b91a33872f0b5d20365a9af4dfa3e6f2e3471577afc45b10d19d25746bf22.html": 32,
    "leaderboard/writeups/855fdbeec80dee5a23c4873e008fedd421a8b31a484f3c0d4de21f546f253a30.html": 29,
    "leaderboard/writeups/8675d68032b35b65e22cdebdb42ca27522b66bb548113629bf3c73a1d1cd722d.html": 16,
    "leaderboard/writeups/87cdbb67ca281accf0c38fde89eaa4712ba9c54e01be76cb6f4d022eb5605706.html": 22,
    "leaderboard/writeups/8dc195468698c506c7e191dc865f1b1dee165c1970a0197031ff382d9a301bb8.html": 2,
    "leaderboard/writeups/8e466b8510dae5eef96730982a71b457ce50ea38f0d90ee9fedafd7e02d77f11.html": 18,
    "leaderboard/writeups/910632ee0830ba2012cc7ddf381dfc7497ae80a2a2fb189b1373f25a1f530228.html": 5,
    "leaderboard/writeups/9a19e39e9f2313abfa41b315673099bfad7eb62ec3ac6d5ecb6a7e7080898aed.html": 6,
    "leaderboard/writeups/a0abe75062d30836a441790c388fe3666be4c2371f9c856de4a7d1c670636a26.html": 4,
    "leaderboard/writeups/b3eb2e73efbd802902309579458233ecdb51c59175982ac43370bd34713ec268.html": 11,
    "leaderboard/writeups/bafe3dba02872e983010173f531e8f32e0782e431347897304e9d18cff0ec3d3.html": 12,
    "leaderboard/writeups/c28965fd22189c599741a0899510eca59502d1168e55cd5c86abce32de76cec6.html": 24,
    "leaderboard/writeups/eb29d6416518b0a74cc12e667e0cb8c213271bdb0a9e67036549064ae2173812.html": 9,
    "leaderboard/writeups/eb45cd8183a47ef2a0ce7f30832f070bb23cbf4d5dd2971e1daa4c8d159c7053.html": 14,
}

# the dollar signs of the prose of the repository's short texts (2026-11-30, the scan's 42, in their sentences), and
# more of their kind: never a formula
SV_PROSE = [
    "Yosys's alumacc merges + and - chains into the same $alu/$macc cells as *, so all of + - * / % ** are banned",
    "constant arithmetic (N-1, i+1 over a genvar, $clog2(N)) stays allowed.",
    "the + - that Yosys merges into the same $macc/$alu cells. Run-time / % ** are banned",
    "Yosys's read_verilog opens the file of a $readmemh/$readmemb itself while it reads the design",
    'Yosys 0.53 rejects $writememh/$writememb ("Can\'t resolve task name"), so',
    "(LRM 21.6; $system and $getenv are tool extensions). The checker",
    "ignores ($dumpfile, $dumpvars, $dumpon, $dumpoff, $dumpall: a warning only; a design with $dumpfile/$dumpvars "
    "scored 5.332 GE like the plain one), because Yosys rejects $dumpports and $fsdb*), but",
    "(measured: it runs $readmemh and reads the file), while a user function $clog2 returning 0 is the user's",
    "++ / --, array .sum() / .product(), $countones & co, run-time index arithmetic",
    "Each builds the same $add / $sub / $mul / $neg cell. Procedural for-loop counters",
    "builds a run-time ordering comparison as an $alu, and rejects every $alu / $macc / $lcu / $fa cell it builds",
    "Casts to a parameter width, and $signed into a wider value",
    "OP_CELLS and _binop_symbol extended with $shl $shr $sshl $sshr $lt $le $gt $ge",
    "$error(\"bad\") and $fatal(1) and $display(\"x=%0d$\", x)",
    "pad `req` to 2^$clog2(N) bits; $signed(a)*$signed(b)",
    "a container runtime ($SVGOLF_CONTAINER_RUNTIME), $HOME/$USER, ${GITHUB_SHA::12} and $RUNNER_TEMP/added",
    "it costs $5 to $10, or $5-$10, US$5, 5$ and 10$; $ 3 and 4 $",
    "the $x$s and $a$b stay text, and so does $x$(y)",
    "a lone $$ and `$$`, and a blank $$ $$",
    "$test$plusargs and $value$plusargs(\"N=%d\", n)",
]


def formulas_md(text):
    """The formulas md.py finds in a Markdown text (typeset by a stand-in that only records them)."""
    found = []
    md.render(text, math=lambda tex, display: found.append((tex, display)) or "<span>F</span>")
    return found


def formulas_writeup(body):
    """The formulas of a writeup's body (typeset by a stand-in)."""
    found = []
    writeup.render(f"<h1>T</h1>\n\n{body}\n", source="w.html",
                   math=lambda tex, display: found.append((tex, display)) or "<span>F</span>")
    return found


def render_writeup(body, title="T"):
    return writeup.render(f"<h1>{title}</h1>\n\n{body}\n", source="w.html")[1]


class SyntaxTest(unittest.TestCase):
    """texmath's rule, no node needed."""

    def test_what_is_a_formula(self):
        cases = {
            "$x$": [("x", False)], "($N$)": [("N", False)], "$2^{s-1}$": [("2^{s-1}", False)],
            "a $x + y$ b": [("x + y", False)], "$$a+b$$": [("a+b", True)], "$$ a + b $$": [(" a + b ", True)],
            r"\(a\) and \[b\]": [("a", False), ("b", True)], "$a \\$5$": [("a \\$5", False)],
            "$x$, $y$.": [("x", False), ("y", False)], "$a $b$": [("b", False)],
            "$x$\n$y$": [("x", False), ("y", False)], "$a\nb$": [("a\nb", False)],
            "$\\{x\\}$": [("\\{x\\}", False)], "$|x|$": [("|x|", False)],
        }
        for text, want in cases.items():
            with self.subTest(text=text):
                got = [(p.tex, p.display) for _, p in texmath.split(text) if isinstance(p, texmath.Formula)]
                self.assertEqual(got, want)

    def test_what_stays_text(self):
        for text in SV_PROSE + ["$ x$", "$x $", "$x$y", "$x$_", "$x$(", "$x$$", "a$b$", "US$5", "$$ x", "$`x`$",
                                "$a\n\nb$", "$$a\n \nb$$", "$ $", "$$  $$", r"\(x", r"\[x", "\\(\\)"]:
            with self.subTest(text=text):
                self.assertEqual(texmath.formulas(text), [])

    def test_an_escaped_dollar_is_a_dollar(self):
        self.assertEqual(texmath.split(r"it costs \$5 and \$x\$"), [(0, "it costs $5 and $x$")])
        self.assertEqual(formulas_md(r"it costs \$5 and \$x\$"), [])
        h = md.render(r"it costs \$5 and \$x\$", math=lambda t, d: "F").html
        self.assertEqual(h, "<p>it costs $5 and $x$</p>")

    def test_markdown_code_is_never_typeset(self):
        doc = ("Inline `$x$` and ``$$y$$`` stay code.\n\n```text\n$x$ and $$y$$\n```\n\n    $x$ indented\n\n"
               "~~~\n$$\nz\n$$\n~~~\n")
        self.assertEqual(formulas_md(doc), [])
        h = md.render(doc, math=lambda t, d: "F").html
        for s in ("<code>$x$</code>", "<code>$$y$$</code>", "$x$ and $$y$$", "$x$ indented", "$$\nz\n$$"):
            self.assertIn(s, h)

    def test_text_without_a_formula_renders_as_before(self):
        """A text with no formula is the same HTML with formulas on and off (md.render without `math`: md_inline,
        the short texts of JSON files, where `$` is always a character)."""
        for text in SV_PROSE + [r"a \( b", r"\[x"]:
            with self.subTest(text=text):
                self.assertEqual(md.render(text, math=lambda t, d: "F").html, md.render(text).html)
        self.assertEqual(md.render(r"\(a\) $x$").html, "<p>(a) $x$</p>")
        self.assertEqual(md.render(r"\(a\) $x$", math=lambda t, d: "F").html, "<p>F F</p>")

    def test_markdown_display_block_and_table(self):
        doc = "Before\n$$\nx^2\n$$\nafter.\n\n| a | b |\n|---|---|\n| $|x|$ | `|` |\n"
        self.assertEqual(formulas_md(doc), [("x^2", True), ("|x|", False)])
        h = md.render(doc, math=lambda t, d: f"<F{int(d)}>").html
        self.assertIn("<p>Before</p>\n<F1>\n<p>after.</p>", h)
        self.assertIn("<td><F0></td><td><code>|</code></td>", h)          # the | of the formula splits no cell
        with self.assertRaisesRegex(md.MarkdownError, "no line `\\$\\$` closes"):
            md.render("$$\nx\n", math=lambda t, d: "F")

    def test_writeup_code_drawings_attributes_and_title_are_never_typeset(self):
        body = ('<p>A <code>$x$</code> and <a href="https://example.org/$y$">$z$</a>.</p>\n'
                '<pre><code class="language-sv">$display("$x$");</code></pre>\n'
                '<figure><svg viewBox="0 0 10 10"><title>$t$</title><text x="1" y="1">$w$</text></svg>'
                '<figcaption>The $c$ caption.</figcaption></figure>')
        self.assertEqual(formulas_writeup(body), [("z", False), ("c", False)])
        title, _ = writeup.render("<h1>The $x$ title</h1>\n\n<p>x</p>\n", source="w.html",
                                  math=lambda t, d: "F")
        self.assertEqual(title, "The $x$ title")

    def test_a_formula_spans_one_text_node(self):
        self.assertEqual(formulas_writeup("<p>$a <em>b</em> c$</p>"), [])

    def test_the_placeholder_cannot_be_written_by_an_author(self):
        """writeup.py marks a formula's place with NUL, digits, U+0001 until its audit has run: a writeup cannot hold
        those characters, raw or as character references (safehtml refuses them)."""
        for body in ("<p>\x000\x01</p>", "<p>&#0;0&#1;</p>", "<p>&#x0;0&#x1;</p>"):
            with self.subTest(body=body), self.assertRaises(safehtml.HtmlError):
                render_writeup(body)

    def test_limits(self):
        b = texmath.Budget()
        for _ in range(texmath.LIMITS["formulas"]):
            b.take("x")
        with self.assertRaisesRegex(texmath.MathError, "formulas in one document"):
            b.take("x")
        b = texmath.Budget()
        with self.assertRaisesRegex(texmath.MathError, "characters of TeX in one document"):
            for _ in range(texmath.LIMITS["tex"] // 900 + 1):
                b.take("x" * 900)
        with self.assertRaisesRegex(texmath.MathError, "over the cap"):
            texmath.render("x" * (texmath.LIMITS["formula"] + 1), False)
        b = texmath.Budget()
        with self.assertRaisesRegex(texmath.MathError, "characters of typeset formulas in one document"):
            for _ in range(3):
                b.render("x", False, lambda t, d: "y" * (texmath.LIMITS["html"] // 2))

    def test_plain_text_for_the_number_check(self):
        for tex, want in ((r"631.856\,\mu\mathrm{m}^2", "631.856 µm²"), (r"1{,}028\ \mathrm{ps}", "1,028 ps"),
                          (r"1028.03\,\mu\mathrm{m}^2\cdot\mathrm{ns}", "1028.03 µm²·ns"), (r"x^{20}", "x^{20}"),
                          (r"\mathrm{\mu m}^{2}", "µm²"), (r"9.4\times 10", "9.4×10")):
            with self.subTest(tex=tex):
                self.assertEqual(texmath.plain(tex), want)


@needs_node
class RenderTest(unittest.TestCase):
    """KaTeX under node: the output, the refusals, the second check."""

    def test_inline_and_display(self):
        h = texmath.render("x^2", False)
        self.assertTrue(h.startswith('<span class="katex"><span class="katex-mathml"><math xmlns='))
        self.assertIn('<annotation encoding="application/x-tex">x^2</annotation>', h)
        self.assertIn('<span class="katex-html" aria-hidden="true">', h)
        d = texmath.render(r"\sum_{j=0}^{N-1} W_{ij}", True)
        self.assertTrue(d.startswith('<span class="katex-display"><span class="katex">'))
        self.assertIn('display="block"', d)
        # escaped where it is shown, in the MathML, its annotation and the HTML
        self.assertEqual(texmath.render("a < b \\& c", False).count("&lt;"), 3)
        self.assertNotIn("<b", texmath.render("a < b", False).replace("<span", ""))

    def test_the_same_formula_gives_the_same_bytes(self):
        a = texmath.render(r"\frac{1}{2} + \sqrt{x}", False)
        texmath._cache.clear()
        self.assertEqual(texmath.render(r"\frac{1}{2} + \sqrt{x}", False), a)

    def test_malformed_and_untrusted_formulas_are_refused(self):
        cases = {r"\frac{a": "KaTeX parse error", r"\undefinedmacro": "Undefined control sequence",
                 r"\href{https://example.org}{x}": r"\\href is not allowed", r"\url{https://example.org}": r"\\url is not",
                 r"\includegraphics{x.png}": r"\\includegraphics is not", r"\htmlClass{c}{x}": "HTML extension",
                 r"\htmlStyle{color:red}{x}": "HTML extension", r"\htmlId{i}{x}": "HTML extension",
                 r"\htmlData{a=b}{x}": "HTML extension", r"\color{red}{x}": "a colour", r"\textcolor{red}{x}": "a colour",
                 r"\colorbox{red}{x}": "a colour", r"\fcolorbox{red}{blue}{x}": "a colour", r"\blueA{x}": "a colour",
                 r"\def\x{\x}\x": "Too many expansions", "x % comment": "comment", r"\text{\char\"202E}": "error"}
        for tex, why in cases.items():
            with self.subTest(tex=tex), self.assertRaisesRegex(texmath.MathError, why):
                texmath.render(tex, False)

    def test_the_second_check_of_the_output(self):
        good = texmath.render("x", False)
        texmath.audit(good)
        for bad in (good.replace('<span class="katex-html"', '<span onclick="x()" class="katex-html"'),
                    good.replace("<span", "<script", 1), good.replace('aria-hidden="true"', 'aria-hidden="false"'),
                    good.replace('style="height:', 'style="background:url(https://example.org/x);height:', 1),
                    good.replace('style="height:', 'style="position:fixed;height:', 1),
                    good.replace("</math>", "<!-- x --></math>"), good.replace("x</annotation>", "x\u202e</annotation>"),
                    good.replace('class="katex-html"', 'class="katex-html X"'),
                    '<span class="katex"><a href="https://example.org">x</a></span>', "<p>x</p>"):
            with self.subTest(bad=bad[:80]), self.assertRaises(texmath.MathError):
                texmath.audit(bad)

    def test_markdown_typesets(self):
        h = md.render("A $x^2$ and\n\n$$\ny\n$$\n", math=texmath.render).html
        self.assertIn('<p>A <span class="katex">', h)
        self.assertIn('<span class="katex-display">', h)
        with self.assertRaisesRegex(md.MarkdownError, r"doc.md:3: the formula \$\\frac\{a\$: KaTeX parse error"):
            md.render("one\n\ntwo $\\frac{a$ three", source="doc.md", math=texmath.render)
        with self.assertRaisesRegex(md.MarkdownError, r"\\href is not allowed"):
            md.render("$\\href{https://example.org}{x}$", math=texmath.render)

    def test_a_writeup_typesets_after_its_audit(self):
        h = render_writeup("<h2>The $N^2$ cells</h2>\n<p>A <em>$x$</em> and \\$5.</p>\n<p>$$\\sum_i a_i$$</p>")
        self.assertIn('<h3 id="writeup-the-n2-cells">The <span class="katex">', h)
        self.assertIn('<em><span class="katex">', h)
        self.assertIn("and $5.</p>", h)
        self.assertIn('<p><span class="katex-display">', h)
        self.assertNotIn("\x00", h)
        with self.assertRaises(writeup.HtmlError) as e:
            render_writeup("<p>one</p>\n<p>two $\\frac{a$</p>")
        self.assertEqual(e.exception.line, 4)
        self.assertIn("the formula $\\frac{a$: KaTeX parse error", e.exception.message)

    def test_the_template_shows_a_formula(self):
        with open(os.path.join(SVGOLF, "leaderboard", "writeups", "TEMPLATE.html"), encoding="utf-8") as fh:
            _, body = writeup.render(fh.read(), source="TEMPLATE.html")
        self.assertEqual(body.count('<span class="katex">'), 2)
        self.assertIn("displayed, and $ is a dollar sign", body)

    def test_a_writeup_with_a_bad_formula_fails_its_check(self):
        lb = _leaderboard()
        render = lb.writeup_renderer(SVGOLF)
        good = "<h1>A title</h1>\n\n<p>The product $p = a \\cdot b$.</p>\n".encode("utf-8")
        self.assertEqual(lb.writeup_text_problems(good, (), render), [])
        for body, why in (("<p>The product $\\frac{a$.</p>", "KaTeX parse error"),
                          ("<p>See $\\href{https://example.org}{x}$.</p>", "\\\\href is not allowed"),
                          ("<p>A $\\color{red}{x}$.</p>", "a colour")):
            with self.subTest(body=body):
                problems = lb.writeup_text_problems(f"<h1>A title</h1>\n\n{body}\n".encode("utf-8"), (), render)
                self.assertEqual(len(problems), 1, problems)
                self.assertRegex(problems[0], "the site cannot render it: line 3: the formula .*" + why)

    def test_a_score_number_in_a_formula_is_checked(self):
        lb = _leaderboard()
        text = "<h1>T</h1>\n\n<p>It has $631.856\\,\\mu\\mathrm{m}^2$ and $123.4\\ \\mathrm{ps}$.</p>\n"
        shown = [s for _, s, _, _, _ in lb.score_numbers(lb._writeup_lines(text))]
        self.assertEqual(shown, ["631.856 µm²", "123.4 ps"])


class NoNodeTest(unittest.TestCase):
    def test_without_node_a_formula_is_a_loud_error(self):
        saved = texmath._node, dict(texmath._cache)
        texmath._node = None
        texmath._cache.clear()
        try:
            with mock.patch.object(texmath.shutil, "which", return_value=None):
                with self.assertRaisesRegex(texmath.ToolError, "needs node"):
                    texmath.render("x_{no node}", False)
                with self.assertRaises(texmath.ToolError):
                    md.render("$y_{no node}$", math=texmath.render)
                render = _leaderboard().writeup_renderer(SVGOLF)
                with self.assertRaisesRegex(ValueError, "its formulas cannot be checked here: .*needs node"):
                    render("<h1>T</h1>\n\n<p>$z_{no node}$</p>\n")
                render("<h1>T</h1>\n\n<p>No formula, no node needed.</p>\n")
                import build
                with tempfile.TemporaryDirectory() as tmp:
                    out, err = os.path.join(tmp, "site"), io.StringIO()
                    with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(err):
                        rc = build.main(["--offline", "--out", out])
                    if FORMULAS:          # a page holds a formula: no site without node
                        self.assertEqual(rc, 1)
                        self.assertRegex(err.getvalue(), r"site build FAILED:\na formula needs node")
                        self.assertFalse(os.path.exists(out))
                    else:                 # none does: no page needs node
                        self.assertEqual(rc, 0, err.getvalue())
        finally:
            texmath._node, cache = saved
            texmath._cache.clear()
            texmath._cache.update(cache)


class VendorTest(unittest.TestCase):
    def test_the_vendored_files_are_the_pinned_ones(self):
        man = texmath.vendored()
        self.assertEqual(man["version"], "0.19.1")
        on_disk = set()
        for root, _, names in os.walk(texmath.VENDOR):
            for n in names:
                on_disk.add(os.path.relpath(os.path.join(root, n), texmath.VENDOR).replace(os.sep, "/"))
        self.assertEqual(on_disk, set(man["files"]) | {"VENDOR.json"})
        fonts = sorted(f for f in man["files"] if f.startswith("fonts/KaTeX_"))
        self.assertEqual(len(fonts), 20)
        self.assertTrue(all(f.endswith(".woff2") for f in fonts))
        for rel, sha in man["files"].items():
            with open(os.path.join(texmath.VENDOR, rel), "rb") as fh:
                self.assertEqual(hashlib.sha256(fh.read()).hexdigest(), sha, rel)
        with open(os.path.join(SVGOLF, "NOTICE"), encoding="utf-8") as fh:
            notice = fh.read()
        for s in ("site/vendor/katex/", "KaTeX 0.19.1", "SIL Open Font License", "site/vendor/katex/fonts/OFL.txt"):
            self.assertIn(s, notice)


def _leaderboard():
    spec = importlib.util.spec_from_file_location("svgolf_leaderboard_math", os.path.join(SVGOLF, "leaderboard",
                                                                                            "leaderboard.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


@needs_node
class SiteMathTest(unittest.TestCase):
    """One build of the site, with md.render watched: the dollar-sign scan, the stylesheet only where a formula is."""

    @classmethod
    def setUpClass(cls):
        import build
        cls.build = build
        cls.calls = []
        real = md.render

        def watched(text, **kw):
            cls.calls.append((kw.get("source"), kw.get("first_line", 1), text, kw.get("math") is not None))
            return real(text, **kw)
        with mock.patch.object(md, "render", watched), contextlib.redirect_stdout(io.StringIO()), \
                contextlib.redirect_stderr(io.StringIO()):
            cls.site = build.build_site(offline=True)
        cls.files = cls.site.files

    def test_the_dollar_sign_scan(self):
        """Every formula of the documents the site renders and of every writeup, per file, is one of FORMULAS (see
        there): a dollar sign never becomes a formula by accident."""
        found = {}
        for source, first, text, math in dict.fromkeys(self.calls):
            self.assertTrue(math, f"{source}: a document rendered without its formulas")
            n = len(formulas_md(text))
            if n:
                found[source] = found.get(source, 0) + n
        for d in ("leaderboard/writeups", "leaderboard/explore/writeups"):
            for root, _, names in os.walk(os.path.join(SVGOLF, d)):
                for name in sorted(names):
                    if not name.endswith(".html"):
                        continue
                    path = os.path.join(root, name)
                    with open(path, encoding="utf-8") as fh:
                        text = fh.read()
                    _, body, first = writeup.split(text)
                    n = len(formulas_writeup(body))
                    if n:
                        found[os.path.relpath(path, SVGOLF).replace(os.sep, "/")] = n
        self.assertEqual(found, FORMULAS)

    def test_only_a_page_with_a_formula_links_the_stylesheet(self):
        pages = {p: d.decode("utf-8") for p, d in self.files.items() if p.endswith(".html")}
        with_math = sorted(p for p, h in pages.items() if self.build.MATH_MARK in h)
        self.assertEqual(sorted(self.site.math_pages), with_math)
        self.assertNotIn("index.html", with_math)
        for p, h in pages.items():
            with self.subTest(page=p):
                link = f'<link rel="stylesheet" href="{self.build.root_of(p)}katex/katex.css">'
                self.assertEqual(link in h, p in with_math)
                if p in with_math:
                    self.assertLess(h.index(link), h.index("style.css"))       # style.css's rules win
                self.assertNotIn("katex.min.js", h)
                self.assertNotIn("<script src=\"", h.replace(f'<script src="{self.build.root_of(p)}', ""))

    def test_the_published_assets(self):
        """With a page that holds a formula: the stylesheet (woff2 fonts only), the fonts it names and the two
        licences, nothing else of KaTeX; without one, no KaTeX file at all."""
        if not self.site.math_pages:
            self.assertEqual([p for p in self.files if p.startswith("katex/")], [])
            return
        css = self.files["katex/katex.css"].decode("utf-8")
        urls = re.findall(r"url\(([^)]*)\)", css)
        self.assertEqual(len(urls), 20)
        for u in urls:
            self.assertRegex(u, r"^fonts/KaTeX_[A-Za-z0-9-]+\.woff2$")
            self.assertIn(f"katex/{u}", self.files)
        self.assertNotIn(".ttf", css)
        self.assertNotIn(".woff)", css)
        self.assertIn("katex/LICENSE", self.files)
        self.assertIn("SIL OPEN FONT LICENSE Version 1.1", self.files["katex/fonts/OFL.txt"].decode("ascii"))
        self.assertEqual(sorted(p for p in self.files if p.startswith("katex/")),
                         sorted(["katex/katex.css", "katex/LICENSE", "katex/fonts/OFL.txt"]
                                + [f"katex/{u}" for u in urls]))
        self.assertNotIn("katex.min.js", " ".join(self.files))

    def test_the_gemm_layer(self):
        """The pages whose sources write formulas hold them; the exploration task's layer, the owner's example, is
        displayed, with the round and the clamp written out."""
        for p in ("explore/gemm/index.html", "tasks/add/index.html", "tasks/fdivp/index.html",
                  "tasks/matmul/index.html", "tasks/mul/index.html",
                  "tasks/mul/records/9dbe4c4918e14e756df0131e9ca964073143e0e7f32cbe259d6b62a9eb1a66f8.html"):
            self.assertIn(p, self.site.math_pages)
        h = self.files["explore/gemm/index.html"].decode("utf-8")
        self.assertIn('<span class="katex-display">', h)
        for tex in (r"Y[i][b] &amp;= \operatorname{clamp}\bigl(\operatorname{round}(\sigma M / 2^{s}) + \mathit{zp},"
                    r"\ \mathit{lo},\ \mathit{hi}\bigr),\\", r"\operatorname{round}(v) = \lfloor v + \tfrac{1}{2} \rfloor"):
            self.assertIn(tex, h)

    def test_no_math_no_assets(self):
        """A site without a formula publishes no KaTeX file (math_assets is a no-op)."""
        class Bare:
            math_pages = []
            files = {}
        self.build.math_assets(Bare())
        self.assertEqual(Bare.files, {})


if __name__ == "__main__":
    unittest.main()

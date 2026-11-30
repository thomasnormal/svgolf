"""Formulas on the svGolf site: TeX between dollar signs, typeset at build time by KaTeX (decided 2026-11-30, the
owner's request "can you support using latex/katex on sv-golf? It would make some task writeups ... and solution
writeups much nicer to read"). Not `math.py`: that would shadow the standard library's `math` module for every file
here.

WHERE. In the Markdown documents the site renders (md.py with `math=`: the task READMEs, the site's content pages, the
README and PROVING.md sections; never a short inline text of a JSON file or a Lean docstring) and in the text of a
writeup (site/writeup.py). Never in a code span, a code block, a <pre> or <code>, an attribute, a drawing, a writeup's
title line, or a Lean or SystemVerilog source.

THE SYNTAX (`scan`):

* `$$ ... $$` and `\\[ ... \\]`: a display formula, centred in a box of its own that scrolls sideways when it is wider
  than the column; in a Markdown document also a block of its own, a line `$$`, the formula, a line `$$`;
* `$ ... $` and `\\( ... \\)`: a formula in the line;
* a single `$` opens a formula only when the character after it is not a space, the character before it is not a
  letter, digit or `_`, and what follows it is not a name of two or more characters and a `(` (`$clog2(`,
  `$display(`: a SystemVerilog system call; `$f(x)$` is a formula); the first `$` after it that is not written `\\$`
  decides: it closes the formula when the character before it is not a space and the character after it is not a
  letter, digit, `_`, `(` or `$`, and otherwise the opening `$` is an ordinary character. So `$5 and $10`, `US$5`,
  `$HOME/$USER`, `$alu/$macc`, `$clog2(N)`, `$display("%0d$", x)` and `a $1-$2 range` stay text, and `$x$`,
  `$2^{s-1}$` and `($N$)` are formulas;
* a formula holds no backtick and no blank line, and its TeX is not empty: otherwise its delimiters are text;
* `\\$` is a dollar sign (in a writeup the backslash is dropped; md.py's backslash escapes already do so); inside a
  formula `\\$` is TeX's own dollar sign;
* `$$` that opens no display formula is two ordinary dollar signs (never a `$` and a formula).

A formula that does not parse, or breaks a rule below, is an error naming the source and the line: the site build
fails (md.MarkdownError, writeup.HtmlError), and so does a writeup's check (leaderboard.py verify --offline, `submit`,
the pull request's). Nothing with raw TeX or an error box reaches a page.

RENDERING. `render(tex, display)` sends the formula to site/texmath.cjs, which runs the vendored KaTeX
(site/vendor/katex/katex.min.js, its version and every file's sha256 in VENDOR.json, checked before use) under node:
ONE node process per Python process, started at the first formula and fed one JSON line per formula, so a page without
a formula needs no node at all. KaTeX's output, HTML for the eye and MathML for a screen reader with the TeX in its
annotation, is the same bytes on every run (it reads no clock and no locale); results are cached by formula.
Without node on PATH a formula is a ToolError, loud, never a page with raw TeX. The stylesheet and the fonts
(site/vendor/katex: katex.min.css, its woff2 fonts) are published by the site build and linked only from a page that
holds a formula.

THE LIMITS (LIMITS): a formula's TeX at most `formula` characters; a document (a writeup, a rendered Markdown document)
at most `formulas` formulas, `tex` characters of TeX and `html` characters of typeset HTML in all (`Budget`); KaTeX at
most 200 macro expansions per formula and no size written in a formula above 10 em (site/texmath.cjs: MAX_EXPAND,
MAX_SIZE); a reply within TIMEOUT seconds.

SAFETY. A writeup comes from anyone, so its formulas are untrusted input. The argument:

1. The author's TeX is taken from a text node of the checked tree (safehtml.py's parse; its characters already checked:
   no control or bidirectional character) or from a Markdown paragraph, as a plain string. It is never HTML: KaTeX
   escapes every character it writes, and the TeX itself only reaches the page escaped, in the MathML annotation.
2. KaTeX runs with trust false: no command can write a link, a picture, a class, an id, a style or a data attribute.
   KaTeX would show such a command as red text; here it is an error instead (site/texmath.cjs). strict "error" refuses
   LaTeX-incompatible input, throwOnError a formula that does not parse, maxExpand and maxSize bound the work and the
   size, LIMITS the length.
3. The output is checked again here, independently of KaTeX (`audit`): only the elements, attributes, class words and
   style properties KaTeX writes for ordinary mathematics, each value against its own grammar (numbers with a unit,
   a path's commands, a closed list of words), no colour (`\\color`, `\\textcolor`, `\\colorbox`: the page's theme
   colours the text), no control or bidirectional character, no comment. A formula whose output fails is refused.
4. Only that output is trusted, and only as a whole: md.py keeps it as one finished fragment, and writeup.py puts a
   placeholder (NUL, digits, U+0001: characters no writeup can hold) where it goes, runs its own audit of the page's
   HTML with the placeholders in, and puts the audited formulas in after. The sanitizer's allowlists are unchanged: an
   author's <math>, style attribute or class is refused as before.
5. Pages carry the site's Content-Security-Policy as before: KaTeX's output is HTML and inline style attributes
   (allowed for the site's own bars and charts), no script; the stylesheet and fonts come from the site itself.

Standard library only; node runs KaTeX.
"""

import atexit
import hashlib
import html
import html.parser
import json
import os
import queue
import re
import shutil
import subprocess
import threading

__all__ = ["Formula", "MathError", "ToolError", "Budget", "LIMITS", "scan", "skip", "split", "formulas", "render",
           "audit", "vendored", "VENDOR", "plain", "plain_text", "content_ok", "used", "close"]

HERE = os.path.dirname(os.path.abspath(__file__))
VENDOR = os.path.join(HERE, "vendor", "katex")
HELPER = os.path.join(HERE, "texmath.cjs")
MANIFEST = os.path.join(VENDOR, "VENDOR.json")
LIMITS = {"formula": 1000, "formulas": 200, "tex": 20_000, "html": 2_000_000}
TIMEOUT = 60


class MathError(ValueError):
    """A formula that does not render: KaTeX's words, or the rule it breaks."""


class ToolError(RuntimeError):
    """The formulas cannot be rendered at all: node is missing, a vendored file is not the pinned one, the helper
    failed. Never caught to leave raw TeX on a page."""


class Formula:
    """A formula found in a text: `start` and `end` (the delimiters included), its TeX, display or in the line."""
    __slots__ = ("start", "end", "tex", "display")

    def __init__(self, start, end, tex, display):
        self.start, self.end, self.tex, self.display = start, end, tex, display

    def shown(self):
        """The formula as an error message quotes it: its delimiters and its TeX, cut at 80 characters."""
        t = self.tex if len(self.tex) <= 80 else self.tex[:76] + " ..."
        return f"$${t}$$" if self.display else f"${t}$"

    def __repr__(self):
        return f"Formula({self.start}, {self.end}, {self.tex!r}, {self.display})"


# --- the syntax -------------------------------------------------------------------------------------------------------

_BLANK_LINE = re.compile(r"\n[ \t]*\n")
_SYSTEM_CALL = re.compile(r"[A-Za-z_][A-Za-z0-9_$]+\(")     # after a `$`: `clog2(`, `display(` (never `f(`)


def _word(ch):
    return ch.isalnum() or ch == "_"


def _escaped(text, j):
    """True when the character at j follows an odd run of backslashes (TeX's `\\$`)."""
    n = 0
    while j - n - 1 >= 0 and text[j - n - 1] == "\\":
        n += 1
    return n % 2 == 1


def content_ok(tex):
    return bool(tex.strip()) and "`" not in tex and not _BLANK_LINE.search(tex)


def scan(text, i):
    """The Formula that starts at text[i], or None (text[i] is then an ordinary character: see `skip` for `$`). The
    caller has handled its own escapes before i (a `\\$` never reaches here as a `$`)."""
    c = text[i]
    if c == "\\":
        if text.startswith("\\(", i) or text.startswith("\\[", i):
            close = "\\)" if text[i + 1] == "(" else "\\]"
            j = text.find(close, i + 2)
            if j >= 0 and content_ok(text[i + 2:j]):
                return Formula(i, j + 2, text[i + 2:j], text[i + 1] == "[")
        return None
    if c != "$":
        return None
    if text.startswith("$$", i):
        j = i + 2
        while True:
            j = text.find("$$", j)
            if j < 0:
                return None
            if _escaped(text, j):                  # `\$$`: TeX's dollar sign, then a `$`
                j += 1
                continue
            break
        tex = text[i + 2:j]
        return Formula(i, j + 2, tex, True) if content_ok(tex) else None
    if (i + 1 >= len(text) or text[i + 1].isspace() or (i > 0 and _word(text[i - 1]))
            or _SYSTEM_CALL.match(text, i + 1)):
        return None
    j = i + 1
    while True:
        j = text.find("$", j)
        if j < 0:
            return None
        if _escaped(text, j):
            j += 1
            continue
        break
    after = text[j + 1:j + 2]
    if text[j - 1].isspace() or (after and (_word(after) or after in "($")):
        return None
    tex = text[i + 1:j]
    return Formula(i, j + 1, tex, False) if content_ok(tex) else None


def skip(text, i):
    """How many characters from a `$` at i that opens no formula are ordinary text: 2 for `$$`, else 1."""
    return 2 if text.startswith("$$", i) else 1


def split(text):
    """[(offset, str or Formula)] of a writeup's text node: its runs of text (`\\$` written as `$`) and its formulas,
    each with the offset in `text` where it starts."""
    out, i, n = [], 0, len(text)
    run, run_at = [], 0
    while i < n:
        c, f = text[i], None
        if c == "\\" and text.startswith("\\$", i):
            piece, step = "$", 2
        elif c in "$\\" and (f := scan(text, i)) is not None:
            if run:
                out.append((run_at, "".join(run)))
                run = []
            out.append((i, f))
            i = f.end
            continue
        else:
            step = skip(text, i) if c == "$" else 1
            piece = text[i:i + step]
        if not run:
            run_at = i
        run.append(piece)
        i += step
    if run:
        out.append((run_at, "".join(run)))
    return out


def formulas(text):
    """The Formulas of a text node of a writeup (`split`'s), in order."""
    return [p for _, p in split(text) if isinstance(p, Formula)]


class Budget:
    """LIMITS of one document: the number of formulas, the TeX and the typeset HTML in all."""

    def __init__(self):
        self.count, self.chars, self.bytes = 0, 0, 0

    def take(self, tex):
        """Count a formula before it is typeset; MathError past the limits."""
        self.count += 1
        self.chars += len(tex)
        if self.count > LIMITS["formulas"]:
            raise MathError(f"more than {LIMITS['formulas']} formulas in one document")
        if self.chars > LIMITS["tex"]:
            raise MathError(f"more than {LIMITS['tex']} characters of TeX in one document")

    def render(self, tex, display, math):
        """`math(tex, display)` (texmath.render, or a stand-in), within the limits."""
        self.take(tex)
        out = math(tex, display)
        self.bytes += len(out)
        if self.bytes > LIMITS["html"]:
            raise MathError(f"more than {LIMITS['html']} characters of typeset formulas in one document")
        return out


# --- rendering --------------------------------------------------------------------------------------------------------

def _sha256(path):
    with open(path, "rb") as fh:
        return hashlib.sha256(fh.read()).hexdigest()


def vendored(check=True):
    """VENDOR.json (the KaTeX version, where it came from, and {path relative to site/vendor/katex: sha256} of every
    vendored file), each file checked against its sha256 unless `check` is false; ToolError for a missing or changed
    file."""
    try:
        with open(MANIFEST, encoding="utf-8") as fh:
            man = json.load(fh)
    except (OSError, ValueError) as e:
        raise ToolError(f"site/vendor/katex/VENDOR.json: {e}") from None
    if check:
        for rel, want in sorted(man["files"].items()):
            path = os.path.join(VENDOR, *rel.split("/"))
            try:
                got = _sha256(path)
            except OSError as e:
                raise ToolError(f"site/vendor/katex/{rel}: {e}") from None
            if got != want:
                raise ToolError(f"site/vendor/katex/{rel}: sha256 {got}, VENDOR.json pins {want}: the vendored KaTeX "
                                "is not the pinned one")
    return man


class _Node:
    """The one KaTeX process (site/texmath.cjs under node): a request line in, a reply line out."""

    def __init__(self):
        node = shutil.which("node")
        if node is None:
            raise ToolError("a formula needs node (Node.js) on PATH: the site typesets TeX with KaTeX at build time "
                            "(site/texmath.py); install node, or take the formula out")
        man = vendored()
        self.version = man["version"]
        self.proc = subprocess.Popen([node, HELPER], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                     stderr=subprocess.PIPE)
        self.lines = queue.Queue()
        threading.Thread(target=self._read, daemon=True).start()
        hello = self._reply()
        if hello.get("version") != self.version:
            raise ToolError(f"site/texmath.cjs runs KaTeX {hello.get('version')!r}, VENDOR.json pins {self.version!r}")
        self.node = subprocess.run([node, "--version"], capture_output=True, text=True, timeout=TIMEOUT).stdout.strip()

    def _read(self):
        for line in self.proc.stdout:
            self.lines.put(line)
        self.proc.stdout.close()
        self.lines.put(None)

    def _reply(self):
        try:
            line = self.lines.get(timeout=TIMEOUT)
        except queue.Empty:
            self.proc.kill()
            raise ToolError(f"site/texmath.cjs gave no answer in {TIMEOUT} s") from None
        if line is None:
            err = self.proc.stderr.read().decode("utf-8", "replace").strip()
            raise ToolError("site/texmath.cjs stopped" + (f": {err[-2000:]}" if err else ""))
        return json.loads(line.decode("utf-8"))

    def render(self, tex, display):
        self.proc.stdin.write(json.dumps({"tex": tex, "display": display}).encode("ascii") + b"\n")
        self.proc.stdin.flush()
        r = self._reply()
        if "error" in r:
            raise MathError(r["error"])
        return r["html"]

    def close(self):
        try:
            self.proc.stdin.close()
            self.proc.wait(timeout=TIMEOUT)
        except (OSError, subprocess.TimeoutExpired):
            self.proc.kill()
            self.proc.wait()
        self.proc.stderr.close()


_node = None
_cache = {}


def render(tex, display):
    """The HTML of one formula (KaTeX's, audited), or MathError. ToolError when it cannot be rendered at all."""
    global _node
    key = (tex, bool(display))
    hit = _cache.get(key)
    if hit is None:
        try:
            if len(tex) > LIMITS["formula"]:
                raise MathError(f"{len(tex)} characters of TeX, over the cap of {LIMITS['formula']}")
            if _node is None:
                _node = _Node()
                atexit.register(close)
            out = _node.render(tex, bool(display))
            audit(out)
            hit = ("ok", out)
        except MathError as e:
            hit = ("error", str(e))
        _cache[key] = hit
    if hit[0] == "error":
        raise MathError(hit[1])
    return hit[1]


def used():
    """(the KaTeX version, node's version) once a formula was rendered by this process, else None."""
    return (_node.version, _node.node) if _node is not None else None


def close():
    """Stop the KaTeX process (it also stops at the end of this process: its input closes)."""
    global _node
    if _node is not None:
        _node.close()
        _node = None


# --- the second check: KaTeX's output read back -----------------------------------------------------------------------

MATHML_NS = "http://www.w3.org/1998/Math/MathML"
SVG_NS = "http://www.w3.org/2000/svg"
_MATHML = frozenset({"math", "semantics", "annotation", "mrow", "mi", "mn", "mo", "ms", "mtext", "mspace", "msup",
                     "msub", "msubsup", "mfrac", "msqrt", "mroot", "mover", "munder", "munderover", "mtable", "mtr",
                     "mtd", "mlabeledtr", "mpadded", "mphantom", "mstyle", "menclose"})
_DIM = r"-?(?:\d+\.?\d*|\.\d+)(?:em|ex|px|pt|mu|%)?"
_DIMS = re.compile(rf"{_DIM}(?: {_DIM}){{0,3}}")
_WORDS = re.compile(r"[A-Za-z][A-Za-z -]{0,60}")
_STYLE_PROPS = frozenset({"height", "top", "bottom", "left", "vertical-align", "margin", "margin-left", "margin-right",
                          "width", "min-width", "padding-left", "border-width", "border-top-width",
                          "border-right-width", "border-bottom-width", "border-style", "border-right-style",
                          "position", "color"})
_STYLE_WORDS = {"border-style": {"solid", "dashed"}, "border-right-style": {"solid", "dashed"},
                "position": {"relative"}, "color": {"transparent"}}
_ATTRS = {
    "span": {"class", "style", "aria-hidden"},
    "math": {"xmlns", "display"}, "annotation": {"encoding"},
    "mi": {"mathvariant"}, "mn": {"mathvariant"}, "mtext": {"mathvariant"}, "ms": {"mathvariant"},
    "mo": {"mathvariant", "fence", "separator", "stretchy", "lspace", "rspace", "minsize", "maxsize", "symmetric",
           "movablelimits", "accent"},
    "mspace": {"width", "height", "depth", "mathbackground"},
    "mpadded": {"class", "width", "height", "depth", "lspace", "voffset", "mathbackground"},
    "mfrac": {"linethickness"}, "mover": {"accent"}, "munder": {"accentunder"}, "munderover": {"accent", "accentunder"},
    "mstyle": {"displaystyle", "scriptlevel", "mathsize"},
    "mtable": {"columnalign", "columnlines", "columnspacing", "rowlines", "rowspacing", "width", "side"},
    "mtd": {"class", "width", "columnalign"}, "mtr": set(), "mlabeledtr": set(),
    "menclose": {"notation"},
    "svg": {"xmlns", "width", "height", "viewbox", "preserveaspectratio", "style"},
    "path": {"d"}, "line": {"x1", "y1", "x2", "y2", "stroke-width"},
}
_FIXED = {"aria-hidden": "true", "display": "block", "encoding": "application/x-tex", "xmlns": None}
_NUMERIC = frozenset({"viewbox", "width", "height", "depth", "x1", "y1", "x2", "y2", "stroke-width", "lspace", "rspace",
                      "minsize", "maxsize", "voffset", "linethickness", "columnspacing", "rowspacing", "mathsize",
                      "scriptlevel"})
_NUMBERS = re.compile(r"[-+]?(?:\d+\.?\d*|\.\d+)(?:em|ex|px|pt|mu|%|width|height)?"
                      r"(?: [-+]?(?:\d+\.?\d*|\.\d+)(?:em|ex|px|pt|mu|%)?){0,3}")
_PATH_D = re.compile(r"[MmLlHhVvCcSsQqTtAaZz0-9eE.,+\-\s]*")
_CLASS = re.compile(r"[a-z][a-z0-9-]*(?: [a-z][a-z0-9-]*)*")
# a character no text may hold (safehtml's _BAD_CHAR: control characters but the newline, DEL, a byte-order mark, a
# bidirectional override or isolate)
_BAD_CHAR = re.compile("[\x00-\x09\x0b-\x1f\x7f\u202a-\u202e\u2066-\u2069\ufeff]")


class _Audit(html.parser.HTMLParser):
    CDATA_CONTENT_ELEMENTS = ()
    RCDATA_CONTENT_ELEMENTS = ()

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.problems = []

    def handle_starttag(self, tag, attrs):
        bad = self.problems.append
        if tag not in _ATTRS and tag not in _MATHML:
            bad(f"the element <{tag}>")
            return
        allowed = _ATTRS.get(tag, set())
        for k, v in attrs:
            v = v or ""
            if k not in allowed:
                bad(f"the attribute {k} on <{tag}>")
                continue
            if _BAD_CHAR.search(v) or any(s in v.lower() for s in ("url(", "javascript:", "expression(", "\\")):
                bad(f"the value {v!r} of {k} on <{tag}>")
                continue
            if k == "style":
                self.style(tag, v)
                continue
            if k == "mathbackground":
                ok = v == "black"                   # (\rule's MathML; any other is a colour)
                if not ok:
                    bad("a colour: the page's theme colours a formula (no \\color, \\textcolor, \\colorbox or "
                        "\\fcolorbox)")
                    continue
            elif k in _FIXED:
                ok = v == (_FIXED[k] if k != "xmlns" else SVG_NS if tag == "svg" else MATHML_NS)
            elif k == "class":
                ok = bool(_CLASS.fullmatch(v))
            elif k == "d":
                ok = bool(_PATH_D.fullmatch(v))
            elif k in _NUMERIC:
                ok = bool(_NUMBERS.fullmatch(v))
            else:
                ok = bool(_WORDS.fullmatch(v))
            if not ok:
                bad(f"the value {v!r} of {k} on <{tag}>")

    handle_startendtag = handle_starttag

    def style(self, tag, v):
        for decl in v.split(";"):
            if not decl.strip():
                continue
            prop, sep, val = decl.partition(":")
            prop, val = prop.strip(), val.strip()
            if not sep or prop not in _STYLE_PROPS:
                if prop in ("background-color", "border-color", "border") or "color" in prop:
                    self.problems.append("a colour: the page's theme colours a formula (no \\color, \\textcolor, "
                                         "\\colorbox or \\fcolorbox)")
                else:
                    self.problems.append(f"the style property {prop!r} on <{tag}>")
            elif prop in _STYLE_WORDS:
                if val not in _STYLE_WORDS[prop]:
                    self.problems.append("a colour: the page's theme colours a formula (no \\color, \\textcolor, "
                                         "\\colorbox or \\fcolorbox)" if prop == "color" else
                                         f"the style {prop}:{val}")
            elif not _DIMS.fullmatch(val):
                self.problems.append(f"the style {prop}:{val}")

    def handle_data(self, data):
        if _BAD_CHAR.search(data):
            self.problems.append(f"the character U+{ord(_BAD_CHAR.search(data).group(0)):04X} (a control character, a "
                                 "byte-order mark or a bidirectional override)")

    def handle_comment(self, data):
        self.problems.append("a comment")

    def handle_decl(self, decl):
        self.problems.append("a declaration")

    def unknown_decl(self, data):
        self.problems.append("a declaration")

    def handle_pi(self, data):
        self.problems.append("a processing instruction")


def audit(out):
    """MathError unless `out`, KaTeX's HTML for one formula, holds only what KaTeX writes for ordinary mathematics (the
    elements, attributes, class words and style properties above, each value by its grammar), and no colour."""
    a = _Audit()
    a.feed(out)
    a.close()
    if not out.startswith(('<span class="katex">', '<span class="katex-display"><span class="katex">')):
        a.problems.append("not KaTeX's output")
    if a.problems:
        problems = sorted(set(a.problems))
        colour = [p for p in problems if p.startswith("a colour")]
        raise MathError(colour[0] if colour else "its output holds " + "; ".join(problems[:5]))


# --- a formula as plain text ------------------------------------------------------------------------------------------

_PLAIN = [
    (re.compile(r"\\mu(?![A-Za-z])\s*"), "µ"),
    (re.compile(r"\\times(?![A-Za-z])\s*"), "×"),
    (re.compile(r"\\cdot(?![A-Za-z])\s*"), "·"),
    (re.compile(r"\\(?:quad|qquad|thinspace|enspace)(?![A-Za-z])\s*|\\[,;:! ]|~"), " "),
    (re.compile(r"\\(?:mathrm|text|textrm|mathit|mathsf|mathbf|operatorname|mbox)\s*\{([^{}]*)\}"), r"\1"),
    (re.compile(r"\{,\}"), ","),
    (re.compile(r"\^(?:2(?!\d)|\{2\})"), "²"),
]


def plain(tex):
    """A formula's TeX as the plain text it shows, for the few spellings a number check must read (leaderboard.py's
    score numbers: `631.856\\,\\mu\\mathrm{m}^2` reads `631.856 µm²`, `1{,}028` reads `1,028`); not a TeX renderer."""
    for pat, rep in _PLAIN:
        before = None
        while before != tex:               # \mathrm{\mathrm{m}} unwraps from the inside out
            before, tex = tex, pat.sub(rep, tex)
    return tex


def plain_text(text):
    """`text` (a line of a writeup, its tags taken out) with each formula replaced by its plain text (`plain`)."""
    return "".join(p if isinstance(p, str) else plain(p.tex) for _, p in split(text))

#!/usr/bin/env python3.12
"""svGolf's formula language: ONE parser, validator and evaluator for every integer formula an entry declares (decided
2026-12-01 with task gemm2: its cycle formula and its memory layouts are formulas of one language; gemm's cycle formulas
are the same language without the name `r` and without the conditional).

A formula is a string; its value is an INTEGER, computed exactly. Nothing is rounded and nothing is floating point.

THE LANGUAGE. Each construct, with the integer term it denotes, written in Lean 4 (`Formula.lean()` prints the term of
a whole formula), so that a layout or a cycle count can be stated in a proof unchanged:

    construct            example              the term                         defined (at every evaluated index) when
    a decimal integer    4096                 (4096 : Int)
    a name               batch                the variable `batch : Int`       it is one of the use's names (below)
    a + b, a - b, a * b  n*batch              a + b, a - b, a * b
    a // b               i//e                 Int.fdiv a b      (the floor)    b != 0
    a % b                i%e                  Int.fmod a b      (b's sign)     b != 0
    -a                   -n                   -a
    min(a, b, ...)       min(e, batch)        min (min a b) ...                at least two arguments
    max(a, b, ...)       max(1, lat)          max (max a b) ...                at least two arguments
    ceil_div(a, b)       ceil_div(n, e)       -(Int.fdiv (-a) b)               b != 0
    A if C else B        x if b < 3 else y    if C then A else B               A and B are BOTH defined
    a comparison, in C   b >= batch - 1       a < b, a ≤ b, a > b, a ≥ b,      C is ONE comparison of two
                                              a = b, a ≠ b  (decidable)        expressions, and only a test
    ( a )                (n - 1)*e            grouping

and, for every formula: every subterm's value is below 2^40 in magnitude at every evaluated index (`LIMIT`; gemm's
cycle formulas have no such bound). A formula outside these rules is refused, with the column and the token.

Precedence, loosest first, as in Python, which reads every formula the same way: the conditional (`A if C else B`, its
`else` part may be another conditional); one comparison; `+ -` (left to right); `* // %` (left to right); unary minus;
an atom (a number, a name, a call, a parenthesis). So `-a // b` is `Int.fdiv (-a) b`, `a - b - c` is `(a - b) - c` and
`a + b if c < d else e` is `if c < d then a + b else e`. Floor division and its remainder are Python's and Lean's
Int.fdiv and Int.fmod: `-7 // 2` is -4, `-7 % 2` is 1, `7 % -2` is -1, and `a == (a // b) * b + a % b` always.

Tokens: decimal integers (`0` or digits without a leading zero; `0x10`, `1_000`, `1.5` and `1e3` are refused), names
(`[A-Za-z_][A-Za-z0-9_]*`: the use's names, the three functions, `if` and `else`), the operators `+ - * // % ( ) ,`
and `< <= > >= == !=`; spaces, tabs and line breaks separate tokens and are otherwise ignored. Nothing else: no `/`,
`**`, unary `+`, shifts, booleans, other functions, keyword arguments or a trailing comma in a call.

THE USES (`PROFILES`): each formula has a use, which fixes its names and caps.

    use           names                                       length  depth  magnitude   conditional
    cycles        n batch e r period tlat tbeat lat           2,000   256    < 2^40      yes   (gemm2's cycle formula)
    data          i b n batch e r                             2,000   256    < 2^40      yes   (activations and results)
    weights       i j n e r                                   2,000   256    < 2^40      yes   (the weights)
    segment       i j h n e r                                 2,000   256    < 2^40      yes   (one weight segment)
    gemm-cycles   n batch e lat period tlat tbeat             4,000   996    none        no    (gemm's cycle formula)

`length` is in characters. `depth` is the depth of the syntax tree (a number or a name is 1; a binary operation, a
unary minus, a comparison and a conditional add one to their deepest operand; a call adds one to its deepest argument),
so a sum of k terms is k deep: a long sum is grouped, for example in `max(...)`, to stay inside. Parentheses, calls and
conditionals nest at most 200 deep (`MAX_NEST`, the limit of Python's own parser). The caps keep every walk over a
formula short, a checker's evaluation small and every formula a term a proof assistant elaborates without trouble.

gemm-cycles is gemm's cycle-formula grammar as check/explore.py has evaluated it since 2026-11-25, reproduced exactly:
its names (`tlat` defaults to `lat * period`, `period` to 1, `tbeat` to 1: `gemm_cycles_fn`), 4,000 characters, no
magnitude bound, no conditional, no `r`, and its check at load time: the formula is evaluated once with every name 8,
and a division by zero there refuses it. Its depth cap of 996 is where Python's recursion limit stopped gemm's
evaluator (measured 2026-12-01: a sum of 996 terms and 995 unary minus signs are accepted, one more is not). gemm's
evaluator parsed with Python's parser, so a few spellings outside its documented grammar differ: `0x10`, `1_000`, `00`,
a `# comment` and a trailing comma in a call, which it accepted, are refused here; a leading space and a line break
outside parentheses, which it refused, are accepted here (tests/gemm2/test_gemm2.py pins both lists, and that no
published declaration uses any of them).

THE INTERFACE.
    f = compile_formula(text, "data")              # refuses (FormulaError, a ValueError) with column and token
    f.eval(i=3, b=1, n=8, batch=5, e=4, r=1)       # one exact value; every guard checked; refusal names the index
    f.column("i", 8, {"b": 1, "n": 8, ...})        # the values over i = 0..7, exact (guarded or proved: below)
    bijection(f, ("b", 5), ("i", 8), {...})        # None, or the refusal naming the first offending index
    f.lean()                                       # the Lean 4 term
    gemm_cycles_fn(text)                           # gemm's cycle formula as check/explore.py's `_formula_fn`

A column is evaluated fast when the guards are PROVED for the whole range by interval arithmetic over the box of the
evaluated indices (every divisor's interval excludes 0, every subterm's interval is inside the bound; both branches of
every conditional, as the rule says); otherwise every index is evaluated with every guard checked, and the first
index that breaks one is named. Either way every value is exact: nothing is sampled.

    python3.12 check/formula.py "(i//e)*e*batch + b*e + i%e" --use data --at n=8,batch=5,e=4,r=1   # a quick look
"""
import argparse
import ast
import collections
import contextlib
import itertools
import re
import sys

LIMIT = 1 << 40          # every subterm's value is below this in magnitude (gemm2's formulas)
MAX_NEST = 200           # parentheses, calls and conditionals nest at most this deep (every use)
FUNCS = ("min", "max", "ceil_div")
KEYWORDS = ("if", "else")
CMP_OPS = ("<", "<=", ">", ">=", "==", "!=")


class FormulaError(ValueError):
    """A formula outside the language, or a guard broken at an evaluated index. `column` (1-based) and `token` say
    where, when the refusal is about the text."""

    def __init__(self, msg, column=None, token=None):
        super().__init__(msg)
        self.column, self.token = column, token


class Profile:
    """A use of the language: its names and its caps."""
    __slots__ = ("use", "noun", "names", "max_len", "max_depth", "magnitude", "conditional", "probe")

    def __init__(self, use, noun, names, max_len=2000, max_depth=256, magnitude=LIMIT, conditional=True, probe=None):
        self.use, self.noun, self.names = use, noun, tuple(names)
        self.max_len, self.max_depth, self.magnitude = max_len, max_depth, magnitude
        self.conditional, self.probe = conditional, probe


PROFILES = {p.use: p for p in (
    Profile("cycles", "the cycle formula", ("n", "batch", "e", "r", "period", "tlat", "tbeat", "lat")),
    Profile("data", "the data formula", ("i", "b", "n", "batch", "e", "r")),
    Profile("weights", "the weight formula", ("i", "j", "n", "e", "r")),
    Profile("image-index", "a weight-image index formula", ("p", "n", "e", "r")),
    Profile("segment", "a segment's formula", ("i", "j", "h", "n", "e", "r")),
    Profile("gemm-cycles", "the cycle formula", ("n", "batch", "e", "lat", "period", "tlat", "tbeat"), max_len=4000,
            max_depth=996, magnitude=None, conditional=False, probe=8),
)}


# ---------------------------------------------------------------------------------------------------- the syntax tree
class Num:
    __slots__ = ("value", "start", "end")

    def __init__(self, value, start, end):
        self.value, self.start, self.end = value, start, end


class Var:
    __slots__ = ("name", "start", "end")

    def __init__(self, name, start, end):
        self.name, self.start, self.end = name, start, end


class Neg:
    """`count` unary minus signs before `operand`."""
    __slots__ = ("count", "operand", "start", "end")

    def __init__(self, count, operand, start, end):
        self.count, self.operand, self.start, self.end = count, operand, start, end


class Chain:
    """A left-to-right chain of one precedence level: `first` then (operator, operand, operator's offset) pairs."""
    __slots__ = ("first", "rest", "start", "end")

    def __init__(self, first, rest, start, end):
        self.first, self.rest, self.start, self.end = first, rest, start, end


class Call:
    __slots__ = ("func", "args", "start", "end")

    def __init__(self, func, args, start, end):
        self.func, self.args, self.start, self.end = func, args, start, end


class Cmp:
    __slots__ = ("op", "left", "right", "at", "start", "end")

    def __init__(self, op, left, right, at, start, end):
        self.op, self.left, self.right, self.at, self.start, self.end = op, left, right, at, start, end


class Cond:
    __slots__ = ("test", "body", "orelse", "at", "start", "end")

    def __init__(self, test, body, orelse, at, start, end):
        self.test, self.body, self.orelse, self.at, self.start, self.end = test, body, orelse, at, start, end


# ---------------------------------------------------------------------------------------------------------- parsing
_TOKEN = re.compile(r"(?P<ws>[ \t\r\n]+)|(?P<int>[0-9]+)|(?P<name>[A-Za-z_][A-Za-z0-9_]*)"
                    r"|(?P<op>//|<=|>=|==|!=|[-+*%(),<>])")
_REFUSED_CHARS = {
    "/": "`/` is not in the language: floor division is `//`",
    "=": "`=` is not in the language: equality, in a conditional's test, is `==`",
    "!": "`!` is not in the language: inequality, in a conditional's test, is `!=`",
    ".": "`.` is not in the language: numbers are integers",
    "#": "a comment is not in the language",
    "[": "`[` is not in the language: no tables or lists",
    "]": "`]` is not in the language: no tables or lists",
    "&": "`&` is not in the language", "|": "`|` is not in the language", "^": "`^` is not in the language",
    "~": "`~` is not in the language", "'": "a string is not in the language", '"': "a string is not in the language",
}


def _fail(why, pos, token):
    raise FormulaError(f"column {pos + 1}: {why}", pos + 1, token)


def _tokens(text):
    """The tokens, then ("end", "", length). A spelling outside the language ends the list with ("bad", (why,
    token), position): the parser raises it when it reaches it, so that refusals come in reading order."""
    out, pos = [], 0
    while pos < len(text):
        m = _TOKEN.match(text, pos)
        bad = None
        if not m:
            ch = text[pos]
            bad = (_REFUSED_CHARS.get(ch, f"the character {ch!r} is not in the language"), ch)
        else:
            kind = m.lastgroup
            s = m.group(kind)
            if kind == "int":
                after = text[m.end():m.end() + 1]
                if after and (after.isalnum() or after in "_."):
                    word = re.match(r"[0-9A-Za-z_.]+", text[pos:]).group(0)
                    bad = (f"`{word}`: a number is decimal digits only (no `0x`, `_`, `.` or exponent)", word)
                elif len(s) > 1 and s[0] == "0":
                    bad = (f"`{s}`: a number has no leading zero", s)
            elif kind == "op":
                two = text[pos:pos + 2]
                if two == "**":
                    bad = ("`**` (a power) is not in the language", two)
                elif two in ("<<", ">>"):
                    bad = (f"`{two}` (a shift) is not in the language", two)
        if bad:
            out.append(("bad", bad, pos))
            break
        if kind != "ws":
            out.append((kind, s, pos))
        pos = m.end()
    out.append(("end", "", len(text)))
    return out


class _Parser:
    def __init__(self, text, profile):
        self.text, self.p, self.toks, self.k, self.nest = text, profile, _tokens(text), 0, 0

    def peek(self, d=0):
        t = self.toks[min(self.k + d, len(self.toks) - 1)]
        if d == 0 and t[0] == "bad":
            _fail(t[1][0], t[2], t[1][1])
        return t

    def take(self):
        t = self.toks[self.k]
        self.k += 1
        return t

    @staticmethod
    def show(t):
        return "the end of the formula" if t[0] == "end" else f"`{t[1]}`"

    def is_op(self, t, *ops):
        return t[0] == "op" and t[1] in ops

    def deeper(self, t):
        self.nest += 1
        if self.nest > MAX_NEST:
            _fail(f"parentheses, calls and conditionals nest more than {MAX_NEST} deep", t[2], t[1])

    def formula(self):
        x = self.cond()
        t = self.peek()
        if t[0] != "end":
            hint = ""
            if t[0] in ("int", "name") or self.is_op(t, "("):
                hint = " (an operator is missing between two terms)"
            elif self.is_op(t, ")"):
                hint = " (a parenthesis closes that was not opened)"
            elif self.is_op(t, ","):
                hint = " (a comma outside a call)"
            _fail(f"unexpected {self.show(t)}{hint}", t[2], t[1])
        return x

    def cond(self):
        a = self.cmpx()
        t = self.peek()
        if t[0] == "name" and t[1] == "if":
            if not self.p.conditional:
                _fail(f"the conditional `A if C else B` is not in the language of {self.p.noun} of this task",
                      t[2], t[1])
            self.take()
            self.deeper(t)
            test = self.cmpx()
            e = self.peek()
            if not (e[0] == "name" and e[1] == "else"):
                _fail(f"expected `else` after the conditional's test, found {self.show(e)}", e[2], e[1])
            self.take()
            b = self.cond()
            self.nest -= 1
            return Cond(test, a, b, t[2], a.start, b.end)
        return a

    def cmpx(self):
        a = self.chain(0)
        t = self.peek()
        if self.is_op(t, *CMP_OPS):
            self.take()
            b = self.chain(0)
            t2 = self.peek()
            if self.is_op(t2, *CMP_OPS):
                _fail(f"`{t2[1]}`: a test is ONE comparison (`a < b < c` is not in the language)", t2[2], t2[1])
            return Cmp(t[1], a, b, t[2], a.start, b.end)
        return a

    def chain(self, level):
        ops = ("+", "-") if level == 0 else ("*", "//", "%")
        first = self.chain(1) if level == 0 else self.unary()
        rest = []
        while self.is_op(self.peek(), *ops):
            t = self.take()
            rest.append((t[1], self.chain(1) if level == 0 else self.unary(), t[2]))
        return Chain(first, rest, first.start, rest[-1][1].end) if rest else first

    def unary(self):
        t = self.peek()
        start, count = t[2], 0
        while self.is_op(t, "-", "+"):
            if t[1] == "+":
                _fail("a unary `+` is not in the language (write the operand alone)", t[2], t[1])
            self.take()
            count += 1
            t = self.peek()
        x = self.atom()
        return Neg(count, x, start, x.end) if count else x

    def atom(self):
        t = self.peek()
        if t[0] == "int":
            self.take()
            return Num(int(t[1]), t[2], t[2] + len(t[1]))
        if t[0] == "name":
            name, nxt = t[1], self.peek(1)
            if name in FUNCS:
                if not self.is_op(nxt, "("):
                    _fail(f"`{name}` is a function: `{name}(...)`", t[2], name)
                self.take()
                self.take()
                self.deeper(t)
                args = [self.cond()]
                while self.is_op(self.peek(), ","):
                    self.take()
                    if self.is_op(self.peek(), ")"):
                        _fail(f"a trailing comma in `{name}(...)`", self.peek()[2], ")")
                    args.append(self.cond())
                close = self.peek()
                if not self.is_op(close, ")"):
                    _fail(f"expected `,` or `)` in `{name}(...)` opened at column {t[2] + 1}, found "
                          f"{self.show(close)}", close[2], close[1])
                self.take()
                self.nest -= 1
                if name == "ceil_div" and len(args) != 2:
                    _fail(f"`ceil_div(a, b)` takes two arguments, not {len(args)}", t[2], name)
                if name != "ceil_div" and len(args) < 2:
                    _fail(f"`{name}(...)` takes at least two arguments", t[2], name)
                return Call(name, args, t[2], close[2] + 1)
            if name in KEYWORDS:
                _fail(f"unexpected `{name}`", t[2], name)
            if name in self.p.names:
                if self.is_op(nxt, "("):
                    _fail(f"`{name}` is a name, not a function", nxt[2], "(")
                self.take()
                return Var(name, t[2], t[2] + len(name))
            _fail(f"`{name}` is not a name of {self.p.noun} (its names: {', '.join(self.p.names)}; its functions: "
                  f"{', '.join(FUNCS)})", t[2], name)
        if self.is_op(t, "("):
            self.take()
            self.deeper(t)
            x = self.cond()
            close = self.peek()
            if not self.is_op(close, ")"):
                _fail(f"expected `)` to close the parenthesis of column {t[2] + 1}, found {self.show(close)}",
                      close[2], close[1])
            self.take()
            self.nest -= 1
            return x
        if t[0] == "end":
            _fail("the formula ends where a number, a name, `-`, `(` or a call was expected", t[2], "")
        _fail(f"unexpected {self.show(t)}: a number, a name, `-`, `(` or a call was expected", t[2], t[1])


@contextlib.contextmanager
def _deep():
    """Walks recurse once per nesting level (at most MAX_NEST, a few frames each): room for them."""
    old = sys.getrecursionlimit()
    if old < 6000:
        sys.setrecursionlimit(6000)
    try:
        yield
    finally:
        sys.setrecursionlimit(old)


def _validate(node, p, test=False, text=None):
    """The depth of `node` (module docstring); refuses a comparison outside a test, a test that is not a comparison and a
    tree deeper than the use's cap, at the operator where the depth first passes it."""
    def cap(d, at, token):
        if d > p.max_depth:
            _fail(f"{p.noun} nests {d} deep here; at most {p.max_depth} (a sum of k terms is k deep: group long sums, "
                  "for example inside max(...))", at, token)
        return d
    if isinstance(node, (Num, Var)):
        return 1
    if isinstance(node, Neg):
        return cap(_validate(node.operand, p, text=text) + node.count, node.start, "-")
    if isinstance(node, Chain):
        d = _validate(node.first, p, text=text)
        for op, x, at in node.rest:
            d = cap(1 + max(d, _validate(x, p, text=text)), at, op)
        return d
    if isinstance(node, Call):
        return cap(1 + max(_validate(a, p, text=text) for a in node.args), node.start, node.func)
    if isinstance(node, Cmp):
        if not test:
            _fail(f"a comparison (`{node.op}`) is only a conditional's test: `A if B {node.op} C else D`", node.at,
                  node.op)
        return cap(1 + max(_validate(node.left, p, text=text), _validate(node.right, p, text=text)), node.at,
                   node.op)
    if not isinstance(node.test, Cmp):
        tok = text[node.test.start:node.test.end] if text else "if"
        _fail(f"the conditional's test `{tok}` is not one comparison of two expressions (`<`, `<=`, `>`, `>=`, `==`, "
              "`!=`)", node.test.start, tok)
    return cap(1 + max(_validate(node.test, p, True, text), _validate(node.body, p, text=text),
                       _validate(node.orelse, p, text=text)), node.at, "if")


# ------------------------------------------------------------------------------------------------------- evaluation
class _Span:
    """A stretch of the text (a chain's left-to-right prefix), for a refusal to quote."""
    __slots__ = ("start", "end")

    def __init__(self, start, end):
        self.start, self.end = start, end


class _Broken(Exception):
    """A guard broken during evaluation: (node, what)."""

    def __init__(self, node, what, value=None):
        super().__init__(what)
        self.node, self.what, self.value = node, what, value


def _ev(node, env, mag):
    """The exact value of `node` (a comparison: a bool), every guard checked: divisors nonzero, every subterm (and every
    left-to-right prefix of a chain) below `mag` in magnitude when `mag` is set; BOTH branches of a conditional are
    evaluated. Raises _Broken."""
    if isinstance(node, Num):
        v = node.value
    elif isinstance(node, Var):
        v = env[node.name]
    elif isinstance(node, Neg):
        v = _ev(node.operand, env, mag)
        if node.count % 2:
            v = -v
    elif isinstance(node, Chain):
        v = _ev(node.first, env, mag)
        for op, x, _ in node.rest:
            w = _ev(x, env, mag)
            if op == "+":
                v = v + w
            elif op == "-":
                v = v - w
            elif op == "*":
                v = v * w
            else:
                if w == 0:
                    raise _Broken(x, "divisor")
                v = v // w if op == "//" else v % w
            if mag is not None and not -mag < v < mag:
                raise _Broken(_Span(node.start, x.end), "magnitude", v)
    elif isinstance(node, Call):
        vals = [_ev(a, env, mag) for a in node.args]
        if node.func == "min":
            v = min(vals)
        elif node.func == "max":
            v = max(vals)
        else:
            if vals[1] == 0:
                raise _Broken(node.args[1], "divisor")
            v = -(-vals[0] // vals[1])
    elif isinstance(node, Cmp):
        a, b = _ev(node.left, env, mag), _ev(node.right, env, mag)
        return {"<": a < b, "<=": a <= b, ">": a > b, ">=": a >= b, "==": a == b, "!=": a != b}[node.op]
    else:
        c = _ev(node.test, env, mag)
        a, b = _ev(node.body, env, mag), _ev(node.orelse, env, mag)
        v = a if c else b
    if mag is not None and not -mag < v < mag:
        raise _Broken(node, "magnitude", v)
    return v


# --------------------------------------------------------------------------------------------- interval arithmetic
class _Unproved(Exception):
    pass


def _fdiv_iv(a, b):
    if b[0] <= 0 <= b[1]:
        raise _Unproved()
    q = [x // y for x in a for y in b]
    return min(q), max(q)


def _fmod_iv(a, b):
    if b[0] <= 0 <= b[1]:
        raise _Unproved()
    if b[0] > 0:
        return (a[0], a[1]) if a[0] >= 0 and a[1] < b[0] else (0, b[1] - 1)
    return (a[0], a[1]) if a[1] <= 0 and a[0] > b[1] else (b[0] + 1, 0)


def _iv(node, box, mag):
    """An interval holding every value `node` takes over the box (a name: (least, largest)); _Unproved when a divisor's
    interval holds 0 or a subterm's interval reaches `mag`. Sound: both branches of a conditional are bounded."""
    if isinstance(node, Num):
        r = (node.value, node.value)
    elif isinstance(node, Var):
        r = box[node.name]
    elif isinstance(node, Neg):
        r = _iv(node.operand, box, mag)
        if node.count % 2:
            r = (-r[1], -r[0])
    elif isinstance(node, Chain):
        r = _iv(node.first, box, mag)
        for op, x, _ in node.rest:
            w = _iv(x, box, mag)
            if op == "+":
                r = (r[0] + w[0], r[1] + w[1])
            elif op == "-":
                r = (r[0] - w[1], r[1] - w[0])
            elif op == "*":
                c = (r[0] * w[0], r[0] * w[1], r[1] * w[0], r[1] * w[1])
                r = (min(c), max(c))
            elif op == "//":
                r = _fdiv_iv(r, w)
            else:
                r = _fmod_iv(r, w)
            if mag is not None and not (-mag < r[0] and r[1] < mag):
                raise _Unproved()
    elif isinstance(node, Call):
        ivs = [_iv(a, box, mag) for a in node.args]
        if node.func == "min":
            r = (min(x[0] for x in ivs), min(x[1] for x in ivs))
        elif node.func == "max":
            r = (max(x[0] for x in ivs), max(x[1] for x in ivs))
        else:
            q = _fdiv_iv((-ivs[0][1], -ivs[0][0]), ivs[1])
            r = (-q[1], -q[0])
    elif isinstance(node, Cmp):
        _iv(node.left, box, mag)
        _iv(node.right, box, mag)
        return None
    else:
        _iv(node.test, box, mag)
        a, b = _iv(node.body, box, mag), _iv(node.orelse, box, mag)
        r = (min(a[0], b[0]), max(a[1], b[1]))
    if mag is not None and not (-mag < r[0] and r[1] < mag):
        raise _Unproved()
    return r


# -------------------------------------------------------------------------------------- compiled column functions
_PYOP = {"+": ast.Add, "-": ast.Sub, "*": ast.Mult, "//": ast.FloorDiv, "%": ast.Mod}
_PYCMP = {"<": ast.Lt, "<=": ast.LtE, ">": ast.Gt, ">=": ast.GtE, "==": ast.Eq, "!=": ast.NotEq}


def _names(node, out=None):
    out = set() if out is None else out
    if isinstance(node, Var):
        out.add(node.name)
    elif isinstance(node, Neg):
        _names(node.operand, out)
    elif isinstance(node, Chain):
        _names(node.first, out)
        for _, x, _ in node.rest:
            _names(x, out)
    elif isinstance(node, Call):
        for a in node.args:
            _names(a, out)
    elif isinstance(node, Cmp):
        _names(node.left, out)
        _names(node.right, out)
    elif isinstance(node, Cond):
        _names(node.test, out)
        _names(node.body, out)
        _names(node.orelse, out)
    return out


class _Gen:
    """Python code for a column: the formula as an expression of the inner name, its subterms that do not depend on
    it hoisted out of the loop (computed once per column, in the same order of operations: the values are equal)."""

    def __init__(self, inner):
        self.inner, self.hoisted = inner, []

    def free(self, node):
        return self.inner not in _names(node)

    def keep(self, code):
        """A hoisted value: computed once, before the loop, from the other names only."""
        name = f"_h{len(self.hoisted)}"
        self.hoisted.append((name, code))
        return ast.Name(name, ast.Load())

    def code(self, node, hoisting):
        """The Python code of `node`; with `hoisting`, its subterms free of the inner name are hoisted (the code of a
        hoisted value is built without hoisting: it runs outside the loop)."""
        if hoisting and not isinstance(node, (Num, Var)) and self.free(node):
            return self.keep(self.code(node, False))
        h = hoisting
        if isinstance(node, Num):
            return ast.Constant(node.value)
        if isinstance(node, Var):
            return ast.Name(node.name, ast.Load())
        if isinstance(node, Neg):
            x = self.code(node.operand, h)
            for _ in range(node.count):
                x = ast.UnaryOp(ast.USub(), x)
            return x
        if isinstance(node, Chain):
            items = [("", node.first)] + [(op, x) for op, x, _ in node.rest]
            k = 0                                   # the longest prefix free of the inner name, hoisted as one value
            while h and k < len(items) and self.free(items[k][1]):
                k += 1
            if k >= 2:
                acc = self.code(items[0][1], False)
                for op, x in items[1:k]:
                    acc = ast.BinOp(acc, _PYOP[op](), self.code(x, False))
                acc = self.keep(acc)
            else:
                acc, k = self.code(items[0][1], h), 1
            for op, x in items[k:]:
                acc = ast.BinOp(acc, _PYOP[op](), self.code(x, h))
            return acc
        if isinstance(node, Call):
            args = [self.code(a, h) for a in node.args]
            if node.func == "ceil_div":
                return ast.UnaryOp(ast.USub(), ast.BinOp(ast.UnaryOp(ast.USub(), args[0]), ast.FloorDiv(), args[1]))
            return ast.Call(ast.Name(node.func, ast.Load()), args, [])
        if isinstance(node, Cmp):
            return ast.Compare(self.code(node.left, h), [_PYCMP[node.op]()], [self.code(node.right, h)])
        return ast.IfExp(self.code(node.test, h), self.code(node.body, h), self.code(node.orelse, h))


def _column_fn(tree, inner, others):
    """A function (range of the inner name, *the other names' values) -> [value, ...], unguarded: use it only where
    the guards are proved."""
    g = _Gen(inner)
    body = g.code(tree, True)
    comp = ast.ListComp(body, [ast.comprehension(ast.Name(inner, ast.Store()), ast.Name("_R", ast.Load()), [], 0)])

    def args(names):
        return ast.arguments(posonlyargs=[], args=[ast.arg(x) for x in names], vararg=None, kwonlyargs=[],
                             kw_defaults=[], kwarg=None, defaults=[])
    hnames = [h for h, _ in g.hoisted]
    inner_fn = ast.Lambda(args(hnames), comp)
    outer = ast.Lambda(args(["_R"] + list(others)), ast.Call(inner_fn, [e for _, e in g.hoisted], []))
    code = ast.fix_missing_locations(ast.Expression(outer))
    return eval(compile(code, "<formula>", "eval"), {"__builtins__": {}, "min": min, "max": max})


# ---------------------------------------------------------------------------------------------------- the formula
class Formula:
    """A formula of one use, parsed and validated (`compile_formula`)."""

    def __init__(self, text, profile, tree, depth):
        self.text, self.profile, self.tree, self.depth = text, profile, tree, depth
        self._cols = {}

    def __repr__(self):
        return f"Formula({self.text!r}, {self.profile.use!r})"

    def names_used(self):
        return sorted(_names(self.tree))

    def subterm(self, node):
        """The source text of a subterm."""
        return self.text[node.start:node.end]

    def _env(self, env):
        missing = [x for x in self.profile.names if x not in env and x in _names(self.tree)]
        if missing:
            raise KeyError(f"{self.profile.noun}: no value for {', '.join(missing)}")
        return env

    def _broken(self, e, env, at_text=None):
        where = at_text or ", ".join(f"{k} = {env[k]}" for k in self.profile.names if k in env)
        node = e.node
        sub = self.subterm(node)
        if e.what == "divisor":
            return FormulaError(f"{self.profile.noun}: at {where}, the divisor `{sub}` (column {node.start + 1}) is 0 "
                                "(every divisor is nonzero at every evaluated index, in both branches of a conditional)",
                                node.start + 1, sub)
        return FormulaError(f"{self.profile.noun}: at {where}, the value of `{sub}` (column {node.start + 1}) is "
                            f"{e.value}, not below 2^40 in magnitude", node.start + 1, sub)

    def eval(self, **env):
        """The exact value at one point, every guard checked (FormulaError naming the subterm and the point)."""
        self._env(env)
        try:
            with _deep():
                return _ev(self.tree, env, self.profile.magnitude)
        except _Broken as e:
            raise self._broken(e, env) from None

    def proved(self, box):
        """True iff interval arithmetic proves every guard over the box ({name: (least, largest)})."""
        try:
            with _deep():
                _iv(self.tree, box, self.profile.magnitude)
            return True
        except _Unproved:
            return False

    def interval(self, box):
        """An interval holding every value over the box, or None when the guards are not proved there."""
        try:
            with _deep():
                return _iv(self.tree, box, self.profile.magnitude)
        except _Unproved:
            return None

    def column_fn(self, inner, box):
        """A function (count, env) -> the exact values for `inner` = 0 .. count-1 at `env` (the other names), for any
        env inside `box`: compiled and unguarded when the guards are proved over the box, else guarded index by
        index (FormulaError naming the first index that breaks one)."""
        others = tuple(x for x in self.profile.names if x != inner)
        if self.proved(box):
            key = (inner, others)
            if key not in self._cols:
                with _deep():
                    self._cols[key] = _column_fn(self.tree, inner, others)
            fn = self._cols[key]
            return lambda count, env: fn(range(count), *[env.get(x, 0) for x in others])
        mag = self.profile.magnitude

        def guarded(count, env):
            out, e2 = [], dict(env)
            with _deep():
                for v in range(count):
                    e2[inner] = v
                    try:
                        out.append(_ev(self.tree, e2, mag))
                    except _Broken as e:
                        raise self._broken(e, e2) from None
            return out
        return guarded

    def column(self, inner, count, env):
        """The exact values for `inner` = 0 .. count-1 with the other names at `env`."""
        box = {k: (v, v) for k, v in env.items()}
        box[inner] = (0, max(0, count - 1))
        return self.column_fn(inner, box)(count, env)

    def lean(self):
        """The formula as a Lean 4 term over Int (module docstring), fully parenthesized."""
        with _deep():
            return _lean(self.tree)


def _lean(node):
    if isinstance(node, Num):
        return str(node.value)
    if isinstance(node, Var):
        return node.name
    if isinstance(node, Neg):
        x = _lean(node.operand)
        for _ in range(node.count):
            x = f"(-{x})"
        return x
    if isinstance(node, Chain):
        acc = _lean(node.first)
        for op, x, _ in node.rest:
            y = _lean(x)
            acc = (f"(Int.fdiv {acc} {y})" if op == "//" else f"(Int.fmod {acc} {y})" if op == "%"
                   else f"({acc} {op} {y})")
        return acc
    if isinstance(node, Call):
        args = [_lean(a) for a in node.args]
        if node.func == "ceil_div":
            return f"(-(Int.fdiv (-{args[0]}) {args[1]}))"
        acc = args[0]
        for y in args[1:]:
            acc = f"({node.func} {acc} {y})"
        return acc
    if isinstance(node, Cmp):
        op = {"<": "<", "<=": "≤", ">": ">", ">=": "≥", "==": "=", "!=": "≠"}[node.op]
        return f"{_lean(node.left)} {op} {_lean(node.right)}"
    return f"(if {_lean(node.test)} then {_lean(node.body)} else {_lean(node.orelse)})"


def profile_of(use):
    if isinstance(use, Profile):
        return use
    if use not in PROFILES:
        raise KeyError(f"no formula use {use!r} (the uses: {', '.join(PROFILES)})")
    return PROFILES[use]


def compile_formula(text, use):
    """The formula `text` of use `use` (a name of PROFILES, or a Profile), parsed and validated; FormulaError (a
    ValueError) naming the column and the token when it is outside the language."""
    p = profile_of(use)
    if not isinstance(text, str):
        raise FormulaError(f"{p.noun} is a string")
    if len(text) > p.max_len:
        raise FormulaError(f"{p.noun} is at most {p.max_len:,} characters; this one has {len(text):,}")
    with _deep():
        tree = _Parser(text, p).formula()
        depth = _validate(tree, p, text=text)
    f = Formula(text, p, tree, depth)
    if p.probe is not None:                 # gemm's check at load time: every name at the probe value
        f.eval(**dict.fromkeys(p.names, p.probe))
    return f


def gemm_cycles_fn(text):
    """gemm's cycle formula as check/explore.py's `_formula_fn` gives it: a function (n, batch, e, lat, period=1,
    tlat=None, tbeat=1) -> int, `tlat` defaulting to lat * period. Refuses (FormulaError) what gemm refuses."""
    f = compile_formula(text, "gemm-cycles")

    def fn(n, batch, e, lat, period=1, tlat=None, tbeat=1):
        return f.eval(n=n, batch=batch, e=e, lat=lat, period=period, tlat=lat * period if tlat is None else tlat,
                      tbeat=tbeat)
    return fn


# ------------------------------------------------------------------------------------------------------ bijections
def bijection(f, outer, inner, env, index=None):
    """None if the formula `f` maps every index pair (outer, inner) = (x, y), 0 <= x < outer count, 0 <= y < inner
    count, with the other names at `env`, one to one onto the positions 0 .. outer count * inner count - 1; else the
    refusal in words, naming the first offending index in scan order (outer, then inner): a position outside the range,
    or a position taken twice (with the index that took it first and the least position nothing maps to). A guard
    broken at an index raises FormulaError naming it. `outer`, `inner`: (name, count); `index`: the names in the order
    the message writes an index (default (outer, inner)).

    Exact at every index: a bitmap of one byte per position (16 MiB at the largest gemm2 job), filled column by
    column; with every position inside the range, it is a bijection iff no byte is left 0 (the counts are equal)."""
    (on, oc), (inn, ic) = outer, inner
    total = oc * ic
    index = index or (on, inn)
    box = {k: (v, v) for k, v in env.items()}
    box[on], box[inn] = (0, max(0, oc - 1)), (0, max(0, ic - 1))
    col = f.column_fn(inn, box)
    seen = bytearray(total)
    put = seen.__setitem__
    ones = list(itertools.repeat(1, ic))
    clean = True
    e2 = dict(env)
    for x in range(oc):
        e2[on] = x
        vals = col(ic, e2)
        if vals and (min(vals) < 0 or max(vals) >= total):
            clean = False
            break
        collections.deque(map(put, vals, ones), maxlen=0)
    if clean and seen.find(0) < 0:
        return None
    return _first_fault(f, col, on, oc, inn, ic, env, total, index, seen if clean else None)


def _first_fault(f, col, on, oc, inn, ic, env, total, index, seen):
    def at(x, y):
        v = {on: x, inn: y}
        return "(" + ", ".join(index) + ") = (" + ", ".join(str(v[k]) for k in index) + ")"
    sizes = ", ".join(f"{k} = {env[k]}" for k in f.profile.names if k in env)
    taken = bytearray(total)
    e2 = dict(env)
    for x in range(oc):
        e2[on] = x
        for y, p in enumerate(col(ic, e2)):
            if not 0 <= p < total:
                return (f"{f.profile.noun} is not a bijection onto 0 .. {total - 1} at {sizes}: {at(x, y)} is at "
                        f"position {p}, outside the region")
            if taken[p]:
                first = _first_at(col, on, oc, inn, ic, env, p)
                gap = seen.find(0) if seen is not None else -1
                return (f"{f.profile.noun} is not a bijection onto 0 .. {total - 1} at {sizes}: {at(x, y)} is at "
                        f"position {p}, which {at(*first)} took first"
                        + (f"; position {gap} is never filled" if gap >= 0 else ""))
            taken[p] = 1
    return f"{f.profile.noun} is not a bijection at {sizes}"      # unreachable: the first pass found a fault


def _first_at(col, on, oc, inn, ic, env, p):
    e2 = dict(env)
    for x in range(oc):
        e2[on] = x
        vals = col(ic, e2)
        if p in vals:
            return x, vals.index(p)
    return None


# ------------------------------------------------------------------------------------------------------- the CLI
def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("formula")
    ap.add_argument("--use", default="cycles", choices=sorted(PROFILES))
    ap.add_argument("--at", default="", help="name=value,... (one point)")
    args = ap.parse_args(argv)
    try:
        f = compile_formula(args.formula, args.use)
        print(f"depth {f.depth}; Lean: {f.lean()}")
        if args.at:
            env = {k: int(v) for k, v in (kv.split("=") for kv in args.at.split(","))}
            print(f.eval(**env))
        return 0
    except FormulaError as e:
        print(f"refused: {e}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())

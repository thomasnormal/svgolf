#!/usr/bin/env python3.12
"""Tests of task gemm2's first parts (no Lean): the formula language (check/formula.py), the oracle
(tasks/gemm2/oracle.py) and the environment (tasks/gemm2/env/tb.sv, with gemm's tasks/gemm/env/memtime.svh), and the
check's hooks for gemm2 (check/explore.py: the declaration, the job sizes the declare stage checks).

    python3.12 tests/gemm2/test_gemm2.py                 # everything; the simulations need Verilator 5 (else skipped)
    python3.12 tests/gemm2/test_gemm2.py Formula Layouts # some classes

  Formula        the language: values, refusals naming the column and the token, the caps, Python's own integer
                 arithmetic on random formulas (every subterm, both branches), columns and intervals against single
                 evaluations, the Lean terms
  GemmFormulas   gemm's cycle formulas on the shared engine: every published declaration gives identical integers at
                 every size gemm's check evaluates and at 1,000 drawn points; random formulas of gemm's grammar agree
                 with check/explore.py's evaluator, refusals included; gemm's own grammar cases; the spellings that
                 differ, none of them in a published declaration
  Layouts        the rules' seven example data and three weight layouts are bijections at the checked sizes; five bad
                 ones are refused with the index or the token named; the interleaved layout at the scored size within
                 60 s
  Oracle         the self-test; image and decode round trips; gemm's weight images word for word; a where-segment's
                 two planes against a hand computation; every rule of the judge flagged on a synthetic trace and a
                 clean trace passing; the declaration; the stimulus; the arbitrary contents
  Environment    (simulation) every beat at its time at six memory timings (five clock periods, latencies that are not
                 whole cycles); unwritten rows seed-dependent and equal to the oracle's, written rows read back; the
                 hold measure against an independent count, unbounded and bounded; the toy design right at every row
                 size under random pauses and power-up states, independent of the data, on corner, boundary, drawn and
                 4,097- and 65,535-vector jobs; each broken design refused by name; Icarus agrees with Verilator
  CheckHooks     check/explore.py on gemm2: the declaration through the oracle (the ABC script checked as for gemm), the
                 job sizes every point runs, a non-bijective data formula refused naming the index, the cycles from
                 one job_done to the next
"""
import ast
import concurrent.futures
import copy
import json
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
import time
import unittest
from unittest import mock

HERE = os.path.dirname(os.path.abspath(__file__))
SVGOLF = os.path.dirname(os.path.dirname(HERE))
sys.dont_write_bytecode = True
sys.path[:0] = [HERE, os.path.join(SVGOLF, "check"), os.path.join(SVGOLF, "score")]
import explore  # noqa: E402
import formula  # noqa: E402
import sim  # noqa: E402

O = sim.ORACLE
F = formula
GEMM_DIR = os.path.join(SVGOLF, "tasks", "gemm")
with open(os.path.join(GEMM_DIR, "task.json")) as _fh:
    GEMM_TASK = json.load(_fh)
GEMM_ORACLE = explore.load_oracle(GEMM_DIR, GEMM_TASK)
needs_sim = unittest.skipUnless(sim.have_verilator(), "needs Verilator 5, make and a C++ compiler")

D = {   # the rules' example data layouts (the declaration's section on the data layout)
    "D1": "b*n + i",
    "D2": "i*batch + b",
    "D3": "(b//e)*e*n + (i//e)*e*min(e, batch - (b//e)*e) + (b%e)*e + i%e",
    "D4": "(b//e)*e*n + i*min(e, batch - (b//e)*e) + b%e",
    "D5": "(i//e)*e*batch + b*e + i%e",
    "D6": "(i//e)*e*batch + (b//e)*e*e + (i%e)*min(e, batch - (b//e)*e) + b%e",
    "D7": "(i//e)*e*batch + b*e + i%e if b >= batch - batch%2 else "
          "(i//e)*e*batch + (b//2)*2*e + ((i%e)//(e//2))*e + (b%2)*(e//2) + i%(e//2)",
}
W = {"W1": O.CANONICAL_WEIGHTS, "W2": "((i//e)*(n//e) + j//e)*e*e + (j%e)*e + i%e", "W3": "i*n + j"}


def published_gemm_declarations():
    out = {}
    for e in GEMM_TASK["entries"]:
        with open(os.path.join(GEMM_DIR, e["declare"])) as fh:
            out[e["declare"]] = json.load(fh)
    return out


# ------------------------------------------------------------------------------------------------ random formulas
def rand_tree(rng, names, depth, cond=True):
    """A random formula tree: ("num", v), ("var", x), ("bin", op, a, b), ("neg", a), ("call", f, [args]),
    ("cond", cmp, l, r, a, b)."""
    if depth <= 0 or rng.random() < 0.25:
        if rng.random() < 0.5:
            return ("num", rng.choice((0, 1, 2, 3, 7, 1000, 1 << 20, (1 << 39) + 3)))
        return ("var", rng.choice(names))
    k = rng.random()
    if k < 0.5:
        return ("bin", rng.choice(("+", "-", "*", "//", "%")), rand_tree(rng, names, depth - 1, cond),
                rand_tree(rng, names, depth - 1, cond))
    if k < 0.6:
        return ("neg", rand_tree(rng, names, depth - 1, cond))
    if k < 0.8 or not cond:
        f = rng.choice(("min", "max", "ceil_div"))
        n = 2 if f == "ceil_div" else rng.choice((2, 3))
        return ("call", f, [rand_tree(rng, names, depth - 1, cond) for _ in range(n)])
    return ("cond", rng.choice(F.CMP_OPS), rand_tree(rng, names, depth - 1, cond), rand_tree(rng, names, depth - 1, cond),
            rand_tree(rng, names, depth - 1, cond), rand_tree(rng, names, depth - 1, cond))


def render(t):
    """(text, precedence): 0 conditional, 1 + -, 2 * // %, 3 unary minus, 4 an atom; parentheses only where the
    grammar (Python's) needs them, so that the parser's precedence is what is tested."""
    def par(x, need):
        return f"({x[0]})" if x[1] < need else x[0]
    if t[0] == "num":
        return str(t[1]), 4
    if t[0] == "var":
        return t[1], 4
    if t[0] == "bin":
        lp = 1 if t[1] in "+-" else 2
        a, b = render(t[2]), render(t[3])
        return f"{par(a, lp)} {t[1]} {par(b, lp + 1)}", lp
    if t[0] == "neg":
        return "-" + par(render(t[1]), 3), 3
    if t[0] == "call":
        return f"{t[1]}(" + ", ".join(render(a)[0] for a in t[2]) + ")", 4
    _, op, l, r, a, b = t
    return f"{par(render(a), 1)} if {par(render(l), 1)} {op} {par(render(r), 1)} else {render(b)[0]}", 0


def subterms(t):
    """Every value-carrying subterm of a tree (a comparison is not one; its operands are)."""
    out = [t]
    kids = {"bin": lambda: t[2:4], "neg": lambda: [t[1]], "call": lambda: t[2], "cond": lambda: t[2:6]}
    for k in kids.get(t[0], lambda: [])():
        out += subterms(k)
    return out


PY_ENV = {"__builtins__": {}, "min": min, "max": max, "ceil_div": lambda a, b: -(-a // b)}


def python_verdict(t, env, mag=F.LIMIT):
    """What the language says, from Python's own arithmetic: ("refuse", why) when a subterm (of either branch) divides
    by zero or reaches the bound, else ("value", Python's value of the whole)."""
    for s in subterms(t):
        try:
            v = eval(render(s)[0], PY_ENV, dict(env))
        except ZeroDivisionError:
            return ("refuse", "divisor")
        if mag is not None and not -mag < v < mag:
            return ("refuse", "magnitude")
    return ("value", eval(render(t)[0], PY_ENV, dict(env)))


class Formula(unittest.TestCase):
    ENV = {"i": 3, "b": 1, "n": 8, "batch": 5, "e": 4, "r": 2}

    def ev(self, text, use="data", **env):
        return F.compile_formula(text, use).eval(**(env or self.ENV))

    def test_values(self):
        for text, want in [("7//2", 3), ("-7//2", -4), ("-7%2", 1), ("7%-2", -1), ("-(7)//2", -4), ("2*-3", -6),
                           ("10-3-2", 5), ("2+3*4", 14), ("(2+3)*4", 20), ("min(3, 1, 2)", 1), ("max(3, 1, 2)", 3),
                           ("ceil_div(7, 2)", 4), ("ceil_div(-7, 2)", -3), ("ceil_div(7, -2)", -3),
                           ("ceil_div(-7, -2)", 4), ("1 if 2 < 3 else 0", 1), ("1 if 2 >= 3 else 0 if 1 == 1 else 5", 0),
                           ("n + 1 if n != 8 else n - 1", 7), ("(i if b <= 1 else 0) + 10", 13),
                           ("min(i if (b < 2) else n, 99)", 3), ("- -i", 3), ("--i*2", 6), ("i - -1", 4),
                           ("(i//e)*e*batch + b*e + i%e", 7), ("1 if i > 2 else 2", 1), ("1 if i == 3 else 2", 1)]:
            with self.subTest(text=text):
                self.assertEqual(self.ev(text), want)
                self.assertEqual(self.ev(text), eval(text, PY_ENV, dict(self.ENV)))      # Python reads it alike

    def test_refusals_name_the_column_and_the_token(self):
        for text, token, words in [
                ("n ** 2", "**", "power"), ("n / 2", "/", "floor division is `//`"), ("0x10", "0x10", "decimal"),
                ("1_000", "1_000", "decimal"), ("1.5", "1.5", "decimal"), ("1e3", "1e3", "decimal"),
                ("01", "01", "leading zero"), ("+i", "+", "unary `+`"), ("i << 1", "<<", "shift"),
                ("max(i)", "max", "at least two"), ("ceil_div(i, b, n)", "ceil_div", "two arguments"),
                ("max(i, b,)", ")", "trailing comma"), ("min + 1", "min", "is a function"), ("i(2)", "(", "not a function"),
                ("mul + 1", "mul", "not a name of the data formula"), ("abs(i)", "abs", "not a name"),
                ("i < b", "<", "only a conditional's test"), ("(i < b) + 1", "<", "only a conditional's test"),
                ("i if b else n", "b", "not one comparison"), ("i if b < n < 3 else 1", "<", "ONE comparison"),
                ("i if b < n", "", "expected `else`"), ("i b", "b", "operator is missing"), ("(i", "", "expected `)`"),
                ("i)", ")", "closes that was not opened"), ("", "", "ends where"), ("i # c", "#", "comment"),
                ("[i]", "[", "no tables"), ("i = b", "=", "`==`"), ("True", "True", "not a name"),
                ("lambda: 1", "lambda", "not a name"), ("i, b", ",", "comma outside a call"), ("if", "if", "unexpected"),
                ("i if b < 1 else", "", "ends where"), ("x.real", "x", "not a name"), ("i ! b", "!", "`!=`")]:
            with self.subTest(text=text), self.assertRaises(F.FormulaError) as cm:
                F.compile_formula(text, "data")
            e = cm.exception
            self.assertIn(words, str(e))
            self.assertEqual(e.token, token, str(e))
            want_col = (text.find(token) + 1) if token else len(text) + 1
            if text == "(i < b) + 1" or text == "i if b < n < 3 else 1":
                want_col = text.find("<", text.find("<") + (0 if text.startswith("(") else 1)) + 1
            self.assertEqual(e.column, want_col, str(e))
            self.assertTrue(str(e).startswith(f"column {e.column}: "), str(e))

    def test_the_conditional_is_not_in_gemms_language_nor_r(self):
        with self.assertRaises(F.FormulaError) as cm:
            F.compile_formula("n if e < 8 else 1", "gemm-cycles")
        self.assertIn("conditional", str(cm.exception))
        with self.assertRaises(F.FormulaError):
            F.compile_formula("n*r", "gemm-cycles")
        self.assertEqual(F.compile_formula("n*r", "cycles").eval(n=2, batch=1, e=4, r=3, period=1, tlat=1, tbeat=1,
                                                                   lat=1), 6)

    def test_the_caps(self):
        F.compile_formula("i" + " " * 1999, "data")                                    # 2,000 characters
        with self.assertRaises(F.FormulaError) as cm:
            F.compile_formula("i" + " " * 2000, "data")
        self.assertIn("at most 2,000 characters", str(cm.exception))
        self.assertEqual(F.compile_formula("+".join(["i"] * 256), "data").depth, 256)     # a sum of k terms is k deep
        with self.assertRaises(F.FormulaError) as cm:
            F.compile_formula("+".join(["i"] * 257), "data")
        self.assertIn("nests 257 deep", str(cm.exception))
        self.assertEqual(cm.exception.column, len("+".join(["i"] * 256)) + 1)            # at the 256th `+`
        F.compile_formula("-" * 255 + "i", "data")
        with self.assertRaises(F.FormulaError):
            F.compile_formula("-" * 256 + "i", "data")
        self.assertEqual(F.compile_formula("max(" + ", ".join(["i"] * 600) + ")", "data").depth, 2)
        F.compile_formula("(" * 200 + "i" + ")" * 200, "data")
        with self.assertRaises(F.FormulaError) as cm:
            F.compile_formula("(" * 201 + "i" + ")" * 201, "data")
        self.assertEqual((cm.exception.column, cm.exception.token), (201, "("))
        F.compile_formula("+".join(["n"] * 996), "gemm-cycles")
        with self.assertRaises(F.FormulaError):
            F.compile_formula("+".join(["n"] * 997), "gemm-cycles")
        # magnitude: every subterm below 2^40, at every evaluated index
        f = F.compile_formula("i*1099511627775", "data")
        self.assertEqual(f.eval(i=1, b=0, n=1, batch=1, e=4, r=1), (1 << 40) - 1)
        with self.assertRaises(F.FormulaError) as cm:
            f.eval(i=2, b=0, n=1, batch=1, e=4, r=1)
        self.assertIn("`i*1099511627775`", str(cm.exception))
        self.assertIn("at i = 2, b = 0", str(cm.exception))
        with self.assertRaises(F.FormulaError) as cm:                                  # an intermediate, not the result
            F.compile_formula("i*1099511627775*2//4", "data").eval(i=1, b=0, n=1, batch=1, e=4, r=1)
        self.assertIn("the value of `i*1099511627775*2` (column 1) is 2199023255550", str(cm.exception))
        with self.assertRaises(F.FormulaError):                                        # a literal is a subterm too
            F.compile_formula("1099511627776 - 1", "data").eval(i=1, b=0, n=1, batch=1, e=4, r=1)
        self.assertEqual(F.gemm_cycles_fn("n*1099511627776*4")(8, 1, 4, 1), 8 << 42)    # gemm's formulas: no bound
        # divisors: nonzero in BOTH branches of a conditional
        f = F.compile_formula("i if b < 99 else i//(b-b)", "data")
        with self.assertRaises(F.FormulaError) as cm:
            f.eval(**self.ENV)
        self.assertIn("the divisor `b-b`", str(cm.exception))
        self.assertEqual(eval("i if b < 99 else i//(b-b)", PY_ENV, dict(self.ENV)), 3)    # Python would not look
        with self.assertRaises(F.FormulaError):
            F.compile_formula("ceil_div(i, b-1)", "data").eval(**self.ENV)

    def test_python_arithmetic_on_random_formulas(self):
        """3,000 random formulas of the language, each at four points: the engine refuses exactly when some subterm
        (in either branch) divides by zero or reaches 2^40, and otherwise gives Python's value."""
        rng = random.Random(20261201)
        names = ("i", "b", "n", "batch", "e", "r")
        counts = {"value": 0, "divisor": 0, "magnitude": 0}
        for k in range(3000):
            t = rand_tree(rng, names, rng.choice((2, 3, 4, 5)))
            text = render(t)[0]
            f = F.compile_formula(text, "data")
            for _ in range(4):
                env = {x: rng.choice((0, 1, 2, -1, -7, 5, 64, 1 << 21, rng.randrange(-50, 50))) for x in names}
                want = python_verdict(t, env)
                counts["value" if want[0] == "value" else want[1]] += 1
                if want[0] == "value":
                    self.assertEqual(f.eval(**env), want[1], (text, env))
                else:
                    with self.assertRaises(F.FormulaError, msg=(text, env)):
                        f.eval(**env)
        self.assertTrue(all(c > 300 for c in counts.values()), counts)                 # every outcome well exercised

    def test_columns_and_intervals_against_single_evaluations(self):
        """A column (compiled where the guards are proved, guarded index by index otherwise) is the list of single
        evaluations, refusing exactly when one of them does; every value lies in the interval when one is proved."""
        rng = random.Random(7)
        proved = guarded = 0
        for k in range(1500):
            t = rand_tree(rng, ("i", "b", "n", "batch", "e", "r"), rng.choice((2, 3, 4)))
            f = F.compile_formula(render(t)[0], "data")
            env = {"b": rng.randrange(0, 9), "n": rng.choice((4, 8, 16)), "batch": rng.randrange(1, 20),
                   "e": rng.choice((4, 8)), "r": rng.choice((1, 2, 4))}
            count = rng.choice((1, 5, 16))
            box = {x: (v, v) for x, v in env.items()}
            box["i"] = (0, count - 1)
            iv = f.interval(box)
            proved, guarded = proved + (iv is not None), guarded + (iv is None)
            singles, err = [], None
            for i in range(count):
                try:
                    singles.append(f.eval(i=i, **env))
                except F.FormulaError as x:
                    err = x
                    break
            if err is None:
                self.assertEqual(f.column("i", count, env), singles, f.text)
                if iv is not None:
                    self.assertTrue(all(iv[0] <= v <= iv[1] for v in singles), (f.text, iv, singles))
            else:
                self.assertIsNone(iv, f.text)                     # a proof never covers a broken guard
                with self.assertRaises(F.FormulaError):
                    f.column("i", count, env)
        self.assertTrue(proved > 300 and guarded > 100, (proved, guarded))

    def test_the_lean_terms(self):
        for text, lean in [
                ("b*n + i", "((b * n) + i)"),
                ("(i//e)*e*batch + b*e + i%e", "(((((Int.fdiv i e) * e) * batch) + (b * e)) + (Int.fmod i e))"),
                ("ceil_div(n, e) - min(i, b, 3)", "((-(Int.fdiv (-n) e)) - (min (min i b) 3))"),
                ("i if b < 3 else -i % e", "(if b < 3 then i else (Int.fmod (-i) e))"),
                ("max(1, i) if b >= n else 0 if i != b else 7",
                 "(if b ≥ n then (max 1 i) else (if i ≠ b then 0 else 7))")]:
            with self.subTest(text=text):
                self.assertEqual(F.compile_formula(text, "data").lean(), lean)

    def test_every_construct_is_documented_with_its_term(self):
        doc = F.__doc__
        for c in ("Int.fdiv a b", "Int.fmod a b", "min (min a b)", "max (max a b)", "-(Int.fdiv (-a) b)",
                  "if C then A else B", "a ≤ b", "a ≠ b", "below 2^40", "gemm-cycles"):
            self.assertIn(c, doc)


# check/explore.py's own evaluator of gemm's cycle formulas before the switch onto the engine (kept verbatim, at
# public main 225594a): the reference the engine is held to (GemmFormulas)
OLD_NAMES = ("n", "batch", "e", "lat", "period", "tlat", "tbeat")


def gemm_formula_fn_before(text):
    """The cycle formula as a function of (n, batch, e, lat, period, tlat, tbeat). Raises ValueError on anything outside
    the grammar."""
    if not isinstance(text, str) or len(text) > 4000:
        raise ValueError("the cycle formula is a string of at most 4000 characters")
    try:
        tree = ast.parse(text, mode="eval")
    except (RecursionError, MemoryError):
        raise ValueError("the cycle formula nests too deeply")

    def ev(node, env):
        if isinstance(node, ast.Expression):
            return ev(node.body, env)
        if isinstance(node, ast.Constant) and isinstance(node.value, int) and not isinstance(node.value, bool):
            return node.value
        if isinstance(node, ast.Name) and node.id in OLD_NAMES:
            return env[node.id]
        if isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Add, ast.Sub, ast.Mult, ast.FloorDiv, ast.Mod)):
            a, b = ev(node.left, env), ev(node.right, env)
            if isinstance(node.op, ast.Add):
                return a + b
            if isinstance(node.op, ast.Sub):
                return a - b
            if isinstance(node.op, ast.Mult):
                return a * b
            if b == 0:
                raise ValueError("division by zero in the cycle formula")
            return a // b if isinstance(node.op, ast.FloorDiv) else a % b
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            return -ev(node.operand, env)
        if (isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and not node.keywords
                and node.func.id in ("min", "max", "ceil_div")):
            args = [ev(a, env) for a in node.args]
            if node.func.id == "ceil_div":
                if len(args) != 2 or args[1] == 0:
                    raise ValueError("ceil_div(a, b) takes two arguments, b nonzero")
                return -(-args[0] // args[1])
            if len(args) < 2:
                raise ValueError(f"{node.func.id}(...) takes at least two arguments")
            return (min if node.func.id == "min" else max)(args)
        raise ValueError("the cycle formula uses the names n, batch, e, lat, period, tlat, tbeat, integers, + - * // %, "
                         "parentheses, "
                         "min(...), max(...) and ceil_div(a, b); not `" + ast.unparse(node)[:60] + "`")
    try:
        ev(tree, dict.fromkeys(OLD_NAMES, 8))   # every node is checked once, before any use
    except RecursionError:
        raise ValueError("the cycle formula nests too deeply (write long sums with fewer levels, e.g. in max(...))")
    return lambda n, batch, e, lat, period=1, tlat=None, tbeat=1: ev(
        tree, {"n": n, "batch": batch, "e": e, "lat": lat, "period": period, "tlat": lat * period if tlat is None else tlat,
               "tbeat": tbeat})


def old_cycles_at(text, point, lgn, batch, memory=None):
    """check/explore.py's `cycles_at` before the switch, on the evaluator above."""
    mem = memory or {"period": 1, "tlat": point["LAT"], "tbeat": 1}
    return gemm_formula_fn_before(text)(1 << lgn, batch, 1 << point["LGE"], explore.memory_lat(mem), mem["period"],
                                        mem["tlat"], mem["tbeat"])


class GemmFormulas(unittest.TestCase):
    """gemm's cycle formulas through the shared engine (`formula.gemm_cycles_fn`, what check/explore.py's `_formula_fn`
    now calls) against check/explore.py's own evaluator before the switch (`gemm_formula_fn_before`, kept above)."""

    @staticmethod
    def sizes():
        """Every (point, lgn, batch, memory) at which gemm's check evaluates a cycle formula: the cycle shapes, the fixed
        identity jobs and the drawn jobs (three salts) of every point under each of its memory timings, and the scored
        job, at seven clock periods."""
        out = []
        cfg = explore.config(GEMM_TASK)
        old = os.environ.get(explore.SALT_ENV)
        try:
            for salt in ("", "a", "b"):
                os.environ[explore.SALT_ENV] = salt
                for period in (626, 1617, 1652, 1875, 2000, 2119, 3000):
                    for pt in cfg["points"]:
                        point, timings, seedpt = explore.point_setup(GEMM_TASK, pt, period)
                        mems = timings or [None]
                        for mem in mems:
                            for q, b in (pt.get("cycle_shapes") or cfg["cycle_shapes"]) + pt.get("identity_shapes", []):
                                out.append((point, point["LGE"] + q, b, mem))
                        depth = (1 << 18, int(pt.get("x_beats", cfg.get("x_beats", 1 << 16))))
                        for lgn, b, mem in explore.draws(GEMM_TASK, point, dict(cfg, _depth=depth), pt, timings, seedpt):
                            out.append((point, lgn, b, mem))
                        if pt.get("scored_job"):
                            out.append((point, GEMM_TASK["scoring"]["job"]["lgn"], GEMM_TASK["scoring"]["job"]["batch"],
                                        mems[0]))
        finally:
            if old is None:
                os.environ.pop(explore.SALT_ENV, None)
            else:
                os.environ[explore.SALT_ENV] = old
        return out

    @staticmethod
    def new_cycles_at(fn, point, lgn, batch, mem):
        """explore.cycles_at's call, through the engine's function `fn` (formula.gemm_cycles_fn)."""
        mem = mem or {"period": 1, "tlat": point["LAT"], "tbeat": 1}
        return fn(1 << lgn, batch, 1 << point["LGE"], explore.memory_lat(mem), mem["period"], mem["tlat"], mem["tbeat"])

    def test_every_published_declaration_gives_identical_integers(self):
        seen, sizes = set(), []
        for s in self.sizes():
            key = json.dumps(s, sort_keys=True)
            if key not in seen:
                seen.add(key)
                sizes.append(s)
        rng = random.Random(1000)
        drawn = []
        for _ in range(1000):
            lge, q = rng.randrange(2, 8), rng.randrange(0, 6)
            period = rng.randrange(300, 5001)
            mem = {"period": period, "tlat": rng.randrange(1, 100001), "tbeat": rng.randrange(1, 5001)}
            drawn.append(({"LGE": lge, "LAT": explore.memory_lat(mem)}, lge + q, rng.randrange(1, 65536), mem))
        decls = published_gemm_declarations()
        # Public main intentionally keeps only the current reference entries; the eleven withdrawn
        # player records are no longer part of the task tree.
        self.assertGreaterEqual(len(decls), 3)
        self.assertEqual(explore.ALLOWED_NAMES, OLD_NAMES)
        n = 0
        for name, d in decls.items():
            text = d["cycles"]
            fn = F.gemm_cycles_fn(text)
            self.assertIsNotNone(fn)
            for point, lgn, batch, mem in sizes + drawn:
                old = old_cycles_at(text, point, lgn, batch, mem)
                self.assertEqual(self.new_cycles_at(fn, point, lgn, batch, mem), old, (name, point, lgn, batch, mem))
                n += 1
        self.assertGreater(len(sizes), 200)
        print(f"\n  gemm's {len(decls)} published cycle formulas: {n} evaluations identical "
              f"({len(sizes)} check sizes + 1,000 drawn points each)", file=sys.stderr)

    def test_random_formulas_of_gemms_grammar_agree_with_explore(self):
        """Acceptance (the load-time evaluation with every name 8 included) and values, refusals included."""
        rng = random.Random(4)
        names = OLD_NAMES
        agree = {"accepted": 0, "refused at load": 0, "refused at a point": 0}
        for k in range(1500):
            text = render(rand_tree(rng, names, rng.choice((1, 2, 3, 4)), cond=False))[0]
            text = text if rng.random() < 0.8 else text + " + n//(e - 8)"              # a divisor 0 at the probe
            try:
                old = gemm_formula_fn_before(text)
            except (ValueError, SyntaxError):
                old = None
            try:
                new = F.gemm_cycles_fn(text)
            except F.FormulaError:
                new = None
            self.assertEqual(old is None, new is None, text)
            if old is None:
                agree["refused at load"] += 1
                continue
            agree["accepted"] += 1
            for _ in range(3):
                args = [rng.choice((4, 8, 16, 4096)), rng.randrange(1, 65536), rng.choice((4, 8, 128)),
                        rng.randrange(1, 40), rng.randrange(300, 3000), rng.randrange(0, 50000), rng.randrange(1, 3000)]
                try:
                    a = old(*args)
                except ValueError:
                    a = "refused"
                try:
                    b = new(*args)
                except F.FormulaError:
                    b = "refused"
                self.assertEqual(a, b, (text, args))
                agree["refused at a point"] += a == "refused"
        self.assertTrue(agree["accepted"] > 500 and agree["refused at load"] > 100 and agree["refused at a point"] >= 5,
                        agree)

    def test_gemms_own_grammar_cases(self):
        """tests/gemm/test_gemm.py's cases of the grammar, through the engine."""
        f = F.gemm_cycles_fn("(batch//(2*e))*max(n, lat+1) + min(batch%(2*e), 1) + ceil_div(n, e) - -1")
        self.assertEqual(f(16, 9, 4, 3), 1 * 16 + 1 + 4 + 1)
        for bad in ("__import__('os')", "n ** 2", "n / 2", "x + 1", "max(n)", "n if e else 1", "ceil_div(n, 0)",
                    "[n][0]", "n.real", "lambda: 1", "min(n, e, key=abs)", "1.5 * n", "True"):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                F.gemm_cycles_fn(bad)(8, 8, 8, 8)
        g = F.gemm_cycles_fn("ceil_div(tlat+(e-1)*tbeat,period)+lat")
        self.assertEqual(g(16, 1, 4, 3, 1000, 2700, 1500), 8 + 3)
        self.assertEqual(F.gemm_cycles_fn("tlat")(1, 1, 4, 3, 7), 21)                   # tlat defaults to lat*period
        F.gemm_cycles_fn("max(" + ",".join(["n"] * 1998) + ")")                          # 4,000 characters
        with self.assertRaises(ValueError):
            F.gemm_cycles_fn("max(" + ",".join(["n"] * 1999) + ")")
        with self.assertRaises(ValueError):
            F.gemm_cycles_fn("n+" * 1500 + "n")

    def test_the_spellings_that_differ_are_in_no_published_declaration(self):
        """gemm's evaluator parsed with Python's parser; these spellings were never in its documented grammar. The
        engine refuses the first list (gemm accepted them) and accepts the second (gemm refused them)."""
        refused_now = ["0x10", "1_000", "n # note", "max(n, e,)", "00"]
        accepted_now = [" n", "n\n+1"]
        for text in refused_now:
            gemm_formula_fn_before(text)
            with self.assertRaises(F.FormulaError):
                F.gemm_cycles_fn(text)
        for text in accepted_now:
            with self.assertRaises((ValueError, SyntaxError)):
                gemm_formula_fn_before(text)
            F.gemm_cycles_fn(text)
        for name, d in published_gemm_declarations().items():
            c = d["cycles"]
            self.assertFalse(re.search(r"0x|[0-9]_|#|,\s*\)|\n|(^|[^0-9])0[0-9]", c) or c != c.strip(), name)


class Layouts(unittest.TestCase):
    SMALL = ([(4, n, bt) for n in (4, 8, 32, 128) for bt in (1, 3, 9, 17, 4100)]
             + [(8, n, bt) for n in (8, 64, 256) for bt in (2, 11, 64)] + [(128, 128, 2), (128, 256, 2), (128, 4096, 3)])

    def test_the_example_data_layouts_are_bijections_at_the_checked_sizes(self):
        for name, text in D.items():
            f = F.compile_formula(text, "data")
            for e, n, bt in self.SMALL:
                for r in (1, 4, min(64, e)):
                    self.assertIsNone(F.bijection(f, ("b", bt), ("i", n), {"n": n, "batch": bt, "e": e, "r": r},
                                                  index=("i", "b")), (name, e, n, bt, r))

    def test_the_example_weight_layouts_are_bijections(self):
        for name, text in W.items():
            f = F.compile_formula(text, "weights")
            for e, n in ((4, 4), (4, 32), (4, 128), (8, 64), (128, 128), (128, 512)):
                self.assertIsNone(F.bijection(f, ("i", n), ("j", n), {"n": n, "e": e, "r": 1}), (name, e, n))

    def test_the_bad_layouts_are_refused_with_the_index_named(self):
        env = {"n": 8, "batch": 5, "e": 4, "r": 1}
        dl = lambda text: O.DataLayout(text).check(8, 5, 4, 1)                              # noqa: E731
        self.assertEqual(dl("i + b"), "the data formula is not a bijection onto 0 .. 39 at n = 8, batch = 5, e = 4, "
                         "r = 1: (i, b) = (0, 1) is at position 1, which (i, b) = (1, 0) took first; position 12 is "
                         "never filled")
        self.assertIn("(i, b) = (0, 0) is at position -8, outside the region", dl("(b - 1)*n + i"))
        self.assertIn("(i, b) = (4, 4) is at position 40, outside the region", dl("b*(n + 1) + i"))
        for text, token in (("i*batch + b + mul", "mul"), ("abs(i - b)", "abs")):
            with self.assertRaises(F.FormulaError) as cm:
                F.compile_formula(text, "data")
            self.assertEqual(cm.exception.token, token)
            self.assertIn(token, O.load_declare({"data": text})[1])
        self.assertIsNone(F.bijection(F.compile_formula(D["D7"], "data"), ("b", 5), ("i", 8), env, ("i", "b")))
        # a divisor 0 at an index: named
        with self.assertRaises(F.FormulaError) as cm:
            F.bijection(F.compile_formula("b*n + i//(b - 4) * 0 + i", "data"), ("b", 5), ("i", 8), env)
        self.assertIn("at i = 0, b = 4", str(cm.exception))

    def test_the_interleaved_layout_at_the_scored_size_within_a_minute(self):
        times = {}
        for name in ("D1", "D5", "D7"):
            t0 = time.time()
            self.assertIsNone(O.DataLayout(D[name]).check(4096, 4096, 128, 32), name)
            times[name] = round(time.time() - t0, 1)
        t0 = time.time()
        self.assertIsNone(O.WeightLayout({"where": W["W1"]}).check(12, 7, 5))
        times["W1"] = round(time.time() - t0, 1)
        print(f"\n  bijection at the scored job (16,777,216 positions): {times} s", file=sys.stderr)
        self.assertLess(times["D7"], 60)


class Oracle(unittest.TestCase):
    PT = {"LGE": 2, "LGR": 1, "LAT": 3}

    def test_the_oracles_self_test(self):
        r = subprocess.run([sys.executable, os.path.join(sim.TASK_DIR, "oracle.py")], capture_output=True, text=True)
        self.assertEqual((r.returncode, r.stdout.strip()), (0, "oracle self-test: ok"), r.stderr)

    def test_the_oracle_loads_as_every_tasks_does(self):
        import postsynth
        fn, why = postsynth.load_oracle(sim.TASK_DIR, {"name": "gemm2", "oracle": "oracle.py"})
        self.assertIsNone(why)
        job = O.jobs(self.PT, 0, [(0, 2)], random.Random(1), random.Random(2))[0]
        self.assertEqual(fn(self.PT, job), {"Y": O.reference(job)})

    def test_image_and_decode_round_trips(self):
        rng = random.Random(3)
        for name, text in D.items():
            dl = O.DataLayout(text)
            for e, lgr in ((4, 0), (4, 2), (8, 3)):
                for n in (e, 4 * e):
                    for batch in (e, 2 * e, 2 * e + 3):                                  # the last one ragged
                        X = [[rng.randrange(65536) for _ in range(n)] for _ in range(batch)]
                        words = dl.image(X, n, e, 1 << lgr)
                        self.assertEqual(dl.decode(words, n, batch, e, 1 << lgr), X, (name, e, lgr, n, batch))
                        beats = O.pad_rows(O.beats_of(words, e), lgr)
                        self.assertEqual(len(beats) % (1 << lgr), 0)
                        self.assertEqual(O.words_of(beats, e)[:n * batch], words)
                        reg = O.Regions({"LGE": e.bit_length() - 1, "LGR": lgr, "LAT": 1}, n.bit_length() - 1, batch, 1)
                        self.assertEqual(reg.rows["activations"], len(beats) >> lgr)

    def test_gemms_weight_images_word_for_word(self):
        rng = random.Random(9)
        layouts = {"canonical": None}
        for entry in GEMM_TASK["entries"]:
            with open(os.path.join(GEMM_DIR, entry["declare"])) as fh:
                declaration = json.load(fh)
            layouts[entry["declare"]] = declaration.get("layout")
        for lge in (2, 3):
            for q in range(0, 4):
                lgn = lge + q
                n = 1 << lgn
                Wm = [[rng.choice((-32768, 32767, -1, 0, 1, rng.randrange(-32768, 32768))) for _ in range(n)]
                      for _ in range(n)]
                for name, lay in layouts.items():
                    try:
                        want = O.gemm.image(Wm, lgn, lge, lay)
                    except ValueError:
                        continue                          # no segments at this scale in that layout
                    wl = O.WeightLayout(None if lay is None else {"segments": lay})
                    for lgr in (0, lge):
                        self.assertEqual(wl.image(Wm, lgn, lge, lgr), want, (name, lge, q, lgr))
                self.assertEqual(O.WeightLayout({"where": W["W1"]}).image(Wm, lgn, lge, 0), O.gemm.image(Wm, lgn, lge))
                # a 16-bit segment placed by the canonical formula in h is the tile rule's own image
                seg = {"level": 0, "terms": [[0, 0, 1]], "bits": 16,
                       "where": "((i//e)*(h//e) + j//e)*e*e + (i%e)*e + j%e"}
                self.assertEqual(O.WeightLayout({"segments": {"default": [seg]}}).image(Wm, lgn, lge, 0),
                                 O.gemm.image(Wm, lgn, lge))

    def test_a_where_segments_two_planes_by_hand(self):
        """E = 2, N = 4, one segment W[0:2,0:2] - W[2:4,2:4] at 17 bits placed by j*h + i (h = 2): the low words at
        positions 0..3 = (0,0) (1,0) (0,1) (1,1), then the upper bits as one plane, one bit an entry, padded to a beat."""
        Wm = [[30000, -30000, 5, 5], [1, 2, 5, 5], [5, 5, -30000, 30000], [5, 5, 3, -4]]
        seg = {"level": 1, "terms": [[0, 0, 1], [1, 1, -1]], "bits": 17, "where": "j*h + i"}
        img = O.WeightLayout({"segments": {"default": [seg]}}).image(Wm, 2, 1, 0)
        # S = [[60000, -60000], [-2, 6]]: low words 60000, 65534 (-2), 5536 (-60000), 6; upper bits 0, 1, 1, 0
        self.assertEqual(img, [60000 | 65534 << 16, 5536 | 6 << 16, 0b0110])
        # after a segment placed by the tile rule: offset = that segment's size (four beats at E = 2, N = 4)
        first = {"level": 0, "terms": [[0, 0, 1]], "bits": 16}
        img2 = O.WeightLayout({"segments": {"default": [first, seg]}}).image(Wm, 2, 1, 0)
        self.assertEqual(img2, O.gemm.image(Wm, 2, 1) + img)
        with self.assertRaises(ValueError):
            O.WeightLayout({"segments": {"default": [dict(seg, tile=0)]}})               # where and tile: ambiguous
        self.assertIn("segment 0", O.WeightLayout({"segments": {"default": [dict(seg, where="i")]}}).check(2, 1, 0))

    # ---- the judge on synthetic traces
    def scene(self, batch=2):
        """One job at (LGE, LGR) = (2, 1): N = 4, results in rows of two beats; its declaration, regions and results."""
        job = O.jobs(self.PT, 0, [(0, batch)], random.Random(1), random.Random(2))[0]
        decl, _ = O.load_declare({})
        info = {"regions": [O.Regions(self.PT, job["lgn"], batch, len(decl.weights.image(job["W"], 2, 2, 1)))]}
        res = O.beats_of(decl.data.image(O.reference(job), 4, 4, 2), 4)
        return job, decl, info, res

    CLEAN = [("J", 5, 0), ("Q", 6, 0, 0, 0, 2), ("D", 9), ("D", 10), ("D", 11), ("D", 12), ("Q", 13, 0, 1, 0, 1),
             ("D", 16), ("D", 17), ("Q", 18, 1, 2, 0, 1), ("B", 21), ("B", 22), ("K", 24, 0), ("H", 24, 0, 1, 1),
             ("H", 90, -1, 1, 1), ("F", 90)]

    def judge(self, events, res=None, batch=2, gseed=None):
        job, decl, info, good = self.scene(batch)
        return O.check_trace(self.PT, [job], decl, info, events, {0: res if res is not None else good}, None, gseed)

    def test_a_clean_trace_passes(self):
        self.assertEqual(self.judge(self.CLEAN), [])
        ev = O.parse_trace("\n".join(" ".join(map(str, e)) for e in self.CLEAN))
        self.assertEqual(ev, self.CLEAN)

    def test_every_rule_is_flagged(self):
        C = self.CLEAN
        rules = {
            "before any job was accepted": [("Q", 3, 0, 0, 0, 1), ("D", 6), ("D", 7)] + C,
            "after job 0's job_done": C[:14] + [("Q", 30, 0, 0, 0, 1), ("D", 33), ("D", 34)] + C[14:],
            "in the cycle job 0 was accepted": [C[0], ("Q", 5, 0, 0, 0, 2)] + C[2:],
            "names region 3": C[:9] + [("Q", 18, 1, 3, 0, 1)] + C[12:],
            "a write to the weights region": C[:9] + [("Q", 18, 1, 0, 0, 1)] + C[12:],
            "leaves it (2 rows)": C[:1] + [("Q", 6, 0, 0, 1, 2)] + C[6:],
            "a request of 0 rows": C[:9] + [("Q", 18, 1, 2, 0, 0)] + C[12:],
            "before its time": C[:2] + [("D", 8)] + C[3:],
            "a read beat outside a read burst": C[:12] + [("D", 23)] + C[12:],
            "while a write burst is under way": C[:11] + [("K", 21, 0)] + C[11:12] + C[13:],
            "in the cycle of the job's last write beat": C[:12] + [("K", 22, 0)] + C[13:],
            "held for more than one cycle": C[:13] + [("K", 25, 0)] + C[13:],
            "job_done again": C[:13] + [("K", 40, 0)] + C[13:],
            "no job_done": C[:12] + C[14:],
            "timeout at cycle 99": C[:12] + [("T", 99)],
            "did not finish": C[:-1],
            "never completed": C[:11] + C[13:],
            "the design dropped": C[:3] + [("E", 9, "the design dropped or changed a memory request")] + C[3:],
        }
        for words, events in rules.items():
            with self.subTest(rule=words):
                self.assertTrue(any(words in b for b in self.judge(events)), (words, self.judge(events)))

    def test_the_results_rules(self):
        job, decl, info, good = self.scene()
        wrong = list(good)
        wrong[1] ^= 5 << 16                                       # word 5: (i, b) = (1, 1)
        bad = self.judge(self.CLEAN, wrong)
        self.assertEqual(len(bad), 1)
        self.assertIn("result (i, b) = (1, 1), word 5 in row 0 of the results region", bad[0])
        # a row read before it is written: the hint names the read
        C = self.CLEAN
        pre = C[:9] + [("Q", 18, 0, 2, 0, 1), ("D", 21), ("D", 22), ("Q", 23, 1, 2, 0, 1), ("B", 26), ("B", 27),
                       ("K", 29, 0)] + C[13:]
        self.assertIn("read at cycle 18, before its first write", self.judge(pre, wrong)[0])
        self.assertEqual(self.judge(pre), [])                     # reading a row first is legal; only the result counts
        # rewritten: the last write is what counts (the dump is the memory after job_done)
        again = C[:12] + [("Q", 23, 1, 2, 0, 1), ("B", 26), ("B", 27), ("K", 29, 0)] + C[13:]
        self.assertEqual(self.judge(again), [])
        # two rows, the second never written; the arbitrary contents the environment shows are checked
        job4, decl4, info4, good4 = self.scene(4)
        g = 11
        dump = good4[:2] + [O.garbage(g, 0, t, 2) for t in (2, 3)]
        ev = C[:13] + C[13:]
        bad = O.check_trace(self.PT, [job4], decl4, info4, ev, {0: dump}, None, g)
        self.assertTrue(any("never written in this job" in b for b in bad), bad)
        dump[3] ^= 1
        bad = O.check_trace(self.PT, [job4], decl4, info4, ev, {0: dump}, None, g)
        self.assertIn("testbench: unwritten row 1", bad[0])

    def test_the_declaration(self):
        ok, why = O.load_declare({"period_ps": 1652, "cycles": "n*batch//e + r + lat", "data": D["D7"],
                                  "weights": {"where": "i*n + j"}, "abc_script": None, "note": "x"})
        self.assertIsNone(why)
        self.assertEqual(ok.cycles_at({"LGE": 2, "LGR": 1, "LAT": 3}, 3, 5, {"period": 1000, "tlat": 2500, "tbeat": 1}),
                         8 * 5 // 4 + 2 + 3)
        self.assertIsNone(ok.check_layouts({"LGE": 2, "LGR": 1, "LAT": 3}, 4, 9))
        for d, words in [({"x": 1}, "keys"), ({"period_ps": 0}, "period_ps"), ({"period_ps": True}, "period_ps"),
                         ({"abc_script": 5}, "a script of the allowed set"), ({"note": "x" * 301}, "300"),
                         ({"cycles": 5}, "a formula"), ({"cycles": "n**2"}, "the declared cycle formula"),
                         ({"cycles": "n + i"}, "`i`"), ({"data": "i + j"}, "the declared data formula"),
                         ({"weights": {"where": "i + b"}}, "the declared weights"),
                         ({"weights": {"where": "i*n+j", "segments": {}}}, "the declared weights"),
                         ({"weights": {"segments": {"default": [{"level": 0, "terms": [[0, 0, 2]]}]}}}, "coefficient"),
                         ({"weights": {"segments": {"default": [{"level": 0, "terms": [[0, 0, 1]], "where": "i if j"}]}}},
                          "segments['default'][0]")]:
            with self.subTest(d=d):
                self.assertIn(words, O.load_declare(d)[1])
        bad, _ = O.load_declare({"data": "i*batch + b - b%2"})
        self.assertIn("not a bijection", bad.check_layouts({"LGE": 2, "LGR": 0, "LAT": 3}, 2, 4))
        # every gemm declaration's layout pastes in unchanged as gemm2 segments
        for name, d in published_gemm_declarations().items():
            if d.get("layout"):
                self.assertIsNone(O.load_declare({"weights": {"segments": d["layout"]}})[1], name)

    def test_the_stimulus(self):
        pt = {"LGE": 2, "LGR": 0, "LAT": 3}
        cj = O.corner_jobs(pt, random.Random(1), random.Random(2))
        self.assertTrue(all(O.legal_job(pt, j) is None for j in cj))
        lohi = [j for j in cj if j["lo"] == j["hi"]]
        self.assertGreaterEqual(len(lohi), 4)
        for j in lohi:
            self.assertTrue(all(y == j["lo"] for v in O.reference(j) for y in v))
        self.assertTrue(any(j["mul"] == 0 for j in cj) and any(j["shift"] == 63 for j in cj))
        bj = O.boundary_jobs(pt, 5)
        self.assertTrue(bj and all(O.legal_job(pt, j) is None for j in bj))
        for lgn, batch in O.draw_jobs(pt, random.Random(5), 200, 4096):
            self.assertTrue(2 <= lgn <= 7 and 1 <= batch <= 65535 and batch << 2 * (lgn - 2) <= max(4096, 1 << 2 * (lgn - 2)))
        big = O.identity_job(pt, 2, 65535, random.Random(1), random.Random(2))
        self.assertIsNone(O.legal_job(pt, big))
        self.assertTrue(big["tag"].startswith("identity") and big["W"] == [[int(i == j) for j in range(4)] for i in range(4)])
        self.assertEqual(sum(O.stalls(1, nominal=True)), 0)
        self.assertTrue(all(0 <= w < 16 for w in O.stalls(1)) and len({w for w in O.stalls(1)}) > 1)

    def test_the_arbitrary_contents(self):
        # pinned values (the environment's `unwritten` computes the same; the simulation tests compare the two)
        self.assertEqual(O.garbage(1, 0, 0, 2), O.garbage(1, 0, 0, 2))
        vals = {O.garbage(s, j, t, 2) for s in (1, 2) for j in (0, 1) for t in range(8)}
        self.assertEqual(len(vals), 32)                           # fresh per run (seed), per job and per beat
        self.assertEqual(O.garbage(5, 3, 7, 7) & ((1 << 64) - 1),
                         O._mix((O._mix((O._mix(5) + 3 * O._G_JOB) & O.M64) + 7 * O._G_BEAT) & O.M64))
        self.assertEqual(O.garbage(5, 3, 7, 7).bit_length() <= 2048, True)

    def test_independence_traffic_and_holds(self):
        C = self.CLEAN
        self.assertIsNone(O.independence(C, list(C)))
        other = C[:6] + [("Q", 14, 0, 1, 0, 1)] + C[7:]
        self.assertIn("part at cycle 13", O.independence(C, other))
        t = O.traffic(C, self.PT)
        self.assertEqual(t["rows_read"], {"weights": 2, "activations": 1, "results": 0})
        self.assertEqual((t["rows_written"], t["bits"]), (1, 4 * 2 * 64))
        self.assertEqual(O.holds(C), {"jobs": [[1, 1]], "run": [1, 1]})
        self.assertEqual(O.acceptance_to_done(C), [(0, 19)])
        self.assertEqual(O.job_period(C), [])                     # one job: no interval from one job_done to the next


# ------------------------------------------------------------------------------------------------- simulations
TIMINGS = {   # [period, ps short of LAT whole periods, tbeat]: gemm's four notional timings
    "full": (1000, 0, 1000), "slow15": (1000, 0, 1500), "slow25": (1000, 300, 2500), "fast": (1652, 100, 1875)}
REAL = {"fast-clock": {"period": 626, "tlat": 40000, "tbeat": 1875},    # the task's memory at two clock periods
        "slow-clock": {"period": 2119, "tlat": 40000, "tbeat": 1875}}


def mem_of(point, name):
    p, short, tb = TIMINGS[name]
    return {"period": p, "tlat": p * point["LAT"] - short, "tbeat": tb}


def port_edges(q_cyc, total, mem):
    """The earliest edge of every beat of a burst requested at `q_cyc`: its time, one beat a cycle (the port)."""
    out = []
    for k in range(total):
        e = q_cyc + O.beat_edge(mem, k)
        out.append(max(e, out[-1] + 1) if out else e)
    return out


def bursts(events, r):
    """[(Q event, [the cycles of its beats])] in order."""
    out = []
    for ev in events:
        if ev[0] == "Q":
            out.append((ev, []))
        elif ev[0] in "DB" and out:
            out[-1][1].append(ev[1])
    return out


def holds_by_hand(events, mem, r):
    """The hold measure counted from the trace alone (no pauses): after edge c, the beats ready by edge c+1 less the
    beats taken by edge c, per direction."""
    best = [0, 0]
    for q, beats in bursts(events, r):
        ready = port_edges(q[1], q[5] * r, mem)
        for c in range(q[1], (beats[-1] if beats else q[1]) + 1):
            held = sum(1 for x in ready if x <= c + 1) - sum(1 for x in beats if x <= c)
            best[q[2]] = max(best[q[2]], held)
    return best


TOY_POINTS = [{"LGE": 2, "LGR": 0, "LAT": 3}, {"LGE": 2, "LGR": 1, "LAT": 1}, {"LGE": 2, "LGR": 2, "LAT": 3},
              {"LGE": 3, "LGR": 0, "LAT": 2}, {"LGE": 3, "LGR": 3, "LAT": 2}, {"LGE": 4, "LGR": 0, "LAT": 5},
              {"LGE": 4, "LGR": 4, "LAT": 5}]
TOY_DECL = {"weights": {"where": "i*n + j"}}            # the toy's declaration: data null (b*n + i), weights row-major
FAULTS = ("TOY_WRONG_RESULT", "TOY_WRONG_ROW", "TOY_READ_UNWRITTEN", "TOY_WRITE_IN_READ", "TOY_DATA_DEP")


@needs_sim
class Environment(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.work = tempfile.mkdtemp(prefix="svgolf-gemm2-test-")
        cls.decl, why = O.load_declare(TOY_DECL)
        assert why is None, why
        stub, toy = os.path.join(sim.DESIGNS, "stub.sv"), os.path.join(sim.DESIGNS, "toy.sv")
        p20, p22 = {"LGE": 2, "LGR": 0, "LAT": 3}, {"LGE": 2, "LGR": 2, "LAT": 3}
        jobs = {f"stub{p['LGR']}": (p, [stub], (), 0) for p in (p20, p22)}
        jobs.update({f"toy{p['LGE']}{p['LGR']}": (p, [toy], (), 0) for p in TOY_POINTS})
        jobs.update({f.lower(): (TOY_POINTS[1], [toy], (f,), 0) for f in FAULTS})
        jobs.update({"late": (p20, [stub], ("STUB_LATE_READ",), 0), "late4": (p20, [stub], ("STUB_LATE_READ",), 4),
                     "latew": (p20, [stub], ("STUB_LATE_WRITE",), 0), "latew4": (p20, [stub], ("STUB_LATE_WRITE",), -4),
                     "toy_rewrite": (TOY_POINTS[1], [toy], ("TOY_REWRITE",), 0),
                     "toy_bound1": (TOY_POINTS[1], [toy], (), "both 1"),
                     "early_wd": (p20, [stub], ("STUB_WRITE_EARLY",), 0),
                     "tb_early": (p20, [stub], ("GEMM2_TB_FAULT_EARLY",), 0)})

        def one(item):
            tag, (p, src, defs, hold) = item
            hr, hw = (1, 1) if hold == "both 1" else (max(hold, 0), max(-hold, 0))
            return tag, sim.build(cls.work, tag, sim.env_params(p, hold=hr, hold_w=hw), src, defs)
        t0 = time.time()
        with concurrent.futures.ThreadPoolExecutor(max_workers=3) as ex:
            cls.builds = dict(ex.map(one, jobs.items()))
        cls.icarus = None
        if sim.have_icarus():
            try:
                cls.icarus = sim.build(cls.work, "stub2i", sim.env_params(p22), [stub], sim="icarus")
            except RuntimeError as e:
                cls.icarus_error = str(e)
        print(f"\n  {len(cls.builds)} Verilator builds in {time.time() - t0:.0f} s"
              + ("" if cls.icarus else "; no Icarus build"), file=sys.stderr)

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.work, ignore_errors=True)

    def stub_jobs(self, point, count=1):
        n_q = {0: (0, 3), 2: (2, 3)}[point["LGR"]]                 # three result rows at least
        return O.jobs(point, 0, [n_q] * count, sim.rng("stub-ctl"), sim.rng("stub-data"))

    def test_every_beat_at_its_time(self):
        """The stub is always ready: every read beat and every write slot moves at the first edge the time rule and the
        port allow, at six timings over five clock periods (latencies of 2.7, 2.94, 63.9 and 18.9 cycles among
        them), for reads and writes alike, at rows of one and of four beats; one request of two rows pays the latency
        once."""
        n = 0
        for lgr in (0, 2):
            point = {"LGE": 2, "LGR": lgr, "LAT": 3}
            b = self.builds[f"stub{lgr}"]
            for name in list(TIMINGS) + list(REAL):
                mem = mem_of(point, name) if name in TIMINGS else REAL[name]
                with self.subTest(lgr=lgr, timing=name):
                    run = sim.run_jobs(b, os.path.join(self.work, f"at_{lgr}_{name}"), point, self.stub_jobs(point), self.decl,
                                       O.stalls(0, nominal=True), 5, mem, maxcyc=100000)
                    self.assertFalse([x for x in run.bad if "testbench" in x or "cycle" in x[:6]], run.bad)
                    for q, beats in bursts(run.events, 1 << lgr):
                        self.assertEqual(beats, port_edges(q[1], q[5] << lgr, mem), (name, q))
                        n += len(beats)
                    self.assertEqual(O.holds(run.events)["run"], [1, 1])
                    self.assertEqual(holds_by_hand(run.events, mem, 1 << lgr), [1, 1])
        print(f"\n  {n} beats, each at its earliest edge", file=sys.stderr)

    def test_unwritten_rows_are_arbitrary_and_written_rows_read_back(self):
        point = {"LGE": 2, "LGR": 2, "LAT": 3}
        r = 4
        dumps = {}
        for g in (5, 6):
            run = sim.run_jobs(self.builds["stub2"], os.path.join(self.work, f"g{g}"), point, self.stub_jobs(point, 2),
                               self.decl, O.stalls(0, nominal=True), g, None, maxcyc=100000)
            dumps[g] = run.dumps
            for k in (0, 1):
                d = run.dumps[k]
                pattern = [sum((((k << 8) ^ (0x1000 + t * 4 + m)) & 0xFFFF) << 16 * m for m in range(4)) for t in range(r)]
                self.assertEqual(d[0:r], pattern)                              # written
                self.assertEqual(d[2 * r:3 * r], pattern)                      # read back and written again
                self.assertEqual(d[r:2 * r], [O.garbage(g, k, t, 2) for t in range(r, 2 * r)])   # read before written
                rest = len(d) // r
                for x in range(3, rest):                                       # never written: the run's arbitrary values
                    self.assertEqual(d[x * r:(x + 1) * r], [O.garbage(g, k, t, 2) for t in range(x * r, (x + 1) * r)])
        self.assertNotEqual(dumps[5][0][r:2 * r], dumps[6][0][r:2 * r])        # another seed, other contents
        self.assertNotEqual(dumps[5][0][r:2 * r], dumps[5][1][r:2 * r])        # another job, other contents

    def test_random_pauses_are_never_early(self):
        point = {"LGE": 2, "LGR": 2, "LAT": 3}
        for seed in range(4):
            mem = mem_of(point, list(TIMINGS)[seed])
            run = sim.run_jobs(self.builds["stub2"], os.path.join(self.work, f"p{seed}"), point,
                               self.stub_jobs(point, 2), self.decl, O.stalls(seed + 1), seed + 1, mem, maxcyc=200000)
            self.assertFalse([x for x in run.bad if "testbench" in x or "cycle" in x[:6]], run.bad)
            for q, beats in bursts(run.events, 4):
                edges = port_edges(q[1], q[5] * 4, mem)
                self.assertEqual(len(beats), len(edges))
                self.assertTrue(all(b >= e for b, e in zip(beats, edges)))

    def test_the_hold_measure_unbounded_and_bounded(self):
        """A design that leaves read beats waiting: with the bound off (the rule as it stands) the run is right and the
        trace reports the most beats held, as an independent count from the trace gives it; with a bound of 4 the
        environment reports the named protocol error, and still drops nothing."""
        point = {"LGE": 2, "LGR": 0, "LAT": 3}
        jobs = O.jobs(point, 0, [(2, 6)], sim.rng("hold-ctl"), sim.rng("hold-data"))     # 24 activation beats
        mem = mem_of(point, "full")
        free = sim.run_jobs(self.builds["late"], os.path.join(self.work, "late"), point, jobs, self.decl,
                            O.stalls(0, nominal=True), 3, mem, maxcyc=100000)
        self.assertFalse([x for x in free.bad if "hold" in x or "testbench" in x], free.bad)
        h = O.holds(free.events)
        self.assertEqual(h["run"], holds_by_hand(free.events, mem, 1))
        self.assertEqual(h["run"][0], 24)
        bound = sim.run_jobs(self.builds["late4"], os.path.join(self.work, "late4"), point, jobs, self.decl,
                             O.stalls(0, nominal=True), 3, mem, maxcyc=100000)
        named = [x for x in bound.bad if "hold bound" in x]
        self.assertEqual(len(named), 1, bound.bad)
        self.assertIn("5 read beats due and not taken (the memory holds 4: it buffers nothing)", named[0])
        self.assertEqual(bound.dumps, free.dumps)                                # nothing dropped
        self.assertEqual(O.holds(bound.events), h)
        # the write side: a design that requests a write burst of every result row and offers its first beat 40
        # cycles later leaves the memory's write slots due and unfilled
        wfree = sim.run_jobs(self.builds["latew"], os.path.join(self.work, "latew"), point, jobs, self.decl,
                             O.stalls(0, nominal=True), 3, mem, maxcyc=100000)
        self.assertFalse([x for x in wfree.bad if "hold" in x or "testbench" in x or x.startswith("cycle")], wfree.bad)
        hw = O.holds(wfree.events)
        self.assertEqual(hw["run"], holds_by_hand(wfree.events, mem, 1))
        self.assertEqual(hw["run"][1], 24)
        wbound = sim.run_jobs(self.builds["latew4"], os.path.join(self.work, "latew4"), point, jobs, self.decl,
                              O.stalls(0, nominal=True), 3, mem, maxcyc=100000)
        named = [x for x in wbound.bad if "hold bound" in x]
        self.assertEqual(len(named), 1, wbound.bad)
        self.assertIn("5 write slots due and not filled (the memory waits for 4: it buffers nothing)", named[0])
        self.assertEqual(wbound.dumps, wfree.dumps)
        print(f"\n  most beats held (reads, writes): late reader {h['run']}, late writer {hw['run']}; the bound of 4 "
              "reported by name in both", file=sys.stderr)

    def run_toy(self, b, point, tag, job_list, seed, mem, gseed=1, second=True, nominal=False):
        st = O.stalls(seed, 4096, sim.rng("stall", tag, seed), nominal=nominal)
        run = sim.run_jobs(b, os.path.join(self.work, tag), point, job_list, self.decl, st, gseed, mem, seed + 11)
        if second and not run.bad:
            other = [dict(j, W=o["W"], X=o["X"]) for j, o in zip(job_list, self.second_data(point, job_list, seed))]
            run2 = sim.run_jobs(b, os.path.join(self.work, tag + "_b"), point, other, self.decl, st, gseed + 1000, mem,
                                seed + 11)
            run.bad = run2.bad or ([] if O.independence(run.events, run2.events) is None
                                   else [O.independence(run.events, run2.events)])
        return run

    @staticmethod
    def second_data(point, job_list, seed):
        """Data of ANOTHER kind for every job (the kind after the job's own in gemm's list), the same sizes and
        parameters: gemm's second data set."""
        rng, out = sim.rng("data2", seed), []
        for k, j in enumerate(job_list):
            kind = j["tag"].split("-")[0]
            other = O.KINDS[(O.KINDS.index(kind) + 1) % 4] if kind in O.KINDS else O.KINDS[k % 4]
            n = 1 << j["lgn"]
            out.append({"W": O.gemm._matrix(rng, n, other), "X": O.gemm._vectors(rng, n, j["batch"], other)})
        return out

    def test_the_toy_is_right_at_every_point_and_row_size(self):
        """The default job lists (ragged batches, N from E to 32 E, gemm's corner cases), random pauses on every
        channel, random power-up states and the four timings in turn; every run repeated on data of another kind with
        other unwritten contents: the same schedule."""
        holds, periods = {}, {}
        for point in TOY_POINTS:
            b = self.builds[f"toy{point['LGE']}{point['LGR']}"]
            shapes = O.SHAPES[:4] if point["LGE"] < 4 else [[(0, 1), (1, 3)], [(0, 17), (1, 2)]]
            for seed, shape in enumerate(shapes):
                name = list(TIMINGS)[seed % 4]
                jl = O.jobs(point, seed, shape, sim.rng("ctl", seed), sim.rng("data", seed))
                with self.subTest(point=point, seed=seed):
                    run = self.run_toy(b, point, f"toy_{point['LGE']}{point['LGR']}_{seed}", jl, seed,
                                       mem_of(point, name), gseed=seed + 1)
                    self.assertEqual(run.bad, [])
                    holds[f"{point['LGE']},{point['LGR']}"] = O.holds(run.events)["run"]
        self.__class__.toy_holds = holds
        print(f"\n  the toy's most beats held (reads, writes) per point: {holds}", file=sys.stderr)

    def test_the_toy_on_the_sweep_corner_boundary_and_drawn_jobs(self):
        p21 = TOY_POINTS[1]
        b = self.builds["toy21"]
        jl = O.jobs(p21, 5, O.SWEEP, sim.rng("sw-ctl"), sim.rng("sw-data"))
        self.assertEqual(self.run_toy(b, p21, "sweep", jl, 5, mem_of(p21, "slow25")).bad, [])
        for point in (TOY_POINTS[0], TOY_POINTS[4]):
            b = self.builds[f"toy{point['LGE']}{point['LGR']}"]
            jl = O.corner_jobs(point, sim.rng("co-ctl"), sim.rng("co-data"))
            self.assertEqual(self.run_toy(b, point, f"corner{point['LGE']}", jl, 2, mem_of(point, "fast")).bad, [])
        p22 = TOY_POINTS[2]
        jl = O.boundary_jobs(p22, 5)
        run = self.run_toy(self.builds["toy22"], p22, "boundary", jl, 3, mem_of(p22, "slow15"), second=False)
        self.assertEqual(run.bad, [])
        for k, (lgn, batch) in enumerate(O.draw_jobs(p21, sim.rng("draws"), 3, 1024 << 2)):
            j = O.identity_job(p21, lgn, batch, sim.rng("dctl", k), sim.rng("ddata", k))
            run = self.run_toy(self.builds["toy21"], p21, f"draw{k}", [j, dict(j)], k,
                               mem_of(p21, list(TIMINGS)[k % 4]), second=False, nominal=True)
            self.assertEqual(run.bad, [], (lgn, batch))
            per = O.acceptance_to_done(run.events)
            self.assertEqual(len(per), 2)
            self.assertEqual(per[0][1], per[1][1])                     # identical jobs: identical cycles
            self.assertEqual(len(O.job_period(run.events)), 1)

    def test_the_toy_at_batches_of_4097_and_65535(self):
        for point in (TOY_POINTS[0], TOY_POINTS[2]):
            for batch in ((4097, 65535) if point["LGR"] == 0 else (4097,)):
                j = O.identity_job(point, 2, batch, sim.rng("big", batch), sim.rng("bigd", batch))
                with self.subTest(point=point, batch=batch):
                    run = sim.run_jobs(self.builds[f"toy2{point['LGR']}"], os.path.join(self.work, f"big{batch}"),
                                       point, [j], self.decl, O.stalls(0, nominal=True), 9, mem_of(point, "full"))
                    self.assertEqual(run.bad, [])

    def test_a_design_always_ready_passes_the_tightest_bounds(self):
        """HOLD_BEATS = HOLD_WBEATS = 1: a design ready for every beat it requested holds one beat at most, and passes,
        under random pauses and at every timing."""
        p21 = TOY_POINTS[1]
        for seed in range(4):
            jl = O.jobs(p21, seed, O.SHAPES[seed], sim.rng("b1-ctl", seed), sim.rng("b1-data", seed))
            run = self.run_toy(self.builds["toy_bound1"], p21, f"bound1_{seed}", jl, seed,
                               mem_of(p21, list(TIMINGS)[seed]), second=False)
            self.assertEqual(run.bad, [])
            self.assertEqual(O.holds(run.events)["run"], [1, 1])

    def test_a_design_that_rewrites_its_rows_is_right(self):
        """Result rows are ordinary memory: every row written twice, first wrong, then right; the last write counts."""
        p21 = TOY_POINTS[1]
        jl = O.jobs(p21, 0, [(1, 3), (0, 5)], sim.rng("rw-ctl"), sim.rng("rw-data"))
        run = self.run_toy(self.builds["toy_rewrite"], p21, "rewrite", jl, 2, mem_of(p21, "slow25"))
        self.assertEqual(run.bad, [])
        rows = sum(r.rows["results"] for r in run.info["regions"])
        self.assertEqual(O.traffic(run.events, p21)["rows_written"], 2 * rows)

    def test_each_broken_design_is_refused_by_name(self):
        p21 = TOY_POINTS[1]
        jl = O.jobs(p21, 0, [(1, 3), (0, 5)], sim.rng("bad-ctl"), sim.rng("bad-data"))
        mem = mem_of(p21, "slow15")
        expect = {"toy_wrong_result": "result (i, b) = (1, 0)", "toy_wrong_row": "never written in this job",
                  "toy_read_unwritten": "before its first write, when it held arbitrary values",
                  "toy_write_in_read": "offered a write beat (wd_valid) while no write burst is under way",
                  "toy_data_dep": "the schedule depends on the data"}
        for tag, words in expect.items():
            with self.subTest(fault=tag):
                run = self.run_toy(self.builds[tag], p21, tag, jl, 1, mem)
                self.assertTrue(any(words in x for x in run.bad), (tag, run.bad[:4]))
        p20 = {"LGE": 2, "LGR": 0, "LAT": 3}
        run = sim.run_jobs(self.builds["early_wd"], os.path.join(self.work, "early_wd"), p20, self.stub_jobs(p20),
                           self.decl, O.stalls(0, nominal=True), 1, None, maxcyc=100000)
        self.assertTrue(any("while no write burst is under way" in x for x in run.bad), run.bad)
        run = sim.run_jobs(self.builds["tb_early"], os.path.join(self.work, "tb_early"), p20, self.stub_jobs(p20),
                           self.decl, O.stalls(0, nominal=True), 1, mem_of(p20, "slow25"), maxcyc=100000)
        self.assertTrue(any("testbench: beat" in x and "before its time" in x for x in run.bad), run.bad)

    def test_icarus_agrees_with_verilator(self):
        if self.icarus is None:
            self.skipTest(getattr(self, "icarus_error", "no Icarus"))
        point = {"LGE": 2, "LGR": 2, "LAT": 3}
        mem = mem_of(point, "slow25")
        runs = [sim.run_jobs(b, os.path.join(self.work, f"ic_{b.sim}"), point, self.stub_jobs(point, 2), self.decl,
                             O.stalls(4), 7, mem, maxcyc=100000) for b in (self.builds["stub2"], self.icarus)]
        self.assertEqual(runs[0].events, runs[1].events)
        self.assertEqual(runs[0].dumps, runs[1].dumps)


@needs_sim
class CheckHooks(unittest.TestCase):
    """check/explore.py on gemm2 (the hooks in the oracle, gemm's code kept for gemm)."""

    @classmethod
    def setUpClass(cls):
        with open(os.path.join(sim.TASK_DIR, "task.json")) as fh:
            cls.task = json.load(fh)
        cls.tmp = tempfile.mkdtemp(prefix="svgolf-gemm2-hooks-")

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.tmp, ignore_errors=True)

    def decl(self, obj):
        p = os.path.join(self.tmp, "d.json")
        with open(p, "w") as fh:
            json.dump(obj, fh)
        return explore.load_declare(p, O)

    def test_the_declaration_through_the_oracle(self):
        d, why = self.decl({"cycles": "n*batch + r", "data": D["D5"], "weights": None, "abc_script": "strash;dc2;&get -n",
                            "period_ps": 1652})
        self.assertIsNone(why)
        self.assertEqual((d["cycles"], d["layout"], d["period_ps"], d["abc_script"]),
                         ("n*batch + r", {"data": D["D5"]}, 1652, "strash; dc2; &get -n"))
        self.assertEqual(explore.cycles_at(d, {"LGE": 2, "LGR": 1, "LAT": 3}, 3, 5), 8 * 5 + 2)
        self.assertIsNone(explore.load_declare(None, O)[0]["layout"])
        self.assertIn("the declared ABC script (abc_script)", self.decl({"abc_script": "strash; source f; &get -n"})[1])
        self.assertIn("the declared data formula", self.decl({"data": "i + mul"})[1])

    def test_the_job_sizes_every_point_runs(self):
        sizes = dict((explore.point_text(p), s) for p, s in explore.run_sizes(self.task, O, 1652))
        scored = [s for t, s in sizes.items() if "LGE=7" in t][0]
        self.assertIn((12, 4096), scored)                         # the scored job
        self.assertIn((12, 16), scored)                           # the small job
        self.assertIn((2, 65535), sizes["LAT=1,LGE=2,LGR=1"])     # the largest batch
        self.assertIn((2, 3), sizes["LAT=3,LGE=2,LGR=0"])         # the corner jobs (q 1 at LGE 2 is lgn 3: below)
        self.assertIn((3, 3), sizes["LAT=3,LGE=2,LGR=0"])

    def test_a_layout_that_is_not_a_bijection_is_refused_naming_the_index(self):
        d, _ = self.decl({"data": "i*batch + b - b%2"})
        why = explore.check_layouts(self.task, O, d, 1652)
        self.assertRegex(why, r"^at LAT=3,LGE=2,LGR=0: at N = 4, batch 2, .*\(i, b\) = \(0, 1\)")
        for name in ("D1", "D3", "D4", "D5", "D6"):
            with self.subTest(layout=name):
                self.assertIsNone(explore.check_layouts(self.task, O, self.decl({"data": D[name]})[0], 1652))
        d, _ = self.decl({"weights": {"where": "i*n + j - j%2"}})
        self.assertIn("not a bijection", explore.check_layouts(self.task, O, d, 1652))

    def test_the_stimulus_hook_refuses_a_layout_a_run_needs(self):
        d, _ = self.decl({"data": "b*n + i if b < 1000 else 0"})
        job = O.jobs({"LGE": 2, "LGR": 0, "LAT": 3}, 0, [(0, 1001)], random.Random(1), random.Random(2))
        with self.assertRaises(explore.Reject) as cm:
            explore.write_stimulus(os.path.join(self.tmp, "s"), {"LGE": 2, "LGR": 0, "LAT": 3}, job, d, [0] * 16, O,
                                   (1 << 16, 1 << 16, 1 << 16), random.Random(3))
        self.assertIn("not a bijection", cm.exception.msg)

    def test_cycles_from_one_job_done_to_the_next(self):
        ev = [("J", 5, 0), ("K", 30, 0), ("J", 32, 1), ("K", 60, 1), ("J", 62, 2), ("K", 90, 2)]
        self.assertEqual(O.job_period(ev, None, 2), [30, 30])
        self.assertEqual(explore.held_of([("H", 9, 0, 1, 2), ("H", 99, -1, 3, 1)], O), 3)


# ------------------------------------------------------------------------------------------- the reference designs
REF_DIR = os.path.join(sim.TASK_DIR, "reference")


def load_gen2():
    """tasks/gemm2/reference/gen.py, imported under a name of its own (gemm's generator is `gen`)."""
    import importlib.util
    spec = importlib.util.spec_from_file_location("svgolf_gemm2_gen", os.path.join(REF_DIR, "gen.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


class References(unittest.TestCase):
    """par and fip for gemm2: the generator's files, their declarations, their formulas at the scored job."""

    @classmethod
    def setUpClass(cls):
        with open(os.path.join(sim.TASK_DIR, "task.json")) as fh:
            cls.task = json.load(fh)

    def test_the_files_are_the_generators(self):
        r = subprocess.run([sys.executable, os.path.join(REF_DIR, "gen.py"), "--check"], capture_output=True,
                           text=True, timeout=120)
        self.assertEqual(r.returncode, 0, r.stderr)

    def test_the_task_lists_them_with_their_declarations(self):
        listed = [e["sv"] for e in self.task["entries"] if "player" not in e]
        self.assertEqual(listed, ["reference/par.sv", "reference/fip.sv", "reference/mirror.sv"])
        for e in self.task["entries"]:
            d, why = explore.load_declare(os.path.join(sim.TASK_DIR, e["declare"]), O)
            self.assertIsNone(why, e)
            self.assertLessEqual(len(d["cycles"]), 2000)
            self.assertIsNone(explore.check_layouts(self.task, O, d, 1652), e)      # bijections at every checked size

    def test_the_formulas_at_the_scored_job(self):
        """The scored job's cycles at two clock periods: a few per cent above the array's compute bound (the passes),
        the memory's share small (the fetches, the writes, the transitions)."""
        for name in ("par", "fip", "mirror"):
            d, _ = explore.load_declare(os.path.join(REF_DIR, f"{name}.json"), O)
            for period in (1052, 1862):
                mem = {"period": period, "tlat": 40000, "tbeat": 1875}
                point = {"LGE": 7, "LGR": 5, "LAT": explore.memory_lat(mem)}
                c = explore.cycles_at(d, point, 12, 4096, mem)
                compute = 16 * 32 * 32 * 257                     # 16 chunks x 32 x 32 tiles x (256 vectors + 1)
                with self.subTest(name=name, period=period):
                    self.assertGreater(c, compute)
                    self.assertLess(c, compute * 1.6)


class ExplorePlanRegression(unittest.TestCase):
    def test_scored_plan_keeps_worker_weight_label_for_its_judge(self):
        class Oracle:
            def scored_job(self, point, lgn, batch, ctl_rng, data_rng):
                return {"tag": "salted-random", "_weights_label": "salted-random", "lgn": lgn, "batch": batch}

            def stalls(self, seed, count, rng=None, nominal=False):
                return []

            def traffic_per_job(self, events, point):
                return [10, 11]

            def job_period(self, events, jobs, lge):
                return [42]

        runs = explore.Runs(1)
        judge = explore.identity_plan(
            runs, {"name": "gemm2"}, {"LGE": 2, "LAT": 3}, "unused", Oracle(),
            {"cycles": None, "layout": None}, {}, tempfile.mkdtemp(), "regression",
            {"lgn": 4, "batch": 3}, what="the scored job")
        with mock.patch.object(explore, "write_stimulus", return_value={"plusargs": []}), \
             mock.patch.object(explore, "run_model", return_value=([], [])), \
             mock.patch.object(explore, "judge_run", return_value=[]):
            row = explore._judged(runs, judge)
        self.assertEqual(row["weights"], "salted-random")
        self.assertEqual(row["measured"], [42])


def run_point(work, tag, text, decl_obj, point, seeds=2, shapes=None, cycle_shapes=None, timings=None):
    """`text` built and run at `point` through check/explore.py's own runs (results with independence, then the cycle
    shapes): None, or the Reject's message. `decl_obj`: the declaration as a dict."""
    with open(os.path.join(sim.TASK_DIR, "task.json")) as fh:
        task = json.load(fh)
    cfg = explore.config(task)
    sv = os.path.join(work, f"{tag}.sv")
    with open(sv, "w") as fh:
        fh.write(text)
    dp = os.path.join(work, f"{tag}.json")
    with open(dp, "w") as fh:
        json.dump(decl_obj, fh)
    declare, why = explore.load_declare(dp, O)
    if why:
        return f"declare: {why}"
    why = explore.check_layouts(task, O, declare, 1652)
    if why:
        return f"declare: {why}"
    sram = os.path.join(work, "sram_models.sv")
    with open(sram, "w") as fh:
        fh.write(explore.sram_models("sim"))
    dep = tuple(O.depth({}, cfg))
    c2 = dict(cfg, _depth=dep[:-1])
    timings = timings or [{"period": per, "tlat": per * point["LAT"] - short, "tbeat": tb}
                          for per, short, tb in cfg["timings"]]
    exe, why = explore.build(work, tag, point, [sv, sram], os.path.join(sim.TASK_DIR, "env", "tb.sv"), dep,
                             hold=explore.hold_bound(task), package=explore.package_path(sim.TASK_DIR, task),
                             task_cfg=cfg, oracle=O, includes=[os.path.join(sim.TASK_DIR, i) for i in cfg["include"]])
    if exe is None:
        return f"build: {why}"
    try:
        explore.results_runs(task, point, exe, O, declare, c2, work, tag, list(range(seeds)),
                             shapes=shapes or cfg["shapes"], timings=timings)
        explore.cycles_runs(task, point, exe, O, declare, c2, work, tag + "c", cycle_shapes or cfg["cycle_shapes"],
                            timings)
    except explore.Reject as r:
        return r.msg
    return None


# par with one edit each (old text, new text, the declaration's change, the words of its refusal); the attacks of the
# rules: a design must be refused for what it does wrong, by the stage that sees it
ATTACKS = {
    "job_done_early": ("          if (sleft == 32'd0 || (sleft == 32'd1 && pop)) begin", "          if (1'b1) begin",
                       None, "job_done while a write burst is under way"),
    "write_to_weights": ("              rq.region <= 2'd2;\n              rq.row    <= wrow;",
                         "              rq.region <= 2'd0;\n              rq.row    <= wrow;", None,
                         "a write to the weights region"),
    "fetch_past_region": ("            rq.count  <= ((32'(cnt) << lgq) + 32'(R - 1)) >> LGR;",
                          "            rq.count  <= (((32'(cnt) << lgq) + 32'(R - 1)) >> LGR) + 32'd1;", None,
                          "leaves it"),
    "reads_unwritten_results": ("            rq.region <= 2'd1;\n            rq.row    <= arow;",
                                "            rq.region <= 2'd2;\n            rq.row    <= arow;", None,
                                "before its first write, when it held arbitrary values"),
    "data_dependent_ready": ("          rd_ready <= (wave <= 16'd1) & ~(rd_take & (li == (LGE+1)'(E - 1)));",
                             "          rd_ready <= (wave <= 16'd1) & ~(rd_take & (li == (LGE+1)'(E - 1))) & ~(rd_take & (rd_data[15:0] == 16'd0));",
                             None, "the schedule depends on the data"),
    "ignores_its_beats": ("            rq_valid  <= 1'b0;\n            rd_ready  <= 1'b1;\n            arow      <= arow + rq.count;",
                          "            rq_valid  <= 1'b0;\n            rd_ready  <= 1'b0;\n            arow      <= arow + rq.count;",
                          None, "the run did not finish"),
    "stalls_to_buffer_off_chip": ("          if (rd_take) begin\n            ab_wr   <= aidx < aend;",
                                  "          rd_ready <= ~rd_ready;\n          if (rd_take) begin\n            ab_wr   <= aidx < aend;",
                                  None, "read beats due and not taken (the memory holds 2: it buffers nothing)"),
    "write_before_its_burst": ("      if ((ms == M_WREQ) & rq_valid & rq_ready)\n", "      if ((ms == M_WREQ) & rq_valid)\n", None,
                               "while no write burst is under way"),
    "rows_for_one_row_size": ("            rq.row    <= 32'((((32'(lr) << lgq) + 32'(lc)) << LGE) >> LGR);\n            rq.count  <= 32'(E >> LGR);",
                              "            rq.row    <= 32'((((32'(lr) << lgq) + 32'(lc)) << LGE) >> 2);\n            rq.count  <= 32'(E >> 2);",
                              None, "the run did not finish"),
    "unsigned_weights": ("  assign p = $signed(w_act) * $signed({1'b0, x_in});", "  assign p = $signed({1'b0, w_act}) * $signed({1'b0, x_in});",
                         None, "result (i, b)"),
    "another_data_layout": (None, None, {"data": "(b//e)*e*n + i*min(e, batch - (b//e)*e) + b%e"}, "result (i, b)"),
    "no_time_terms": (None, None, "tbeat->period", "the declared cycle formula gives"),
}


@needs_sim
class Attacks(unittest.TestCase):
    """par for gemm2 with one edit each, at (LGE, LGR, LAT) = (2, 1, 3): each refused for its reason, by the runs that
    see it; par itself passes the same runs."""

    @classmethod
    def setUpClass(cls):
        cls.work = tempfile.mkdtemp(prefix="svgolf-gemm2-attacks-")
        with open(os.path.join(REF_DIR, "par.sv")) as fh:
            cls.par = fh.read()
        with open(os.path.join(REF_DIR, "par.json")) as fh:
            cls.decl = json.load(fh)
        cls.point = {"LGE": 2, "LGR": 1, "LAT": 3}

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.work, ignore_errors=True)

    def test_par_passes(self):
        self.assertIsNone(run_point(self.work, "par", self.par, self.decl, self.point))

    def test_each_edit_is_refused_for_its_reason(self):
        point = self.point
        for name, (old, new, dchange, words) in ATTACKS.items():
            with self.subTest(attack=name):
                text, decl = self.par, dict(self.decl)
                if old is not None:
                    self.assertEqual(text.count(old), 1, name)
                    text = text.replace(old, new)
                if isinstance(dchange, dict):
                    decl.update(dchange)
                elif dchange == "tbeat->period":
                    decl["cycles"] = decl["cycles"].replace("tbeat", "period")
                pt = dict(point, LGR=0) if name == "rows_for_one_row_size" else point
                why = run_point(self.work, name, text, decl, pt)
                self.assertIsNotNone(why, name)
                self.assertIn(words, why, name)

    def test_identity_weight_specialization_is_refused_by_salted_scored_job(self):
        """A design that returns activations for the known identity must not match the scored challenge."""
        point = {"LGE": 2, "LGR": 1, "LAT": 3}
        old = os.environ.get(explore.SALT_ENV)
        try:
            os.environ[explore.SALT_ENV] = "identity-attack-test"
            ctl = explore.seed_rng("gemm2", point, 0, "scored-ctl")
            data = explore.seed_rng("gemm2", point, 0, "scored-data")
            job = O.scored_job(point, 4, 3, ctl, data)
        finally:
            if old is None:
                os.environ.pop(explore.SALT_ENV, None)
            else:
                os.environ[explore.SALT_ENV] = old
        self.assertEqual(job["_weights_label"], "salted-random")
        self.assertTrue(any(job["W"][i][j] != (1 if i == j else 0) for i in range(16) for j in range(16)))
        want = O.reference(job)
        identity_bypass = [list(vec) for vec in job["X"]]
        self.assertNotEqual(identity_bypass, want)

if __name__ == "__main__":
    unittest.main(verbosity=2)

"""Oracle of task `gemm` (README.md; task.json `oracle`): the software model of the task.

The task's OWN evaluator, Python integers only. It states, and the exploration check (check/explore.py) uses:

- the arithmetic: `reference(job, W, X)`, the exact sums and the output stage `scale` (`oracle(params, inputs)`
  is the same in the shape every task's oracle has);
- the memory: `image(W, lgn, lge, layout)`, the beats the external memory holds for a job under the
  canonical layout or an entry's declared one (`check_layout` refuses a malformed declaration);
- the two stores (decided 2026-12-02): `x_image(job, lge)`, the activation store's segments of a job, and
  `y_segments(job, lge)`, the result store a job must leave; `STORE_SEGS`, a store's size in segments;
- the stimulus: `jobs(point, seed, shape, rng, data_rng, data_shift)`, a deterministic job list with corner cases
  (and the `sweep` list: one job per shift 0..63, each with data and a multiplier under which that shift's results
  are inside the clamp), and `stalls(seed, n, rng, nominal)`, the environment's pauses on the job channel and the
  weights' memory (the two stores are never paused);
- the memory's timing (decided 2026-11-30: in picoseconds): `memory_times(point, memory)`, `beat_edge(memory, k)`,
  the first clock edge after a request at which beat k of its burst may be valid;
- the protocol's legal timings and the results: `check_trace(point, jobs, images, events, memory)`, which reads the
  events the environment (env/tb.sv) records and returns what is wrong in words, or nothing: the result store
  replayed from the design's writes and judged at each job_done;
- the steady-state cycle count: `job_period(events)`, from one job_done to the next; `beats_per_job(events)`, the
  weights' beats each job read; and `control_trace(events)`, what two runs on different data must agree on
  (data-independence: the requests, the reads, the writes' places, every valid, ready and done).

A point is {"LGE": log2 of the entries per beat, "LAT": the first beat's latency in whole cycles}. E = 2^LGE; a beat
of the memory and a segment of a store are 16*E bits, entry k in bits [16k+15:16k]. A memory timing is {"period", "tlat", "tbeat"} in ps: the clock's period,
a request's latency to its first beat, the least spacing of a burst's beats; LAT = ceil(tlat / period).

A job is a dict: "lgn" (N = 2^lgn, LGE <= lgn <= LGE+5), "batch" (>= 1), "mul" (M, 0..65535), "shift"
(s, 0..63), "zp", "lo", "hi" (0..65535, lo <= hi), and for the stimulus "W" (N rows of N signed 16-bit ints),
"X" (batch vectors of N unsigned 16-bit ints) and "tag". A job fits the stores: batch x N/E <= STORE_SEGS.

    sum[i][b] = sum_j W[i][j] * X[b][j]                         (exact)
    r         = floor((sum*M + 2^(s-1)) / 2^s) if s >= 1 else sum*M
    Y[b][i]   = min(max(r + zp, lo), hi)

`python3 oracle.py` runs the self-test.
"""
import ast
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SVGOLF = os.path.dirname(os.path.dirname(HERE))
_CHECK = os.path.join(SVGOLF, "check")
if _CHECK not in sys.path:
    sys.path.insert(0, _CHECK)
import formula  # noqa: E402

MAX_SCALE = 5            # N <= 32 E
STORE_SEGS = 1 << 17     # a store's size in segments (decided 2026-12-02): the scored job's, 4096 vectors of 32
JOB_FIELDS = ("lgn", "batch", "mul", "shift", "zp", "lo", "hi")
CHANNELS = ("job", "rq", "rd")      # the stall word's bits, in order: the job channel and the weights' memory


class ImageFormula:
    """A bounded `image` expression: integer +/- constants and signed 16-bit W[A][B] references."""

    def __init__(self, text):
        if not isinstance(text, str) or not text.strip():
            raise ValueError("an image formula is a non-empty string")
        if len(text) > 2000:
            raise ValueError("an image formula is at most 2,000 characters")
        try:
            tree = ast.parse(text, mode="eval")
        except (SyntaxError, ValueError) as e:
            raise ValueError(f"an image formula is not valid: {e.msg if hasattr(e, 'msg') else e}") from None
        self.text = text
        self.tree = tree.body
        if self._depth(self.tree) > 256:
            raise ValueError("an image formula nests more than 256 levels")
        self._validate(self.tree)
        self.refs = [node for node in ast.walk(self.tree)
                     if isinstance(node, ast.Subscript) and isinstance(node.value, ast.Subscript)
                     and isinstance(node.value.value, ast.Name) and node.value.value.id == "W"]

    @staticmethod
    def _depth(node):
        if isinstance(node, (ast.Constant, ast.Name)):
            return 1
        if isinstance(node, ast.UnaryOp):
            return 1 + ImageFormula._depth(node.operand)
        if isinstance(node, ast.BinOp):
            return 1 + max(ImageFormula._depth(node.left), ImageFormula._depth(node.right))
        if isinstance(node, ast.Subscript):
            return 1 + ImageFormula._depth(node.value) + ImageFormula._depth(node.slice)
        raise ValueError("an image formula contains an unsupported expression")

    @staticmethod
    def _index(node):
        try:
            return formula.compile_formula(ast.unparse(node), "image-index")
        except formula.FormulaError as e:
            raise ValueError(f"a weight index is invalid: {e}") from None

    @classmethod
    def _validate(cls, node):
        if isinstance(node, ast.Constant):
            if not isinstance(node.value, int) or isinstance(node.value, bool):
                raise ValueError("an image formula uses only integer constants")
            return
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            cls._validate(node.operand)
            return
        if isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Add, ast.Sub, ast.Mult)):
            cls._validate(node.left)
            cls._validate(node.right)
            return
        if isinstance(node, ast.Subscript):
            if not (isinstance(node.value, ast.Subscript) and isinstance(node.value.value, ast.Name)
                    and node.value.value.id == "W"):
                raise ValueError("a weight reference must be W[A][B]")
            node._a_formula = cls._index(node.value.slice)
            node._b_formula = cls._index(node.slice)
            return
        raise ValueError("an image formula uses only W[A][B], integer constants, +, -, *, and parentheses")

    def _eval(self, node, env, W):
        if isinstance(node, ast.Constant):
            return node.value
        if isinstance(node, ast.UnaryOp):
            return -self._eval(node.operand, env, W)
        if isinstance(node, ast.BinOp):
            a, b = self._eval(node.left, env, W), self._eval(node.right, env, W)
            if isinstance(node.op, ast.Add):
                return a + b
            if isinstance(node.op, ast.Sub):
                return a - b
            return a * b
        if isinstance(node, ast.Subscript):
            a = node._a_formula.eval(**env)
            b = node._b_formula.eval(**env)
            n = len(W)
            if not (0 <= a < n and 0 <= b < n):
                raise ValueError(f"a weight index is outside 0..{n - 1}: W[{a}][{b}]")
            return W[a][b]
        raise ValueError("an image formula uses an unsupported expression")

    def eval(self, p, n, e, r, W):
        return self._eval(self.tree, {"p": p, "n": n, "e": e, "r": r}, W) & 0xFFFF

    def check(self, n, e, r):
        """Return a refusal if any referenced weight index is outside the matrix at this size."""
        env = {"p": 0, "n": n, "e": e, "r": r}
        for p in range(n * n):
            env["p"] = p
            for ref in self.refs:
                a = ref._a_formula.eval(**env)
                b = ref._b_formula.eval(**env)
                if not (0 <= a < n and 0 <= b < n):
                    return f"at p = {p}: W[{a}][{b}] is outside 0..{n - 1}"
        return None


def entries(point):
    return 1 << point["LGE"]


def legal_job(point, job):
    """None, or why `job` is not a job the environment may offer at `point`."""
    lge = point["LGE"]
    if not lge <= job["lgn"] <= lge + MAX_SCALE:
        return f"lgn {job['lgn']} outside {lge}..{lge + MAX_SCALE}"
    if not 1 <= job["batch"] <= 65535:
        return f"batch {job['batch']} outside 1..65535"
    if job["batch"] << (job["lgn"] - lge) > STORE_SEGS:
        return (f"batch {job['batch']} x {1 << (job['lgn'] - lge)} segments a vector exceeds a store's "
                f"{STORE_SEGS} segments")
    if not (0 <= job["mul"] < 1 << 16 and 0 <= job["shift"] < 64):
        return "mul or shift out of range"
    if not 0 <= job["lo"] <= job["hi"] < 1 << 16 or not 0 <= job["zp"] < 1 << 16:
        return "zp, lo, hi must be 16-bit with lo <= hi"
    return None


def scale(acc, job):
    """The output stage on one exact sum."""
    p = acc * job["mul"]
    s = job["shift"]
    r = (p + (1 << (s - 1))) >> s if s else p          # Python's >> is the floor
    return min(max(r + job["zp"], job["lo"]), job["hi"])


def sums(W, X):
    """The exact sums: sums(W, X)[b][i] = sum_j W[i][j] * X[b][j]. (A zero weight adds nothing and is skipped: the
    scored job with identity weights, 4096 x 4096 x 4096, is then 2^24 products.)"""
    rows = [[(j, w) for j, w in enumerate(row) if w] for row in W]
    return [[sum(w * vec[j] for j, w in row) for row in rows] for vec in X]


def reference(job, W=None, X=None):
    """Y[b][i] for the job (its own W and X when none are given)."""
    W, X = job["W"] if W is None else W, job["X"] if X is None else X
    return [[scale(a, job) for a in vec] for vec in sums(W, X)]


def oracle(params, inputs):
    """The loader shape every task's oracle has: {"Y": the results} of one job, `inputs` the job's fields with its
    "W" and "X" (`params` is the point; the arithmetic does not depend on it)."""
    return {"Y": reference(inputs)}


# ----------------------------------------------------------------------------------------------- the memory image

def check_layout(layout, lgn=None, lge=None):
    """None, or why a weight declaration is malformed at the optional matrix size."""
    if layout is None:
        return None
    if not isinstance(layout, dict) or len(layout) != 1:
        return 'a layout is null, {"where": "<formula>"} or {"image": "<formula>"}'
    key, text = next(iter(layout.items()))
    if key == "where":
        try:
            formula.compile_formula(text, "weights")
        except formula.FormulaError as e:
            return f"the weight-position formula: {e}"
        return None
    if key == "image":
        try:
            image_formula = ImageFormula(text)
        except ValueError as e:
            return f"the image formula: {e}"
        if lgn is not None:
            n, e = 1 << lgn, 1 << lge
            try:
                why = image_formula.check(n, e, 1)
            except formula.FormulaError as e:
                return f"the image formula: {e}"
            if why:
                return f"the image formula: {why}"
        return None
    return "the old segment layout is removed; use {\"where\": F} or {\"image\": G}"


def canonical_layout():
    """The canonical `where` declaration, retained for generators and compatibility helpers."""
    return {"where": "((i//e)*(n//e) + j//e)*e*e + (i%e)*e + j%e"}

def image(W, lgn, lge, layout=None):
    """The exact `n*n`-word image packed into `e` words per beat."""
    n, e = 1 << lgn, 1 << lge
    if layout is None:
        layout = {"where": "((i//e)*(n//e) + j//e)*e*e + (i%e)*e + j%e"}
    if not isinstance(layout, dict) or len(layout) != 1:
        raise ValueError('a layout is null, {"where": "<formula>"} or {"image": "<formula>"}')
    why = check_layout(layout, lgn, lge)
    if why:
        raise ValueError(why)
    key, text = next(iter(layout.items()))
    if key == "where":
        try:
            f = formula.compile_formula(text, "weights")
            why = formula.bijection(f, ("i", n), ("j", n), {"n": n, "e": e, "r": 1})
        except formula.FormulaError as x:
            raise ValueError(f"the weight-position formula: {x}") from None
        if why:
            raise ValueError(f"the weight-position formula at N = {n}: {why}")
        words = [0] * (n * n)
        for i in range(n):
            for j in range(n):
                words[f.eval(i=i, j=j, n=n, e=e, r=1)] = W[i][j] & 0xFFFF
    elif key == "image":
        g = ImageFormula(text)
        words = [g.eval(p, n, e, 1, W) for p in range(n * n)]
    else:
        raise ValueError("the old segment layout is removed; use {\"where\": F} or {\"image\": G}")
    return [sum(words[p + k] << (16 * k) for k in range(e)) for p in range(0, n * n, e)]


def x_image(job, lge):
    """The activation store's image of a job: vector by vector, N/E segments each (segment k of vector b at
    b * N/E + k)."""
    e, out = 1 << lge, []
    for vec in job["X"]:
        for k in range(0, len(vec), e):
            beat = 0
            for m, v in enumerate(vec[k:k + e]):
                beat |= v << (16 * m)
            out.append(beat)
    return out


def y_segments(job, lge):
    """{(vector, segment): the result segment} of a job: what the result store must hold at its job_done."""
    e, out = 1 << lge, {}
    for b, vec in enumerate(reference(job)):
        for r in range(len(vec) // e):
            beat = 0
            for m, v in enumerate(vec[r * e:(r + 1) * e]):
                beat |= v << (16 * m)
            out[(b, r)] = beat
    return out


# ------------------------------------------------------------------------------------------------- the stimulus
W_CORNERS = (-32768, 32767, -1, 0, 1)
X_CORNERS = (0, 1, 65535, 32768, 32767)


def data_small(rng, m):
    """A value in 0 .. m-1 (m <= 8)."""
    return rng.getrandbits(8) % m


def _matrix(rng, n, kind):
    if kind == "max":                     # the largest sums: every product at its extreme
        return [[-32768] * n for _ in range(n)]
    if kind == "identity":
        return [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    if kind == "small":                   # sums near zero, of both signs: the rounding shows
        return [[data_small(rng, 5) - 2 for _ in range(n)] for _ in range(n)]
    out = []
    for _ in range(n):
        row = []
        for _ in range(n):
            r = rng.getrandbits(4)
            row.append(W_CORNERS[rng.getrandbits(8) % 5] if r < 3 else rng.getrandbits(16) - 32768)
        out.append(row)
    return out


def _vectors(rng, n, batch, kind):
    if kind == "max":
        return [[65535] * n for _ in range(batch)]
    if kind == "small":
        return [[data_small(rng, 4) for _ in range(n)] for _ in range(batch)]
    out = []
    for _ in range(batch):
        vec = []
        for _ in range(n):
            r = rng.getrandbits(4)
            vec.append(X_CORNERS[rng.getrandbits(8) % 5] if r < 3 else rng.getrandbits(16))
        out.append(vec)
    return out


KINDS = ("max", "identity", "small", "random")
SWEEP = "sweep"
SWEEP_BIG = range(45, 55)            # the shifts whose results need the largest sums: the sweep's jobs of N = 32 E


def sweep_shape():
    """The shape `sweep`: 64 jobs of one vector, job s at shift s (a triple (q, batch, s))."""
    return [(MAX_SCALE if s in SWEEP_BIG else 0, 1, s) for s in range(64)]


def sum_bits(kind, lgn):
    """About how many bits the sums of a job of `kind` data have (max: exactly 2^(31 + lgn), less 2^(15 + lgn))."""
    return {"max": 31 + lgn, "identity": 16, "small": 2 + lgn // 2, "random": 30 + lgn // 2}[kind]


def shift_job(rng, s, lgn, seed):
    """The data kind and the layer parameters of a sweep job at shift `s`: data whose sums, times a multiplier of
    1 to 16 bits, shifted right by s, land inside 16 bits wherever legal data can (small or identity data for the
    short shifts, random for the middle ones, the extreme sums for the long ones; above about 2^(47 + lgn) every
    legal sum rounds to 0 and the result is the clamped zero point, which is what the job then checks)."""
    kind = ("identity" if seed % 2 == 0 else "small") if s < 17 else "random" if s < 45 else "max"
    want = 6 + rng.getrandbits(3)                                   # result bits aimed at: 6..13
    mb = min(16, max(1, s + want - sum_bits(kind, lgn)))
    mul = (1 << (mb - 1)) | rng.getrandbits(mb - 1)
    zp = rng.getrandbits(8) if kind == "identity" else 32768 - rng.getrandbits(8)
    return kind, {"mul": mul, "shift": s, "zp": zp, "lo": 0, "hi": 65535}


# THE BOUNDARY ROWS (decided 2026-12-01): an output stage decides on the high bits of sum*M (does r fit, which way
# does it clamp, does it round up), and a stage that drops a group of those bits fails only where every lower
# decision bit is quiet, a set that data of natural shape never reaches (an independent attack found such a design
# that passed every extreme and the sweep). A boundary job sets every row's exact sum: one vector X = [1, 32768,
# 65535, ...], and row i's weights chosen so that its sum is the target t_i, as far as N columns reach; the targets
# put r on and around every power of two (all lower bits zero, and all lower bits one), on the half-way points of
# the rounding, and on the clamp's edges, under the settings below, which carry those bits through every part of
# sum*M: M = 1 and M = 2^15 at shift 0, the rounding through a short and a long shift, M = 65535, a tight clamp.
BOUNDARY = "boundary"
BOUNDARY_SETTINGS = (                 # (M, s, zp, lo, hi, the kind of target)
    (1, 0, 0, 0, 65535, "pow"), (32768, 0, 32768, 0, 65535, "pow"), (65535, 0, 0, 0, 65535, "pow"),
    (1, 1, 1, 0, 65535, "half"), (32768, 16, 100, 0, 65535, "half"), (32768, 40, 32768, 0, 65535, "half40"),
    (1, 0, 1000, 500, 60000, "clamp"))
BOUNDARY_X = (1, 32768)               # the vector's first entries; every other entry is 65535


def boundary_reach(n):
    """The largest |sum| a boundary row of n >= 3 columns reaches: 32767 x 65535 per column after the first two, and
    the remainder in the first."""
    return 32767 * 65535 * (n - 2) + 32767


def boundary_row(t, n):
    """Weights of one row whose sum against the boundary vector is exactly t (|t| <= boundary_reach(n))."""
    q = (t + 32767) // 65535 if t >= 0 else -((-t + 32767) // 65535)
    r = t - 65535 * q                                    # |r| <= 32767: the first column's weight
    row = [r, 0] + [0] * (n - 2)
    k = 2
    while q:
        w = max(-32768, min(32767, q))
        row[k], q, k = w, q - w, k + 1
    assert sum(w * x for w, x in zip(row, BOUNDARY_X + (65535,) * (n - 2))) == t
    return row


def boundary_targets(setting, reach):
    """The sums a setting's rows are set to: r on and around every power of two its sums reach."""
    mul, shift, zp, lo, hi, kind = setting
    out = []
    for g in range(64):
        if kind == "pow":                                 # r = sum*M = +-2^g*M, +-(2^g - 1)*M
            ts = (1 << g, -(1 << g), (1 << g) - 1, 1 - (1 << g))
        elif kind == "half":                              # sum*M/2^s exactly halfway, and one either side
            unit = (1 << shift) // mul                    # the sum of one step of r (2^s / M, a power of two)
            half = unit // 2
            ts = tuple(sg * ((1 << g) * unit + d) for sg in (1, -1) for d in (half - 1, half, half + 1))
        elif kind == "half40":                            # the same at a long shift: r's halves at sums of 2^24 x odd
            ts = tuple(sg * ((1 << (g + 25)) + d) for sg in (1, -1) for d in ((1 << 24) - 1, 1 << 24, (1 << 24) + 1))
        else:                                             # r + zp on and around lo and hi, and r around 0 and 65535
            ts = tuple(v - zp + d for v in (lo, hi, 0, 65535) for d in (-1, 0, 1)) if g == 0 else ()
        out += [t for t in ts if abs(t) <= reach and t not in out]
    return out


def boundary_jobs(point, q):
    """The shape `boundary` at scale q: the boundary settings' jobs of one vector, N = 2^(LGE+q) rows each, every row
    set to a target (a setting with more targets than rows takes several jobs; spare rows repeat its targets)."""
    lge = point["LGE"]
    n = 1 << (lge + q)
    x = list(BOUNDARY_X) + [65535] * (n - 2)
    out = []
    for k, setting in enumerate(BOUNDARY_SETTINGS):
        ts = boundary_targets(setting, boundary_reach(n))
        for c in range(0, len(ts), n):
            part = ts[c:c + n]
            part += [part[i % len(part)] for i in range(n - len(part))]
            mul, shift, zp, lo, hi, kind = setting
            out.append({"lgn": lge + q, "batch": 1, "mul": mul, "shift": shift, "zp": zp, "lo": lo, "hi": hi,
                        "tag": f"boundary-{kind}-m{mul}-s{shift}-q{q}-{c // n}",
                        "W": [boundary_row(t, n) for t in part], "X": [list(x)]})
    return out


def jobs(point, seed, shape=None, rng=None, data_rng=None, data_shift=0):
    """A deterministic list of jobs at `point`.

    `shape`: a list of (scale q, batch) pairs, one per job (None: a default list that grows with the seed), or
    of triples (q, batch, s) that fix the job's shift (`shift_job`), or the word `sweep` (`sweep_shape`).
    `rng` draws the layer parameters (M, s, zp, lo, hi) and `data_rng` the weights and activations: two runs
    with the same `rng` and different `data_rng` are the two runs of the data-independence check, and
    `data_shift` = 1 gives every job data of ANOTHER kind under the same parameters (identity weights against
    small ones, the extreme sums against identity, ...), so that a schedule keyed on a pattern both data sets
    would share is seen. Both sources default to deterministic ones of (seed, point). Only `getrandbits` is
    used (stable across CPython versions)."""
    lge = point["LGE"]
    rng = rng or random.Random(f"gemm-ctl-{seed}-{lge}-{point['LAT']}")
    data_rng = data_rng or random.Random(f"gemm-data-{seed}-{lge}-{point['LAT']}")
    if shape is None:
        shape = [(0, 1), (1, 3), (0, 2), (2, 5)] if seed % 2 == 0 else [(1, 1), (0, 4), (2, 2), (1, 7)]
    if shape == SWEEP:
        shape = sweep_shape()
    out = []
    for k, (q, batch, *fixed) in enumerate(shape):
        n = 1 << (lge + q)
        kind = KINDS[(k + seed) % 4]
        if fixed:                         # a job at a given shift
            kind, par = shift_job(rng, fixed[0], lge + q, seed)
        elif kind == "max":               # the sums as they are, clamped to the full range
            par = {"mul": 1, "shift": 0, "zp": 0, "lo": 0, "hi": 65535}
        elif kind == "identity":          # the activations pass through unchanged
            par = {"mul": 1, "shift": 0, "zp": 0, "lo": 0, "hi": 65535}
        elif kind == "small":             # small sums, a small odd multiplier and a short shift: halves, both signs
            par = {"mul": 1 + 2 * (rng.getrandbits(8) % 4), "shift": 1 + rng.getrandbits(8) % 3,
                   "zp": 1000 + rng.getrandbits(8), "lo": 0, "hi": 65535}
        else:
            # typical results inside the 16-bit range (a sum is around 2^(29.5 + lgn/2), M around 2^15), a wide
            # clamp; now and then a tight clamp, an extreme multiplier or an extreme shift
            odd = rng.getrandbits(3)
            lo, hi = rng.getrandbits(13), 65535 - rng.getrandbits(13)
            if odd == 0:
                lo = rng.getrandbits(16)
                hi = min(65535, lo + rng.getrandbits(8))
            shift = 32 + (lge + q) // 2 + rng.getrandbits(1)
            if odd == 1:
                shift = (0, 63, 1)[rng.getrandbits(8) % 3]
            mul = 16384 + rng.getrandbits(15)
            if odd == 2:
                mul = (1, 65535, 0)[rng.getrandbits(8) % 3]
            par = {"mul": mul, "shift": shift, "zp": 16384 + rng.getrandbits(15), "lo": lo, "hi": hi}
        job = {"lgn": lge + q, "batch": batch, **par,
               "tag": f"{kind}-q{q}-b{batch}" + (f"-s{fixed[0]}" if fixed else "")}
        kind = KINDS[(KINDS.index(kind) + data_shift) % 4]         # the data's kind (the parameters stay)
        job["W"] = _matrix(data_rng, n, kind)
        job["X"] = _vectors(data_rng, n, batch, kind)
        if kind == "max" and data_rng.getrandbits(1):      # the other extreme sign
            job["W"] = [[32767] * n for _ in range(n)]
        out.append(job)
    return out


def stalls(seed, n=4096, rng=None, nominal=False):
    """The environment's pauses: n words, bit k = 1 pauses channel CHANNELS[k] in a cycle (job_valid, rq_ready,
    rd_valid), read cyclically. The two stores are never paused. `nominal`: no pause anywhere (the scored timing)."""
    if nominal:
        return [0] * n
    rng = rng or random.Random(f"gemm-stall-{seed}")
    dens = [(0, 1, 2, 3, 6)[rng.getrandbits(8) % 5] for _ in CHANNELS]    # per channel: pause 0/8 .. 6/8 of the time
    out = []
    for _ in range(n):
        w = 0
        for k, d in enumerate(dens):
            if rng.getrandbits(3) < d:
                w |= 1 << k
        out.append(w)
    return out


# --------------------------------------------------------------------------------------------------- the trace
def parse_trace(text):
    """The events env/tb.sv writes, one per line:
       J cyc k                          job k accepted (in progress from the next cycle)
       Q cyc addr len                   a request to the weights' memory accepted
       D cyc                            a beat of the weights' memory transferred
       R cyc vec seg                    a read of the activation store (its data in the next cycle)
       W cyc vec seg data               a write of the result store (data in hex), taken at this edge
       C cyc k                          job k's job_done (its results are judged at this edge)
       S cyc bits addr len              the design's other control outputs changed (bits: job_ready rq_valid
                                        rd_ready, then the request)
       E cyc words...                   a protocol violation the environment saw
       H cyc n                          the most memory beats due and not taken at once, and when
       F cyc                            every job is done (the run's last line)
       T cyc                            the run timed out
    """
    out = []
    for line in text.splitlines():
        p = line.split()
        if not p:
            continue
        if p[0] in "JQDRCFTH":
            out.append((p[0], int(p[1]), *map(int, p[2:])))
        elif p[0] == "W":
            out.append(("W", int(p[1]), int(p[2]), int(p[3]), int(p[4], 16)))
        elif p[0] == "S":
            out.append(("S", int(p[1]), p[2], *map(int, p[3:])))
        else:
            out.append((p[0], int(p[1]) if len(p) > 1 and p[1].isdigit() else -1, " ".join(p[2:])))
    return out


def memory_times(point, memory=None):
    """The memory's timing of a run: {"period", "tlat", "tbeat"} in ps (the clock's period, the first beat's latency,
    the least spacing of a burst's beats). None: LAT cycles and full rate (period 1, tlat LAT, tbeat 1)."""
    return dict(memory) if memory else {"period": 1, "tlat": point["LAT"], "tbeat": 1}


def beat_edge(memory, k):
    """The first edge, counted from the request's, at which beat k of a burst may be valid: the least d with
    d * period >= tlat + k * tbeat (the port then takes at most one beat per cycle)."""
    return -(-(memory["tlat"] + k * memory["tbeat"]) // memory["period"])


def _mismatch(lge, data, want):
    """The first entry of a segment where `data` differs from `want`: (entry, got, reference)."""
    k = next(m for m in range(1 << lge) if (data >> 16 * m) & 0xFFFF != (want >> 16 * m) & 0xFFFF)
    return k, (data >> 16 * k) & 0xFFFF, (want >> 16 * k) & 0xFFFF


def check_trace(point, job_list, images, events, memory=None):
    """What is wrong with a run, in words (an empty list: nothing).

    The results (decided 2026-12-02): job by job, the result store is replayed from the design's writes in order (the
    last write of a segment holds) and judged at the job's job_done: every segment of the job written during the job
    and holding the reference's value. A segment never written is wrong whatever the store held before: the design
    has no port that reads the store, and the check does not model what it held. Every job has exactly one job_done,
    after its acceptance. The design's side of the protocol besides: every read and every write inside the job in
    progress (a vector below its batch, a segment below N/E), none outside a job; every requested beat inside the
    current job's image, a length of at least 1 (the environment also reports a request dropped before its transfer,
    as `E` events). The environment's side (a check of the testbench itself): the next job accepted only after the
    last one's job_done; beat k of a burst no earlier than `beat_edge(memory, k)` edges after its request
    (`memory_times`), one burst at a time."""
    lge = point["LGE"]
    e_ = 1 << lge
    mem = memory_times(point, memory)
    bad = [f"cycle {e[1]}: {e[2]}" for e in events if e[0] == "E"]
    if any(e[0] == "T" for e in events):
        bad.append(f"timeout at cycle {[e[1] for e in events if e[0] == 'T'][0]}: not every job_done came")
    elif not any(e[0] == "F" for e in events):
        bad.append("the run did not finish (no end marker)")
    cur, active, store, burst, dones = -1, False, {}, None, []
    for e in events:
        kind = e[0]
        if kind == "J":
            if active:
                bad.append(f"cycle {e[1]}: testbench: job {e[2]} accepted while job {cur} is in progress")
            if e[2] != cur + 1:
                bad.append(f"cycle {e[1]}: testbench: job {e[2]} accepted after job {cur}")
            cur, active, store = e[2], True, {}
        elif kind in "RW":
            vec, seg = e[2], e[3]
            what = "read" if kind == "R" else "write"
            if not active:
                bad.append(f"cycle {e[1]}: a {what} (vector {vec}, segment {seg}) with no job in progress")
                continue
            j = job_list[cur]
            if not (vec < j["batch"] and seg < 1 << (j["lgn"] - lge)):
                bad.append(f"cycle {e[1]}: a {what} of segment {seg} of vector {vec}, outside job {cur} "
                           f"({j['batch']} vectors of {1 << (j['lgn'] - lge)} segments)")
            elif kind == "W":
                store[(vec, seg)] = e[4]
        elif kind == "C":
            if not active or e[2] != cur:
                bad.append(f"cycle {e[1]}: job_done of job {e[2]} with job {cur} {'in progress' if active else 'done'}")
                continue
            active = False
            dones.append(cur)
            j = job_list[cur]
            want = y_segments(j, lge)
            missing = [p for p in want if p not in store]
            if missing:
                bad.append(f"cycle {e[1]}: job {cur} ({j.get('tag', '')}): at its job_done {len(missing)} of "
                           f"{len(want)} result segments were never written in the job (first: vector "
                           f"{missing[0][0]}, segment {missing[0][1]})")
            for (vec, seg), w in want.items():
                got = store.get((vec, seg))
                if got is not None and got != w:
                    k, g, r = _mismatch(lge, got, w)
                    bad.append(f"cycle {e[1]}: job {cur} ({j.get('tag', '')}): at its job_done the result store's "
                               f"vector {vec} row {seg * e_ + k} holds {g}, the reference is {r}")
                    break
        elif kind == "Q":
            _, cyc, addr, length = e
            if burst is not None and burst[1] > 0:
                bad.append(f"cycle {cyc}: testbench: a request accepted while a burst is outstanding")
            if cur < 0:
                bad.append(f"cycle {cyc}: a memory request before any job was accepted")
            elif length < 1 or addr + length > len(images[cur]):
                bad.append(f"cycle {cyc}: request of {length} beats at {addr} leaves job {cur}'s image "
                           f"({len(images[cur])} beats)")
            burst = [cyc, length, 0]
        elif kind == "D":
            if burst is None or burst[1] <= 0:
                bad.append(f"cycle {e[1]}: testbench: a memory beat without a burst")
            else:
                if e[1] < burst[0] + beat_edge(mem, burst[2]):
                    bad.append(f"cycle {e[1]}: testbench: beat {burst[2]} of a burst {e[1] - burst[0]} cycles after "
                               f"the request, before its time ({mem})")
                burst[1] -= 1
                burst[2] += 1
    if not any(e[0] == "T" for e in events):
        for k in range(len(job_list)):
            if k not in dones:
                bad.append(f"job {k}: no job_done")
    return bad


def control_trace(events):
    """What must not depend on the data: every event with its cycle, the writes without their data."""
    return [e[:4] if e[0] == "W" else e for e in events]


def job_period(events, job_list=None, lge=None):
    """The cycles between consecutive jobs' job_done (decided 2026-12-02: a job ends at its job_done): a list, one per
    job after the first."""
    ends = [e[1] for e in events if e[0] == "C"]
    return [b - a for a, b in zip(ends, ends[1:])]


def beats_per_job(events):
    """The weights' beats each job read: the memory beats transferred from its acceptance to the next job's (the last
    job's to the run's end), a list, one per job."""
    out = []
    for e in events:
        if e[0] == "J":
            out.append(0)
        elif e[0] == "D" and out:
            out[-1] += 1
    return out


# ------------------------------------------------------------------------------------------------- the self-test
def _selftest():
    job = {"mul": 3, "shift": 2, "zp": 10, "lo": 0, "hi": 65535}
    assert scale(5, job) == 14 and scale(-5, job) == 6 and scale(-1 << 46, job) == 0      # 3.75 -> 4, -3.75 -> -4
    assert scale(2, dict(job, shift=2, mul=1)) == 11 and scale(-2, dict(job, shift=2, mul=1)) == 10   # halves round up
    assert scale(7, dict(job, shift=0)) == 31 and scale(1 << 46, dict(job, shift=63)) == 10
    assert scale(1 << 40, dict(job, hi=77)) == 77 and scale(-9, dict(job, lo=12)) == 12
    W = [[1, -2], [3, 4]]
    assert sums(W, [[5, 6], [1, 0]]) == [[-7, 39], [1, 3]]
    pt = {"LGE": 1, "LAT": 2}
    assert image([[1, -2], [3, 4]], 1, 1) == [1 | (0xFFFE << 16), 3 | (4 << 16)]
    W4 = [[30000, 30000, -30000, 1], [2, 3, 4, 5], [30000, 30000, -30000, -1], [6, 7, 8, 9]]
    assert check_layout({"image": "W[p//n][p%n] + W[p%n][p//n]"}) is None
    assert len(image(W4, 2, 1, {"image": "W[p//n][p%n]"})) == 8
    assert check_layout({"default": []}) and "old segment" in check_layout({"segments": {}})
    seen = [0, 0]                           # results strictly inside the clamp, of the jobs with a wide clamp
    for seed in range(8):
        for j in jobs({"LGE": 2, "LAT": 3}, seed):
            assert legal_job({"LGE": 2, "LAT": 3}, j) is None, j["tag"]
            n = 1 << j["lgn"]
            assert len(j["W"]) == n and len(j["X"]) == j["batch"] and len(x_image(j, 2)) == j["batch"] * n // 4
            ys = [v for vec in reference(j) for v in vec]
            assert all(0 <= v < 65536 for v in ys)
            if j["tag"].startswith(("small", "random")) and j["shift"] not in (0, 1, 63) and j["mul"] > 1 \
                    and j["hi"] - j["lo"] > 4096:
                seen[0] += sum(1 for v in ys if j["lo"] < v < j["hi"])
                seen[1] += len(ys)
    assert 4 * seen[0] >= 3 * seen[1] > 0, seen      # the stimulus exercises the unclamped range
    assert check_layout({"segments": {}})
    assert check_layout({"where": "i*n+j"}) is None
    assert check_layout({"image": "W[p//n][p%n]"}) is None
    assert sums([[0, 3], [0, 0]], [[7, 5]]) == [[15, 0]]
    # the sweep: one job per shift; for every shift up to 54 some result is strictly inside the clamp and not the
    # bare zero point (the shift's own bits show), with data of both parities
    for seed in (0, 1):
        sw = jobs({"LGE": 2, "LAT": 3}, seed, SWEEP)
        assert [j["shift"] for j in sw] == list(range(64)) and all(legal_job({"LGE": 2, "LAT": 3}, j) is None for j in sw)
        for j in sw[:55]:
            ys = {v for vec in reference(j) for v in vec}
            assert any(j["lo"] < v < j["hi"] and v != j["zp"] for v in ys), (seed, j["tag"], sorted(ys)[:8])
    # the second data set of the independence check: the same parameters, data of another kind for every job
    a, b = jobs(pt, 0), jobs(pt, 0, data_rng=random.Random(1), data_shift=1)
    assert [[j[f] for f in JOB_FIELDS] for j in a] == [[j[f] for f in JOB_FIELDS] for j in b]
    assert all(x["W"] != y["W"] for x, y in zip(a, b)) and [j["tag"] for j in a] == [j["tag"] for j in b]
    a, b = jobs(pt, 0), jobs(pt, 0, data_rng=random.Random(1))
    assert [[j[f] for f in JOB_FIELDS] for j in a] == [[j[f] for f in JOB_FIELDS] for j in b]
    assert any(x["W"] != y["W"] for x, y in zip(a, b))
    j = jobs(pt, 0)[:1]
    img = [image(j[0]["W"], 1, 1)]
    ys = sorted(y_segments(j[0], 1).items())
    ev = [("J", 5, 0), ("Q", 6, 0, 2), ("D", 8), ("D", 9), ("R", 10, 0, 0)]
    ev += [("W", 20 + k, v, r, d) for k, ((v, r), d) in enumerate(ys)] + [("C", 29, 0), ("F", 30)]
    assert check_trace(pt, j, img, ev) == []
    assert beats_per_job(ev) == [2] and job_period(ev + [("C", 40, 1)]) == [11]
    assert control_trace(ev)[5][:4] == ev[5][:4] and len(control_trace(ev)[5]) == 4    # a write's data is not control
    assert check_trace(pt, j, img, ev[:-2] + [("T", 40)])
    assert check_trace(pt, j, img, [("J", 5, 0), ("Q", 6, 1, 2)] + ev[2:])
    assert check_trace(pt, j, img, ev[:2] + [("D", 7)] + ev[3:])

    def said(evs, words):                       # the run is refused, and a finding names the rule
        found = check_trace(pt, j, img, evs)
        assert found and any(words in f for f in found), (words, found)
    w = [e for e in ev if e[0] == "W"]
    said(ev[:5] + w[1:] + ev[-2:], "never written in the job")                    # a missing segment
    v0, r0, d0 = w[0][2:]
    said(ev[:5] + [("W", 19, v0, r0, d0 ^ 1)] + w[1:] + ev[-2:], "holds")          # a wrong word
    assert check_trace(pt, j, img, ev[:5] + [("W", 19, v0, r0, d0 ^ 1)] + w + ev[-2:]) == []   # the last write holds
    said(ev[:5] + w[:-1] + [("C", 28, 0), w[-1]] + ev[-1:], "no job in progress")  # a write after job_done
    said(ev[:5] + w + [("C", 29, 0), ("C", 30, 0), ("F", 31)], "job_done of job 0")   # two job_done
    said(ev[:-2] + [("F", 30)], "no job_done")                                     # none
    said(ev[:4] + [("R", 10, 0, 1 << 5)] + ev[5:], "outside job 0")                  # a read outside the job
    said(ev[:4] + [("R", 10, j[0]["batch"], 0)] + ev[5:], "outside job 0")
    said([("R", 4, 0, 0)] + ev, "with no job in progress")                         # a read before the job
    said(ev[:5] + [("W", 19, j[0]["batch"], 0, 0)] + w + ev[-2:], "outside job 0")   # a write outside the job
    two = jobs(pt, 0)[:2]
    assert check_trace(pt, two, img * 2, ev[:-1] + [("J", 31, 1), ("F", 40)])[-1] == "job 1: no job_done"
    said2 = check_trace(pt, two, img * 2, ev[:-2] + [("J", 29, 1), ("C", 30, 0), ("F", 40)])
    assert any("accepted while job 0 is in progress" in f for f in said2), said2      # the environment's own rule
    assert legal_job(pt, dict(j[0], lgn=2, batch=65535)) is None                   # the stores' size (2^17)
    assert legal_job(pt, dict(j[0], lgn=3, batch=65535)) and legal_job({"LGE": 7, "LAT": 3},
                                                                       dict(j[0], lgn=12, batch=4096)) is None
    assert legal_job({"LGE": 7, "LAT": 3}, dict(j[0], lgn=12, batch=4097))
    assert sum(stalls(3)) > 0 and sum(stalls(3, nominal=True)) == 0
    # the memory in time: beat k at the first edge at or after tlat + k * tbeat; a beat per cycle is LAT cycles, then
    # full rate; a later beat before its time is the environment's fault and is reported
    slow = {"period": 1000, "tlat": 2700, "tbeat": 1500}
    assert [beat_edge(slow, k) for k in range(4)] == [3, 5, 6, 8]
    assert memory_times(pt) == {"period": 1, "tlat": 2, "tbeat": 1} and [beat_edge(memory_times(pt), k) for k in range(3)] == [2, 3, 4]
    assert [beat_edge({"period": 1000, "tlat": 2000, "tbeat": 400}, k) for k in range(3)] == [2, 3, 3]   # the port caps it
    ev2 = [("J", 5, 0), ("Q", 6, 0, 2), ("D", 9), ("D", 10)] + ev[4:]
    assert check_trace(pt, j, img, ev2, {"period": 1000, "tlat": 2700, "tbeat": 1000}) == []
    late = check_trace(pt, j, img, ev2, slow)
    assert len(late) == 1 and "beat 1 of a burst 4 cycles after the request" in late[0], late
    # the boundary rows: every row's sum is its target; at LGE 4 and N = 32E the sums reach 2^39, so sum*M at M = 2^15
    # reaches 2^54 with every lower bit zero; every job is legal and its results are in range
    p4 = {"LGE": 4, "LAT": 5}
    bj = boundary_jobs(p4, 5)
    assert all(legal_job(p4, j) is None for j in bj)
    for j in bj:
        assert all(0 <= y < 65536 for vec in reference(j) for y in vec)
    pw = [t for j in bj if j["mul"] == 32768 and j["shift"] == 0 for vec in sums(j["W"], j["X"]) for t in vec]
    assert {1 << 39, -(1 << 39), (1 << 39) - 1} <= set(pw) and boundary_reach(512) < 1 << 40
    print("oracle self-test: ok")


if __name__ == "__main__":
    _selftest()

"""Oracle of task `gemm2`: the software model of the task, the definition the exploration check judges a run by.

gemm2 is gemm's layer beside a memory that holds the weights, the activations and the results, in rows, through one
port timed in picoseconds. The arithmetic is gemm's (tasks/gemm/oracle.py: `scale`, `sums`, `reference`, the job and
data generators, the declared weight segments `check_layout`, `segment_matrix`, `image`), imported, never copied; the
formulas are check/formula.py's. Python integers only. It states:

- the arithmetic: gemm's `reference` (Y[b][i]), `scale`, `sums`, and `oracle(params, inputs)`, the shape every task's
  oracle has;
- the point and the job: a point is {"LGE", "LGR", "LAT"} (`legal_point`: LGR from 0 to min(6, LGE)); a job is gemm's
  (`legal_job`: N = 2^lgn with E <= N <= 32 E, batch 1 to 65,535, M, s, zp, lo <= hi);
- the declaration (`load_declare`): period_ps, cycles (a formula in n, batch, e, r, period, tlat, tbeat, lat: the
  cycles from one job's job_done to the next's, as gemm's since 2026-12-02), data (a formula in i, b, n, batch, e, r:
  where entry (i, b) of the activations and of the results sits; null: `b*n + i`), weights (null: gemm's canonical
  E x E blocks; {"where": a formula in i, j, n, e, r}; {"segments": gemm's layout object, a segment may add "where", a
  formula in i, j, h, n, e, r}), abc_script (a script of the allowed set, which the check validates with
  score/abc_script.py before this file sees it; null: the pinned flow) and a note; `Declaration.check_layouts`
  verifies every layout to be a bijection at a job size, exactly;
- the regions (`Regions`): each a flat array of 16-bit words; word w is entry w mod E of beat w div E, beat t is beat
  t mod 2^LGR of row t div 2^LGR; a region's last row is padded (zeros in the inputs, not checked in the results);
- the stimulus: `jobs` (gemm's generator), `corner_jobs` (the clamp's edges, lo = hi among them), `boundary_jobs`
  (gemm's decision-edge rows), `draw_jobs` (drawn sizes), `identity_job`, `stalls` (the environment's pauses on the
  channels job, rq, rd, wd), `garbage` (what an unwritten result row holds: a function of the run's seed, the job and
  the beat, computed identically by env/tb.sv), `stimulus_files` and `tb_params` (what env/tb.sv reads);
- the check's hooks (check/explore.py calls them where gemm's oracle has its own code): `depth` and `tb_build_params`
  (the environment's sizes at a check point), `stimulus` (the files of one run, the layouts verified at its job sizes,
  the run's seed of the arbitrary contents), `judge` (one run's trace and dumps), `held_of`, `job_period`,
  `traffic_per_job`, `shape_rows`;
- the memory's timing (`memory_times`, `beat_edge`): beat k of a burst, a read beat or a write slot, is ready no
  earlier than the first edge at or after the request's time + tlat + k tbeat; at most one beat per cycle;
- the judge: `parse_trace`, `read_dumps`, `check_trace` (the protocol, the environment's own invariants, and the
  results region after every job_done, decoded through the data formula, at every entry), `control_trace` (what must
  not depend on the data), `job_period` (from one job_done to the next), `traffic`, `holds` and `record_extras`.

THE HOLD MEASURE (decided 2026-12-03 as gemm's: the memory buffers nothing; a read beat is taken and a write slot is
filled as it comes, the bound task.json's `hold_beats`, 2, for both). The environment counts, after every edge, the beats of the current burst that the memory has
made ready and the design has not taken: for a read, due beats not taken (the one on the bus included); for a write,
due slots not yet filled. A beat becomes ready at the first edge at which it is due, the previous beat of the burst was
made ready at an earlier edge (the port: one per cycle) and the environment does not delay it (a paused cycle delays
the memory, never adds to the count). So a design that is always ready holds at most 1, and the count is the design's
own lag. The environment's parameters HOLD_BEATS and HOLD_WBEATS bound it (0: unbounded); beyond a bound the run
reports the protocol error by name and goes on, never dropping data. Every job's and every run's
maximum is in the trace (`H` lines) and in `record_extras`.

    python3 oracle.py        # the self-test
"""
import array
import importlib.util
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SVGOLF = os.path.dirname(os.path.dirname(HERE))
_CHECK = os.path.join(SVGOLF, "check")
if _CHECK not in sys.path:
    sys.path.insert(0, _CHECK)
import formula  # noqa: E402  (check/formula.py: the one formula language)


def _gemm_oracle():
    name = "svgolf_gemm2_base_oracle"
    if name not in sys.modules:
        spec = importlib.util.spec_from_file_location(name, os.path.join(SVGOLF, "tasks", "gemm", "oracle.py"))
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        sys.modules[name] = mod
    return sys.modules[name]


gemm = _gemm_oracle()

MAX_SCALE = gemm.MAX_SCALE               # N <= 32 E
MAX_LGR = 6                              # LGR <= min(6, LGE)
MAX_BATCH = 65535
JOB_FIELDS = gemm.JOB_FIELDS
CHANNELS = ("job", "rq", "rd", "wd")     # the stall word's bits, in order
REGIONS = ("weights", "activations", "results")
DEFAULT_DATA = "b*n + i"                 # vector by vector
CANONICAL_WEIGHTS = "((i//e)*(n//e) + j//e)*e*e + (i%e)*e + j%e"   # gemm's canonical image, as a formula (W1)
DECLARE_KEYS = ("period_ps", "cycles", "data", "weights", "abc_script", "note")
NOTE_MAX = 300
T_LAT_PS, T_BEAT_PS = 40000, 1875        # the task's memory (decided 2026-12-01; task.json holds it with the check)

# the stimulus, as gemm's: the kinds of data and the sweep (one job per shift of the output stage)
KINDS = gemm.KINDS
SWEEP = gemm.SWEEP
oracle = gemm.oracle          # the loader shape every task's oracle has: {"Y": the results} of one job
scale = gemm.scale
sums = gemm.sums
sweep_shape = gemm.sweep_shape


def reference(job, W=None, X=None):
    """Y[b][i] for a job, with a fast exact path for the scored salted challenge."""
    W = job["W"] if W is None else W
    X = job["X"] if X is None else X
    if job.get("_scored_challenge") and W is job["W"] and X is job["X"]:
        return [[scale(W[i][vec.index] * vec.value, job) for i in range(len(W))] for vec in X]
    return gemm.reference(job, W, X)


def legal_job(point, job):
    """None, or why `job` is not a job the environment may offer at `point`: gemm's job without gemm's store cap (gemm2
    has no stores; its regions hold any legal job: N = 2^lgn with E <= N <= 32 E, batch 1 to 65,535)."""
    lge = point["LGE"]
    if not lge <= job["lgn"] <= lge + MAX_SCALE:
        return f"lgn {job['lgn']} outside {lge}..{lge + MAX_SCALE}"
    if not 1 <= job["batch"] <= MAX_BATCH:
        return f"batch {job['batch']} outside 1..{MAX_BATCH}"
    if not (0 <= job["mul"] < 1 << 16 and 0 <= job["shift"] < 64):
        return "mul or shift out of range"
    if not 0 <= job["lo"] <= job["hi"] < 1 << 16 or not 0 <= job["zp"] < 1 << 16:
        return "zp, lo, hi must be 16-bit with lo <= hi"
    return None


def entries(point):
    return 1 << point["LGE"]


def row_beats(point):
    return 1 << point["LGR"]


def legal_point(point):
    """None, or why `point` is not a legal parameter set: 2 <= LGE <= 7, 0 <= LGR <= min(6, LGE), 1 <= LAT <= 1024."""
    lge, lgr, lat = point.get("LGE"), point.get("LGR"), point.get("LAT")
    if not (isinstance(lge, int) and 2 <= lge <= 7):
        return f"LGE {lge} outside 2..7"
    if not (isinstance(lgr, int) and 0 <= lgr <= min(MAX_LGR, lge)):
        return f"LGR {lgr} outside 0..{min(MAX_LGR, lge)} (0 to min(6, LGE))"
    if not (isinstance(lat, int) and 1 <= lat <= 1024):
        return f"LAT {lat} outside 1..1024"
    return None


def lgr_points(lge):
    """The three row sizes a small check point runs at: one beat, one E x E block (LGR = LGE) and the largest."""
    return sorted({0, min(MAX_LGR, lge), lge if lge <= MAX_LGR else MAX_LGR})


# ------------------------------------------------------------------------------------------------- words and beats
def beats_of(words, e):
    """The beats (ints of 16 e bits) of a word array (array('H') or a list of 16-bit ints), e words a beat; a last
    partial beat is padded with zeros."""
    w = words if isinstance(words, array.array) else array.array("H", words)
    if len(w) % e:
        w = w + array.array("H", bytes(2 * (e - len(w) % e)))
    raw = w.tobytes() if sys.byteorder == "little" else _swapped(w)
    step = 2 * e
    return [int.from_bytes(raw[k:k + step], "little") for k in range(0, len(raw), step)]


def _swapped(w):
    c = array.array("H", w)
    c.byteswap()
    return c.tobytes()


def words_of(beats, e):
    """The 16-bit words of a list of beats (array('H'))."""
    out = array.array("H")
    for b in beats:
        out.frombytes(b.to_bytes(2 * e, "little"))
    if sys.byteorder != "little":
        out.byteswap()
    return out


def pad_rows(beats, lgr):
    """`beats` padded with zero beats to a whole number of rows of 2^LGR beats."""
    r = 1 << lgr
    return beats + [0] * (-len(beats) % r)


def rows_of(beats, lgr):
    return -(-beats >> lgr) if beats >= 0 else 0


# -------------------------------------------------------------------------------------------------- the layouts
class DataLayout:
    """Where entry (i, b) of the activations and of the results sits: `data` (a formula in i, b, n, batch, e, r; None:
    vector by vector, b*n + i). A bijection onto 0 .. n*batch - 1 at every checked job size (`check`)."""

    def __init__(self, text=None):
        self.text = text
        self.f = formula.compile_formula(DEFAULT_DATA if text is None else text, "data")

    @staticmethod
    def env(n, batch, e, r):
        return {"n": n, "batch": batch, "e": e, "r": r}

    def check(self, n, batch, e, r):
        """None, or why the formula is not a bijection at this size (the first offending (i, b) named)."""
        try:
            return formula.bijection(self.f, ("b", batch), ("i", n), self.env(n, batch, e, r), index=("i", "b"))
        except formula.FormulaError as x:
            return str(x)

    def columns(self, n, batch, e, r):
        """(b, the positions of (0, b) .. (n-1, b)) for every vector b, in order."""
        env = self.env(n, batch, e, r)
        box = {k: (v, v) for k, v in env.items()}
        box["b"], box["i"] = (0, batch - 1), (0, n - 1)
        col = self.f.column_fn("i", box)
        for b in range(batch):
            env["b"] = b
            yield b, col(n, env)

    def image(self, X, n, e, r):
        """The words of the region holding X (batch vectors of n 16-bit values: X[b][i])."""
        batch = len(X)
        words = array.array("H", bytes(2 * n * batch))
        for b, col in self.columns(n, batch, e, r):
            vec = X[b]
            for p, v in zip(col, vec):
                words[p] = v & 0xFFFF
        return words

    def decode(self, words, n, batch, e, r):
        """Y[b][i] = the word at (i, b)'s position."""
        return [[words[p] for p in col] for _, col in self.columns(n, batch, e, r)]


class WeightLayout:
    """What the weights region holds and where: None (gemm's canonical E x E blocks, 16 bits), {"where": F} (W[i][j] at
    F(i, j, n, e, r), 16 bits, F a bijection onto 0 .. n*n - 1), or {"segments": L} (gemm's layout object L, verbatim:
    what is stored, a sum or difference of distinct aligned blocks a segment; a segment without "where" is placed by
    gemm's tile rule, one with "where" (a formula in i, j, h, n, e, r, a bijection onto 0 .. h*h - 1 for its h x h
    matrix) stores its low 16-bit words at the segment's offset + F and its upper bits (bits - 16 an entry) after them
    as one plane, the entry at position p in bits (bits-16)p .. (bits-16)(p+1) - 1, padded to a whole beat). A
    segment's offset is the total size of the segments before it. Raises ValueError on a malformed declaration."""

    def __init__(self, w=None):
        self.decl = w
        if w is None:
            self.kind = "canonical"
            return
        if not isinstance(w, dict) or len(w) != 1 or next(iter(w)) not in ("where", "segments"):
            raise ValueError('the weights are null, {"where": "<formula>"} or {"segments": <gemm\'s layout object>}')
        if "where" in w:
            self.kind = "where"
            self.f = formula.compile_formula(w["where"], "weights")
            return
        self.kind = "segments"
        layout = w["segments"]
        if not isinstance(layout, dict) or not layout:
            raise ValueError("the segments are gemm's layout object {scale or \"default\": [segments]}")
        self.plain, self.where = {}, {}
        for key, segs in layout.items():
            if not isinstance(segs, list):
                raise ValueError(f"segments[{key!r}] is not a list of segments")
            out = []
            for k, seg in enumerate(segs):
                if isinstance(seg, dict) and "where" in seg:
                    if "tile" in seg:
                        raise ValueError(f"segments[{key!r}][{k}]: a segment placed by `where` takes no `tile`")
                    try:
                        self.where[(key, k)] = formula.compile_formula(seg["where"], "segment")
                    except formula.FormulaError as x:
                        raise ValueError(f"segments[{key!r}][{k}]: {x}") from None
                    seg = {f: v for f, v in seg.items() if f != "where"}
                out.append(seg)
            self.plain[key] = out
        why = gemm.check_layout(self.plain)
        if why:
            raise ValueError(f"the segments: {why}")

    def _segments(self, q):
        """[(segment, its formula or None)] at scale q."""
        key = str(q) if str(q) in self.plain else "default"
        segs = gemm.segments(self.plain, q)
        return [(seg, self.where.get((key, k))) for k, seg in enumerate(segs)]

    def check(self, lgn, lge, lgr):
        """None, or why a formula of the layout is not a bijection at N = 2^lgn (the first offending (i, j) named)."""
        n, e, r = 1 << lgn, 1 << lge, 1 << lgr
        try:
            if self.kind == "where":
                return formula.bijection(self.f, ("i", n), ("j", n), {"n": n, "e": e, "r": r})
            if self.kind == "segments":
                try:
                    pairs = self._segments(lgn - lge)
                except ValueError as x:
                    return str(x)
                for k, (seg, f) in enumerate(pairs):
                    if f is not None:
                        h = n >> seg["level"]
                        why = formula.bijection(f, ("i", h), ("j", h), {"h": h, "n": n, "e": e, "r": r})
                        if why:
                            return f"segment {k} at N = {n}: {why}"
        except formula.FormulaError as x:
            return str(x)
        return None

    def image(self, W, lgn, lge, lgr):
        """The beats of the weights region for W (unpadded; `pad_rows` pads it to rows)."""
        n, e, r = 1 << lgn, 1 << lge, 1 << lgr
        if self.kind == "canonical":
            return gemm.image(W, lgn, lge, None)
        if self.kind == "where":
            return beats_of(_placed(self.f, W, n, {"n": n, "e": e, "r": r}), e)
        out = []
        q = lgn - lge
        for seg, f in self._segments(q):
            if f is None:
                out += gemm.image(W, lgn, lge, {str(q): [seg]})          # gemm's tile rule, this segment alone
                continue
            S, bits = gemm.segment_matrix(W, seg), seg.get("bits", 16)
            h = len(S)
            lo, hi = -(1 << (bits - 1)), (1 << (bits - 1)) - 1
            for row in S:
                for v in row:
                    if not lo <= v <= hi:
                        raise ValueError(f"layout: the value {v} does not fit {bits} signed bits")
            env = {"h": h, "n": n, "e": e, "r": r}
            out += beats_of(_placed(f, S, h, env), e)
            if bits > 16:
                out += _upper_plane(f, S, h, env, bits - 16, 16 * e)
        return out


def _placed(f, M, size, env):
    """The low 16-bit words of the size x size matrix M placed by the formula f(i, j, ...)."""
    words = array.array("H", bytes(2 * size * size))
    box = {k: (v, v) for k, v in env.items()}
    box["i"], box["j"] = (0, size - 1), (0, size - 1)
    col = f.column_fn("j", box)
    e2 = dict(env)
    for i in range(size):
        e2["i"] = i
        for p, v in zip(col(size, e2), M[i]):
            words[p] = v & 0xFFFF
    return words


def _upper_plane(f, M, size, env, ub, memw):
    """The upper `ub` bits of every entry, entry at position p in bits ub*p .. ub*(p+1) - 1, padded to whole beats."""
    vals = [0] * (size * size)
    box = {k: (v, v) for k, v in env.items()}
    box["i"], box["j"] = (0, size - 1), (0, size - 1)
    col = f.column_fn("j", box)
    e2, mask = dict(env), (1 << ub) - 1
    for i in range(size):
        e2["i"] = i
        for p, v in zip(col(size, e2), M[i]):
            vals[p] = (v >> 16) & mask
    out, cur, nb, wmask = [], 0, 0, (1 << memw) - 1
    for v in vals:
        cur |= v << nb
        nb += ub
        while nb >= memw:
            out.append(cur & wmask)
            cur >>= memw
            nb -= memw
    if nb:
        out.append(cur)
    return out


# ----------------------------------------------------------------------------------------------- the declaration
class Declaration:
    """An entry's declaration, validated: period_ps, cycles, data, weights, abc_script, note."""

    def __init__(self, d):
        self.raw = d
        self.period_ps = d.get("period_ps")
        self.cycles_text = d.get("cycles")
        self.cycles = formula.compile_formula(self.cycles_text, "cycles") if self.cycles_text is not None else None
        self.data = DataLayout(d.get("data"))
        self.weights = WeightLayout(d.get("weights"))
        self.abc_script = d.get("abc_script")
        self.note = d.get("note")

    def as_json(self):
        return {k: self.raw.get(k) for k in DECLARE_KEYS if k in self.raw}

    def cycles_at(self, point, lgn, batch, memory=None):
        """The declared cycles (acceptance to job_done) of a job of N = 2^lgn and `batch` vectors at `point` and the
        memory's timing ({"period", "tlat", "tbeat"}, ps; None: LAT cycles, a beat per cycle)."""
        mem = memory_times(point, memory)
        lat = -(-mem["tlat"] // mem["period"])
        return self.cycles.eval(n=1 << lgn, batch=batch, e=entries(point), r=row_beats(point), period=mem["period"],
                                tlat=mem["tlat"], tbeat=mem["tbeat"], lat=lat)

    def check_layouts(self, point, lgn, batch):
        """None, or why the data or a weight formula is not a bijection at this job size (the index named)."""
        e, r = entries(point), row_beats(point)
        why = self.data.check(1 << lgn, batch, e, r)
        if why:
            return f"at N = {1 << lgn}, batch {batch}, E = {e}, 2^LGR = {r}: {why}"
        why = self.weights.check(lgn, point["LGE"], point["LGR"])
        return f"at N = {1 << lgn}, E = {e}, 2^LGR = {r}: {why}" if why else None


def load_declare(src):
    """The declaration (`src`: a path, a dict or None): (Declaration, None) or (None, why)."""
    if src is None:
        d = {}
    elif isinstance(src, dict):
        d = src
    else:
        import json
        try:
            with open(src) as fh:
                d = json.load(fh)
        except (OSError, ValueError) as e:
            return None, f"cannot read the declaration {os.path.basename(str(src))}: {e}"
    if not isinstance(d, dict) or set(d) - set(DECLARE_KEYS):
        return None, ("the declaration is an object with the keys " + ", ".join(DECLARE_KEYS)
                      + (f"; not {', '.join(sorted(set(d) - set(DECLARE_KEYS)))}" if isinstance(d, dict) else ""))
    p = d.get("period_ps")
    if p is not None and not (isinstance(p, int) and not isinstance(p, bool) and 1 <= p <= 1000000):
        return None, "the declared period (period_ps) is an integer number of ps, 1 to 1,000,000"
    if d.get("abc_script") is not None and not isinstance(d["abc_script"], str):
        return None, "abc_script: a script of the allowed set (a string), or null for the pinned flow"
    note = d.get("note")
    if note is not None and not (isinstance(note, str) and len(note) <= NOTE_MAX):
        return None, f"the note is a string of at most {NOTE_MAX} characters"
    for key in ("cycles", "data"):
        if d.get(key) is not None and not isinstance(d[key], str):
            return None, f"`{key}` is a formula (a string) or null"
    for key, use, what in (("cycles", "cycles", "cycle formula"), ("data", "data", "data formula")):
        if d.get(key) is not None:
            try:
                formula.compile_formula(d[key], use)
            except formula.FormulaError as e:
                return None, f"the declared {what}: {e}"
    try:
        WeightLayout(d.get("weights"))
    except ValueError as e:
        return None, f"the declared weights: {e}"
    return Declaration(d), None


# ---------------------------------------------------------------------------------------------------- the regions
class Regions:
    """The three regions of one job at one point: words, beats and rows. Weights: the image's beats; activations and
    results: n*batch words each."""

    def __init__(self, point, lgn, batch, weight_beats):
        e, lgr = entries(point), point["LGR"]
        self.n, self.batch = 1 << lgn, batch
        self.words = self.n * batch
        self.beats = {"weights": weight_beats, "activations": self.words // e, "results": self.words // e}
        self.rows = {k: rows_of(v, lgr) for k, v in self.beats.items()}

    def rows_at(self, region):
        return self.rows[REGIONS[region]] if 0 <= region < 3 else 0


# --------------------------------------------------------------------------------------------------- the stimulus
CORNER = "corner"


def jobs(point, seed, shape=None, rng=None, data_rng=None, data_shift=0):
    """gemm's job list (tasks/gemm/oracle.py `jobs`: corner cases, the kinds of data, the sweep, two data sets for the
    independence check), its random sources gemm2's own by default; or the word `corner`: `corner_jobs`."""
    lge = point["LGE"]
    rng = rng or random.Random(f"gemm2-ctl-{seed}-{lge}-{point.get('LGR', 0)}-{point['LAT']}")
    data_rng = data_rng or random.Random(f"gemm2-data-{seed}-{lge}-{point.get('LGR', 0)}-{point['LAT']}")
    if shape is None:
        shape = SHAPES[seed % len(SHAPES)]
    if shape == CORNER:
        return corner_jobs(point, rng, data_rng, data_shift=data_shift)
    return gemm.jobs(point, seed, shape, rng, data_rng, data_shift)


def shape_rows(shape):
    """The [(scale, batch)] rows of a job list of task.json (a list, or the word `sweep` or `corner`): the run's size,
    for the check's queue."""
    if shape == SWEEP:
        return sweep_shape()
    if shape == CORNER:
        return [(1, 3)] * len(CORNER_SETTINGS)
    return [tuple(r) for r in shape]


SHAPES = (   # the default job lists: [scale q (N = E 2^q), batch]; ragged batches (not a multiple of E) throughout
    [(0, 1), (1, 3), (0, 2), (2, 5)], [(1, 1), (0, 9), (2, 2), (1, 17)], [(3, 2), (0, 1)], [(0, 20), (1, 9)],
    [(5, 1), (4, 2)], SWEEP)

CORNER_SETTINGS = (   # (M, s, zp, lo, hi) or a rule: the clamp's edges, lo = hi among them
    "lo=hi", (1, 0, 0, 0, 0), (1, 0, 0, 65535, 65535), (0, 0, 1234, 0, 65535), (65535, 63, 65535, 0, 65535),
    (65535, 0, 0, 7, 7), "narrow")


def corner_jobs(point, rng, data_rng, q=1, batch=3, data_shift=0):
    """Jobs at the clamp's edges: lo = hi (drawn, 0 and 65,535: every result is lo), M = 0, the longest shift, the
    largest zero point, a clamp one wide; data of every kind (`data_shift`: of another kind, gemm's rule)."""
    out = []
    for k, st in enumerate(CORNER_SETTINGS):
        j = gemm.jobs(point, k, [(q, batch)], rng, data_rng, data_shift)[0]
        if st == "lo=hi":
            v = rng.getrandbits(16)
            par = {"mul": 1 + rng.getrandbits(15), "shift": rng.getrandbits(6), "zp": rng.getrandbits(16), "lo": v,
                   "hi": v}
        elif st == "narrow":
            lo = rng.getrandbits(16) % 65535
            par = {"mul": 1, "shift": 0, "zp": lo, "lo": lo, "hi": lo + 1}
        else:
            par = dict(zip(("mul", "shift", "zp", "lo", "hi"), st))
        j.update(par)
        j["tag"] = f"corner-{k}-q{q}-b{batch}"
        out.append(j)
    return out


def boundary_jobs(point, q):
    """gemm's boundary rows (decided 2026-12-01): one vector, every row's exact sum on a decision edge of the output
    stage."""
    return gemm.boundary_jobs(point, q)


def draw_jobs(point, rng, count, work, xdepth=None):
    """`count` job sizes drawn from `rng`, as gemm's check draws them: the scale uniform over 0..5, the batch uniform
    from 1 to the most that keeps batch x (N/E)^2 within `work` (and two jobs' activations within `xdepth` beats, when
    given), at most 65,535. [(lgn, batch)]."""
    lge, out = point["LGE"], []
    for _ in range(count):
        q = rng.getrandbits(8) % (MAX_SCALE + 1)
        top = max(1, min(MAX_BATCH, work >> (2 * q), (xdepth // (2 << q)) if xdepth else MAX_BATCH))
        out.append((lge + q, 1 + rng.getrandbits(32) % top))
    return out


def identity_job(point, lgn, batch, rng, data_rng):
    """A job of identity weights and random activations (its sums are the activations: any size can be judged)."""
    j = gemm.jobs(point, 0, [(lgn - point["LGE"], batch, 15)], rng, data_rng)[0]
    if j["tag"].split("-")[0] != "identity":
        raise ValueError("gemm's job at shift 15 is not an identity job")
    return j


class _SaltedDenseRow:
    def __init__(self, seed, row, n):
        self.seed, self.row, self.n = seed, row, n

    def __len__(self):
        return self.n

    def __getitem__(self, key):
        if isinstance(key, slice):
            return [self[i] for i in range(*key.indices(self.n))]
        if not 0 <= key < self.n:
            raise IndexError(key)
        return ((_mix(self.seed + self.row * 0xD1B54A32D192ED03 + key * 0x9E3779B97F4A7C15) >> 16)
                & 0xFFFF) - 32768

    def __iter__(self):
        return (self[i] for i in range(self.n))


class _SaltedDense:
    def __init__(self, seed, n):
        self.seed, self.n = seed, n

    def __len__(self):
        return self.n

    def __getitem__(self, key):
        if isinstance(key, slice):
            return [self[i] for i in range(*key.indices(self.n))]
        if not 0 <= key < self.n:
            raise IndexError(key)
        return _SaltedDenseRow(self.seed, key, self.n)

    def __iter__(self):
        return (self[i] for i in range(self.n))


class _SaltedProbe:
    def __init__(self, seed, row, n):
        self.seed, self.row, self.n = seed, row, n
        self.index = _mix(seed + row * 0xBF58476D1CE4E5B9) % n
        self.value = 1 + (_mix(seed + row * 0x94D049BB133111EB) % 65535)

    def __len__(self):
        return self.n

    def __getitem__(self, key):
        if isinstance(key, slice):
            return [self[i] for i in range(*key.indices(self.n))]
        if not 0 <= key < self.n:
            raise IndexError(key)
        return self.value if key == self.index else 0

    def __iter__(self):
        return (self[i] for i in range(self.n))


class _SaltedProbes:
    def __init__(self, seed, batch, n):
        self.seed, self.batch, self.n = seed, batch, n

    def __len__(self):
        return self.batch

    def __getitem__(self, key):
        if isinstance(key, slice):
            return [self[i] for i in range(*key.indices(self.batch))]
        if not 0 <= key < self.batch:
            raise IndexError(key)
        return _SaltedProbe(self.seed, key, self.n)

    def __iter__(self):
        return (self[i] for i in range(self.batch))


def scored_job(point, lgn, batch, rng, data_rng):
    """A salted dense-weight scored job with exact, linear-time probe activations.

    The weights are dense and unpredictable until the memory is read.  Each activation vector is a random one-hot
    probe, so the oracle can check the dense product exactly without expanding an N by N by batch Python multiply.
    """
    n = 1 << lgn
    _, par = gemm.shift_job(rng, 20, lgn, 1)
    seed = data_rng.getrandbits(64)
    return {"lgn": lgn, "batch": batch, **par, "tag": f"salted-random-q{lgn - point['LGE']}-b{batch}",
            "W": _SaltedDense(seed, n), "X": _SaltedProbes(seed ^ 0xA0761D6478BD642F, batch, n),
            "_scored_challenge": True, "_weights_label": "salted-random"}


def stalls(seed, n=4096, rng=None, nominal=False):
    """The environment's pauses: n words, bit k = 1 delays channel CHANNELS[k] in a cycle (the offer of a job, the
    acceptance of a request, the memory's next read beat, its next write slot), read cyclically. `nominal`: none."""
    if nominal:
        return [0] * n
    rng = rng or random.Random(f"gemm2-stall-{seed}")
    dens = [(0, 1, 2, 3, 6)[rng.getrandbits(8) % 5] for _ in CHANNELS]
    out = []
    for _ in range(n):
        w = 0
        for k, d in enumerate(dens):
            if rng.getrandbits(3) < d:
                w |= 1 << k
        out.append(w)
    return out


M64 = (1 << 64) - 1
_G_JOB, _G_BEAT, _G_LANE = 0xD1B54A32D192ED03, 0x9E3779B97F4A7C15, 0xBF58476D1CE4E5B9


def _mix(x):
    """splitmix64's step: the bench's `mt_mix`."""
    z = (x + 0x9E3779B97F4A7C15) & M64
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & M64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & M64
    return z ^ (z >> 31)


def garbage(seed, job, beat, lge):
    """What beat `beat` of the results region holds before it is first written in job `job` of a run of seed `seed`:
    arbitrary, fresh in every run and every job (env/tb.sv computes the same)."""
    base = _mix((_mix(seed & M64) + job * _G_JOB) & M64)
    out = 0
    for m in range((16 << lge) // 64):
        out |= _mix((base + beat * _G_BEAT + m * _G_LANE) & M64) << (64 * m)
    return out


def _hex(v, bits):
    return f"{v:0{(bits + 3) // 4}x}"


JOB_WORD_BITS = 256


def job_word(j, wbase, wrows, abase, arows, rrows):
    """A job of jobs.hex: lgn [3:0], batch [23:8], mul [39:24], shift [45:40], zp [63:48], lo [79:64], hi [95:80],
    the weights' first beat in wmem [127:96] and rows [159:128], the activations' first beat in amem [191:160] and rows
    [223:192], the results' rows [255:224]."""
    return (j["lgn"] | j["batch"] << 8 | j["mul"] << 24 | j["shift"] << 40 | j["zp"] << 48 | j["lo"] << 64
            | j["hi"] << 80 | wbase << 96 | wrows << 128 | abase << 160 | arows << 192 | rrows << 224)


def stimulus_files(d, point, job_list, decl, stall_words, depth=None):
    """The files env/tb.sv reads, in directory `d`: jobs.hex (`job_word`), wmem.hex (the jobs' weight images back to
    back, each padded to whole rows; consecutive jobs on the SAME weights, one object, share one), amem.hex (the
    activations' images, each from the data formula, padded to rows; consecutive jobs on the same activations share
    one), stall.hex. Returns the run's facts: per job its
    Regions and bases, and the memories' depths in beats (`depth`, when given, is the environment's (wmem, amem,
    results) depth: a job list that needs more raises ValueError, said in words)."""
    lge, lgr = point["LGE"], point["LGR"]
    e, r, memw = 1 << lge, 1 << lgr, 16 << lge
    os.makedirs(d, exist_ok=True)
    regs, wbases, abases, wimgs, aimgs = [], [], [], [], []
    wtop = atop = 0
    for k, j in enumerate(job_list):
        n = 1 << j["lgn"]
        if k and j["W"] is job_list[k - 1]["W"] and j["lgn"] == job_list[k - 1]["lgn"]:
            wbase, wbeats = wbases[-1], regs[-1].beats["weights"]
        else:
            img = decl.weights.image(j["W"], j["lgn"], lge, lgr)
            wbase, wbeats = wtop, len(img)
            wimgs.append(pad_rows(img, lgr))
            wtop += len(wimgs[-1])
        reg = Regions(point, j["lgn"], j["batch"], wbeats)
        if k and j["X"] is job_list[k - 1]["X"] and j["lgn"] == job_list[k - 1]["lgn"]:
            abase = abases[-1]                    # the same activations (one object): one image
        else:
            aimg = pad_rows(beats_of(decl.data.image(j["X"], n, e, r), e), lgr)
            aimgs.append(aimg)
            abase = atop
            atop += len(aimg)
        regs.append(reg)
        wbases.append(wbase)
        abases.append(abase)
    rtop = max((reg.rows["results"] << lgr for reg in regs), default=0)
    if depth is not None and (wtop > depth[0] or atop > depth[1] or rtop > depth[2]):
        raise ValueError(f"the job list needs {wtop} weight beats, {atop} activation beats and {rtop} result beats; "
                         f"the environment holds {depth[0]}, {depth[1]} and {depth[2]}")
    with open(os.path.join(d, "jobs.hex"), "w") as fh:
        for j, reg, wb, ab in zip(job_list, regs, wbases, abases):
            fh.write(_hex(job_word(j, wb, reg.rows["weights"], ab, reg.rows["activations"], reg.rows["results"]),
                          JOB_WORD_BITS) + "\n")
    for name, imgs in (("wmem.hex", wimgs), ("amem.hex", aimgs)):
        with open(os.path.join(d, name), "w") as fh:
            for img in imgs:
                fh.writelines(_hex(b, memw) + "\n" for b in img)
            if not imgs or not any(imgs):
                fh.write(_hex(0, memw) + "\n")
    with open(os.path.join(d, "stall.hex"), "w") as fh:
        fh.writelines(_hex(w, 8) + "\n" for w in stall_words)
    return {"regions": regs, "wbases": wbases, "abases": abases, "wbeats": wtop, "abeats": atop, "rbeats": rtop}


def tb_params(point, info, hold_beats=0, hold_wbeats=0, maxjobs=None, maxstall=1 << 14):
    """The environment's parameters (Verilator -G): the point, the memories' depths, the hold bounds."""
    return {"LGE": point["LGE"], "LGR": point["LGR"], "LAT": point["LAT"], "WBEATS": max(1, info["wbeats"]),
            "ABEATS": max(1, info["abeats"]), "RBEATS": max(1 << point["LGR"], info["rbeats"]),
            "MAXJOBS": maxjobs or max(1, len(info["regions"])), "MAXSTALL": maxstall, "HOLD_BEATS": hold_beats,
            "HOLD_WBEATS": hold_wbeats}


# ------------------------------------------------------------------------------------------------ the memory's time
def memory_times(point, memory=None):
    """{"period", "tlat", "tbeat"} in ps; None: LAT cycles and a beat per cycle (period 1, tlat LAT, tbeat 1)."""
    return dict(memory) if memory else {"period": 1, "tlat": point["LAT"], "tbeat": 1}


beat_edge = gemm.beat_edge     # the least d with d * period >= tlat + k * tbeat: beat k's earliest edge


# ------------------------------------------------------------------------------------------------------ the judge
def parse_trace(text):
    """The events env/tb.sv writes, one per line:
       J cyc k                          job k accepted
       K cyc k                          job_done seen (job k, the job under way)
       Q cyc w region row count         a request accepted (w: 1 write, 0 read)
       D cyc                            a read beat transferred
       B cyc                            a write beat transferred (the memory took it)
       S cyc bits w region row count    the design's control outputs changed (bits: job_ready rq_valid rd_ready
                                        wd_valid job_done; the request's fields while rq_valid)
       H cyc k rd wr                    at job k's done (k = -1: the run's end): the most read beats due and untaken,
                                        and the most write slots due and unfilled, during the job (the run)
       E cyc words...                   a protocol violation the environment saw
       F cyc                            the run's end
       T cyc                            the run timed out
    """
    out = []
    for line in text.splitlines():
        p = line.split()
        if not p:
            continue
        if p[0] in "JKQDBHFT" and len(p[0]) == 1:
            out.append((p[0], *map(int, p[1:])))
        elif p[0] == "S":
            out.append(("S", int(p[1]), p[2], *map(int, p[3:])))
        else:
            out.append((p[0], int(p[1]) if len(p) > 1 and p[1].lstrip("-").isdigit() else -1, " ".join(p[2:])))
    return out


def read_dumps(d, njobs):
    """{k: the results region's beats at job k's job_done} from res<k>.hex (the jobs that reached it)."""
    out = {}
    for k in range(njobs):
        path = os.path.join(d, f"res{k}.hex")
        if os.path.isfile(path):
            with open(path) as fh:
                out[k] = [int(x, 16) for x in fh.read().split()]
    return out


def _region_name(region):
    return REGIONS[region] if 0 <= region < 3 else f"region {region}"


def check_trace(point, job_list, decl, info, events, dumps, memory=None, gseed=None, max_results=4):
    """What is wrong with a run, in words (an empty list: nothing).

    The design's side: a request only while a job is under way (after its acceptance, before its job_done), inside
    its region, with a count of at least 1, a write only to the results region; job_done once per job, after the job's
    last write burst ended; the environment's `E` events (a request or a write beat dropped or changed before its
    transfer, a write beat offered outside a write burst, a hold bound exceeded). The results: after every job_done,
    the results region decoded through the data formula is the reference's Y at every entry (a mismatch names (i, b),
    the word's row and whether that row was written in the job, or read before its first write). The environment's
    side (its own invariants): one burst at a time, every burst count * 2^LGR beats, every beat no earlier than its
    time (`beat_edge`), read beats only in a read burst and write beats only in a write burst, and the arbitrary
    contents of an unwritten row equal to `garbage` (when `gseed` is given)."""
    lge, lgr = point["LGE"], point["LGR"]
    e, r = 1 << lge, 1 << lgr
    mem = memory_times(point, memory)
    regs = info["regions"]
    bad = [f"cycle {ev[1]}: {ev[2]}" for ev in events if ev[0] == "E"]
    timed_out = any(ev[0] == "T" for ev in events)
    if timed_out:
        bad.append(f"timeout at cycle {[ev[1] for ev in events if ev[0] == 'T'][0]}: the run did not finish")
    elif not any(ev[0] == "F" for ev in events):
        bad.append("the run did not finish (no end marker)")
    cur, since, done, burst, last_b, last_k = -1, -1, set(), None, -1, -2
    written = [dict() for _ in job_list]          # per job: row -> the cycle its last beat was written
    pre_read = [dict() for _ in job_list]         # per job: row -> the cycle a read of it began before any write
    for ev in events:
        kind, cyc = ev[0], ev[1]
        if kind == "J":
            if cur >= 0 and cur not in done:
                bad.append(f"cycle {cyc}: testbench: job {ev[2]} offered before job {cur}'s job_done")
            cur, since = ev[2], cyc
        elif kind == "Q":
            _, _, w, region, row, count = ev
            if burst is not None:
                bad.append(f"cycle {cyc}: testbench: a request accepted while a burst is under way")
            if cur < 0:
                bad.append(f"cycle {cyc}: a memory request before any job was accepted")
            elif cur in done:
                bad.append(f"cycle {cyc}: a memory request after job {cur}'s job_done, before the next job's acceptance")
            elif cyc <= since:
                bad.append(f"cycle {cyc}: a memory request in the cycle job {cur} was accepted")
            if region > 2:
                bad.append(f"cycle {cyc}: a request names region {region}: the regions are 0 weights, 1 activations, "
                           "2 results")
                burst = None
                continue
            if w and region != 2:
                bad.append(f"cycle {cyc}: a write to the {_region_name(region)} region: only the results region is "
                           "written")
            rows = regs[cur].rows_at(region) if 0 <= cur < len(regs) else 0
            if count < 1 or row + count > rows:
                bad.append(f"cycle {cyc}: a request of {count} rows from row {row} of the {_region_name(region)} "
                           f"region leaves it ({rows} rows)")
            if w and region != 2 or count < 1 or row + count > rows:
                burst = None                       # refused: the environment serves no beat of it
                continue
            burst = {"cyc": cyc, "w": w, "region": region, "row": row, "total": count * r, "taken": 0}
            if region == 2 and not w and 0 <= cur < len(job_list):
                for x in range(row, row + count):
                    if x not in written[cur]:
                        pre_read[cur].setdefault(x, cyc)
        elif kind in "DB":
            want_w = 1 if kind == "B" else 0
            if burst is None or burst["w"] != want_w:
                bad.append(f"cycle {cyc}: testbench: a {'write' if want_w else 'read'} beat outside a "
                           f"{'write' if want_w else 'read'} burst")
                continue
            k = burst["taken"]
            if cyc < burst["cyc"] + beat_edge(mem, k):
                bad.append(f"cycle {cyc}: testbench: beat {k} of a burst {cyc - burst['cyc']} cycles after the request, "
                           f"before its time ({mem})")
            if kind == "B":
                last_b = cyc
                if k % r == r - 1 and 0 <= cur < len(job_list):
                    written[cur][burst["row"] + k // r] = cyc
            burst["taken"] = k + 1
            if burst["taken"] == burst["total"]:
                burst = None
        elif kind == "K":
            held, last_k = cyc == last_k + 1, cyc
            if held:
                bad.append(f"cycle {cyc}: job_done held for more than one cycle")
                continue
            if cur < 0:
                bad.append(f"cycle {cyc}: job_done with no job accepted")
                continue
            if cur in done:
                bad.append(f"cycle {cyc}: job_done again after job {cur}'s, with no job under way")
                continue
            if burst is not None:
                bad.append(f"cycle {cyc}: job_done while a {'write' if burst['w'] else 'read'} burst is under way "
                           "(job_done comes after the job's last burst)")
            elif last_b == cyc:
                bad.append(f"cycle {cyc}: job_done in the cycle of the job's last write beat (it comes after)")
            done.add(cur)
            if cur in dumps and 0 <= cur < len(job_list):
                bad += _check_results(point, job_list[cur], cur, decl, dumps[cur], written[cur], pre_read[cur], e, r,
                                      gseed, max_results)
    if burst is not None and not timed_out:
        bad.append(f"a burst requested at cycle {burst['cyc']} never completed ({burst['taken']} of {burst['total']} "
                   "beats)")
    for k in range(len(job_list)):
        if k not in done:
            bad.append(f"job {k} ({job_list[k].get('tag', '')}): no job_done" + (" before the timeout" if timed_out
                                                                                 else ""))
    return bad


def _check_results(point, job, k, decl, beats, written, pre_read, e, r, gseed, max_results):
    n, batch = 1 << job["lgn"], job["batch"]
    rows = rows_of(n * batch // e, point["LGR"])
    bad = []
    if len(beats) != rows * r:
        return [f"job {k}: testbench: the results dump has {len(beats)} beats, not {rows * r}"]
    if gseed is not None:
        for x in range(rows):
            if x not in written:
                for t in range(x * r, (x + 1) * r):
                    if beats[t] != garbage(gseed, k, t, point["LGE"]):
                        return [f"job {k}: testbench: unwritten row {x} does not hold the run's arbitrary contents"]
    words = words_of(beats, e)
    Y = reference(job)
    tag = job.get("tag", "")
    wrong = 0
    for b, col in decl.data.columns(n, batch, e, r):
        want = Y[b]
        got = [words[p] for p in col]
        if got == want:
            continue
        for i in range(n):
            if got[i] != want[i]:
                wrong += 1
                if wrong <= max_results:
                    p = col[i]
                    row = p // (e * r)
                    why = ("; that row was never written in this job" if row not in written else
                           f"; that row was read at cycle {pre_read[row]}, before its first write, when it held "
                           "arbitrary values" if row in pre_read else "")
                    bad.append(f"job {k} ({tag}): result (i, b) = ({i}, {b}), word {p} in row {row} of the results "
                               f"region: got {got[i]}, the reference is {want[i]}{why}")
    if wrong > max_results:
        bad.append(f"job {k}: {wrong} results wrong in all")
    unwritten = [x for x in range(rows) if x not in written]
    if unwritten and not wrong:
        bad.append(f"job {k}: rows {unwritten[:8]} of the results region were never written")
    return bad


def control_trace(events):
    """What must not depend on the weights, the activations or the unwritten contents: every event with its cycle
    (requests with their direction, region, row and count; beats; dones; the design's control outputs; the holds).
    No event carries data."""
    return list(events)


def independence(events_a, events_b):
    """None if two runs that differ only in weights, activations and unwritten contents show the same control trace;
    else where they part, in words."""
    a, b = control_trace(events_a), control_trace(events_b)
    if a == b:
        return None
    k = next((x for x, (u, v) in enumerate(zip(a, b)) if u != v), min(len(a), len(b)))
    at = (a + b)[k][1] if k < len(a) or k < len(b) else 0
    show = lambda ev: " ".join(map(str, ev)) if ev is not None else "the end"      # noqa: E731
    return (f"the schedule depends on the data: two runs that differ only in weights, activations and unwritten "
            f"result contents part at cycle {at} ({show(a[k] if k < len(a) else None)} against "
            f"{show(b[k] if k < len(b) else None)})")


def job_period(events, job_list=None, lge=None):
    """The cycles between consecutive jobs' job_done (gemm's definition since 2026-12-02: a job ends at its job_done, and
    the environment offers the next job only after it): a list, one per job after the first. The arguments after the
    events are gemm's (unused)."""
    ends = [ev[1] for ev in events if ev[0] == "K"]
    return [b - a for a, b in zip(ends, ends[1:])]


def acceptance_to_done(events):
    """The cycles from each job's acceptance to its job_done, in job order: [(k, cycles)] (shown, not checked)."""
    acc, out = {}, []
    for ev in events:
        if ev[0] == "J":
            acc[ev[2]] = ev[1]
        elif ev[0] == "K" and ev[2] in acc:
            out.append((ev[2], ev[1] - acc.pop(ev[2])))
    return out


def traffic(events, point):
    """The rows and bits the run moved, from its accepted requests: rows read per region, rows written."""
    rows = {"weights": 0, "activations": 0, "results": 0}
    written = 0
    for ev in events:
        if ev[0] == "Q" and ev[3] <= 2:
            if ev[2]:
                written += ev[5]
            else:
                rows[REGIONS[ev[3]]] += ev[5]
    row_bits = (16 << point["LGE"]) << point["LGR"]
    return {"rows_read": rows, "rows_written": written, "bits": (sum(rows.values()) + written) * row_bits}


def holds(events):
    """The hold measure (module docstring) from the `H` lines: {"jobs": [[rd, wr], ...], "run": [rd, wr]}."""
    out = {"jobs": [], "run": None}
    for ev in events:
        if ev[0] == "H":
            if ev[2] < 0:
                out["run"] = [ev[3], ev[4]]
            else:
                out["jobs"].append([ev[3], ev[4]])
    return out


def record_extras(events, point):
    return {"traffic": traffic(events, point), "hold": holds(events)}


def traffic_per_job(events, point):
    """`traffic` of each job: the requests accepted from its acceptance to the next job's (the last job's to the run's
    end), a list, one per job."""
    out, cur = [], None
    for ev in events:
        if ev[0] == "J":
            cur = []
            out.append(cur)
        elif ev[0] == "Q" and cur is not None:
            cur.append(ev)
    return [traffic(evs, point) for evs in out]


# ------------------------------------------------------------------------------------------- the check's hooks
# check/explore.py runs gemm and gemm2 with one code; where the two differ it calls these (gemm's oracle has none of
# them, and explore.py keeps gemm's code for gemm).
class LayoutError(ValueError):
    """A declared layout that is not a bijection at a job size a run needs (the design's declaration: refused)."""


def depth(pt, cfg):
    """The environment's memories at a check point, in beats: (weights, activations, results) (task.json `explore`:
    `w_beats`, `a_beats`, `r_beats`, a point's own first), and the pauses' words (`stall_words`)."""
    get = lambda k, d: int(pt.get(k, cfg.get(k, d)))          # noqa: E731
    return (get("w_beats", 1 << 16), get("a_beats", 1 << 16), get("r_beats", 1 << 16), int(cfg.get("stall_words", 4096)))


MAXJOBS = 128      # the most jobs a run's list holds (the sweep's 64 with room)


def tb_build_params(point, dep, hold):
    """The environment's parameters at a check point (Verilator -G, beside the point's own): the memories' depths, the
    jobs and pauses it holds, and the hold bound for reads and writes alike (decided 2026-12-03: as gemm's)."""
    return {"WBEATS": dep[0], "ABEATS": dep[1], "RBEATS": dep[2], "MAXJOBS": MAXJOBS, "MAXSTALL": dep[3],
            "HOLD_BEATS": int(hold), "HOLD_WBEATS": int(hold)}


_CHECKED = {}


def checked_layouts(decl, point, lgn, batch):
    """None, or why the declaration's layouts are not bijections at this job size (each size checked once)."""
    import json
    key = (json.dumps([decl.raw.get("data"), decl.raw.get("weights")], sort_keys=True), point["LGE"], point["LGR"],
           lgn, batch)
    if key not in _CHECKED:
        _CHECKED[key] = decl.check_layouts(point, lgn, batch)
    return _CHECKED[key]


def stimulus(d, point, job_list, decl, stall_words, dep=None, gseed=1):
    """The files of one run in `d` (`stimulus_files`), each job's layouts verified first (LayoutError: not a bijection
    at that size); `gseed` the seed of what unwritten result rows hold in this run. The run's facts (`info`), with the
    environment's run-time arguments (`plusargs`) and `gseed`."""
    for j in job_list:
        why = checked_layouts(decl, point, j["lgn"], j["batch"])
        if why:
            raise LayoutError(why)
    if len(job_list) > MAXJOBS:
        raise ValueError(f"a job list of {len(job_list)} jobs; the environment holds {MAXJOBS}")
    info = stimulus_files(d, point, job_list, decl, stall_words, dep[:3] if dep else None)
    info["gseed"] = int(gseed)
    info["plusargs"] = [f"+gseed={int(gseed)}"]
    return info


def judge(d, point, job_list, decl, info, events, memory=None):
    """What is wrong with one run (`check_trace` on its trace and its results dumps)."""
    return check_trace(point, job_list, decl, info, events, read_dumps(d, len(job_list)), memory, info.get("gseed"))


def held_of(events):
    """The run's most read beats due and not taken, or write slots due and not filled, at once (its last `H` line), or
    None without one."""
    run = [ev for ev in events if ev[0] == "H" and ev[2] < 0]
    return max(run[-1][3], run[-1][4]) if run else None


# ------------------------------------------------------------------------------------------------- the self-test
def _selftest():
    pt = {"LGE": 2, "LGR": 1, "LAT": 3}
    assert legal_point(pt) is None and legal_point(dict(pt, LGR=3)) and legal_point({"LGE": 7, "LGR": 6, "LAT": 25}) is None
    assert legal_point({"LGE": 7, "LGR": 7, "LAT": 25}) and lgr_points(2) == [0, 2] and lgr_points(7) == [0, 6]
    # words and beats round-trip; rows pad
    w = array.array("H", range(1, 13))
    assert words_of(beats_of(w, 4), 4) == w and beats_of(w, 4)[0] == 1 | 2 << 16 | 3 << 32 | 4 << 48
    assert pad_rows([1, 2, 3], 1) == [1, 2, 3, 0] and rows_of(5, 1) == 3
    # the data layout's image and decode
    X = [[10 * b + i for i in range(4)] for b in range(3)]
    for text in (None, "i*batch + b", "(i//e)*e*batch + b*e + i%e"):
        dl = DataLayout(text)
        assert dl.check(4, 3, 4, 2) is None
        assert dl.decode(dl.image(X, 4, 4, 2), 4, 3, 4, 2) == X
    assert DataLayout("i + b").check(4, 3, 4, 1)
    # the weights: the canonical formula is gemm's image; a where-segment's planes
    W = [[(7 * i + 3 * j) % 65536 - 32768 for j in range(8)] for i in range(8)]
    assert WeightLayout({"where": CANONICAL_WEIGHTS}).image(W, 3, 2, 0) == gemm.image(W, 3, 2, None)
    lay = {"segments": {"default": [{"level": 1, "terms": [[0, 0, 1], [1, 1, 1]], "bits": 17, "where": "j*h + i"}]}}
    wl = WeightLayout(lay)
    img = wl.image(W, 3, 2, 0)
    S = gemm.segment_matrix(W, {"level": 1, "terms": [[0, 0, 1], [1, 1, 1]]})
    words = words_of(img[:4], 4)
    assert all(words[j * 4 + i] == S[i][j] & 0xFFFF for i in range(4) for j in range(4))
    upper = img[4]
    assert all((upper >> (j * 4 + i)) & 1 == (S[i][j] >> 16) & 1 for i in range(4) for j in range(4)) and len(img) == 5
    # the declaration
    dcl, why = load_declare({"cycles": "n*batch + r", "data": "i*batch + b", "weights": None})
    assert why is None and dcl.cycles_at(pt, 3, 5, None) == 42
    assert load_declare({"cycles": "n", "abc_script": 7})[1] and load_declare({"cycles": "n", "x": 1})[1]
    assert load_declare({"cycles": "n", "abc_script": "strash"})[1] is None      # the check validates the script
    assert "data" in load_declare({"data": "i + mul"})[1]
    # the hold measure and the judge on a synthetic trace
    job = gemm.jobs(pt, 0, [(0, 2)], random.Random(1), random.Random(2))[0]
    dcl, _ = load_declare({})
    info = {"regions": [Regions(pt, job["lgn"], 2, len(dcl.weights.image(job["W"], 2, 2, 1)))]}
    Y = reference(job)
    res = beats_of(dcl.data.image(Y, 4, 4, 2), 4)
    ev = [("J", 5, 0), ("Q", 6, 1, 2, 0, 1), ("B", 10), ("B", 11), ("K", 13, 0), ("F", 80)]
    assert check_trace(pt, [job], dcl, info, ev, {0: res}) == []
    assert job_period(ev + [("J", 15, 1), ("K", 40, 1), ("J", 42, 2), ("K", 70, 2)]) == [27, 30]
    assert acceptance_to_done(ev) == [(0, 8)]
    assert held_of([("H", 13, 0, 1, 2), ("H", 80, -1, 1, 2)]) == 2 and held_of(ev) is None
    assert legal_job({"LGE": 7}, dict(job, lgn=12, batch=4100)) is None       # no store cap (gemm's is 2^17 segments)
    assert check_trace(pt, [job], dcl, info, ev[:2] + [("B", 8)] + ev[3:], {0: res})            # before its time
    assert check_trace(pt, [job], dcl, info, ev[:2] + [ev[2], ("K", 12, 0), ev[3]] + ev[4:], {0: res})  # done mid-burst
    print("oracle self-test: ok")


if __name__ == "__main__":
    _selftest()

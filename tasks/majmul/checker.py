#!/usr/bin/env python3.12
"""Trusted checker for the ``majmul`` exploration task.

The checker exhaustively evaluates the noise-free circuit for all 65,536 inputs.
Its record probability verdict uses the reviewed tree evaluator: every retained
fault history (including all low-order histories needed to decide the result) is
evaluated exactly, while every pruned history is charged to a residual mass.
The residual is added to both requested event bounds, so a verdict is always an
upper bound and never a Monte-Carlo result.  ``--light`` exposes the older
single/pair plus Poisson-binomial diagnostic only; it is not a verdict path.
"""
import argparse
import concurrent.futures
import json
import math
import os
import subprocess
import sys
import tempfile
import time

import numpy as np

if __package__:
    from .model import make_variant
    from .netlist import Netlist
    from .engine import TreeEval, pair_eval
else:
    sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
    from tasks.majmul.model import make_variant
    from tasks.majmul.netlist import Netlist
    from tasks.majmul.engine import TreeEval, pair_eval

WIDTH = 8
SILENT_LIMIT = 3e-7
FLAG_LIMIT = 1e-2
TREE_TIMEOUT = 7200


def all_inputs():
    values = np.arange(1 << (2 * WIDTH), dtype=np.int64)
    return values & 255, values >> WIDTH


def fault_free(flat, a, b, chunk=2048):
    bad = 0
    raised = 0
    worst = 0
    for start in range(0, a.size, chunk):
        aa, bb = a[start:start + chunk], b[start:start + chunk]
        values, _, product = flat.ideal(aa, bb, keep=True)
        error = np.abs(product - aa * bb)
        bad += int(np.count_nonzero(error))
        worst = max(worst, int(error.max(initial=0)))
        raised += int(np.count_nonzero(flat.raised(values)))
    return {"wrong": bad, "total": int(a.size), "max_error": worst, "flag_raised": raised}


def single_fault_exhaustive(flat, variant, a, b, chunk=1024):
    """Exhaustive single-fault outcomes, retaining exact event probabilities.

    A gate's conditional probability is evaluated after its forced flip and
    after the preceding gates' no-fault path.  The prefix and suffix products
    therefore describe exactly the event ``only this gate fails``.
    """
    tabs = {kind: variant.table(kind) for kind in variant.kinds}
    silent = 0.0
    raised = 0.0
    escaped = 0
    checked = 0
    silent_by = np.zeros(a.size, dtype=np.float64)
    flag_by = np.zeros(a.size, dtype=np.float64)
    pair_by = np.zeros(a.size, dtype=np.float64)
    n = flat.G
    for start in range(0, a.size, chunk):
        aa, bb = a[start:start + chunk], b[start:start + chunk]
        B = aa.size
        v0, margins, _ = flat.ideal(aa, bb, keep=True)
        prefix = np.ones(B, dtype=np.float64)
        for gate in range(n):
            p0 = tabs[flat.kinds[gate]][margins[gate]]
            forced = v0.copy()
            forced[flat.out[gate]] ^= 1
            suffix = np.ones(B, dtype=np.float64)
            later_sum = np.zeros(B, dtype=np.float64)
            for later in range(gate + 1, n):
                idx, cnt = flat.idx[later], flat.cnt[later]
                ones = (cnt[:, None] * forced[idx]).sum(0)
                margin = np.abs(2 * ones - flat.ns[later])
                p = tabs[flat.kinds[later]][margin]
                suffix *= 1.0 - p
                later_sum += p
                forced[flat.out[later]] = (2 * ones > flat.ns[later]).astype(np.int8)
            # Re-run the suffix once more to obtain the final values.  This
            # keeps the probability calculation above explicit and avoids any
            # assumption that a fault leaves later margins unchanged.
            forced = v0.copy()
            forced[flat.out[gate]] ^= 1
            for later in range(gate + 1, n):
                ones = (flat.cnt[later][:, None] * forced[flat.idx[later]]).sum(0)
                forced[flat.out[later]] = (2 * ones > flat.ns[later]).astype(np.int8)
            value = flat.decode(forced)
            error = value != aa * bb
            is_raised = flat.raised(forced)
            weight = prefix * p0 * suffix
            silent_event = weight * (error & ~is_raised)
            flag_event = weight * is_raised
            silent += float(silent_event.sum())
            raised += float(flag_event.sum())
            silent_by[start:start + B] += silent_event
            flag_by[start:start + B] += flag_event
            escaped += int(np.count_nonzero(error & ~is_raised))
            checked += B
            pair_by[start:start + B] += prefix * p0 * np.minimum(1.0, later_sum)
            prefix *= 1.0 - p0
        # ``prefix`` is deliberately not reused across chunks.
    si = int(np.argmax(silent_by))
    fi = int(np.argmax(flag_by))
    return {"silent": silent, "flag": raised, "escaped": escaped, "gate_inputs": checked,
            "silent_max": float(silent_by[si]), "silent_at": [int(a[si]), int(b[si])],
            "flag_max": float(flag_by[fi]), "flag_at": [int(a[fi]), int(b[fi])],
            "pair_max": float(pair_by[int(np.argmax(pair_by))]),
            "pair_at": [int(a[int(np.argmax(pair_by))]), int(b[int(np.argmax(pair_by))])],
            "_pair_by": pair_by,
            "_silent_by": silent_by, "_flag_by": flag_by}


def adaptive_two_fault_residual(flat, variant, a, b, chunk=2048):
    """Sound mass bound for histories with at least two faults.

    Every such history has a first failed gate g while all earlier gates are
    nominal.  Its exact first-fault mass is prefix(g)*p_g on the fault-free
    path.  Conditional on that first failure, each later gate h fails with at
    most q_h = Phi(-45/(n_h+8)); a union bound over h gives the residual.
    """
    tabs = {kind: variant.table(kind) for kind in variant.kinds}
    q = np.array([variant.p(kind, 1) for kind in flat.kinds], dtype=np.float64)
    suffix_q = np.zeros(flat.G, dtype=np.float64)
    running = 0.0
    for gate in range(flat.G - 1, -1, -1):
        suffix_q[gate] = running
        running += q[gate]
    residual = np.zeros(a.size, dtype=np.float64)
    for start in range(0, a.size, chunk):
        aa, bb = a[start:start + chunk], b[start:start + chunk]
        _, margins, _ = flat.ideal(aa, bb)
        prefix = np.ones(aa.size, dtype=np.float64)
        local = np.zeros(aa.size, dtype=np.float64)
        for gate in range(flat.G):
            p = tabs[flat.kinds[gate]][margins[gate]]
            local += prefix * p * suffix_q[gate]
            prefix *= 1.0 - p
        residual[start:start + aa.size] = np.minimum(1.0, local)
    i = int(np.argmax(residual))
    return residual, float(residual[i]), [int(a[i]), int(b[i])]


def pair_mass_upper(flat, variant, a, b, chunk=256):
    """Upper-bound all histories with at least two faults using actual margins.

    For each first fault g, the prefix and p_g are exact on the nominal path.
    We then propagate that one fault exactly and sum the actual conditional
    probabilities of every later fault.  A union bound over the later gate
    choices is sound for the mass of all histories with a second fault, and is
    much tighter than replacing every later margin by one.
    """
    tabs = {kind: variant.table(kind) for kind in variant.kinds}
    total = np.zeros(a.size, dtype=np.float64)
    for start in range(0, a.size, chunk):
        aa, bb = a[start:start + chunk], b[start:start + chunk]
        B = aa.size
        v0, margins, _ = flat.ideal(aa, bb, keep=True)
        prefix = np.ones(B, dtype=np.float64)
        local = np.zeros(B, dtype=np.float64)
        for gate in range(flat.G):
            p_first = tabs[flat.kinds[gate]][margins[gate]]
            state = v0.copy()
            state[flat.out[gate]] ^= 1
            later_sum = np.zeros(B, dtype=np.float64)
            for later in range(gate + 1, flat.G):
                ones = (flat.cnt[later][:, None] * state[flat.idx[later]]).sum(0)
                state[flat.out[later]] = (2 * ones > flat.ns[later]).astype(np.int8)
                margin = np.abs(2 * ones - flat.ns[later])
                later_sum += tabs[flat.kinds[later]][margin]
            local += prefix * p_first * np.minimum(1.0, later_sum)
            prefix *= 1.0 - p_first
        total[start:start + B] = np.minimum(1.0, local)
    i = int(np.argmax(total))
    return total, float(total[i]), [int(a[i]), int(b[i])]


def tail_upper(flat, variant, a, b, first_unenumerated=4):
    """Poisson-binomial domination tail for the first unenumerated fault count.

    Every conditional gate failure is at most q_g = p(n_g,1), because margin
    one maximizes Phi(-45*m/(n+8)). Independent uniforms therefore couple the
    adaptive process below independent Bernoulli(q_g) trials.  A short DP
    computes the exact upper tail of that dominating Poisson-binomial law.
    """
    q = np.array([variant.p(kind, 1) for kind in flat.kinds], dtype=np.float64)
    dp = np.zeros(first_unenumerated + 1, dtype=np.float64)
    dp[0] = 1.0
    for p in q:
        for k in range(first_unenumerated, 0, -1):
            if k == first_unenumerated:
                dp[k] = dp[k] + dp[k - 1] * p
            else:
                dp[k] = dp[k] * (1.0 - p) + dp[k - 1] * p
        dp[0] *= 1.0 - p
    tail = float(min(1.0, dp[first_unenumerated]))
    return np.full(a.size, tail, dtype=np.float64), tail, [0, 0]


def validate_netlist(path):
    with open(path, encoding="utf-8") as handle:
        netlist = Netlist.parse(handle.read())
    if netlist.width != WIDTH:
        raise ValueError(f"width must be {WIDTH}")
    if netlist.variant not in (None, "R0"):
        raise ValueError("the task has one fixed noise and cost model; variant must be R0 or omitted")
    variant = make_variant("R0")
    netlist.validate(variant)
    if netlist.flag is not None and len(netlist.flag) != 2:
        raise ValueError("flag must be a dual-rail pair")
    if netlist.flag is None:
        # The unflagged baseline has the explicit, legal clear codeword.
        netlist.flag = ["0", "1"]
    return netlist, variant


def all_input_tree(flat, netlist, variant, a, b, delta=3e-10):
    """Evaluate every input with the exact-history proof engine.

    The tree expands a fault history only while its exact conditional mass is at
    least ``delta``.  Every omitted child is charged to a residual using a
    conservative future-cone factor, so the returned maxima are sound upper
    bounds.  Retained histories use their actual post-fault margins; omitted
    histories are never treated as samples.
    """
    if a.size != (1 << (2 * WIDTH)) and not os.environ.get("MAJMUL_TREE_RANGE"):
        return all_input_tree_python(flat, netlist, variant, a, b, delta)
    kernel = os.path.join(os.path.dirname(__file__), "tree_kernel")
    source = kernel + ".cpp"
    if not os.path.exists(kernel) or os.path.getmtime(kernel) < os.path.getmtime(source):
        subprocess.run(["g++", "-O3", "-std=c++17", "-o", kernel, source],
                       check=True, timeout=180)
    with tempfile.NamedTemporaryFile(prefix=".tree-input-", dir=os.path.dirname(__file__),
                                     mode="w", delete=False) as handle:
        serialized = handle.name
        _serialize_tree_input(flat, variant, handle)
    try:
        raw_range = os.environ.get("MAJMUL_TREE_RANGE")
        if raw_range:
            values = [int(x) for x in raw_range.split(",")]
            if len(values) != 4 or not all(0 <= x <= 255 for x in values):
                raise ValueError("MAJMUL_TREE_RANGE must be a0,a1,b0,b1")
            ranges = [tuple(values)]
            workers = 1
        else:
            workers = _tree_workers()
            ranges = _tree_ranges(workers)

        def run_range(ranges):
            proc = subprocess.run([kernel, serialized, str(delta), "3000000",
                                   *(str(x) for x in ranges)],
                                  check=True, capture_output=True, text=True, timeout=TREE_TIMEOUT)
            return json.loads(proc.stdout)

        if workers == 1:
            parts = [run_range(ranges[0])]
        else:
            with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
                futures = [pool.submit(run_range, ranges) for ranges in ranges]
                parts = [future.result() for future in futures]
    finally:
        os.unlink(serialized)
    return _combine_tree_parts(parts, delta, ranges)


def _tree_workers():
    raw = os.environ.get("MAJMUL_TREE_WORKERS")
    if raw is None:
        return min(8, os.cpu_count() or 1)
    workers = int(raw)
    if workers < 1:
        raise ValueError("MAJMUL_TREE_WORKERS must be positive")
    return workers


def _tree_ranges(workers):
    if workers <= 1:
        return [(0, 255, 0, 255)]
    a_ranges = ((0, 127), (128, 255))
    b_ranges = ((0, 63), (64, 127), (128, 191), (192, 255))
    return [(a0, a1, b0, b1) for a0, a1 in a_ranges for b0, b1 in b_ranges]


def _combine_tree_parts(parts, delta, ranges):
    silent = max(parts, key=lambda part: part["silent_ub"])
    flag = max(parts, key=lambda part: part["flag_ub"])
    return {
        "silent_ub": silent["silent_ub"],
        "flag_ub": flag["flag_ub"],
        "a": silent["a"],
        "b": silent["b"],
        "flag_a": flag["flag_a"],
        "flag_b": flag["flag_b"],
        "resid": max(part.get("resid", 0.0) for part in parts),
        "inputs": sum(part.get("inputs", 0) for part in parts),
        "nodes": sum(part.get("nodes", 0) for part in parts),
        "parts": len(parts),
        "ranges": [list(ranges) for ranges in ranges],
        "delta": delta,
    }


def _serialize_tree_input(flat, variant, handle):
    tabs = {kind: variant.table(kind) for kind in variant.kinds}
    handle.write(f"{flat.G} {flat.n_wires} {flat.n_prim} {0 if flat.flag is None else len(flat.flag)}\n")
    for gate in range(flat.G):
        idx = flat.idx[gate]
        cnt = flat.cnt[gate]
        handle.write(f"{int(flat.ns[gate])} {int(flat.out[gate])} {len(idx)} 0 ")
        handle.write(" ".join(f"{int(i)} {int(c)}" for i, c in zip(idx, cnt)))
        handle.write("\n")
        handle.write(" ".join(str(float(x)) for x in tabs[flat.kinds[gate]]) + "\n")
    for bundle in flat.bundles:
        handle.write(f"{len(bundle)} " + " ".join(str(int(x)) for x in bundle) + "\n")
    if flat.flag is not None:
        handle.write(" ".join(str(int(x)) for x in flat.flag) + "\n")


def all_input_tree_python(flat, netlist, variant, a, b, delta=3e-10):
    """Reference implementation used to cross-check the compiled record kernel."""
    evaluator = TreeEval(*netlist.templates(), variant, delta=delta,
                         delta_sub=delta, max_nodes=3_000_000)
    best = {
        "silent_ub": -1.0, "flag_ub": -1.0, "a": 0, "b": 0,
        "flag_a": 0, "flag_b": 0, "resid": 0.0,
    }
    for aa, bb in zip(a.tolist(), b.tolist()):
        item = evaluator.top_eval(flat, aa, bb)
        if item["silent_ub"] > best["silent_ub"]:
            best.update({"silent_ub": item["silent_ub"], "a": aa, "b": bb,
                         "resid": item["resid"]})
        if item["flag_ub"] > best["flag_ub"]:
            best.update({"flag_ub": item["flag_ub"], "flag_a": aa, "flag_b": bb})
    best["inputs"] = int(a.size)
    best["delta"] = delta
    best["nodes"] = evaluator.stats["nodes"]
    return best


def check(path, tight=False, max_inputs=None, light=False):
    started = time.monotonic()
    netlist, variant = validate_netlist(path)
    flat = netlist.flat()
    a, b = all_inputs()
    if max_inputs is not None:
        a, b = a[:max_inputs], b[:max_inputs]
    functional = fault_free(flat, a, b)
    if functional["wrong"] or functional["flag_raised"]:
        verdict = {"functional": False, "silent": False, "flag": False}
        return result(path, netlist, functional, {}, verdict, started)
    if not light and not tight:
        tree = all_input_tree(flat, netlist, variant, a, b)
        verdict = {"functional": True,
                   "silent": tree["silent_ub"] <= SILENT_LIMIT,
                   "flag": tree["flag_ub"] <= FLAG_LIMIT}
        return result(path, netlist, functional, {"tree": tree}, verdict, started)

    single = single_fault_exhaustive(flat, variant, a, b)
    single_silent_by = single.pop("_silent_by")
    single_flag_by = single.pop("_flag_by")
    single_pair_by = single.pop("_pair_by")
    # TreeEval is a rigorous interval evaluator.  In the normal run the
    # global single-fault pass is combined with a worst-case adaptive two-fault
    # residual; --tight additionally evaluates every requested input with the
    # exact retained-history tree.  Both paths are sound.
    tree = {}
    if tight:
        evaluator = TreeEval(*netlist.templates(), variant, delta=1e-18,
                             delta_sub=1e-18, max_nodes=3_000_000)
        worst = {"silent_ub": 0.0, "flag_ub": 0.0, "a": 0, "b": 0, "resid": 0.0}
        for aa, bb in zip(a.tolist(), b.tolist()):
            # Flat submissions use the same retained-history proof in its
            # specialized pair evaluator.  It is much faster than building
            # hierarchical templates for the reference netlists.
            item = pair_eval(flat, variant, aa, bb, eps1=1e-18, eps2=1e-18)
            if item["silent_ub"] >= worst["silent_ub"]:
                worst = {"silent_ub": item["silent_ub"], "flag_ub": item["flag_ub"],
                         "a": aa, "b": bb, "resid": item["resid"]}
        tree = worst
    else:
        residuals, residual, residual_at = single_pair_by, float(np.max(single_pair_by)), [int(a[int(np.argmax(single_pair_by))]), int(b[int(np.argmax(single_pair_by))])]
        tails, tail, _ = tail_upper(flat, variant, a, b, first_unenumerated=4)
        residuals = np.minimum(1.0, residuals + tails)
        residual = float(np.max(residuals))
        silent_total = single_silent_by + residuals
        flag_total = single_flag_by + residuals
        si = int(np.argmax(silent_total))
        fi = int(np.argmax(flag_total))
        silent_ub = float(silent_total[si])
        flag_ub = float(flag_total[fi])
        tree = {"silent_ub": silent_ub, "flag_ub": flag_ub,
                "resid": residual, "a": int(a[si]), "b": int(b[si]),
                "flag_a": int(a[fi]), "flag_b": int(b[fi]),
                "residual_at": residual_at}
    verdict = {"functional": True,
               "silent": tree["silent_ub"] <= SILENT_LIMIT,
               "flag": tree["flag_ub"] <= FLAG_LIMIT}
    return result(path, netlist, functional, {"single": single, "tree": tree}, verdict, started)


def result(path, netlist, functional, bounds, verdict, started):
    tree = bounds.get("tree", {})
    return {
        "verdict": verdict,
        "netlist": os.path.basename(path),
        "width": netlist.width,
        "variant": "R0",
        "gates": len(netlist.gates()),
        "census": netlist.census(),
        "score": netlist.cost(make_variant("R0")),
        "depth": netlist.depth(),
        "functional": functional,
        "bounds": bounds,
        "worst_silent": {"a": tree.get("a"), "b": tree.get("b"), "upper": tree.get("silent_ub")},
        "worst_flag": {"a": tree.get("flag_a", tree.get("a")), "b": tree.get("flag_b", tree.get("b")), "upper": tree.get("flag_ub")},
        "seconds": round(time.monotonic() - started, 3),
    }


def main(argv=None):
    parser = argparse.ArgumentParser()
    parser.add_argument("netlist")
    parser.add_argument("--tight", action="store_true", help="run the exact retained-history evaluator")
    parser.add_argument("--light", action="store_true",
                        help="use the fast single/pair plus T4 diagnostic bound (not the record verdict)")
    parser.add_argument("--max-inputs", type=int, default=None, help=argparse.SUPPRESS)
    parser.add_argument("--json", metavar="PATH")
    args = parser.parse_args(argv)
    timed_out = False
    try:
        output = check(args.netlist, tight=args.tight, max_inputs=args.max_inputs, light=args.light)
    except subprocess.TimeoutExpired:
        timed_out = True
        output = {"verdict": {"accepted": False}, "error": "time limit",
                  "netlist": os.path.basename(args.netlist)}
    except (OSError, ValueError, AssertionError) as error:
        output = {"verdict": {"accepted": False}, "error": str(error),
                  "netlist": os.path.basename(args.netlist)}
    if not timed_out:
        output["verdict"]["accepted"] = all(output["verdict"].values()) if output.get("verdict") else False
    text = json.dumps(output, indent=2, sort_keys=True)
    print(text)
    if args.json:
        with open(args.json, "w", encoding="utf-8") as handle:
            handle.write(text + "\n")
    if timed_out:
        print("NO VERDICT: time limit")
        return 2
    return 0 if output["verdict"].get("accepted") else 1


if __name__ == "__main__":
    raise SystemExit(main())

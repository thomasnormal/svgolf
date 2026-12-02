#!/usr/bin/env python3.12
"""A bounded, repeatable search for an exploration entry's ABC script (score/abc_script.py), from the allowed
commands only: how par's declared script was found (decided 2026-12-01: par is re-scored at its best script when the
rule lands). Anyone may run it on any entry; searching scripts is allowed.

    python3.12 score/abc_search.py tasks/gemm tasks/gemm/reference/par.sv tasks/gemm/reference/par.json \\
        --screen gemm_cell,gemm_row,gemm_scale --seed 1 --random 24 --climb 36 --top 4 --out DIR [--jobs 4]

THE BUDGET, all of it fixed by the command line (the task README states par's):
  candidates  first the pinned script (absent: the baseline, not a declared script), the five profiles of the
              2026-11-30 study in the declared form (today's script without its two sequential commands, `dc2 -l`
              for `dc2`, no `dc2`, resyn2's commands in its place, SOP balancing before the mapping: PROFILES) and
              PRIOR (scripts found before: for another entry's cell, and this search's first result on par, both
              2026-12-01); then RANDOM random scripts (`strash`, one to eight UNITS, one of the TAILS) and CLIMB
              hill-climbing steps from the best so far (insert, delete, replace or swap a unit, or change the tail; a
              step is kept only if strictly better). Every candidate is
              checked by abc_script.parse, and one already scored is drawn again. The random source is
              random.Random(SEED): the run repeats exactly, because every module is synthesized in a Yosys of its own
              (score/hier.py), so its netlist is a function of its text and the script.
  screen      every candidate is scored with the modules --screen names synthesized under it and every other module
              held at its netlist under the pinned script: the composed score of that mixture, exactly as
              score/hier.py composes it (area x cycles x the effective period; cycles from the declaration's formula
              at that period, LAT included).
  exact       the TOP best of the screen are scored with every module under the script; the best of them, if it
              beats the pinned script's exact score, is the result.
The modules are taken from the design's canonical RTLIL at the scored parameters at the declaration's period (else
T_BEAT): a design whose text reads LAT may map differently at another LAT, which the check then measures.
Output: DIR/search.tsv (every candidate: phase, index, origin, score mm2*ms, area um2, period ps, slowest module,
script) and DIR/best.json. No equivalence check here (the scored run checks every module of the result).
"""
import argparse
import concurrent.futures
import json
import os
import random
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
SVGOLF = os.path.dirname(HERE)
for _p in (HERE, os.path.join(SVGOLF, "check")):
    if _p not in sys.path:
        sys.path.insert(0, _p)
import abc_script  # noqa: E402
import explore  # noqa: E402
import hier  # noqa: E402
import score  # noqa: E402

FRX = "&get -n; &fraig -x; &put"
RESYN2 = ["balance", "rewrite", "refactor", "balance", "rewrite", "rewrite -z", "balance", "refactor -z",
          "rewrite -z", "balance"]
UNITS = ["balance", "balance -l", "balance -x", "rewrite", "rewrite -z", "rewrite -l", "rewrite -l -z", "refactor",
         "refactor -z", "refactor -l", "refactor -N 12", "resub", "resub -z", "resub -K 10", "resub -K 12 -N 2",
         "resub -l", "dc2", "dc2 -l", "dc2 -b", "drw", "drw -z", "drf", "drf -z",
         FRX, "&get -n; &b; &put", "&get -n; &b -d; &put", "&get -n; &syn2; &put", "&get -n; &dc2; &put",
         "&get -n; &st; &if -g; &st; &put", "&get -n; &sopb; &put", "&get -n; &dsdb; &put"]
TAILS = {"dch-f": "strash; &get -n; &dch -f", "dch": "strash; &get -n; &dch", "plain": "strash; &get -n",
         "ifg": "strash; &get -n; &st; &if -g; &st; &dch -f"}
PROFILES = {"today": ([FRX, "dc2"], "dch-f"), "dc2l": ([FRX, "dc2 -l"], "dch-f"), "nodc2": ([FRX], "dch-f"),
            "resyn2": ([FRX] + RESYN2, "dch-f"), "ifg": ([FRX], "ifg")}
# scripts found before: one for another entry's cell (2026-12-01), and the result of this search's first run, on par
# before the memory rule (2026-12-01: par's cycles at a fast clock rose with the rule, which changed the climb's path)
PRIOR = {"prior": (["rewrite -z", "rewrite -l", "balance"], "ifg"),
         "first": (["rewrite -z", "refactor", "balance"], "ifg")}


def render(units, tail):
    """The script of `units` and `tail` in canonical form, or None when it breaks a rule (a climb that grew past the
    caps)."""
    try:
        return abc_script.canonical("; ".join(["strash"] + list(units) + [TAILS[tail]]))
    except abc_script.ScriptError:
        return None


class Search:
    def __init__(self, args):
        self.a = args
        with open(os.path.join(args.task, "task.json")) as fh:
            self.task = json.load(fh)
        oracle = explore.load_oracle(args.task, self.task)
        self.declare, why = explore.load_declare(args.declare, oracle)
        if self.declare is None:
            raise SystemExit(f"abc_search: {why}")
        self.yosys = score.yosys_bin()
        self.work = os.path.abspath(args.out)
        os.makedirs(self.work, exist_ok=True)
        p0 = self.declare.get("period_ps") or explore.notional_period(self.task)
        self.params = explore.scored_params(self.task, p0)
        self.top = self.task["top"]
        self.mods = self.canonical()
        names = {hier.show(n.lstrip("\\")): n for n, _ in self.mods}
        self.screen = [names[m] for m in args.screen.split(",")] if args.screen else [n for n, _ in self.mods]
        self.nets = {}                     # (module, script or None) -> netlist text
        self.weigh = {}                    # hier.compose's cache
        self.seen = {}                     # script (canonical; None: pinned) -> (score, row)
        self.tsv = os.path.join(self.work, "search.tsv")
        with open(self.tsv, "w") as fh:
            fh.write("phase\tindex\torigin\tscore_mm2ms\tarea_um2\tperiod_ps\tslowest\tscript\n")
        self.k = 0

    def canonical(self):
        d = os.path.join(self.work, "canon")
        os.makedirs(d, exist_ok=True)
        table, _ = hier.sram_table()
        lib = os.path.join(d, "sram_blackbox.sv")
        with open(lib, "w") as fh:
            fh.write(hier.sram_blackboxes(table))
        read, _ = score.gate_sources([self.a.sv], d)
        il = os.path.join(d, "canon.il")
        score.run_yosys(self.yosys, score.render_canon(read + [lib], self.top, self.params, il, hier.CANON_HIER), d,
                        "canon", read + [lib])
        with open(il) as fh:
            return hier.module_texts(fh.read())

    def netlists(self, script, which):
        """The netlists of the modules `which` under `script` (None: pinned), synthesized `--jobs` at once."""
        todo = [(n, t) for n, t in self.mods if n in which and (n, script) not in self.nets]
        tag = "pinned" if script is None else abc_script.sha256(script)[:12]

        def one(k):
            n, t = todo[k]
            d = os.path.join(self.work, "m", tag, f"{k:03d}")
            text, _, _ = hier.synth_module(self.yosys, n, t, d, script)
            return n, text
        with concurrent.futures.ThreadPoolExecutor(max_workers=self.a.jobs) as pool:
            for n, text in pool.map(one, sorted(range(len(todo)), key=lambda k: -len(todo[k][1]))):
                self.nets[(n, script)] = text

    def evaluate(self, script, exact, phase, origin):
        which = {n for n, _ in self.mods} if exact else set(self.screen)
        self.netlists(None, {n for n, _ in self.mods})
        try:
            self.netlists(script, which)
        except hier.HierError as e:
            self.log(phase, origin, None, None, script, str(e)[:200])
            return None
        text = "\n".join(self.nets[(n, script if n in which else None)] for n, _ in self.mods)
        cols = hier.compose(text, self.top, check_rule=exact, cache=self.weigh)
        period = max(self.declare.get("period_ps") or 0, cols["module_period_ps"])
        job = self.task["scoring"]["job"]
        cycles = explore.cycles_at(self.declare, explore.scored_params(self.task, period), job["lgn"], job["batch"],
                                   explore.scored_memory(self.task, period))
        value = cols["area_e5um2"] * cycles * period
        row = {"area_um2": cols["area_um2"], "period_ps": period, "slowest": cols["slowest_module"],
               "cycles": cycles, "mm2ms": value / 1e5 / 1e6 / 1e9}
        self.log(phase, origin, value, row, script)
        return value

    def log(self, phase, origin, value, row, script, error=None):
        self.k += 1
        with open(self.tsv, "a") as fh:
            fh.write(f"{phase}\t{self.k}\t{origin}\t"
                     + (f"{row['mm2ms']:.6f}\t{row['area_um2']:.5f}\t{row['period_ps']}\t{row['slowest']}"
                        if row else f"refused\t\t\t{error}")
                     + f"\t{script if script is not None else '(pinned)'}\n")
        print(f"{phase} {self.k} {origin}: " + (f"{row['mm2ms']:.4f} mm2*ms ({row['period_ps']} ps, {row['slowest']})"
                                                 if row else f"refused: {error}"), file=sys.stderr, flush=True)

    def screen_score(self, script, origin, phase="screen"):
        if script not in self.seen:
            self.seen[script] = self.evaluate(script, False, phase, origin)
        return self.seen[script]

    def random_script(self, rng):
        units = [rng.choice(UNITS) for _ in range(rng.randint(1, 8))]
        return units, rng.choice(sorted(TAILS))

    def mutate(self, rng, units, tail):
        units = list(units)
        op = rng.choice(["insert", "delete", "replace", "swap", "tail"])
        if op == "insert" or not units:
            units.insert(rng.randint(0, len(units)), rng.choice(UNITS))
        elif op == "delete":
            del units[rng.randrange(len(units))]
        elif op == "replace":
            units[rng.randrange(len(units))] = rng.choice(UNITS)
        elif op == "swap" and len(units) > 1:
            i, j = rng.sample(range(len(units)), 2)
            units[i], units[j] = units[j], units[i]
        else:
            tail = rng.choice(sorted(t for t in TAILS if t != tail))
        return units, tail

    def run(self):
        a, rng = self.a, random.Random(self.a.seed)
        t0 = time.time()
        pinned = self.screen_score(None, "pinned")
        best = None                                      # (score, units, tail)
        for name, (units, tail) in {**PROFILES, **PRIOR}.items():
            v = self.screen_score(render(units, tail), name)
            if v is not None and (best is None or v < best[0]):
                best = (v, units, tail)
        for _ in range(a.random):
            for _try in range(50):
                units, tail = self.random_script(rng)
                s = render(units, tail)
                if s is not None and s not in self.seen:
                    break
            v = self.screen_score(s, "random")
            if v is not None and v < best[0]:
                best = (v, units, tail)
        for _ in range(a.climb):
            for _try in range(50):
                units, tail = self.mutate(rng, best[1], best[2])
                s = render(units, tail)
                if s is not None and s not in self.seen:
                    break
            if s is None:
                continue
            v = self.screen_score(s, "climb")
            if v is not None and v < best[0]:
                best = (v, units, tail)
        ranked = sorted((v, s) for s, v in self.seen.items() if v is not None and s is not None)[:a.top]
        exact = {None: self.evaluate(None, True, "exact", "pinned")}
        for v, s in ranked:
            exact[s] = self.evaluate(s, True, "exact", "screen")
        win = min((v, s) for s, v in exact.items() if v is not None and s is not None)
        out = {"script": win[1] if win[0] < exact[None] else None, "score_e5um2_cycles_ps": win[0],
               "pinned_score_e5um2_cycles_ps": exact[None], "screen": [hier.show(n.lstrip("\\")) for n in self.screen],
               "seed": a.seed, "random": a.random, "climb": a.climb, "top": a.top, "params": self.params,
               "evaluations": self.k, "seconds": round(time.time() - t0, 1), "pinned_screen": pinned}
        with open(os.path.join(self.work, "best.json"), "w") as fh:
            json.dump(out, fh, indent=1)
        print(json.dumps(out, indent=1))
        return 0


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("task")
    ap.add_argument("sv")
    ap.add_argument("declare")
    ap.add_argument("--screen", help="the modules synthesized under every candidate (comma-separated; default all)")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--random", type=int, default=24)
    ap.add_argument("--climb", type=int, default=36)
    ap.add_argument("--top", type=int, default=4)
    ap.add_argument("--jobs", type=int, default=hier.hier_jobs())
    ap.add_argument("--out", required=True)
    args = ap.parse_args(argv)
    return Search(args).run()


if __name__ == "__main__":
    sys.exit(main())

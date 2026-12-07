# `majmul`: a noisy-majority multiplier

Build an 8-bit by 8-bit unsigned multiplier using only odd majority gates. The 16 product
bits are emitted as majority bundles, and a dual-rail flag reports whether the computation is
trusted. Every gate can fail independently, so a good design uses redundancy and a checker rather
than relying on a noise-free simulation.

For a gate of arity `n`, let `m` be its actual input vote margin, the absolute difference between
the number of one votes and zero votes. Its independent output-failure probability is

$$
p(n,m)=\Phi\!\left(-\frac{45m}{n+8}\right),
$$

where `Phi` is the standard normal cumulative distribution function. The constants 45 and 8 are
the task's fixed noise-law calibration, not design parameters. Margins are recomputed after each
earlier fault, so the checker uses the conditional probability for the state it reaches.

The requirements are evaluated over the product probability space of the independent gate-failure
coin flips, separately for every one of the 65,536 unsigned input pairs `(a,b)` (not as an average
over inputs):

* the probability of a wrong product while the flag is clear is at most `3e-7`;
* the probability that the dual-rail flag is raised is at most `1%`.

For a concrete MAJ3 example with inputs `(1,1,0)`, `m=1` and `n=3`, so
`p(3,1)=Phi(-45/11)=2.15e-5` to three significant digits.

## Start here

### Set up (once)

Use Python 3.12 and run the checker from this directory; the checker is exhaustive over all 65,536 input
pairs and does not need network access. The first run automatically compiles `tree_kernel.cpp`, so a C++17
compiler (`g++` or equivalent) is also required; later runs reuse that binary while its source is unchanged.
The reference timings below were measured on the rating host under its normal reference load (the load average was not
recorded): roughly 6–50 minutes for PASS references, while larger failing examples take hours. A loaded server can be
much slower. For reproducibility, a fresh checkout of this revision began its first `par` check on the same host at
load average `157.90` on 2026-12-07 UTC and produced no result in 120 seconds; the run was stopped by that observation
limit, before the checker's own limit. Another run of `dadda_maj5_hybrid` on a server reported at load about 200 did
not finish in 3,000 seconds. Treat those observations as timing warnings, not verdicts.

Write a plain-text netlist in the format below and run `python3.12 checker.py DESIGN.net` from
this directory. For a full result with a useful final line, run:

```bash
python3.12 checker.py reference/par.net --json par-result.json >/dev/null && python3.12 -c 'import json; r=json.load(open("par-result.json")); v=r["verdict"]; print("accepted={} score={} silent_ub={} flag_ub={}".format(v["accepted"], r["score"], r["worst_silent"]["upper"], r["worst_flag"]["upper"]))'
```

The expected final output line for the checked `par` reference is
`accepted=True score=3915 silent_ub=4.1055862102841733e-13 flag_ub=4.1055862102841733e-13`.
For quick iteration, use the checker’s `--max-inputs N` smoke-check option, then run the full 65,536-input
check before treating a result as a verdict. `MAJ3`, `MAJ5`, `MAJ7`, `MAJ9`, and `MAJ15` are the only gates. Primary
bits and their complements (`a0` and `~a0`) are free dual-rail inputs; constants `0` and `1` are
free votes. A repeated input such as `x*3` contributes three votes.

Each product line is an odd-sized bundle. The reader takes a noise-free majority over the listed
wires to obtain that product bit; the output votes and this final read are not scored because the
task grants the decoder/read operation for free, while every majority-gate vote is scored. The
flag is a pair `flag = E Z`; the only clear codeword is `(E,Z) = (0,1)`. A missing flag line is
treated as that constant clear pair, which is useful for the unprotected baseline but cannot hide
an error. Flag wires are read noiselessly after the noisy gates because the flag is the decoder's
side-channel decision, not another gate: only gate failures are in the probability model, and the
two final flag reads are free.

The score is the sum of gate arities; depth breaks ties. The all-input-checker PASS references in `reference/`
show the uniform-MAJ9 baseline, a simple flagged construction, a Dadda-style MAJ5 hybrid, and a
balanced MAJ5 array. Failed all-input-checker examples are kept under `tests/failing/` with the
requirement each one misses.

| reference | full-check time on the rating host |
|---|---:|
| `par` | 373.461 s (6.2 min) |
| `simple_flagged` | 395.610 s (6.6 min) |
| `dadda_maj5_hybrid` | 722.996 s (12.0 min) |
| `balanced_maj5_array` | 3,152.585 s (52.5 min) |

The six retained failing examples took about 20,961–27,995 s (5.8–7.8 hours) on that host.

## Scoring

The score is the sum of the majority-gate arities, in votes; lower is better, and longest gate depth breaks ties. The
exploration board shows votes and depth for the PASS reference netlists.

## What the check does not show

For every one of the 65,536 input pairs, the checker computes a guaranteed upper bound on each
probability, without sampling, and a design passes when both bounds are under the limits. The
bound can have slack from omitted fault histories: expansion stops at `delta = 3e-10`, but total
slack is design- and input-dependent, so a design can be rejected even when its true probability
is under a limit. The checker program itself has no Lean proof yet. Entries
on this developing exploration board remain unproved and may be re-scored when the task or checker changes.

## Netlist format

```text
width 8
variant R0
g0 = MAJ3 0 a0 b0
...
out 0 = g0 g1 g2
...
out 15 = g15 g16 g17
flag = error_wire clear_wire
```

Statements are topologically ordered. Gate names are unique identifiers; combinational loops,
undriven wires, unlisted gate sizes, NOT gates, and malformed bundles are refused.

If the full run exceeds the checker time limit, it prints `NO VERDICT: time limit` and exits with status 2;
this is not a pass or a rejection. Retry on a less-loaded machine, or use `--max-inputs N` while iterating and
then rerun the full command before submitting. A timeout may leave no JSON verdict beyond the error record, so do
not treat a partial output as a score.

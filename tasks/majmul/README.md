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

Use the pinned Python environment and run the checker from this directory; the checker is exhaustive over all
65,536 input pairs and does not need network access.

Write a plain-text netlist in the format below and run `python3.12 checker.py DESIGN.net` from
this directory. The checker evaluates all 65,536 input pairs and reports a sound interval for both
probability requirements. `MAJ3`, `MAJ5`, `MAJ7`, `MAJ9`, and `MAJ15` are the only gates. Primary
bits and their complements (`a0` and `~a0`) are free dual-rail inputs; constants `0` and `1` are
free votes. A repeated input such as `x*3` contributes three votes.

Each product line is an odd-sized bundle. The bundle's perfect majority is the output bit. The
flag is a pair `flag = E Z`; the only clear codeword is `(E,Z) = (0,1)`. A missing flag line is
treated as that constant clear pair, which is useful for the unprotected baseline but cannot hide
an error. Flag wires are read noiselessly after the noisy gates.

The score is the sum of gate arities; depth breaks ties. The exact-PASS references in `reference/`
show the uniform-MAJ9 baseline, a simple flagged construction, a Dadda-style MAJ5 hybrid, and a
balanced MAJ5 array. Failed exact-checker examples are kept under `tests/failing/` with the
requirement each one misses.

## Scoring

The score is the sum of the majority-gate arities, in votes; lower is better, and longest gate depth breaks ties. The
exploration board shows votes and depth for the exact-PASS reference netlists.

## What the check does not show

The checker computes the stated probability upper bounds exactly for every input pair; it does not
use sampling or an average-case estimate. The checker program itself has no Lean proof yet. Entries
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

Build an 8-bit by 8-bit unsigned multiplier from `MAJ3`, `MAJ5`, `MAJ7`, `MAJ9`, and `MAJ15` gates.
Every gate is independently noisy, so the design must use redundancy and may raise a dual-rail flag.

For a gate with arity `n` and actual vote margin `m`, the independent output-failure probability is

$$
p(n,m)=\Phi\!\left(-\frac{45m}{n+8}\right).
$$

Here `m` is the absolute difference between one and zero votes, `n` is the number of votes, and
`Phi` is the standard normal cumulative distribution function. The constants 45 and 8 are fixed
calibration constants of the task's noise law. For example, a MAJ3 receiving `(1,1,0)` has `m=1`
and fails with `Phi(-45/11)=2.15e-5` (three significant digits).

The probability space is the product space of independent gate-failure coin flips, with each gate's
conditional probability recomputed after earlier faults. For every one of the 65,536 input pairs
`(a,b)`, not merely on average, the checker requires a wrong product with a clear flag to have
probability at most `3e-7`, and a raised flag to have probability at most `1%`.

The noise-free plain multiplier costs 1,305. The uniform-`MAJ9` `par` baseline costs 3,915,
and the lowest-cost reference that passes the all-input probability-bound checker costs 2,622.

The exploration board is under development while the task receives its first review. The interface,
checker, rules, and reference set may still change; entries are re-scored when checker or task rules
change. The local checker and complete rules are available from the buttons above, and the reference
files are downloadable so a player can reproduce the baseline measurements without network access.
For every one of the 65,536 input pairs, the local checker computes a guaranteed upper bound on each
probability without sampling. A design passes when both bounds are under the limits; omitted fault
histories add a residual, so the bound has design- and input-dependent slack rather than a fixed
`delta` amount. The checker program itself has no Lean proof yet.

# `majmul` rules

## Circuit

The submission is a topologically ordered text netlist with `width 8`. It may contain only
`MAJ-n` gates for `n` in `{3,5,7,9,15}`. A gate has exactly `n` votes, counting repeated wires.
Its output is the strict majority of its votes. Constants `0` and `1`, each primary bit, and each
primary complement are free; there is no NOT gate and no other primitive. Fan-out is unlimited.

This also rules out a disguised NOT: strict majority is monotone in every input (changing one vote
from 0 to 1 cannot change the majority from 1 to 0), and composition preserves monotonicity.
Repeating a wire or padding with a constant changes a threshold but never reverses it. A gate name
starting with `~` is therefore rejected rather than interpreted as an inverter.

The 16 product outputs are odd-sized wire bundles. The reader takes a noise-free majority over
each listed bundle to obtain the corresponding product bit. Those output votes and the final
majority reads are free decoder operations, so they are not included in the score; only majority
gates in the submitted netlist are scored. A submission may name a dual-rail flag with `flag = E Z`; the pair `(0,1)` means
**clear**, and every other pair means **raised**. If the line is omitted, the checker uses the
constant clear pair `(0,1)`, so a design without flag logic is still well-defined.

The checker reads `E` and `Z` noiselessly after the gates because the flag is the decoder's
side-channel decision. The probability model contains only independent gate failures; these two
final reads are free and cannot add another failure event.

## Noise law

For a gate of arity `n`, let `m = |ones - zeros|` be its actual input vote margin. Each gate use
fails independently, and its output is inverted with probability

\[
  p(n,m)=\Phi\!\left(-\frac{45m}{n+8}\right),
\]

where `Phi` is the standard normal CDF. The checker evaluates `Phi` with the correctly rounded
double-precision complementary-error-function formula `0.5*erfc(x/sqrt(2))`; no sampled estimate
is used for a verdict. Gate probabilities are evaluated in the state produced by earlier faults,
so a changed margin changes later probabilities.

## Requirements

For every pair of unsigned 8-bit inputs `(a,b)`, the checker requires the noise-free product to be
exact and proves sound upper bounds for

* `P(product wrong and flag clear) <= 3e-7`, and
* `P(flag raised) <= 0.01`.

“For every input” means all 65,536 pairs, not a random subset. The record checker evaluates every
pair independently with adaptive history enumeration. A history is a set of forced gate failures in
topological order. Given a retained history, the evaluator propagates the circuit exactly,
recomputes each later gate's margin after earlier flips, and multiplies the corresponding
conditional failure or no-failure factors. No fault-free margin is substituted for a retained
history. Its exact leaf probability is the history weight multiplied by the no-failure factors for
every later gate.

For sound pruning, a child history is expanded only when its exact conditional mass is at least
`delta = 3e-10`. If it is smaller, its complete mass is added to a residual instead of being
discarded. The residual is multiplied only by a safe upper bound on the chance that later faults in
the product or flag cone can change the event; when the current event is already possible, the
factor is conservatively one. The omitted children are disjoint conditional branches, so their
weighted masses remain an upper bound on every event they could produce. Every retained leaf is
classified by the exact product and flag wires; adding the residual to both requested event bounds
therefore gives a proved upper bound. This is adaptive exact enumeration plus a proved residual,
not an assertion that every triple is enumerated.

As an independent domination fact, if a further tail is needed, put
`q_g = Phi(-45/(n_g+8))`. Margin one maximizes a gate's failure probability, so adaptive gate
failures are dominated by independent Bernoulli variables with probabilities `q_g`; a short
Poisson-binomial dynamic program computes the corresponding four-fault tail. The `--light` command
line mode reports the older single/pair plus this tail diagnostic for quick exploration only and
is not the checker verdict. Neither path samples executions or uses a confidence interval.

## Score and refusals

The score is `sum(n)` over all gates. Longest gate path is reported and breaks equal scores.
The checker refuses a wrong arity, an unlisted gate, NOT syntax, a duplicate or undriven wire, a
combinational loop, an even or missing product bundle, a malformed flag, or a noise-free mismatch.
It also refuses a flag that is raised in the fault-free circuit. A constant-clear flag is legal but
offers no protection; it is included to make the unflagged reference precise.

The checker is trusted code for this exploration task. Its probability result is a guaranteed upper
bound from exact retained-history evaluation plus residual mass, never a Monte-Carlo estimate or
confidence interval.

# gemm2 handoff report

The task is ready for maintainer review as an exploration task. The public index keeps `gemm2` hidden; the local strict
site build renders its page and the board verifier accepts the two scored entries (`par` and `fip`). The generated mirror
is present and its formula/oracle/reference tests pass, but it has no independent rating record yet.

## Representative shapes

These are declared-cycle measurements from the checked formulas at `LGE = 7`, `LGR = 5`, with each design's recorded
period and the task memory timing (`T_LAT = 40,000 ps`, `T_BEAT = 1,875 ps`). They are not additional score records.

| job shape `(N, batch)` | par (1,052 ps) | fip (1,862 ps) | mirror (1,052 ps) |
| --- | ---: | ---: | ---: |
| `(128, 1)` | 738 | 478 | 738 |
| `(256, 2)` | 1,810 | 1,080 | 1,810 |
| `(4,096, 4,096)` | 4,882,714 | 4,727,426 | 4,882,714 |

The scored records are `par = 25.75 mm²·ms` and `fip = 29.53 mm²·ms`; the mirror is deliberately unscored rather than
inventing a number from the identical generated text.

## Open decisions

- Whether the mirror should receive a separate rating run and board entry, or remain a source-level symmetry reference.
- Whether training's forward, transposed-weight backward, and weight-sized gradient products should become named job
  shapes in a later task revision; the current checker is general in `(N, batch)` but the board records inference jobs.
- Whether a future rating host that cannot sustain the measured simulation rate may use the proposed `batch = 2,048`
  fallback; it must be approved before changing the scored job.

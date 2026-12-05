# Maintainer reference ports

The withdrawn maintainer references were regenerated from `gen_strassen.py` at the public baseline identified in the
lane inbox and wrapped by `gen_strassen_stores.py`. The wrapper keeps the legacy arithmetic and weight layout, maps
activation reads to the current read-only store, and maps result FIFO output to the current write-only store.

The wrappers compile through Verilator lint and the declarations load. A one-point, one-seed simulation also reaches
results for all three designs. The full cheap check is the acceptance gate for publishing, so none is listed on the
board:

- **s1 — NOT-PORTED:** the full randomized cheap check timed out before all jobs reached `job_done`; the store adapter's
  read/output sequencing needs a design-specific fix rather than a score.
- **s2 — NOT-PORTED:** the full cheap check reached the cycle stage, but the measured store-interface timing differs from
  the inherited streamed-interface formula (for example, at `N = 8`, `batch = 11`, `E = 4`, declared 205 versus
  measured 206 cycles).
- **s2s — NOT-PORTED:** the same timing incompatibility (for example, at `N = 8`, `batch = 2`, `E = 4`, declared 172
  versus measured 171 cycles).

No scored run was started for a design that failed the cheap check. The generated sources remain available for a future
maintainer to repair; their task entries are intentionally absent so the public board contains numbers only from accepted
result files.

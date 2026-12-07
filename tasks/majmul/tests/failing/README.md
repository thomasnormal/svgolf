# All-input-checker failing examples

These six named examples are retained as regression fixtures, not board entries. Each was evaluated
by the all-input history checker for all 65,536 input pairs; the silent wrong-product upper bound is over
the required `3e-7` limit in every case. Their flag-raised upper bounds remain below `0.01`, but that
does not repair the missed silent-product requirement.

| file stem | score | missed requirement | silent upper bound |
|---|---:|---|---:|
| `best_2388` | 2,388 | silent wrong product ≤ `3e-7` | `3.1692088354617085e-7` |
| `ablation_2184` | 2,184 | silent wrong product ≤ `3e-7` | `3.692299552000278e-7` |
| `ablation_2163` | 2,163 | silent wrong product ≤ `3e-7` | `3.532740059913242e-7` |
| `ha_early_1977` | 1,977 | silent wrong product ≤ `3e-7` | `3.275982619051723e-7` |
| `pure3m3_1911` | 1,911 | silent wrong product ≤ `3e-7` | `3.3784385260998136e-7` |
| `best_known` | 1,890 | silent wrong product ≤ `3e-7` | `3.386309006348353e-7` |

The probability-bound verdict table is in `tasks/majmul/reference/VERDICTS.md`.

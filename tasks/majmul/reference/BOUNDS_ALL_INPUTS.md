# `majmul` all-input checker table

This table records checker-owned all-input runs for all ten reviewed designs; no sampled estimate is retained. Full rows use the compiled adaptive history evaluator (`delta = 3e-10`) and return guaranteed upper bounds; the omitted-history residual contributes design- and input-dependent slack. Light rows run all 65,536 inputs through the checker’s sound single/pair plus Poisson-binomial diagnostic and are labeled separately because `--light` is not the normal record path. Their FAIL bounds are conservative checker rejections, not Monte-Carlo results.

| design | score | mode | verdict | seconds | worst silent `(a,b)` / upper | worst flag `(a,b)` / upper |
|---|---:|---|---|---:|---|---|
| uniform MAJ9 baseline (`par`) | 3915 | bounds | **PASS** | 373.461 | `(169,255)` / `4.10558621e-13` | `(169,255)` / `4.10558621e-13` |
| simple flagged array (`simple_flagged`) | 3966 | bounds | **PASS** | 395.610 | `(160,171)` / `1.4681309e-08` | `(223,203)` / `0.00154583216` |
| Dadda MAJ5 hybrid (`dadda_maj5_hybrid`) | 3621 | bounds | **PASS** | 722.996 | `(255,141)` / `2.14100545e-07` | `(150,255)` / `2.561539e-13` |
| balanced MAJ5 array (`balanced_maj5_array`) | 2622 | bounds | **PASS** | 3152.585 | `(23,239)` / `2.53361231e-07` | `(255,87)` / `0.0089829909` |
| MAJ3/MAJ9 dadda-style array (`positive_n_32`) | 2580 | bounds | **PASS** | 24132.408 | `(1,255)` / `2.31887508e-07` | `(255,117)` / `0.00717119212` |
| dadda 3m3 output check (`best_2388`) | 2388 | light | **FAIL** | 255.130 | `(169,255)` / `0.00252073569` | `(169,255)` / `0.0103446281` |
| absorbed collector all bits (`ablation_2184`) | 2184 | light | **FAIL** | 223.511 | `(169,255)` / `0.00147253452` | `(169,255)` / `0.00906371315` |
| absorbed collector selective (`ablation_2163`) | 2163 | light | **FAIL** | 202.330 | `(169,255)` / `0.00151368885` | `(169,255)` / `0.00882947903` |
| low-depth absorbed (`ha_early_1977`) | 1977 | light | **FAIL** | 221.610 | `(173,255)` / `0.000518292798` | `(255,170)` / `0.00859561468` |
| pure MAJ3/MAJ9 absorbed (`pure3m3_1911`) | 1911 | light | **FAIL** | 202.098 | `(255,101)` / `0.000321086433` | `(166,255)` / `0.00844567341` |
| champion absorbed (`best_known`) | 1890 | light | **FAIL** | 196.977 | `(255,101)` / `0.000331613149` | `(255,105)` / `0.00851988312` |

PASS rows: five (`par`, `simple_flagged`, `dadda_maj5_hybrid`, `balanced_maj5_array`, `positive_n_32`). The remaining six rows have concrete sound checker FAIL bounds above the silent limit and are retained under `tests/failing/` with their missed requirement.

The full runs use independent input partitions merged by maximum bound. Every partition covered disjoint inputs and reported `functional.wrong = 0` and `functional.flag_raised = 0`; the merged input count is 65,536.

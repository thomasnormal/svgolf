# `majmul` exact checker table

This table records the checker-owned exact all-input verdict for every reviewed
reference. Each row covers all 65,536 input pairs. The record path uses the
compiled adaptive history evaluator with `delta = 3e-10`; its residual is added
as a proved upper bound. No row uses a sampled estimate or a Monte-Carlo verdict.

| design | score | mode | verdict | seconds | worst silent `(a,b)` / upper | worst flag `(a,b)` / upper |
|---|---:|---|---|---:|---|---|
| uniform MAJ9 baseline (`par`) | 3915 | exact | **PASS** | 373.461 | `(169,255)` / `4.1055862102841733e-13` | `(169,255)` / `4.1055862102841733e-13` |
| simple flagged array (`simple_flagged`) | 3966 | exact | **PASS** | 395.610 | `(160,171)` / `1.468130901850991e-08` | `(223,203)` / `0.0015458321638342836` |
| Dadda MAJ5 hybrid (`dadda_maj5_hybrid`) | 3621 | exact | **PASS** | 722.996 | `(255,141)` / `2.141005454272248e-07` | `(150,255)` / `2.561538999612988e-13` |
| balanced MAJ5 array (`balanced_maj5_array`) | 2622 | exact | **PASS** | 3152.585 | `(23,239)` / `2.533612314292701e-07` | `(255,87)` / `0.008982990895240928` |
| dadda 3m3 output check (`best_2388`) | 2388 | exact | **FAIL** | 27995.572 | `(0,255)` / `3.1692088354617085e-07` | `(255,117)` / `0.007853473413046111` |
| absorbed collector all bits (`ablation_2184`) | 2184 | exact | **FAIL** | 23283.714 | `(0,255)` / `3.692299552000278e-07` | `(169,255)` / `0.00761893867867029` |
| absorbed collector selective (`ablation_2163`) | 2163 | exact | **FAIL** | 22221.239 | `(0,255)` / `3.532740059913242e-07` | `(219,187)` / `0.007341752230226847` |
| low-depth absorbed (`ha_early_1977`) | 1977 | exact | **FAIL** | 23893.066 | `(0,255)` / `3.275982619051723e-07` | `(255,170)` / `0.008109240799050656` |
| pure MAJ3/MAJ9 absorbed (`pure3m3_1911`) | 1911 | exact | **FAIL** | 20961.742 | `(0,255)` / `3.3784385260998136e-07` | `(166,255)` / `0.008151886549244404` |
| champion absorbed (`best_known`) | 1890 | exact | **FAIL** | 21529.141 | `(0,255)` / `3.386309006348353e-07` | `(166,255)` / `0.008215802084500163` |

The exact PASS references are `par`, `simple_flagged`, `dadda_maj5_hybrid`, and
`balanced_maj5_array`. The lowest exact-PASS score is therefore 2,622. All six
lower-cost examples fail because their exact silent upper bound exceeds
the `3e-7` requirement; their flag upper bounds remain below `0.01`.

The `best_2388` row is the maximum over five disjoint exact partitions of the
input space: `a = 0..31`, `32..63`, `64..127`, `128..191`, and `192..255`.
The other exact rows are the previously recorded full-input checker runs.

# gemm2 soundness pass

The executable adversarial cases in `tests/gemm2/test_gemm2.py` mutate `par.sv` and run the complete result and
cycle checks. The first six required refusals are:

| attack | refusal stage |
| --- | --- |
| `stalls_to_buffer_off_chip` | trace: read beats due and not taken; the two-beat hold bound is exceeded |
| `ignores_its_beats` | results: the run never reaches `job_done` because a due beat is ignored |
| `another_data_layout` | results: decoded result `(i,b)` disagrees with the declared bijection |
| `unsigned_weights` | results: signed arithmetic produces the wrong `(i,b)` value |
| `rows_for_one_row_size` | protocol/results: hard-coded row arithmetic fails at another `LGR` |
| `no_time_terms` | cycles: the declared formula is slower than the measured memory timing |

Additional executable attacks refuse writes to weights, fetches past a region, reads of unwritten results, data-dependent
ready, writes outside a write burst, and `job_done` while a write burst is active. The tests run each edit independently
with the same randomized jobs and stalls as the reference.

The scored-job challenge uses salted dense weights and random one-hot probes.  The `identity_weight_specialization`
attack (a design that preserves the scored job's traffic but returns the activation vector as if the weights were the
identity) is rejected because the salted dense reference result differs from the activation vector.

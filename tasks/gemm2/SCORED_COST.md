# Scored-run cost (WP9)

The scored shape remains `N = 4096`, `batch = 4096`, `LGE = 7`, `LGR = 5`. The declarations and the checked
records give these cycle counts:

| design | period | cycles/job | two jobs at the report's 4,982 cycles/s |
| --- | ---: | ---: | ---: |
| par | 1,052 ps | 4,882,714 | 1,960 s |
| fip | 1,862 ps | 4,727,426 | 1,897 s |
| mirror | 1,052 ps | 4,882,714 | 1,960 s |

All three are below the 5,400-second run limit at the measured host rate. The report's conservative floor of 1,700
cycles/s would make par 5,744 s and fip 6,466 s for two jobs; that is a capacity warning, not a silent task change.
If a future rating host cannot sustain the measured rate, the proposed fallback is `batch = 2048`: it reduces the
steady-state job work by one half while keeping `N = 4096`, and must be approved and recorded before use.

The memory-soak case is covered by the trace tests' alternating full-row reads and writes with the two-beat hold bound;
it does not enter the score and produces no additional board record.

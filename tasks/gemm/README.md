# Task `gemm`: a streamed inference layer (exploration)

Build an accelerator for one neural-network layer beside an external read-only memory. A job is a layer applied to
a batch of activation vectors:

$$
\begin{aligned}
Y[i][b] &= \operatorname{clamp}\bigl(\operatorname{round}(\sigma M / 2^{s}) + \mathit{zp},\ \mathit{lo},\ \mathit{hi}\bigr),\\
\sigma &= \sum_{j=0}^{N-1} W[i][j] \, X[j][b],
\end{aligned}
$$

for $0 \le i < N$ and $0 \le b < \mathit{batch},$ where $\operatorname{round}(v) = \lfloor v + \tfrac{1}{2} \rfloor$
rounds half up and $\operatorname{clamp}(v, \mathit{lo}, \mathit{hi}) = \min(\max(v, \mathit{lo}), \mathit{hi}),$ as
[`oracle.py`](oracle.py)'s `scale` computes them in integers.

`W` is an `N x N` matrix of signed 16-bit weights that the design reads from the memory in bursts. `X` arrives as
a stream of unsigned 16-bit activations, vector by vector. `Y`, unsigned 16-bit, leaves as a stream from the
design's own accumulators. The sums are exact for every weight matrix and every batch. The score is throughput
per area on ASAP7.

**Status: exploration, unproved entries.** The task has no trusted statement yet. Entries are checked by
simulation against [`oracle.py`](oracle.py) and shown on an exploration board, apart from the proved records of the
other tasks. A simulation shows less than a proof: [what the check does not show](#what-the-check-does-not-show).
[What a proof will have to show](#what-a-proof-will-have-to-show) describes the statement to come.

Words used below: **par** is the plain classical array, the board's reference point, and "× par" is a score divided
by par's. A **composed** score weighs every module of a design alone on the ASAP7 cells-only view (each gate of the
pinned netlist one cell of the open ASAP7 library, with its area and delay; no wires) and puts the modules together
([Scoring](#scoring)). An entry's **declaration** is a small JSON file beside the design: its cycle formula and its
memory layout ([Checking an entry](#checking-an-entry)). To take part: [set up once](#set-up-once),
[the golfing loop](#the-golfing-loop), [submitting an entry](#submitting-an-entry).

| file | what |
|---|---|
| [`task.json`](task.json) | kind `explore-stream`, the ports, the check points, the scored job |
| [`oracle.py`](oracle.py) | the software model: the arithmetic, the memory image, the stimulus, the protocol and result checks |
| [`env/tb.sv`](env/tb.sv) | the environment: the external memory, the activation source, the result sink |
| [`env/sram_asap7.sv`](env/sram_asap7.sv) | behavioural models of the SRAM catalogue blocks, for simulation |
| [`reference/par.sv`](reference/par.sv), [`par.json`](reference/par.json) | par: the plain classical array, and its declaration |
| `reference/<name>.sv`, `<name>.json` | the other entries (`task.json` lists them), each with its declaration: the maintainers' made by the generators, a player's as submitted |
| [`reference/gen.py`](reference/gen.py) | the generator of the reference designs (`gen_*.py` beside it: the designs that build on par) |

## The first entries

The board starts with five plain designs, published as they are: the classical array (par), the inner-product
form (fip: the 1968 identity that halves the multiplications, [`gen_fip.py`](reference/gen_fip.py)), and Strassen at
one and two levels. Under this score the inner-product form leads: half the multipliers and a
shorter cell. The Strassen entries trail par. A level does save passes (11 % fewer cycles at one level, 20 % at two
on one array), but these designs pay more than that in area, in two places:

- **memory**: they hold the activation block sums in extra buffer banks and keep one accumulator group per result
  block, so the on-chip memory grows from 0.75 mm² in par to 1.65 at one level and 3.86 at two;
- **the cell**: the $17 \times 17$ and $18 \times 18$ products are written with a plain `*`, and the cell is 23 % and 35 %
  larger than par's $16 \times 16$ one.

As arithmetic on the board's figures, not a measurement: one level with par's memory would stand at about 1.03 x
par; with a cell that grows about 5 % per operand bit, about 1.13 x par; with both, about 0.95 x par. (A product
written as an unsigned core plus separate sign rows measured about 5 % per extra bit on this view, against about
14 % for the plain operator.) So the open moves are forming the block sums in the stream instead of storing them,
sharing accumulators between result blocks, and a cheaper wide product. The plain array has slack of its own: its
read-out pass idles the array, its result FIFO is flip-flops, and its accumulate add sets the period.

The first player's entry, `fip_sign`, takes the cheaper product: the inner-product form with its cell's $18 \times 18$
product written as an unsigned core and sign rows. The cell grows 0.14 % and its own period drops from 1,880 to
1,699 ps, so the row module's 1,809 ps now sets the clock: 0.685 x par.

The same player's second entry, `fip_row_csa`, builds on it: the weight-correction unit's $16 \times 16$ products are
written the same way, and the row's 48-bit accumulator add becomes six 8-bit carry-select slices. The row grows
4.6 % and its own period drops from 1,809 to 1,735 ps; the row still sets the clock: 0.657 x par.

Its third, `fip_row_csa4`, is the same idea at a finer granularity: twelve 4-bit carry-select slices instead of six
8-bit ones (eight 6-bit slices measured slower in the player's own run). The row's own period drops to 1,704 ps, only
5 ps above the cell's 1,699: 0.645 x par.

The fourth, `fip_row_csa4_off17`, changes the cell's product instead. Each pre-added operand, a signed 16-bit weight
plus an unsigned 16-bit activation, lies in $[-2^{15}, 2^{15} + 2^{16} - 2]$; offset by $2^{15}$ it fits 17 unsigned bits, so one
unsigned $17 \times 17$ product, two shifted subtractions and a constant give the signed product exactly. The cell shrinks
6.7 % and its own period drops to 1,652 ps, but the row's 1,704 ps still sets the clock: 0.614 x par. The fifth,
`fip_row_off17_csa3`, cuts that design's row adder into sixteen 3-bit carry-select slices (which bought little with
the old cell, the cell then setting the clock): the row drops to 1,664 ps, 12 ps above the cell: 0.600 x par.

The sixth, `fip_row_off17_fifo8hi_add44_csa3_fix1000`, narrows the row's accumulator add to 44 bits (a job's sums
stay below $2^{43}$ in magnitude, $N$ being at most $32E$ with `E` the entries per beat) and, at the scored size, halves the result FIFO to 8 entries and
narrows the two correction trees by a bit. The row drops to 1,617 ps, so the cell's 1,652 ps sets the clock, and the
design is 0.36 % smaller; the smaller FIFO adds 15,872 cycles of backpressure per job (0.35 %), which its
declaration states: 0.596 x par, the board's best.

## The interface

```systemverilog
module gemm #(parameter int LGE = 7, parameter int LAT = 32) (
  input  logic                   clk, rst,
  input  logic                   job_valid,            // a job: the layer's size, batch and output stage
  input  logic [3:0]             job_lgn,              //   log2 N
  input  logic [15:0]            job_batch, job_mul,   //   the number of vectors; M
  input  logic [5:0]             job_shift,            //   s
  input  logic [15:0]            job_zp, job_lo, job_hi,
  input  logic                   rq_ready,             // the memory accepts a burst request
  input  logic                   rd_valid,             // a beat of the burst
  input  logic [16*(1<<LGE)-1:0] rd_data,
  input  logic                   x_valid,              // a beat of activations
  input  logic [16*(1<<LGE)-1:0] x_data,
  input  logic                   y_ready,              // the sink takes a result beat
  output logic                   job_ready,
  output logic                   rq_valid,             // a burst: rq_len beats from beat rq_addr
  output logic [31:0]            rq_addr,
  output logic [23:0]            rq_len,
  output logic                   rd_ready,
  output logic                   x_ready,
  output logic                   y_valid,              // a result beat and its position
  output logic [15:0]            y_vec,                //   the vector b
  output logic [4:0]             y_row,                //   the beat in the vector: rows y_row*E .. y_row*E + E - 1
  output logic [16*(1<<LGE)-1:0] y_data
);
```

`E = 2^LGE` entries make a beat (`16*E` bits; 128 entries, 2048 bits, at the scored `LGE = 7`); entry `k` is bits
`[16k+15:16k]`. On every channel a transfer happens in a cycle where valid and ready are both 1, and a sender
holds valid and its payload until then. Every output is a register.

- **Job.** `N = 2^job_lgn` with `E <= N <= 32*E` (128 to 4096 at the scored point), `1 <= batch`,
  `lo <= hi`. `round` is half up: $\operatorname{round}(\sigma M / 2^s) = \lfloor (\sigma M + 2^{s-1}) / 2^s \rfloor$
  for $s \ge 1,$ and $\sigma M$ for $s = 0.$
- **Memory.** It is addressed in beats and holds the job's weights in the entry's
  [declared layout](#the-memory-layout). Bursts are sequential: a request is accepted only when the previous
  burst has ended, the first beat is valid no earlier than `LAT` cycles after the request's transfer, and the later
  beats follow at full rate or slower. The image changes in the cycle after a job is accepted, and nothing of an
  earlier job stays.
- **Activations.** After its job is accepted, vector by vector, `N/E` beats per vector.
- **Results.** Every `(y_vec, y_row)` of a job exactly once, in any order, all of a job before any of the next.
  A result beat is `E` consecutive rows of one vector, whatever the design's own tile.
- **Timing.** The environment may pause any channel for any finite time and drives garbage on data lines whose
  valid is 0. The design starts from an arbitrary power-up state.
- **Data-independence.** The requests, every valid and ready the design drives and the result positions must not
  depend on weights or activations.

## What a design may use

- Any algorithm that gives the exact sums: the classical array, the inner-product form, Strassen at the top
  levels over a systolic array, several arrays, any tile and cell width.
- On-chip memory as flip-flops or as blocks of the open ASAP7 SRAM catalogue
  ([`score/sram_asap7.json`](../../score/sram_asap7.json): 36 blocks, 256 to 1024 words, 16 to 80 bits),
  instantiated by name with the ports `clk, ADDRESS, wd, banksel, read, write, dataout`. A block has one port and
  a one-cycle read; it must not be read and written in the same cycle. Its table area is counted.
- Run-time `/ % **` are banned, as in every task. Weights in a transformed basis, a reduced activation range and
  rounded block sums are not the task: the sums are exact.
- The design text must be legal at every `LGE` from 2 to 7 and every `LAT` from 1 to 64: the check runs it at
  small `LGE`. A `generate` on the parameters is allowed.

### The memory layout

Without a declaration the memory holds the matrix in `E x E` blocks, block after block (row-major over the
blocks), each block row-major, one block row per beat: block $(R, C)$ starts at beat $(R \cdot N/E + C) \cdot E.$

An entry may declare another layout, computed offline from the weights (decided 2026-11-30): for each scale a list
of at most 64 segments, each a sum and difference of distinct aligned square blocks of the matrix
($\sum_k c_k \cdot W[\text{block } k]$ with every $c_k$ in $\{-1, +1\}$ and no block named twice in a segment), stored
tile by tile at the width it needs. A segment of one term stores one block and the segments come in any order, so a
permutation of the blocks, or a selection of them, is a layout too; so is a Strassen design's weight-block sums at 17
or 18 bits. The format is `oracle.py`'s (`check_layout`, `image`). It fixes the order inside a segment (square
blocks, tile after tile, the low 16 bits of a tile first), and a combination must fit its declared width for every
weight matrix. An order inside a block (a transposed block, rows or entries permuted), another coefficient or any
other function of the weights cannot be declared. The results are checked against the reference computed from the
weights themselves: a layout changes only what the memory holds, so a design that reads the memory in another
layout than the one it declares fails the check.

## Set up (once)

gemm needs no Lean: skip `lake build`, which builds the Lean of the proved tasks (6 to 23 minutes in the measurements,
after a 3 GB toolchain download) and nothing gemm uses. It needs Python 3.12, Verilator 5, a C++ compiler and `make`,
the pinned extractor (a Python program in the Proglib repository, fetched alone by the sparse checkout of the
repository's unit workflow, `.github/workflows/unit.yml`) and, for a scored run, the five ASAP7 liberty files. On
Linux or macOS:

```bash
git clone https://github.com/thomasnormal/svgolf && cd svgolf
python3.12 -m venv .venv && . .venv/bin/activate
python3.12 -m pip install -r requirements.txt
python3.12 score/yosys_wasm.py --self-check
verilator --version; c++ --version; make --version
# the pinned extractor alone, as the unit workflow fetches it
rev=$(python3.12 -c 'import json; print(next(p["rev"] for p in json.load(open("lake-manifest.json"))["packages"] if p["name"].strip("\u00ab\u00bb") == "lean-models"))')
dep=.lake/packages/lean-models
git init -q "$dep"
git -C "$dep" remote add origin https://github.com/thomasnormal/lean-surfaces
git -C "$dep" sparse-checkout set --no-cone /LeanModels/ /docs/sv-refusals.json /extractors/sv/ /tools/gen_sv_refusals.py
git -C "$dep" fetch -q --depth 1 --filter=blob:none origin "$rev"
git -C "$dep" checkout -q FETCH_HEAD
python3.12 score/ppa.py --pdk asap7 --fetch-liberty
```

Any CPython 3.12 will do (install one first if there is none), and Verilator, the C++ compiler and `make` are
installed by hand: the version line must say Verilator 5. `pip` installs pyslang and the rating build of Yosys (about
26 MB); the self-check's last line is "ok: the rating build ..."; the last line fetches the five pinned ASAP7 files
(46 MB, checked by their hashes). In a fresh clone on Linux all of it took under a minute. Without the ASAP7 files the
cheap check still runs, but a scored run and `score/hier.py` (except `--rules`) stop only after the synthesis, minutes
in. Without the extractor, `check.py` stops at once with a Python traceback (`FileNotFoundError` naming
`.lake/packages/lean-models/extractors/sv/extract.py`). Verilator was checked at 5.052; a Verilator from conda-forge
writes its own compiler's name (such as `x86_64-conda-linux-gnu-c++`) into the model's makefile, so put that
environment's `bin` on `PATH` too.

## Checking an entry

```bash
cp tasks/gemm/reference/par.sv design.sv; cp tasks/gemm/reference/par.json design.json   # start from par
python3.12 check.py tasks/gemm design.sv --unproved --declare design.json --no-score       # the cheap check
python3.12 check.py tasks/gemm design.sv --unproved --declare design.json --json result.json   # the scored run
```

**On Linux, add `--sandbox off` for now.** The default sandbox (bubblewrap) cannot start a virtual environment's
Python on every machine, and the check then stops at stage `extract` ("the extractor refused the design") or `banlist`
("banned run-time operators (or the design does not elaborate)") with a message that ends in
`bwrap: execvp ... python3.12: No such file or directory`. That message is the sandbox failing, not your design.

**What a pass looks like.** The check prints one line per stage and per check point on stderr and a JSON result on
stdout (and into the `--json` file). A pass exits with status 0 and its result says `"stage": "unproved"`,
`"unproved_ok": true` and `"accepted": false`: `accepted` is false for every gemm entry, because the task has no
statement yet and nothing is accepted without a proof. A scored run's last line on stderr is its composed score
(`composed (asap7 cells only, unproved): ... mm2*ms per job`). A failure exits with status 1, its stage in `"stage"`
and the reason in `"errors"`.

`design.json` is the entry's declaration: `{"cycles": "<formula>", "layout": null}`. `cycles` is the number of
cycles from one job's last result beat to the next job's, identical jobs back to back at nominal timing, as a
formula in `n`, `batch`, `e`, `lat` (integers, `+ - * // %`, `min`, `max`, `ceil_div`).

| stage | what it checks | at |
|---|---|---|
| source, extract, banlist, clocked_rules | the clocked tasks' source rules: one clock, synchronous reset, the ports, no banned operator | every check point |
| fourstate, the banlist's backstop | no value that can be `x`; no banned cell after elaboration | the small check points |
| hier | the [hierarchy rule](#scoring); every module synthesized once | the scored parameters |
| explore: results | every result beat once and right, requests inside the image, valid held, from random power-up states under random pauses; one job list has a job per shift 0 to 63 | every check point |
| explore: independence | the same run on data of another kind has the same schedule, cycle for cycle | every check point |
| explore: cycles | the declared formula equals the measured cycles per job | every check point |
| explore: the scored job | the scored job itself, twice back to back at nominal timing, with identity weights: every result right, and its measured cycles equal to the declared formula | the scored parameters |
| explore: netlist | the result runs on the gate netlist of the pinned passes, hierarchy kept as for the score | `LGE = 2, LAT = 3` |

The check points are `(LGE, LAT) = (2, 3), (2, 1), (3, 2)`, beats of 4 and 8 entries and layers of 4 to 128 rows,
and the scored parameters `(7, 32)` themselves. There the design text as it is scored runs short jobs (`N = 128`,
`256` and `4096`, one to three vectors) and then the scored job, `N = 4096` with a batch of 4096, twice. With
identity weights the reference's sums are the activations, so that job can be judged; its cycle count is measured,
and the declared formula must give the same number. `--no-score` leaves this run out, and with it the hierarchy rule
(stage `hier`), the netlist run and the score.

### What each step costs

Measured on par, on a loaded shared Linux machine (64 cores at a load of about 100, every process at the lowest
priority); a laptop may well be faster. On Linux add `--sandbox off` to the two `check.py` lines.

| step | time | memory |
|---|---|---|
| one module weighed alone | 2 to 3 min | under 0.3 GB |
| the hierarchy rule alone | 2 to 2.5 min | under 0.3 GB |
| the cheap check | 6 to 9 min | about 2 GB |
| the scored run | 45 to 60 min | 2 to 3 GB |

```bash
python3.12 score/hier.py design.sv --top gemm_cell                                       # one module weighed alone
python3.12 score/hier.py design.sv --top gemm --param LGE=2 --param LAT=3 --rules        # the hierarchy rule alone
python3.12 check.py tasks/gemm design.sv --unproved --declare design.json --no-score     # the cheap check
python3.12 check.py tasks/gemm design.sv --unproved --declare design.json --json result.json   # the scored run
```

Of the scored run, the scored job alone takes 30 to 35 minutes, and it prints nothing while it runs.

## The golfing loop

Change one module of your copy, then:

1. weigh that module alone (`score/hier.py design.sv --top <module>`): its cells, area and own period. The board's
   period is the slowest module's (par's is `gemm_row`'s, 2,119 ps), so a faster module moves the score only if it
   was the slowest;
2. run the hierarchy rule alone (`--rules`): the cheap check does not check it, and the scored run reaches it only
   after five to eight minutes of synthesis;
3. run the cheap check: every result right at every check point, the declared cycles, the same schedule on other data.
   A change of schedule needs a new cycle formula in the declaration; par's is in
   [`par.json`](reference/par.json);
4. only then the scored run.

## Submitting an entry

Open a pull request with three files: the design, `tasks/gemm/reference/<name>.sv`; its declaration,
`tasks/gemm/reference/<name>.json` (the cycle formula and the layout, in the format above); and a writeup,
`leaderboard/explore/writeups/gemm/<name>.html`, in a record writeup's form: a first line `<h1>title</h1>`, then what
the idea is, why it scores as it does and what did not work (start from `leaderboard/writeups/TEMPLATE.html`;
README.md, "Writeups"). Give your handle, a note of at most 300 characters and the tools or AI systems that helped in
the pull request's text.

You do not need to finish the scored run yourself: the cheap check's output is enough to open the pull request. The
maintainers re-make every score on the rating setup with the pinned tools before an entry is listed, so a number from
your own machine is a preview, not a binding score. They add the entry's row to the board,
`leaderboard/explore/gemm.json` (`leaderboard/exploreboard.py add`, from their scored run), and its line to
`tasks/gemm/task.json`. Until that row is there, the writeup is a pending entry: `leaderboard/exploreboard.py verify`
names it and checks its form, and the board and the page do not show it.

Entries are unproved for now, and the score is composed module by module; a placed-and-routed score of hardened blocks
is the next stage.

## What the check does not show

No entry of this task is proved. The check is a simulation, and a wrong design can pass it:

- At the scored parameters, dense weights run only on short jobs; the scored job runs with identity weights. A
  design that is wrong only for dense weights on a large layer with a large batch passes.
- The stimulus is a fixed function of the task, the point and the seed, so a design can be fitted to it.
- Data-independence is checked on two data sets per run, not for every data set.
- The gate netlist is simulated at `LGE = 2` only. At the scored parameters the source text is simulated and the
  netlist is weighed.
- The composed period is not a routed one ([Scoring](#scoring) lists what it leaves out).

A proof closes the first four; a placed-and-routed score closes the last.

## Scoring

$$
\text{score} = \text{area} \times \text{cycles} \times \text{period}
$$

in mm²·ms per job (lower is better), at the scored job `N = 4096`, `batch = 4096`, `LGE = 7`, `LAT = 32`, on the ASAP7 cells-only view. The score is
**composed** ([`score/hier.py`](../../score/hier.py)), because a design of this size cannot be flattened:

- **area**: every distinct module is synthesized once by the pinned passes, hierarchy kept; the area is the sum of
  instances times each module's own cells, plus the catalogue blocks at their table areas.
- **period**: the longest of the modules' own register-to-register periods at the scored parameters (each
  module alone, its child instances cut at their pins).
- **cycles**: the declared formula at the scored job.

The composition is meaningful because of the **hierarchy rule**: in every module below the top, each output is a
register output, a child instance's output or a module input passed through, and each input of a child instance is
driven by a register, a child output, a module input or a constant (the inputs of a catalogue block are exempt).
No combinational path then crosses a module boundary inside logic.

What the composed score leaves out: wires, the clock tree, the delay of nets that fan out across module
boundaries (their buffers are counted as area), the clock-to-output time of a register whose path continues in
another module (a module's inputs are timed from 0), and a catalogue block's own clock-to-output and setup times.
A placed-and-routed score of hardened blocks is the next stage.

## What a proof will have to show

The statement is not written yet. It will say, for every `LGE` and `LAT` in range, from every power-up state, for
every sequence of legal jobs and every legal timing of the environment, with the memory holding the declared
layout of each job's weights:

1. the result stream of every job is the reference's: each position once, with `oracle.py`'s value;
2. every requested beat lies in the job's image;
3. two runs that differ only in weights and activations show the same requests, valids, readys and result
   positions in every cycle;
4. every output is a register, and no construct creates an `x` from known operands.

An entry moves to a ranked board only with a kernel-checked proof of that statement.

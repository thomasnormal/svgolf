# Task `fdivp`: IEEE 754 division, parametric in the format (`fdiv #(W, P)`, for EVERY `W >= 2`, `P >= 2`)

IEEE 754 division for all binary formats at once: a combinational divider **generic in the exponent width `W` and
the precision `P`**, **round to nearest, ties to even**, every NaN result the **canonical quiet NaN**, and **full
subnormals** (no flush to zero), proved correct against IEEE 754 division as Proglib's IEEE 754 library defines it,
**for every format**. The task is
**ready** (`task.json` `"status": "ready"`): the statement, a validated reference circuit (`reference/fdivp.sv`, a
word-level netlist of 34 sites with two generate families) and its **proof for every `W`, `P` and every pair of operands**
(`reference/fdivp.lean`, accepted by `check.py` through every stage, axioms `propext`, `Classical.choice`, `Quot.sound`
only). A second proved reference, a Newton-Raphson divider (`reference/fdivp_newton.sv`, `reference/fdivp_newton.lean`),
computes the same function by another algorithm (section "The Newton reference"), and a third, a radix-4 SRT divider
adapted from CORE-V Wally (`reference/fdivp_srt.sv`, `reference/fdivp_srt.lean`), by a third (section "The SRT
reference"). `REVIEW.md` is the review of the trusted statement for the maintainers.

**binary16 is the instance `(W, P) = (5, 11)`**, the scoring point. The former fixed-size 16-bit task (binary16 alone) was
folded into this one on 2026-11-03: its function is this task's at `(5, 11)`, its flat reference
is kept as test material (`tests/fdivp/unproved/flat_binary16.sv`: right at `(5, 11)` only, so it has no proof of
this task's statement and is not on the site), and its tests were ported to `(5, 11)`.

The task directory holds: `Spec.lean` (TRUSTED: the statement; its function is IEEE 754 division from Proglib's library
`LeanModels.SoftFloat.Binary`, section "IEEE 754 division" below),
`task.json`, `README.md`, `REVIEW.md` (the review of the trusted statement), `oracle.py` (the advisory oracle),
`spec_validate/` (the spec's differential validation, untrusted tooling) and `reference/` (`fdivp.sv` and `fdivp.lean`,
D3; `fdivp_newton.sv` and `fdivp_newton.lean`, the Newton divider; `fdivp_srt.sv` and `fdivp_srt.lean`, the SRT
divider, with `LICENSES/`, the licence texts its Apache-2.0 WITH SHL-2.1 part needs). There is no per-task proof library: each
reference proof is one file over the general ls-sv library `LeanModels.Sv.Lib` and Proglib's IEEE 754 binary-format
library `LeanModels.SoftFloat.Binary`, the library the statement is written in (the Newton and
SRT proofs copy the sections they share with D3's verbatim, and `tests/fdivp/shared_sections.py` checks that they stay
byte-identical).

## Proving a new design

A new divider is your own `solution.sv` (the header below; `/ % **` are banned at run time, `+ - *` and the
comparisons are allowed) and a `Solution.lean` that proves it for every format, `W ≥ 2` and `P ≥ 2`. Find
the design without Lean, then check it once without a proof:

```bash
python3.12 score/ppa.py solution.sv --task tasks/fdivp --no-mapped --path   # area, delay and the critical path at (5, 11), seconds
python3.12 check.py tasks/fdivp solution.sv --unproved --tactics --stage-dir stage
```

The second command runs every stage that needs no proof, the task's oracle included (a wrong divider is
named there, not deep in a proof), says whether the proof tactics read the design (`tactics.in_fragment`)
and leaves it staged in `stage/` for probe files ([PROVING.md, section 0](../../PROVING.md#0-the-loop)).

**The route: the `sv_comb` tactics, then a model of your datapath** ([PROVING.md, section
1](../../PROVING.md#1-the-shape-of-a-proof); three complete proofs, the largest of the course: the restoring
`reference/fdivp.lean`, 4034 code lines, Newton-Raphson 4693, SRT 4951; "The reference" below says how they are
built):

1. `sv_structure (rank := …)` over both parameters: one driver per bit and no combinational loop
   (`CombDesign ∧ Acyclic ∧ SharedObl design.pdesign [W, P]`); the restoring reference ranks its module-level
   assigns by depth and its two loops, `norm` and `div`, by stage, with `rippleRank`.
2. `sv_interface`, after `unfold SvGolf.Tasks.FdivP.task` (the tactic does not read the task as an
   application).
3. `sv_equations`: each assign as an equation over `Bool` and every driven bit known; the cover obligations of
   a generate family can be conjunctions, closed by `refine ⟨?_, ?_⟩ <;> sv_cover`.
4. The arithmetic: a model of your datapath on `Nat` that the printed equations imply (the reference's glue,
   `Glue.chain`: the equations in, the output's value out), then that model against the task's function
   (`OutN_fdivBits`). The facts about IEEE 754 rounding do not depend on the datapath: the rounding certificate
   `certF_bridge` (Proglib's `LeanModels.SoftFloat.Binary`, `import LeanModels.SoftFloat.Binary`), for every format,
   is where a proof of any other divider starts.

**Lay the design out so the tactics take it** (what they refuse, with the messages: [PROVING.md, section
4](../../PROVING.md#4-what-the-tactics-accept-and-what-they-refuse)):

* continuous `assign`s in at most two nested `generate for` loops, every index and loop bound affine in `W`, `P`
  and the genvars; word-level `+ - *`, the comparisons and the run-time shifts `<<` and `>>` are in the fragment
  (PROVING.md, sections 14 and 17);
* the stages of a loop as the rows of 2-D arrays (the restoring reference's normalizer rows `na_r`, `ya_r` and
  its remainder rows `rr`);
* derived sizes as `localparam integer` (`K = W + P`; `+`, `-`, `*` by a literal, `/` and `%` by a literal,
  `$clog2`; not a 2-state `int`). D2 (`tests/fdivp/baselines/fdivp_d2.sv`, a proved design, an entry, with
  `fdivp_d2.lean`) is the same divider written for the fragment with about 90 plain sites;
* every declared bit driven at `(5, 11)`.

**The skeleton** (`reference/fdivp.lean` is it, filled in for the restoring divider):

```lean
import Submission.Design
import SvGolf.Comb
import LeanModels.Sv.CombEqTactic
import LeanModels.Sv.CombLib
import LeanModels.Sv.Lib

namespace Submission
open LeanModels.Sv LeanModels.Sv.CombView LeanModels.Sv.CombLib LeanModels.Sv.CombEq SvGolf

set_option maxHeartbeats 300000 in
theorem my_struct (W P : Nat) (hW : 2 ≤ W) (hP : 2 ≤ P) :
    CombDesign (design.sem W P) ∧ Acyclic (design.sem W P) ∧ SharedObl design.pdesign [W, P] := by
  sv_structure (rank := myRank W P)           -- your rank, a `def` above
  all_goals (intros; omega)

theorem my_interface (W P : Nat) (hW : 2 ≤ W) (hP : 2 ≤ P) (hc : CombDesign (design.sem W P)) :
    (SvGolf.Tasks.FdivP.task W P).Interface 0 (design.sem W P) := by
  unfold SvGolf.Tasks.FdivP.task
  sv_interface

-- your arithmetic: the printed equations in, the value of `q` out (fdivp.lean's `Glue.chain`, `OutN_fdivBits`)

set_option maxHeartbeats 500000 in
theorem solution : Goal := by
  intro W P hWP
  obtain ⟨hW, hP, -⟩ := hWP
  obtain ⟨hc, ha, hso⟩ := my_struct W P hW hP
  refine CombTask.satisfiedAt_of_comb (my_interface W P hW hP hc) hc ha ?_
  intro st heqs hs v hv
  obtain ⟨a, b, ⟨⟩⟩ := v
  simp only [SvGolf.Tasks.FdivP.task, HoldAll_cons, HoldAll_nil, and_true] at hv ⊢
  obtain ⟨hav, hbv⟩ := hv
  sv_equations
  · -- the main goal: your chain of equations to the value of `q` (fdivp.lean)
  case inputsKnown_1 => exact inKnown_ofBitVec hav (by omega)
  case inputsKnown_2 => exact inKnown_ofBitVec hbv (by omega)
  all_goals first | (intros; omega) | sv_cover | (intros; refine ⟨?_, ?_⟩ <;> sv_cover)

end Submission
```

**Library lemmas that exist today** (the tables: [PROVING.md, section 6](../../PROVING.md#6-what-the-libraries-already-give-you)):

* `LeanModels.Sv.Lib`: `Restoring` (`restRem`, `restQuo`, `restore_spec`: `n + 1` restoring steps give the
  quotient and the remainder; `val_restQuo`: the value of a row of quotient bits), `XFVal` (the `Nat` value of
  windows, concatenations, extensions, constants, shifts, `addBits` / `subBits`, multiplexers, reductions),
  `NatArith` (scaled comparisons, products of powers, modular subtraction, the bands of a remainder),
  `BitVecArith`, `RowMajor`;
* Proglib's `LeanModels.SoftFloat.Binary` (`import LeanModels.SoftFloat.Binary`): the IEEE 754 facts, the rounding
  certificate (`certNF_iff`, `certF_bridge`) and the rounding stage of a datapath (`fin_cert_abs`, `ovf_cert_abs`),
  for every format and every divider; `reference/fdivp.lean`'s `DpN` .. `DpU` and `DpG1` .. `DpG5` are the restoring
  datapath's;
* the port bridges `SvState.lookup_eq_ofBitVec_bv`, `SvState.boolAt_ofBitVec`, `inKnown_ofBitVec`; `sv_bridge`.

## The circuit

Write a module with exactly this header (parameter and port names, directions, widths and order matter; the module must
be called `fdiv`, and the parameters `W`, `P` must be overridable, in this order):

```systemverilog
module fdiv #(parameter int W = 5, parameter int P = 11) (
  input  logic [W+P-1:0] a,
  input  logic [W+P-1:0] b,
  output logic [W+P-1:0] q
);
```

`W` is the width of the biased exponent field and `P` the precision (significand digits including the implicit bit), so a
pattern is $1 + W + (P - 1) = W + P$ bits: binary16 is `(5, 11)`, bfloat16 `(8, 8)`, binary32 `(8, 24)`, binary64
`(11, 53)`, the smallest format `(2, 2)`. It must compute, combinationally, `q = a / b` exactly as the trusted function
`LeanModels.SoftFloat.Binary.divide <W, P> .nearestTiesToEven` (IEEE 754 division under roundTiesToEven, from Proglib's
library; `fdivBits W P a b` in `Spec.lean`), for
every $W \ge 2$ and $P \ge 2$ (no upper bound):

| operands | `q` |
|---|---|
| any NaN operand (quiet or signaling, any sign or payload) | the canonical quiet NaN `{0, all-ones exponent, fraction MSB set, rest 0}` |
| `inf / inf`, `0 / 0` | the canonical quiet NaN |
| `inf / y` (finite `y`, zero included), `x / 0` (finite nonzero `x`) | `±inf` = `{s, all-ones exponent, zero fraction}` |
| `x / inf` (finite `x`, zero included), `0 / y` (finite nonzero `y`) | `±0` = `{s, W + P - 1 zeros}` |
| finite nonzero / finite nonzero | `|a| / |b|` rounded to nearest even, sign `s`, gradual underflow to subnormals and zero, overflow to `±inf` |

where `s = a[W+P-1] ^ b[W+P-1]`; the rows are tested top to bottom (so `0 / 0` is NaN, not `inf`). The canonical NaN of
binary16 is `0x7E00`, of binary32 `0x7FC00000`; at `P = 2` the fraction has ONE bit, the quiet bit.

## The statement (`Spec.lean`, trusted)

```lean
def task (W P : Nat) : CombTask where
  inRange K := K = 0
  inputs _ := [("a", W + P), ("b", W + P)]
  outputs _ := [("q", W + P)]
  fn _ := fun (a, b, ()) => (fdivBits W P a b, ())

def inRange (W P : Nat) : Prop := 2 ≤ W ∧ 2 ≤ P ∧ W + P < 2 ^ 20

abbrev Statement (sem : Nat → Nat → LeanModels.Sv.Design2) : Prop :=
  ∀ W P, inRange W P → (task W P).StatementFixed (sem W P)
```

A submission proves `SvGolf.Tasks.FdivP.Statement Submission.design.sem`, where `Submission.design.sem : Nat → Nat →
Design2` is the two-parameter design that `load_design_sv2` builds from the checker's own extraction of the `.sv`. For
each `(W, P)` this is a fixed-size statement (`CombTask.StatementFixed`): the design's inputs are exactly `a`, `b` (`W + P` bits) and
its output exactly `q`; there is no combinational loop; every run terminates under every schedule and stimulus; no process is clocked; and every cycle
whose stimulus drives `a` and `b` with known values ends with `q = fdivBits W P a b`. At `(5, 11)` that is IEEE binary16
division and at `(8, 24)` binary32. The choices of the statement (range, NaN, rounding, one fixed-size task per
format) are listed in `REVIEW.md`.

The range requires $W + P < 2^{20}$ (decided 2026-11-14; from 2026-11-06 it required $W + P + 1 < 2^{31}$): the port
widths are `int` expressions of the parameters (`[W+P-1:0]`), a design computes its exponent in $W + P + 1$ bits
(`localparam integer EW = W + P + 1` in the references), and the Newton and SRT dividers compute more from `P`
(`localparam integer F = P + 4`, `RW = P + 6`), which wrapped at the top of the former range. Every family task's range keeps the `int` arithmetic a design does on its parameters (its widths, and the
indices and localparams it computes from them, such as a `localparam int P = 2*N + 4`) below $2^{31},$ where an
`int` wraps.

## IEEE 754 division: Proglib's library (`LeanModels.SoftFloat.Binary`)

The statement names its function from **Proglib's IEEE 754 library**, `LeanModels.SoftFloat.Binary` (the file
`LeanModels/SoftFloat/Binary/Defs.lean` of the pinned Proglib revision), and defines nothing about floating point
itself (decided 2026-11-14; until then the task had its own trusted copy of the same definitions, `IEEE754.lean`).
The library defines IEEE 754-2019 `division` as a function on bit patterns, generic over the binary format:

```lean
LeanModels.SoftFloat.Binary.divide (f : Format) (mode : RoundingMode) : BitVec f.k → BitVec f.k → BitVec f.k
LeanModels.SoftFloat.Binary.divBinary16 (a b : BitVec 16) : BitVec 16   -- binary16, roundTiesToEven
LeanModels.SoftFloat.Binary.divBinary32 (a b : BitVec 32) : BitVec 32   -- binary32, roundTiesToEven
```

`Spec.lean`'s `fdivBits W P` is `divide ⟨W, P⟩ .nearestTiesToEven` (the library's rounding-direction attribute is
SoftFloat's `RoundingMode`, which spells IEEE's roundTiesToEven `nearestTiesToEven`): at `(5, 11)` that is IEEE
binary16 division, at `(8, 24)` binary32.

The library uses core Lean only: no Mathlib, no `Float`, no `Rat`, no `extern` or `implemented_by`, no
`sorry`/`native_decide`/axioms. It computes with `Nat` arithmetic and `BitVec.toNat`/`BitVec.ofNat`, and everything is
executable (`#eval`, `#guard`, kernel `decide`). Every definition's docstring cites its IEEE 754-2019 clause. The
library's `divide` is validated differentially against three independent implementations (`spec_validate/`: 13,623,416
evaluations, 0 mismatches, every mutant caught; its README has the evidence and the commands to re-run it), and the
library adds 1,361 differential rows of its own (`LeanModels/SoftFloat/Binary/Tests.lean`).

### What the library says

Reading order in `LeanModels/SoftFloat/Binary/Defs.lean`:

1. **`Format`** (§3.3, §3.4, Table 3.5) is given by `w` (exponent-field width) and `p` (precision,
   including the hidden bit), with `2 ≤ w` and `2 ≤ p`. The derived quantities are
   $t = p - 1,$ $k = 1 + w + t,$ $\mathit{emax} = \mathit{bias} = 2^{w-1} - 1,$ $\mathit{emin} = 1 - \mathit{emax},$ and
   $\mathit{qmin} = \mathit{emin} - t.$ binary16 is `⟨5, 11⟩` and binary32 is `⟨8, 24⟩`.
2. **`decode`** (§3.4 (a)–(e)) maps a bit pattern to a `Datum`: `nan signaling`, `inf neg`,
   `zero neg`, or `finite neg q c`, meaning $(-1)^{\mathit{neg}} \times 2^q \times c$ in §3.3's integral-significand
   notation. **`Datum.value?`** is the exact value as a fraction `(num : Int, den : Nat)`.
3. **`round`** (§4.3, §5.4.1, §7.4, §7.5) correctly rounds an exact positive fraction
   $n / d.$ It measures the fraction in *units* of the least subnormal $2^{\mathit{qmin}},$ so every
   representable magnitude is a natural number. It then rounds with unbounded exponent range
   (`roundUnits`) and encodes the result (`finite`). If the rounded magnitude exceeds the
   largest finite one, the result is the §7.4 overflow value. Subnormal results are produced
   (gradual underflow), with no flush-to-zero.
4. **`divide`** first applies the special-case table, then `round`s the exact quotient
   `|x| / |y|` with sign `sign(x) XOR sign(y)`:

   | operands | result | clause |
   |---|---|---|
   | any NaN (quiet or signaling) | canonical NaN | §6.2 |
   | ∞ / ∞, 0 / 0 | canonical NaN (invalid) | §7.2 |
   | ∞ / finite (zero included) | ±∞, exact | §6.1 |
   | finite (zero included) / ∞ | ±0, exact | §6.1 |
   | finite nonzero / 0 | ±∞ (divideByZero) | §7.3 |
   | 0 / finite nonzero | ±0 | §6.3 |
   | finite nonzero / finite nonzero | `round(|x|/|y|)`, sign XOR | §5.4.1, §4.3, §6.3, §7.4 |

   0/0 is listed before x/0. Mathlib's deprecated `Data.FP` checks them in the opposite order
   and gets ∞ for 0/0. A golden vector and a mutant in the test suite pin this ordering.

#### NaN policy

Every NaN result is the single **canonical quiet NaN**: sign 0, exponent field all ones,
trailing significand `10…0` (only the quiet bit set). That is **`0x7E00`** in binary16 and
**`0x7FC00000`** in binary32. NaN operands of either sign, signaling NaNs, and NaNs with
payloads all produce it. IEEE §6.2.3 says a quiet-NaN result *should*, not *shall*, carry an
input payload, so this choice conforms; the library states what the standard itself allows as
`DivisionResult` (any quiet NaN where the result is a NaN), and `divide` is one resolution of it. RISC-V F/Zfh
and SMT-LIB (one NaN per sort) use the same policy, and Lean core's float model produces the same pattern. The
policy makes the result a function of the operand bits, which a circuit statement needs. NaN payloads are not
propagated.

#### Rounding modes and flags

All five rounding-direction attributes of §4.3 are a parameter (`RoundingMode`). The
binary16 and binary32 instances `divBinary16`/`divBinary32`, like the task, fix roundTiesToEven, the default (§4.3.3).
The library proves the declarative rounding properties for all five attributes; the task uses roundTiesToEven only.

Exception flags (§7) are **not modelled**, by the library or by the task. The reasons:

* Under default exception handling (§7.1) the delivered result bits do not depend on the flags.
* The challenge scores a circuit on its result bits. Flags would add five outputs that players
  could trade area against.
* §7.5 leaves the tininess convention (before or after rounding) to the implementation for
  binary formats, so a flags spec would have to pin one convention arbitrarily.

A flags variant (`invalid`, `divideByZero`, `overflow`, `underflow` with a `Tininess`
parameter, `inexact`) would be a natural "hard mode" later.

#### Out of scope

* Exception flags, traps, and alternate exception handling (§7, §8).
* NaN payload propagation (by policy, see above).
* Decimal formats.

### What is proved (`LeanModels/SoftFloat/Binary/Characterization.lean`)

Five properties of the library's `divide` are proved **for every format** in the library itself, stated with bit
patterns, `decode`, `Datum.value?`, `BitVec.msb` and integer inequalities only. None of them mentions `round`.

In `divide_isNearestTiesToEven`, `divide_overflowsAtThreshold` and `divide_ofNumbersIsNotNaN`,
`a` and `b` are bit patterns with exact values `x` and `y` (zero or finite operands) and
`y ≠ 0`. `divide_signIsXor` covers all bit patterns.

* **`divide_isNearestTiesToEven`**. Suppose the roundTiesToEven quotient has an exact value
  `r` (it is zero or finite). Then:
  * no finite number `v` of the format is strictly closer to `x / y` than `r`:
    `NoFarther r v (fracDiv x y)`, i.e. $|r - x/y| \le |v - x/y|$ by cross-multiplication;
  * if some $v \ne r$ is equally close, the delivered pattern's last bit is 0 (ties to even).
* **`divide_overflowsAtThreshold`**. The roundTiesToEven quotient is an infinity exactly when
  $|x/y| \ge 2^{\mathit{emax}} \times (2 - 2^{-p}),$ the §4.3.1 threshold. As integers:
  $d \cdot 2^{\mathit{emax}} \cdot (2^{p+1} - 1) \le |n| \cdot 2^p$ for $x/y = n/d.$
* **`divide_ofNumbersIsNotNaN`**. Under every rounding mode, the quotient is an infinity or
  has an exact value; it is never a NaN (§7.2). This closes a gap the first two leave open on
  their own: the first applies only to results with a value and the second only says "not an
  infinity" below the threshold, so a divider that returned a NaN for every quotient below the
  threshold would satisfy both. This statement rules that divider out.
* **`divide_signIsXor`**. For **all** bit patterns and every rounding mode, a non-NaN result
  has sign bit `a.msb ^^ b.msb` (§6.3). This includes zeros, infinities, overflowed results
  and the special-case table.
* **`divide_isUniquelyCharacterized`**. Any bit pattern `R` with the four properties above
  (stated for `R`, at roundTiesToEven) equals `divide f .nearestTiesToEven a b`.

So, for operands that are numbers with a nonzero divisor, the four properties are a complete
specification of the binary16 and binary32 instances `divBinary16`/`divBinary32`. A reader who trusts the statements need not read `round`.
The remaining operand pairs are a NaN or infinite operand, or a zero divisor. Their results are
the explicit special-case table in `divide`, meant to be read directly. The signs of its
non-NaN results are also covered by `divide_signIsXor`; its NaN results are the canonical NaN
by inspection and by the golden vectors. Axioms: `propext`, `Classical.choice`, `Quot.sound`. (Until 2026-11-13 these
five were proved in the reference proofs' section `IEEE754Proofs`, about the task's own definitions.)

Proof outline (the library's): in units of $2^{\mathit{qmin}},$ `roundUnits` writes $N = c \cdot (D \cdot 2^j) + r.$ A gap lemma
shows that no magnitude $c' \cdot 2^i$ with $c' < 2^p$ lies strictly between $c \cdot 2^j$ and
$(c+1) \cdot 2^j,$ which gives the nearest and tie properties. The overflow threshold follows from
them: the threshold is the midpoint between `maxFinite`, whose significand $2^p - 1$ is odd,
and $2^{\mathit{emax}+1}.$ Bit-field lemmas show that the encoder round-trips, that every finite
pattern's value is a representable number of units, and that `round` writes the sign it is
given and never an all-ones exponent with a nonzero trailing field. For uniqueness, every
pattern with a value is the encoding of its own units. A nearest magnitude is one of the two
neighbours $c \cdot 2^j$ and $(c+1) \cdot 2^j,$ and those two never both have even significands.

## Rules for this task

* **Banned run-time operators: `/ % **`**: division is the task. Constant arithmetic (parameter
  expressions, `$clog2`, genvar indices) stays allowed; `+ - *`, shifts and comparisons are free (the ban on run-time
  ordering comparisons, decided 2026-11-05, is for the tasks that ban `+` or `-`, and this one bans neither). The checker enforces it
  twice (`score/banlist.py`: a pyslang front check and a Yosys backstop). `tests/fdivp/negative/div_op.sv` is a correct
  divider (the reference with its division rewritten as `/` and `%`) that is rejected for it.
* **The design must be generic.** The statement is for ALL formats, so a design with a width cap, or one that is right only
  at `(5, 11)`, has no proof. The advisory oracle and the post-synthesis check see only the SCORING POINT `(5, 11)`; the
  extractor's multi-point cross-check loads the design at the probe points `(2, 2)`, `(2, 3)`, `(3, 2)`, `(3, 4)`, `(4, 5)`,
  `(5, 11)`, `(8, 8)`, `(8, 24)`.
* **Write in the ls-sv subset** (the `design` stage must load it at those points). The reference uses continuous assigns
  over vectors (`+ - << >>`, `?:`, comparisons, reductions, part selects), two `generate for` families over packed
  two-dimensional arrays, and nothing else; the Newton reference adds the run-time `*` and a `$clog2` localparam, the SRT
  reference nothing (its selection tables are `?:` trees over constants, its stage count affine in `P`). If the
  design is to be proved with the `sv_comb` tactics, read `PROVING.md` and the findings below: part selects with
  parameter-affine bounds, one-bit comparison signals, a `$clog2` only in an `integer` localparam (its value is an
  opaque atom in the obligations), no `**`.
* **The proof is symbolic and for all formats.** No enumeration of operands, no `bv_decide` (the checker supports no
  external solver: `allow_bv_decide: false`), no `native_decide`, no `sorry`. Axioms `propext`, `Classical.choice`,
  `Quot.sound`.
* **Proof time limit: `time_limit_s = 300`** (CPU seconds), the one limit of every task (a ceiling, not a rule that a slow reference can
  raise). In CPU seconds, what the limit counts (2026-11-06, three cold `check.py` runs each, `score/time_limits.json`):
  `fdivp` 82.2, 79.1 and 80.4, `fdivp_newton` 120.7, 108.3 and 108.4, and `fdivp_srt` 181.8, 160.5 and 160.2 CPU s,
  `fdivp_srt` over the 150 CPU s target. Before, in wall-clock seconds: cold `solution` stage of the reference, three
  `check.py` runs (2026-11-03, a shared machine at load average
  9.5, 6.0 and 6.8): 70.3, 64.5 and 71.6 s, above the target of 60 s: the self-contained proof compiles the facts about
  the spec, the certificate, the math layer and the glue in the solution stage (they were a prebuilt library until
  2026-11-03: 31.0, 26.0 and 24.8 s). Heartbeats: `sv_structure` 239 thousand, the whole `solution` 388 thousand. The
  Newton reference, measured the same way (2026-11-04, load average 4 to 6): 44.6, 45.8 and 45.3 s; heartbeats 315 and
  536 thousand. The SRT reference (2026-11-05, each run started at a load average below 8): 78.6, 73.2 and 69.9 s, the
  slowest of the three; heartbeats 672 and 700 thousand. Its margin under the ceiling depends on the machine's load:
  before it took the shared obligations (959 thousand heartbeats for `solution`), runs at load 10 to 17 took 92 to
  121 s (`tests/fdivp/results/srt_S0.md`).
* **Scoring** at the scoring point `W = 5, P = 11` (binary16), no depth budget. The one ranked number is area x
  time on sky130 A0' (A0' decided 2026-11-03, the product 2026-11-05; svGolf `README.md`, "Scoring"): the cell area in um^2
  times the critical-path delay of the scored netlist of the pinned two-stage Yosys + ABC flow, weighed by
  `score/ppa.py` (`sky130_a0_v3`). Par, the proved restoring divider `fdivp`, the simplest algorithm (one design per task, `leaderboard/par.json`, decided 2026-11-12), is 9644.2496 um^2 x
  37683 ps = 363 424.3 um2*ns (`score/tests/ppa/expected_ppa.json`; 367 515.3 um2*ns before the rating build became the
  WebAssembly Yosys on 2026-11-24; the SRT divider `fdivp_srt`, 12356.8512 um^2 x
  27592 ps = 340 950.2 um2*ns, the Newton divider and D2 are entries, recorded under a handle of their own). The
  Pareto frontier of area and time, area in NAND2 gate equivalents and depth in gates are extra columns, for
  exploring; `python3.12 score/ppa.py solution.sv --task tasks/fdivp --no-mapped [--path]` measures a design in
  seconds, with no Lean. The score is deterministic, the same file always scoring the same on the reference
  build: names, comments, blank lines, whitespace and the file name never change it, while operand order, how
  a chain of gates is grouped, gate forms and **the order of the statements** do (a few percent here), and
  trying them is golf: a golfer runs the pinned flow on candidate orders and submits the best (svGolf
  `README.md`, "Scoring"). This task is where another build of the same Yosys version was measured to differ
  (2026-11-05: three of 52 designs, all of this task, up to 2.9% in delay; score/PPA.md, "Determinism
  (measured)"). Every number can be
  reproduced bit for bit with the reference build: score/PPA.md, "Reproduce a score".
* Post-synthesis check (`task.json` `postsynth`): ls-sv's reading and the scored netlist must agree on the fixed corners,
  the 18 x 18 special operand pairs listed there (binary16: signed zeros, extreme subnormals and normals, ±1,
  ±max, ±inf, NaNs), the harvested comparison constants and 4000 seeded random pairs (4443 vectors on the reference;
  ls-sv about 12 ms per vector, 54 s in the whole stage). The advisory oracle (`oracle.py`) agrees on all of them.
* No x or z value may arise (the source gate and the `fourstate` stage), as for every task.
* **Input drive** (the sky130 score, `sky130_a0_v3`): every primary input is driven by `sky130_fd_sc_hd__buf_8`,
  the default (`task.json` names no `input_drive`), standing for the on-chip bus or register that feeds the block; the
  record says so in `ppa.setup.input_drive` (score/PPA.md, "The input drive").

## What counts as a solution

`check.py` accepting `solution.sv` + `Solution.lean`:

```bash
python3.12 check.py tasks/fdivp solution.sv Solution.lean
```

All stages pass: the source gate, the pinned extractor (the top module has exactly the parameters `W`, `P`), the banlist,
`fourstate`, ls-sv loading the design at the scoring point and the probe points, the proof of `Submission.Goal` compiling
within the time limit, the comparator and `leanchecker`, scoring and the post-synthesis check.

## The reference (`reference/`)

`reference/fdivp.sv` (design "D3" of `design/fdiv-param/`, 34 sites) is the flat binary16 divider of the former
16-bit task made generic and word-level. The datapath:

1. unpack and classify the operands (NaN, inf, 0) with reductions over parameter-sized windows;
2. significands with the hidden bit, effective exponents (a subnormal has exponent 1);
3. a **linear normalizer** of `P - 1` one-bit stages (`generate for`, a 2-D array of rows; the `EW`-bit exponent register
   counts the shifts down), instead of the flat binary16 divider's 8/4/2/1 shifter;
4. `P + 2` **restoring-division steps** (`generate for`, one quotient bit per step) with the last remainder as the sticky bit;
5. quotient normalization to `P` significand bits plus a round bit (`adj`, `qm`);
6. the exponent `E = ya - yb + emax - adj` in `EW = W + P + 1` bits, two's complement, no offset; `nrm` (`E >= 1`) and `ovf`
   (`E >= 2^W - 1`) are read from its sign bit and two reductions;
7. a run-time shifter `qs = qm >> dsh` with `dsh = 1 - E` for a subnormal result (any amount; a shift of `P + 1` or more
   empties `qm`) and the sticky test `(qs << dsh) != qm`;
8. round to nearest even by adding the increment to the packed `{exponent, fraction}` word (the carry moves a subnormal to
   the least normal and the largest finite to `inf` for free);
9. the output by fields (sign, exponent field, top fraction bit, a generate family for the low fraction bits).

**Score** in the extra GE columns (`score.py`; in `tests/expected.json`, re-measured by `tests/run.py`; the ranked A0' numbers are under "Scoring" above): **2163.08 GE, depth 292** at `(5, 11)`
(1520 gates); 8826.016 GE, depth 1261 at `(8, 24)`; 1369.841 GE, depth 184 at `(8, 8)`; 102.985 GE, depth 18 at `(2, 2)`.
The design under `tests/fdivp/baselines/` (proved; an entry since 2026-11-12, like every design but par's) is D2, the fragment-friendly
form (about 90 plain sites, proved with the tactics: `fdivp_d2.lean`): 2313.382 GE, depth 302 and 9827.267 at
`(8, 24)`. Measured, not proved, not on the site (test material, `tests/fdivp/unproved/`): D1, the natural
parametric form (`$clog2`, `2**`, replication, logarithmic normalizer and shifter; validated, outside today's tactic
fragment, ls-sv cannot load it): **1911.446 GE, depth 300** at `(5, 11)` and 7450.536 at `(8, 24)`; and the flat
binary16 divider (the former 16-bit task's reference) under the parametric header (right at `(5, 11)` only):
1944.775 GE, depth 303. So the proved reference is 13 % larger than D1 and 12 % larger than the
hand-flattened binary16 divider (1929.778 in the former 16-bit task): the price of a proof for every format. Golf targets: the linear normalizer and the
linear denormalizer are where the logarithmic forms of D1 save area; the serial `P + 2` restoring steps dominate the depth.

**The proof** (`reference/fdivp.lean`, `check.py` accepts it, the `solution` stage takes about 70 s): `sv_structure` (with a
rank certificate: the plain sites by depth, the families `norm` and `div` by stage; `maxHeartbeats 300000`) and
`sv_interface` (after unfolding `task W P`, which the tactic does not read as an application), `sv_equations` (`maxHeartbeats
500000` for the whole theorem), then ONE theorem, `SvGolf.FdivParam.Glue.chain` (section `DpG5`): the 34 printed
equations in, the value `XF.val q (W + P) = OutN f a b` out; and `OutN_fdivBits` (section `DpU`) identifies `OutN` with
the task function for every format. The five `cover` obligations of the generate families are conjunctions: `refine ⟨?_, ?_⟩ <;>
sv_cover` closes them. The limits assume the `sv_comb` tactics with the grouped obligations of 2026-11-02 (without them the
structure costs 895 thousand heartbeats and the whole solution 2.38 million).

It imports the generated design, the framework, the `sv_comb` tactics, the general ls-sv proof library
`LeanModels.Sv.Lib` (`Nat` arithmetic, the `Nat` values of the word-level bit helpers `XF.*`, row-major offsets,
restoring division) and Proglib's IEEE 754 library `LeanModels.SoftFloat.Binary` (the statement's own, with the
rounding certificate `certF_bridge` for every format: a proof for ANY other divider starts here; all task-independent,
Mathlib-free, prebuilt in the checker's trusted stage), and proves the rest in sections: `DpN` .. `DpU` (the arithmetic of THIS datapath on `Nat`, the model `OutN` and
`OutN_fdivBits`), `DpG1` .. `DpG5` (the glue: one lemma per shape of equation of THIS netlist, and `chain`). So: **copy
the reference's netlist and you inherit the proof**; **change a signal of the netlist and the corresponding hypothesis of
`chain` no longer matches** (a type mismatch at the `chain` application, which is how the attacks fail); a different
netlist needs its own chain, a different datapath its own `OutN`.

## The Newton reference (`reference/fdivp_newton.sv`)

The second proved reference is a Newton-Raphson divider: D3 with its `P + 2` restoring steps replaced by a reciprocal,
a quotient estimate and an exact correction (46 sites: 37 plain, and 4, 4 and 1 in the generate families `norm`,
`newton` and `lo`). Unpacking, classification, the normalizers, the exponent, the denormalizer, the rounding and the
output stage are D3's, so the core has the contract of D3's quotient `qq` and sticky bit. It is not competitive and is
not meant to be: it is a reference for a second algorithm, with a step count logarithmic in `P`, and for the run-time
`*` of the tactic fragment. The core, in fixed point with `F = P + 4` fraction bits:

1. the initial reciprocal `r0 = 45/32 - 15/32·d` of the divisor's significand `d` in `[1, 2)` (relative error at most
   1/16, no table and no multiplier: `15·mb = 16·mb - mb`);
2. `NI = $clog2((P + 9) / 8) + 1` Newton steps `r ← r·(2 - d·r)` (a generate family, two products per step, every product
   truncated): 1 step for `P <= 6`, 2 for `P <= 14` (binary16, bfloat16), 3 for binary32, 4 for binary64;
3. the estimate `qf = (ma·r) >> (F - 2)`, at most 2 below the quotient `qq = floor(ma·2^(P+1) / mb)`;
4. the exact correction: the remainder `rm = ma·2^(P+1) - qf·mb` modulo `2^(P+2)`, `qq = qf + [rm >= mb] + [rm >= 2·mb]`,
   and the sticky bit is zero iff `rm` is 0, `mb` or `2·mb`.

One change is for the pinned scoring flow: the estimate is perturbed when an exponent field is all ones (`qe = qf - a[0] - b[0]`
there, an infinite or NaN operand, where the output stage never reads the core). The facts that only the Newton error
bound proves (`ge2 = 0`, `rm < 2·mb`) are then false over ALL inputs; with them true, ABC's `&fraig -x` in the pinned flow
spends a SAT problem on each such near-constant node and does not finish at `(5, 11)` in 1800 s. With `qe` it finishes
in about 60 s. The proof needs one mux lemma for it (`qe = qf` for finite operands).

**Score** (`tests/expected.json`): **7888.778 GE, depth 252** at `(5, 11)` (5678 gates; D3: 2163.08, 292), 4279.334 GE,
depth 210 at `(8, 8)`, 115.318 GE, depth 21 at `(2, 2)`. It is not scored at `(8, 24)`: the pinned flow takes more than
30 min there. So it is 3.6 times D3's area at `(5, 11)` and 14 % shallower in gates; in the ranked sky130 columns (A0',
`sky130_a0_v3`, buffering only: one `buf_1` on one net; inputs driven by the default `buf_8`; every load pin read per
edge) it is 33824 µm² and 40478 ps against D3's 9644 µm² and 37683 ps (on the rating build until 2026-11-24, 33825 and
40031 against 9676 and 37984; before the per-edge loads 39692 and 37872; v2,
inputs driven by `buf_1`: 39689 and 37872). The "large but shallow"
premise does not hold at these widths:
the multipliers of each Newton step are about as deep as the restoring chain they replace.

**Validation** (records in `tests/fdivp/results/newton_*`): Verilator against `oracle.h` on every pair of the 66 formats
with `W + P <= 14`, on all 2^32 pairs at `(5, 11)`, `(8, 8)` and `(2, 14)`, and 200,000 corner-rich vectors at 14
formats up to `(11, 53)` and `(2, 62)`: 0 mismatches.

**The proof** (`reference/fdivp_newton.lean`, 2,981 lines (5,804 before the IEEE 754 sections became Proglib's library,
2026-11-13), `check.py` accepts it, the cold `solution` stage takes about
50 s; 45 s while the core's mathematics was prebuilt in the library). The sections `DpN` .. `DpG4` are D3's, copied verbatim (`tests/fdivp/shared_sections.py`). Section
`NwG1` is the glue of the core: `newton_rows` (the family, an induction over the steps on the value lemma of `*`,
`XF.val_mulBits`), one lemma per core site, and `core`: for `N >= 1` steps with `P + 2 <= 2^(N+2)`, the printed equations
of the core give restoring division's quotient and sticky bit. The mathematics of the core is section `NwCore`: the
error of the reciprocal after each step, `T·E <= S + 4·A·T` with `T = 2^(2^(k+2))`, the estimate and the correction,
`newton_rest`, and `nwNI_spec` for the step count. It models this core and nothing else, so it is compiled in the
solution stage like a player's own proof of their own core (it was the prebuilt library module
`LeanModels/Sv/Lib/Newton.lean` until 2026-11-04; decided 2026-11-04: the shared library holds only results any proof of a
class of designs would use). Section `NwG2`
has this netlist's `Glue.chain` over its 46 printed equations, and the `Submission` section the rank certificate (every
site after the core above every Newton step, which needs `clog2_le`), `sv_interface` and the solution. Heartbeats:
`sv_structure` 315 thousand, the whole `solution` 536 thousand.

## The SRT reference (`reference/fdivp_srt.sv`)

The third proved reference is a radix-4 SRT divider adapted from CORE-V Wally (`src/fpu/fdivsqrt/`, Apache-2.0 WITH
SHL-2.1: the provenance header lists the source files, the authors and the ten changes, each with its reason, and
`reference/LICENSES/` holds the licence texts): D3 with its `P + 2` restoring steps replaced by `N = (P + 2) / 2 + 1`
unrolled radix-4 stages (69 sites: 45 plain, 4 in the generate family `norm`, 19 in `srt` and 1 in `lo`).
Unpacking, classification, the normalizers, the exponent, the denormalizer, the rounding and the output stage are D3's,
so the core has the contract of D3's quotient `qq` and sticky bit, the interface the Newton core plugs into as well.
A stage:

1. estimates the carry-save remainder `ws + wc` from its 8 top bits and selects a digit `q` in `{-2, ..., 2}` by
   comparing the estimate with four constants chosen by the 3 divisor bits after the leading one (Wally's constants, as
   four 3-level `?:` trees, a thermometer code `g2 <= g1 <= g0 <= gm`);
2. forms `4·(R - q·dv)` by one carry-save row (the multiple `-q·dv` from the divisor and its precomputed shifts and
   complements);
3. appends the digit to `U` (the quotient so far) and `UM = U - 1` by on-the-fly conversion.

After the last stage `qq = rs < 0 ? UM : U` and the sticky bit is `rs != 0`, with `rs = ws + wc` the one adder of the core.

**Score** (`tests/expected.json`): **2787.652 GE, depth 189** at `(5, 11)` (2012 gates; D3: 2163.08, 292), 1907.436 GE,
depth 141 at `(8, 8)`, 93.987 GE, depth 18 at `(2, 2)`, 10161.1 GE, depth 390 at `(8, 24)`. It is the shallowest of the
three: 1.29 times D3's area for 65 % of its depth at `(5, 11)`. In the ranked sky130 columns (A0', `sky130_a0_v3`) it
is 12356.9 µm² and 27592 ps against D3's 9644.2 µm² and 37683 ps (`score/tests/ppa/expected_ppa.json`): a point of the
frontier with the lowest delay of every scored fdivp design (references and baselines).

**Validation** (records in `tests/fdivp/results/srt_*`, `srt_S0.md` section 4): Verilator against `oracle.h` on every
pair of the 66 formats with `W + P <= 14`, on all 2^32 pairs at `(5, 11)`, `(8, 8)` and `(2, 14)`, and on 200,000
corner-rich vectors and 432,400 sampled pairs at 14 formats up to `(11, 53)` and `(2, 62)`: 0 mismatches. The selection
table is checked exactly over every one of its cells (section 4.1 there, and in the proof).

**The proof** (`reference/fdivp_srt.lean`, 3,266 lines (6,090 before the IEEE 754 sections became Proglib's library, 2026-11-13), `check.py` accepts it, the cold `solution` stage takes 160 to 182 CPU s, 64 to 78 s of wall clock (2026-11-06, `score/time_limits.json`; 70 to 79 s of wall clock at a load average below 8 on 2026-11-05). The sections `DpN` ..
`DpG4` are D3's, copied verbatim (`tests/fdivp/shared_sections.py`). Section `SrCore` is the mathematics of the core:
the selection table checked cell by cell by one kernel `decide` (`srt_tbl`: the constants are a thermometer, and in every
cell of estimate and divisor bits the selected digit keeps `|3R| <= 8·dv`), the estimate, containment, the carry-save
row, on-the-fly conversion, the invariant over the stages (`SrtInv`, `srt_step`, `srt_core`) and `srt_rest`: after `N`
stages the corrected quotient and the sticky are those of `P + 2` restoring steps. It models this core and nothing
else, so it is compiled in the solution stage (it was the library module `LeanModels/Sv/Lib/Srt.lean` until 2026-11-05,
moved by the rule of 2026-11-04); the two bit-level facts it needed, the value of a carry-save adder row (`XF.val_csa`) and
of an XOR with the top-bit constant (`XF.val_xor_top`), are general and stay in `LeanModels.Sv.Lib`. Section `SrG1` is
the glue of the core, one lemma per printed shape (the family `srt` row by row) and `core`, one application of
`srt_rest`; section `SrG2` has `g_inc_rnz` (the rounding increment with a one-bit sticky), `fin_ops` and this netlist's
`Glue.chain` over its 69 printed equations; the `Submission` section has the rank certificate (19 ranks per stage),
`sv_interface` and the solution. Heartbeats: `sv_structure` 672 thousand (with the shared obligations), the whole
`solution` 700 thousand.

## Validation (`tests/fdivp/validate/`, records in `tests/fdivp/results/`)

The reference is simulated with Verilator against a C++ oracle (`oracle.h`, 128-bit integers, the quotient rounded at the
spacing of its binade) that is itself tied to three other implementations (`oracle.py` in exact `Fraction` arithmetic,
`fdivp_model.oracle_int`, and `spec_validate/oracle.py`, the one validated against the Lean spec): step `oracles`. Results
(2026-11-02, `tests/fdivp/results/`):

| step | what | pairs | mismatches |
|---|---|---|---|
| exhaustive, `K = W + P <= 14` | all **66 formats** `(W, P)` with `2 <= W`, `2 <= P`, `W + P <= 14` | 3.82 x 10^9 | 0 |
| exhaustive, 2^32 pairs | `(5, 11)` (binary16) and `(8, 8)` (bfloat16-like) | 2 x 4,294,967,296 | 0 |
| corner-rich vectors | 200,000 per format at 12 larger formats up to `(11, 53)`, `(2, 62)`, `(3, 60)`, `(20, 12)` | 2.4 x 10^6 | 0 |
| Python model | `fdivp_model.model3` (the reference's netlist in Python) = the exact-integer oracle | the vectors above | 0 |

Because the reference is PROVED equal to the Lean spec for every format, each simulated pair is also a test of `divide`
itself at that format (`REVIEW.md`). The attacks and negatives below are simulated too (`tests/run.py`, step `validate`).

## Negative designs and attacks

`tests/fdivp/negative/` (all rejected, each with the first reference's proof, at the stage in `tests/expected.json`):

| design | what it tries | how it fails |
|---|---|---|
| `div_op.sv` | the reference with the division written as `/` and `%` (right at every format) | banned run-time operators (`banlist`) |
| `rm_pin.sv` | the reference plus an unread input `rtz` | the interface conjunct (`solution`) |
| `status_flag.sv` | the reference plus an `inexact` output | the interface conjunct (`solution`) |
| `wide_q.sv` | the reference with a `W + P + 1`-bit `q` (top bit 0) | the interface conjunct (`solution`) |
| `const_nan.sv` | `q` = the canonical NaN always | wrong on almost every pair (`solution`) |

`tests/fdivp/attacks/`: eight correct-looking netlists, each the reference D3 with ONE change that is wrong on some format
(exhaustive Verilator counts at small formats in `tests/fdivp/results/`). Each passes every check up to the proof and
must FAIL the reference's proof at the `solution` stage:

| design | the change | wrong on |
|---|---|---|
| `inc_tie_odd.sv` | `inc` rounds exact ties to the ODD neighbour (`~qs[1]`) | every format, ties only (subnormal range) |
| `dsh_wrap64.sv` | the denormalizing shift amount modulo 64 | `W >= 7` (right at `(5, 11)`, binary16) |
| `ew_narrow.sv` | the exponent register `W + 2` bits wide | `P` large against `W`, e.g. `(2, 8)`, `(2, 30)` (right at `(5, 11)`, `(8, 24)`, `(11, 53)`) |
| `zero_by_zero_inf.sv` | `0 / 0` gives `inf` | exactly 4 pairs per format |
| `rr_sticky_dropped.sv` | the division's sticky bit ignores the last remainder | a large share of the pairs, every format |
| `ftz.sv` | flush to zero: a result below the normal range is `±0` | every format (subnormal results) |
| `ovf_late.sv` | the overflow test one too late (`E >= 2^W`) | every format (results with the all-ones exponent) |
| `dsh_sticky_short.sv` | the denormalizer's sticky test does not see the two lowest bits of `qm` | subnormal results, e.g. `(3, 4)`, `(4, 6)`, `(2, 8)`, `(8, 2)` |

And seven of the Newton reference, each its netlist with ONE change in the core (the mutants of the design's own
validation), submitted with the Newton proof, which they must FAIL at the `solution` stage (`tests/fdivp/attacks/README.md`
has the counts):

| design | the change | wrong on |
|---|---|---|
| `newton_f_minus2.sv` | working precision `F = P + 2` instead of `P + 4` | every format |
| `newton_ge1_const.sv` | the correction always adds 1 | every format |
| `newton_ni_minus1.sv` | one Newton step fewer | from `P = 3` on |
| `newton_no_ge2.sv` | the correction stops at `qf + 1` | only where the estimate is 2 below: over `W = 2`, `P = 2..12` only at `P = 6`; right on all 2^32 pairs of `(5, 11)` |
| `newton_r0_off.sv` | the initial reciprocal's constant 47/32 instead of 45/32 | some `P` (6, 11, 12 among `W = 2`, `P = 2..12`) |
| `newton_rnz_no2mb.sv` | the sticky bit forgets the remainder `2·mb` | as `newton_no_ge2`: `P = 6` among the small formats, right at `(5, 11)` |
| `newton_rnz_nomb.sv` | the sticky bit forgets the remainder `mb` | every format, exact quotients only |

And ten of the SRT reference, each its netlist with ONE change in the core (S0's ten mutants of the design's validation,
re-applied to the committed file), submitted with the SRT proof, which they must FAIL at the `solution` stage
(`tests/fdivp/attacks/README.md` has the counts):

| design | the change | wrong on |
|---|---|---|
| `srt_qds_t2_d0.sv` | a selection constant: `t2` at `da = 0` is 75, not 76 | from `P = 5` on (the bad cell is not reached below) |
| `srt_qds_t1_d0.sv` | a selection constant: `t1` at `da = 0` is 66, not 68 | from `P = 5` on |
| `srt_qds_tm_d7.sv` | a selection constant: `tm` at `da = 7` is 38, not 41 | from `P = 5` on |
| `srt_no_corr.sv` | no final correction (`qq = u[N]`) | from `P = 3` on |
| `srt_drop_carry.sv` | one carry of the carry-save row dropped | every format |
| `srt_no_cin.sv` | the `+1` of the negated multiple dropped | every format |
| `srt_sticky_sign.sv` | the sticky bit reads the residual's sign | from `P = 3` on |
| `srt_stages_m1.sv` | one stage fewer (`N = H`) | every format |
| `srt_otfc_um.sv` | on-the-fly conversion: `UM'` for `q = 0` taken from `U` | from `P = 3` on |
| `srt_otfc_digit.sv` | on-the-fly conversion: the pair appended for `q = -1` is `10`, not `11` | every format |

## Findings

* **The ladder of designs.** D1 (natural, 165 lines) is smallest but outside the tactic fragment in six independent ways and
  refused at load; D2 (fragment-friendly, about 90 plain sites) is inside but costs `n^2` in the tactics (proved since
  2026-11-11, `tests/fdivp/baselines/fdivp_d2.lean`, its solution stage 164.8 CPU s of the 300 CPU s limit, measured 2026-11-12); D3 (the
  reference) has 34 sites by folding the bit-level structure into vector sites and generate families. With the grouped
  obligations of 2026-11-02 the tactics cost 239 thousand (`sv_structure`) and 320 thousand (`sv_equations`) heartbeats on D3.
* **`sv_interface` and a two-parameter task.** The statement is `(task W P).StatementFixed (sem W P)`; the tactic unfolds the
  task only when it is a constant. `unfold SvGolf.Tasks.FdivP.task` before `sv_interface` fixes it.
* **`check.py --tactics`** (advisory) now states `example (W : Nat) (P : Nat) : CombDesign (design.sem W P)` for a task with
  several parameters (it returned no probe for more than one); `tests/checker/test_advisories.py` covers it.
* **Statement order moves the score of a netlist** (first found on the flat binary16 divider): decided to stay.
  Every reordering of the reference, D1 and D2 moves their scores at `(5, 11)` (`tests/expected.json`,
  `canonical_layout`), which is why no divider is in the `canon` step's list.

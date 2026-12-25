import SvGolf.TaskSeq
import tasks.WeightImage

/-!
# Task `gemm2`: ranked existential-layout statement

This is the ranked-task statement for `gemm2`, paired with `tasks/gemm/Spec.lean`.  The layout and weight
storage are existentially quantified because the single row memory may place weight words and result rows in any
legal regions.  The statement is checked against the published checker and oracle at the declaration boundary.


This module states the existential ranked contract for the task. It defines legal parameters and jobs, the shared data layout, weight storage, reference arithmetic, and event traces. The specification covers result, memory, control and data-independence obligations. It does not prove that an RTL design meets those obligations, and it does not describe synthesis area, timing, routing, or the checker implementation.
-/

namespace SvGolf.Tasks.Gemm2

open LeanModels.Sv SvGolf

abbrev Params := Nat × Nat × Nat

def inRange (p : Params) : Prop :=
  2 ≤ p.1 ∧ p.1 ≤ 7 ∧ p.2.1 ≤ 6 ∧ p.2.1 ≤ p.1 ∧ 1 ≤ p.2.2 ∧ p.2.2 ≤ 1024

def RectBijection (rows cols : Nat) (f : Nat → Nat → Nat) : Prop :=
  (∀ i < rows, ∀ j < cols, f i j < rows * cols) ∧
  (∀ i₁ < rows, ∀ j₁ < cols, ∀ i₂ < rows, ∀ j₂ < cols,
    f i₁ j₁ = f i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂) ∧
  (∀ s < rows * cols, ∃ i < rows, ∃ j < cols, f i j = s)

structure Layout (p : Params) where
  activationSlot : Nat → Nat → Nat → Nat → Nat
  resultSlot : Nat → Nat → Nat → Nat → Nat
  -- RULES.md declares one `data` formula for activations and results.  Keep
  -- the two semantic projections explicit, but require that they are the
  -- same witness at every legal shape and entry.
  sharedData : ∀ n batch b i, activationSlot n batch b i = resultSlot n batch b i
  activationBijection : ∀ n batch, RectBijection batch n (activationSlot n batch)
  resultBijection : ∀ n batch, RectBijection batch n (resultSlot n batch)
  activationRegion : ∀ n batch b k, b < batch → k < n → activationSlot n batch b k < batch * n
  resultRegion : ∀ n batch b i, b < batch → i < n → resultSlot n batch b i < batch * n

/- The published checker admits `null`, a bijective `where` placement, or an
   exactly N*N-word `image`.  Formula parsing, index bounds, and bijection checks
   are declaration-boundary obligations.  The semantic witness below carries the
   selected published mode and its exact bounded word image. -/
inductive WeightStorage
  | null
  | where
  | image
deriving DecidableEq, Repr

structure WeightImage where
  storage : WeightStorage
  declaration : WeightDeclaration
  words : (Nat → Nat → Int) → Nat → Nat
  word : (Nat → Nat → Int) → Nat → Nat → Nat
  wordsExact : ∀ weight n, words weight n = n * n
  wordBound : ∀ weight n addr, addr < words weight n → word weight n addr < 2 ^ 16

def whereEnv (i j n e r : Nat) : FormulaName → Int
  | .i => i
  | .j => j
  | .p => 0
  | .n => n
  | .e => e
  | .r => r

def imageEnv (p n e r : Nat) : FormulaName → Int
  | .i => 0
  | .j => 0
  | .p => p
  | .n => n
  | .e => e
  | .r => r

def WeightImage.published (entryLog rowLog : Nat) (image : WeightImage) : Prop :=
  image.declaration.syntaxValid ∧
  image.storage = (match image.declaration with
    | .null => .null
    | .where _ => .where
    | .image _ => .image) ∧
  (match image.declaration with
  | .null =>
      ∀ lgn, entryLog ≤ lgn → lgn ≤ entryLog + 5 → ∀ weight i j,
        i < 2 ^ lgn → j < 2 ^ lgn →
          image.word weight (2 ^ lgn) (canonicalIndex (2 ^ lgn) (2 ^ entryLog) i j) =
            mod16 (weight i j)
  | .where formula =>
      ∀ lgn, entryLog ≤ lgn → lgn ≤ entryLog + 5 → ∀ weight i j,
        let n := 2 ^ lgn
        let e := 2 ^ entryLog
        let r := 2 ^ rowLog
        i < n → j < n →
        formula.safeAt (whereEnv i j n e r) ∧
        0 ≤ formula.eval (whereEnv i j n e r) ∧ formula.eval (whereEnv i j n e r) < n * n ∧
        image.word weight n (formula.eval (whereEnv i j n e r)).toNat = mod16 (weight i j) ∧
        (∀ i₁ < n, ∀ j₁ < n, ∀ i₂ < n, ∀ j₂ < n,
          formula.eval (whereEnv i₁ j₁ n e r) = formula.eval (whereEnv i₂ j₂ n e r) →
            i₁ = i₂ ∧ j₁ = j₂) ∧
        (∀ addr < n * n, ∃ i' < n, ∃ j' < n,
          formula.eval (whereEnv i' j' n e r) = addr)
  | .image formula =>
      ∀ lgn, entryLog ≤ lgn → lgn ≤ entryLog + 5 → ∀ weight,
        (∀ i j, -(2 ^ 15 : Int) ≤ weight i j ∧ weight i j < 2 ^ 15) → ∀ p,
        let n := 2 ^ lgn
        let e := 2 ^ entryLog
        let r := 2 ^ rowLog
        p < n * n →
        formula.indexSafeAt (imageEnv p n e r) ∧
        formula.indicesBoundAt (imageEnv p n e r) n ∧
        formula.safeAt (imageEnv p n e r) weight ∧
        image.word weight n p = mod16 (formula.eval (imageEnv p n e r) weight))

structure Job where
  lgn : Nat
  batch : Nat
  mul : Nat
  shift : Nat
  zp : Nat
  lo : Nat
  hi : Nat
deriving DecidableEq, Repr

def jobN (j : Job) : Nat := 2 ^ j.lgn

def Job.legal (p : Params) (j : Job) : Prop :=
  p.1 ≤ j.lgn ∧ j.lgn ≤ p.1 + 5 ∧ 1 ≤ j.batch ∧ j.batch ≤ 65535 ∧
    j.batch * 2 ^ (j.lgn - p.1) > 0 ∧ j.mul < 2 ^ 16 ∧ j.shift < 64 ∧
    j.zp < 2 ^ 16 ∧ j.lo ≤ j.hi ∧ j.hi < 2 ^ 16

def reference (weight : Nat → Nat → Int) (activation : Nat → Nat → Nat)
    (n mul shift zp lo hi b i : Nat) : Nat :=
  let acc := (List.range n).foldl (fun s k => s + weight i k * activation b k) 0
  let product := acc * mul
  let rounded := if shift = 0 then product else (product + 2 ^ (shift - 1)) / 2 ^ shift
  Int.toNat (max (lo : Int) (min (hi : Int) (rounded + zp)))

def rowWords (p : Params) : Nat := 2 ^ p.1 * 2 ^ p.2.1

def rowsFor (p : Params) (words : Nat) : Nat :=
  if words = 0 then 0 else (words + rowWords p - 1) / rowWords p

def resultRegionWords (p : Params) (j : Job) : Nat :=
  rowsFor p (jobN j * j.batch) * rowWords p

def ceilDivNat (a b : Nat) : Nat :=
  if b = 0 then 0 else (a + b - 1) / b

structure Environment (p : Params) (l : Layout p) where
  jobs : List Job
  weight : Nat → Nat → Nat → Int
  activation : Nat → Nat → Nat → Nat
  initialResult : Nat → Nat → Nat
  weightImage : WeightImage
  legalJobs : ∀ j, j ∈ jobs → j.legal p
  weightBound : ∀ h, ∀ hh : h < jobs.length, ∀ i k,
    i < jobN (jobs.get ⟨h, hh⟩) →
    k < jobN (jobs.get ⟨h, hh⟩) →
    -(2 ^ 15 : Int) ≤ weight h i k ∧ weight h i k < 2 ^ 15
  activationBound : ∀ h, ∀ hh : h < jobs.length, ∀ b k,
    b < (jobs.get ⟨h, hh⟩).batch →
    k < jobN (jobs.get ⟨h, hh⟩) →
    0 ≤ activation h b k ∧ activation h b k < 2 ^ 16
  initialResultBound : ∀ h, ∀ hh : h < jobs.length, ∀ address,
    address < resultRegionWords p (jobs.get ⟨h, hh⟩) →
    initialResult h address < 2 ^ 16
  -- The checker supplies one declared clock period for the run.  Beat timing
  -- is the specification's picosecond ceiling projected into cycle counts.
  periodPs : Nat
  periodPositive : 0 < periodPs
  memoryTiming : Nat → Nat × Nat
  timingPositive : ∀ k, 0 < (memoryTiming k).1 ∧ 0 < (memoryTiming k).2
  timingLatencyProjection : ∀ k, (memoryTiming k).1 = ceilDivNat 40000 periodPs
  timingBeatProjection : ∀ k, (memoryTiming k).2 = ceilDivNat 1875 periodPs

structure Request where
  cycle : Nat
  job : Nat
  write : Bool
  region : Nat
  row : Nat
  count : Nat
  payload : Nat

structure WriteBeat where
  cycle : Nat
  requestCycle : Nat
  job : Nat
  row : Nat
  beat : Nat
  index : Nat
  data : Nat

structure ReadBeat where
  cycle : Nat
  requestCycle : Nat
  job : Nat
  region : Nat
  row : Nat
  beat : Nat
  index : Nat
  data : Nat

structure Trace where
  states : List SvState
  requests : List Request
  reads : List ReadBeat
  writes : List WriteBeat
  doneCycles : List Nat

def requestInRegion (p : Params) (l : Layout p) (e : Environment p l) (r : Request) : Prop :=
  ∃ h : r.job < e.jobs.length,
    let j := e.jobs.get ⟨r.job, h⟩
    r.count > 0 ∧ r.region < 3 ∧
      (r.write → r.region = 2) ∧
      r.row + r.count ≤
        (match r.region with
        | 0 => rowsFor p (e.weightImage.words (e.weight r.job) (jobN j))
        | 1 => rowsFor p (jobN j * j.batch)
        | _ => rowsFor p (jobN j * j.batch))

def writeWordAddress (p : Params) (w : WriteBeat) (entry : Nat) : Nat :=
  ((w.row * 2 ^ p.2.1 + w.beat) * 2 ^ p.1) + entry

def writeWord (w : WriteBeat) (entry : Nat) : Nat :=
  w.data / 2 ^ (16 * entry) % 2 ^ 16

def readWord (r : ReadBeat) (entry : Nat) : Nat :=
  r.data / 2 ^ (16 * entry) % 2 ^ 16

def readWordAddress (p : Params) (r : ReadBeat) (entry : Nat) : Nat :=
  ((r.row * 2 ^ p.2.1 + r.beat) * 2 ^ p.1) + entry

def expectedWord (e : Environment p l) (job : Nat) (j : Job) (b i : Nat) : Nat :=
  reference (e.weight job) (e.activation job) (jobN j) j.mul j.shift j.zp j.lo j.hi b i

/- The checker reads the result region after `job_done`, outside the RTL trace.
   `res<job>.hex` contains one packed beat per line, so the formal boundary keeps
   those beats and derives the 16-bit words in the same least-entry-first order
   as `writeWord` and `readWord`. -/
structure ResultDump where
  job : Nat
  cycle : Nat
  beats : List Nat

def resultDumpWord (p : Params) (beat entry : Nat) : Nat :=
  beat / 2 ^ (16 * entry) % 2 ^ 16

def resultDumpWords (p : Params) (dump : ResultDump) : List Nat :=
  dump.beats.flatMap (fun beat => (List.range (2 ^ p.1)).map (resultDumpWord p beat))

theorem resultDumpWords_length (p : Params) (dump : ResultDump) :
    (resultDumpWords p dump).length = dump.beats.length * 2 ^ p.1 := by
  have hsum : ∀ xs : List Nat, (xs.map (fun _ => 2 ^ p.1)).sum = xs.length * 2 ^ p.1 := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]
  simp [resultDumpWords, hsum]

def resultDumpBeatWidth (p : Params) (dump : ResultDump) : Prop :=
  ∀ beat ∈ dump.beats, beat < 2 ^ (16 * 2 ^ p.1)

/- The declaration boundary for `res<job>.hex`.  The testbench supplies one
   packed result beat per line, in increasing beat address order.  `regionBeat`
   is intentionally an explicit parameter because Lean does not parse files or
   execute the SystemVerilog testbench.  A loader proof must establish this
   relation from `tb.sv` and then separately prove the row-complete/garbage
   meaning of `regionBeat`. -/
def resultDumpFileBoundary (p : Params) (dump : ResultDump) (job done expectedBeats : Nat)
    (regionBeat : Nat → Nat) : Prop :=
  dump.job = job ∧ dump.cycle > done ∧ dump.beats.length = expectedBeats ∧
  (∀ t < expectedBeats, dump.beats[t]? = some (regionBeat t)) ∧
  resultDumpBeatWidth p dump

def latestResultWord (p : Params) (l : Layout p) (e : Environment p l) (t : Trace)
    (job address : Nat) (done : Nat) (value : Nat) : Prop :=
  (∃ w ∈ t.writes, ∃ entry < 2 ^ p.1,
    w.job = job ∧ w.cycle < done ∧ writeWordAddress p w entry = address ∧
    writeWord w entry = value ∧
    (∀ w' ∈ t.writes, ∀ entry' < 2 ^ p.1,
      w'.job = job ∧ w'.cycle < done ∧ writeWordAddress p w' entry' = address →
        w'.cycle ≤ w.cycle)) ∨
  (value = e.initialResult job address ∧
    (∀ w ∈ t.writes, ∀ entry < 2 ^ p.1,
      w.job = job ∧ w.cycle < done ∧ writeWordAddress p w entry = address → False))

def resultDumpMatchesMemory (p : Params) (l : Layout p) (e : Environment p l)
    (t : Trace) (dump : ResultDump) : Prop :=
  ∃ hd : dump.job < t.doneCycles.length,
    ∃ hj : dump.job < e.jobs.length,
      dump.cycle > t.doneCycles.get ⟨dump.job, hd⟩ ∧
      dump.beats.length = rowsFor p (jobN (e.jobs.get ⟨dump.job, hj⟩) *
        (e.jobs.get ⟨dump.job, hj⟩).batch) * 2 ^ p.2.1 ∧
      resultDumpBeatWidth p dump ∧
      ∀ address < (resultDumpWords p dump).length, ∃ value,
        (resultDumpWords p dump)[address]? = some value ∧
        latestResultWord p l e t dump.job address (t.doneCycles.get ⟨dump.job, hd⟩) value

def resultDumpResultCorrect (p : Params) (l : Layout p) (e : Environment p l)
    (t : Trace) (dump : ResultDump) : Prop :=
  ∃ hd : dump.job < t.doneCycles.length,
    ∃ hj : dump.job < e.jobs.length,
      let j := e.jobs.get ⟨dump.job, hj⟩
      dump.beats.length = rowsFor p (jobN j * j.batch) * 2 ^ p.2.1 ∧
      resultDumpBeatWidth p dump ∧
      ∀ b < j.batch, ∀ i < jobN j,
        ∃ address, l.resultSlot (jobN j) j.batch b i = address ∧
          ∃ value, (resultDumpWords p dump)[address]? = some value ∧
            value = expectedWord e dump.job j b i

def resultDumpsCorrect (p : Params) (l : Layout p) (e : Environment p l)
    (t : Trace) (dumps : List ResultDump) : Prop :=
  -- The checker loader enumerates `res0.hex`, `res1.hex`, ... in job order.
  -- Keeping that order in the semantic boundary prevents an existential
  -- permutation of otherwise-valid dumps from proving the wrong job's result.
  dumps.length = e.jobs.length ∧
  ∀ h : Nat, ∀ hh : h < e.jobs.length,
    ∃ hd : h < dumps.length,
      let dump := dumps.get ⟨h, hd⟩
      dump.job = h ∧ resultDumpMatchesMemory p l e t dump ∧
        resultDumpResultCorrect p l e t dump



def writeBeatCorrect (p : Params) (l : Layout p) (e : Environment p l)
    (j : Job) (w : WriteBeat) : Prop :=
  ∀ entry < 2 ^ p.1,
    let address := writeWordAddress p w entry
    if address < jobN j * j.batch then
      ∃ b < j.batch, ∃ i < jobN j,
        l.resultSlot (jobN j) j.batch b i = address ∧
          writeWord w entry = expectedWord e w.job j b i
    else True

def resultWordReadCorrect (p : Params) (l : Layout p) (e : Environment p l) (t : Trace)
    (r : ReadBeat) (entry address : Nat) : Prop :=
  (∃ w ∈ t.writes, ∃ we < 2 ^ p.1,
    w.job = r.job ∧ w.cycle < r.cycle ∧
    writeWordAddress p w we = address ∧ readWord r entry = writeWord w we ∧
    ∀ w' ∈ t.writes, ∀ we' < 2 ^ p.1,
      w'.job = r.job ∧ w'.cycle < r.cycle ∧
        writeWordAddress p w' we' = address → w'.cycle ≤ w.cycle) ∨
  (readWord r entry = e.initialResult r.job address ∧
    ∀ w ∈ t.writes, ∀ we < 2 ^ p.1,
      w.job = r.job ∧ w.cycle < r.cycle ∧ writeWordAddress p w we = address → False)

def resultReadCorrect (p : Params) (l : Layout p) (e : Environment p l)
    (t : Trace) (r : ReadBeat) (j : Job) (entry address : Nat) : Prop :=
  if address < jobN j * j.batch then
    ∃ b < j.batch, ∃ i < jobN j, l.resultSlot (jobN j) j.batch b i = address ∧
      resultWordReadCorrect p l e t r entry address
  else resultWordReadCorrect p l e t r entry address

def writeMatches (p : Params) (l : Layout p) (e : Environment p l)
    (j : Job) (b i : Nat) (w : WriteBeat) : Prop :=
  ∃ entry < 2 ^ p.1,
    l.resultSlot (jobN j) j.batch b i = writeWordAddress p w entry ∧
      writeWord w entry = expectedWord e w.job j b i ∧
      writeBeatCorrect p l e j w

def resultCorrect (p : Params) (l : Layout p) (e : Environment p l) (t : Trace) : Prop :=
  ∀ h : Nat, ∀ hj : h < e.jobs.length, ∀ b, b < (e.jobs.get ⟨h, hj⟩).batch →
    ∀ i, i < jobN (e.jobs.get ⟨h, hj⟩) →
      ∃ w ∈ t.writes, ∃ hd : h < t.doneCycles.length,
        w.job = h ∧ w.cycle < t.doneCycles.get ⟨h, hd⟩ ∧
        writeMatches p l e (e.jobs.get ⟨h, hj⟩) b i w ∧
        ∀ w' ∈ t.writes, w'.job = h → w.cycle < w'.cycle →
          w'.cycle < t.doneCycles.get ⟨h, hd⟩ →
          ∀ entry < 2 ^ p.1,
            writeWordAddress p w' entry = l.resultSlot
              (jobN (e.jobs.get ⟨h, hj⟩)) (e.jobs.get ⟨h, hj⟩).batch b i →
              writeWord w' entry = expectedWord e h (e.jobs.get ⟨h, hj⟩) b i

def readDataCorrect (p : Params) (l : Layout p) (e : Environment p l) (t : Trace) : Prop :=
  ∀ r ∈ t.reads, ∃ h : r.job < e.jobs.length,
    ∀ entry < 2 ^ p.1,
      let j := e.jobs.get ⟨r.job, h⟩
      let address := readWordAddress p r entry
      if r.region = 0 then
        if address < e.weightImage.words (e.weight r.job) (jobN j) then
          readWord r entry = e.weightImage.word (e.weight r.job) (jobN j) address
        else readWord r entry = 0
      else if r.region = 1 then
        if address < jobN j * j.batch then
          ∃ b < j.batch, ∃ k < jobN j, l.activationSlot (jobN j) j.batch b k = address ∧
            readWord r entry = e.activation r.job b k
        else readWord r entry = 0
      else if r.region = 2 then
        resultReadCorrect p l e t r j entry address
      else False

/-- Writes and reads are constrained when a corresponding completion is
present.  A prefix ending before completion therefore remains admissible. -/
def writesBeforeDone (e : Environment p l) (t : Trace) : Prop :=
  ∀ w ∈ t.writes, ∀ hd : w.job < t.doneCycles.length,
    w.cycle < t.doneCycles.get ⟨w.job, hd⟩

def readsBeforeDone (t : Trace) : Prop :=
  ∀ r ∈ t.reads, ∀ hd : r.job < t.doneCycles.length,
    r.cycle < t.doneCycles.get ⟨r.job, hd⟩

def outputsRegistered (d : Design2) : Prop :=
  ∀ n ∈ d.outputNames.toList,
    (∃ p ∈ d.processes.toList, n ∈ processDataNames p) ∧
    (∀ p ∈ d.processes.toList, n ∈ processDataNames p → edgeClock p ≠ none)

/-- Declaration-level interface obligations that survive the Design2 loader.

The contract is sourced from `tasks/gemm2/RULES.md:32-70`.  Package identity,
packed-field metadata, and source parameter declarations are intentionally not
reconstructed here because `Design2` does not carry them.  Those remain loader
obligations at the PDesign/envelope boundary.
-/
structure PortContract where
  name : String
  input : Bool
  output : Bool
  width : Nat

def gemm2PortContract (p : Params) : List PortContract :=
  [ { name := "clk", input := true, output := false, width := 1 }
  , { name := "rst", input := true, output := false, width := 1 }
  , { name := "job_valid", input := true, output := false, width := 1 }
  , { name := "job", input := true, output := false, width := 90 }
  , { name := "job_ready", input := false, output := true, width := 1 }
  , { name := "job_done", input := false, output := true, width := 1 }
  , { name := "rq_valid", input := false, output := true, width := 1 }
  , { name := "rq", input := false, output := true, width := 67 }
  , { name := "rq_ready", input := true, output := false, width := 1 }
  , { name := "rd_valid", input := true, output := false, width := 1 }
  , { name := "rd_data", input := true, output := false, width := 16 * 2 ^ p.1 }
  , { name := "rd_ready", input := false, output := true, width := 1 }
  , { name := "wd_valid", input := false, output := true, width := 1 }
  , { name := "wd_data", input := false, output := true, width := 16 * 2 ^ p.1 }
  , { name := "wd_ready", input := true, output := false, width := 1 } ]

def declarationMatchesPort (dc : Decl) (pc : PortContract) : Prop :=
  dc.name = pc.name ∧ dc.isInput = pc.input ∧ dc.isOutput = pc.output ∧ dc.width = pc.width

def declarationContractMatches (decls : List Decl) (ports : List PortContract) : Prop :=
  decls.length = ports.length ∧
    (∀ pc ∈ ports, ∃ dc ∈ decls, declarationMatchesPort dc pc) ∧
    (∀ dc ∈ decls, ∃ pc ∈ ports, declarationMatchesPort dc pc)

def interfaceMatches (p : Params) (d : Design2) : Prop :=
  d.name = "gemm2" ∧
    declarationContractMatches
      (d.decls.toList.filter (fun dc => dc.isInput || dc.isOutput))
      (gemm2PortContract p)

def signalNat (st : SvState) (name : String) : Nat :=
  (SvState.lookup st name).bind LVec.toNat? |>.getD 0

def signalBit (st : SvState) (name : String) : Bool := signalNat st name != 0

def packedField (word width offset : Nat) : Nat :=
  word / 2 ^ offset % 2 ^ width

def decodeJob (st : SvState) : Job :=
  let word := signalNat st "job"
  { lgn := packedField word 4 86
    batch := packedField word 16 70
    mul := packedField word 16 54
    shift := packedField word 6 48
    zp := packedField word 16 32
    lo := packedField word 16 16
    hi := packedField word 16 0 }

def decodeRequest (cycle job : Nat) (st : SvState) : Request :=
  let word := signalNat st "rq"
  { cycle := cycle
    job := job
    write := packedField word 1 66 != 0
    region := packedField word 2 64
    row := packedField word 32 32
    count := packedField word 32 0
    payload := word }

def decodeRequestsAux (job cycle : Nat) : List SvState → List Request
  | [] => []
  | st :: rest =>
      let done := signalBit st "job_done"
      let tail := decodeRequestsAux (if done then job + 1 else job) (cycle + 1) rest
      (if signalBit st "rq_valid" && signalBit st "rq_ready" then [decodeRequest cycle job st] else []) ++ tail

def decodeRequests (tr : List SvState) : List Request :=
  decodeRequestsAux 0 0 tr

def decodeOfferedRequestsAux (job cycle : Nat) : List SvState → List Request
  | [] => []
  | st :: rest =>
      let done := signalBit st "job_done"
      let tail := decodeOfferedRequestsAux (if done then job + 1 else job) (cycle + 1) rest
      (if signalBit st "rq_valid" then [decodeRequest cycle job st] else []) ++ tail

def decodeOfferedRequests (tr : List SvState) : List Request :=
  decodeOfferedRequestsAux 0 0 tr

def decodeDoneCyclesAux (cycle : Nat) : List SvState → List Nat
  | [] => []
  | st :: rest =>
      (if signalBit st "job_done" then [cycle] else []) ++ decodeDoneCyclesAux (cycle + 1) rest

def decodeDoneCycles (tr : List SvState) : List Nat :=
  decodeDoneCyclesAux 0 tr

structure PendingWrite where
  requestCycle : Nat
  job : Nat
  row : Nat
  total : Nat
  beat : Nat

structure PendingRead where
  requestCycle : Nat
  job : Nat
  region : Nat
  row : Nat
  total : Nat
  beat : Nat

def pendingReadOf (rq : Request) : PendingRead where
  requestCycle := rq.cycle
  job := rq.job
  region := rq.region
  row := rq.row
  total := rq.count
  beat := 0

def decodeWriteBeatsAux (p : Params) (job cycle : Nat) (pending : Option PendingWrite) : List SvState → List WriteBeat
  | [] => []
  | st :: rest =>
      let accepted := signalBit st "rq_valid" && signalBit st "rq_ready"
      let rq := decodeRequest cycle job st
      let transferred := signalBit st "wd_valid" && signalBit st "wd_ready"
      let current :=
        match pending with
        | none => []
        | some q =>
            if transferred then
              [{ cycle := cycle, requestCycle := q.requestCycle, job := q.job,
                 row := q.row + q.beat / 2 ^ p.2.1,
                 beat := q.beat % 2 ^ p.2.1, index := q.beat, data := signalNat st "wd_data" }]
            else []
      let afterBeat :=
        match pending with
        | none => none
        | some q =>
            if transferred then
              if q.beat + 1 = q.total then none else some { q with beat := q.beat + 1 }
            else some q
      let afterRequest :=
        match afterBeat with
        | some q => some q
        | none =>
            if accepted && rq.write && rq.region = 2 then
              some { requestCycle := cycle, job := rq.job, row := rq.row, total := rq.count * 2 ^ p.2.1, beat := 0 }
            else none
      current ++ decodeWriteBeatsAux p (if signalBit st "job_done" then job + 1 else job) (cycle + 1)
        afterRequest rest

def decodeWriteBeats (p : Params) (tr : List SvState) : List WriteBeat :=
  decodeWriteBeatsAux p 0 0 none tr

def decodeWriteOffersAux (p : Params) (job cycle : Nat) (pending : Option PendingWrite) : List SvState → List WriteBeat
  | [] => []
  | st :: rest =>
      let accepted := signalBit st "rq_valid" && signalBit st "rq_ready"
      let rq := decodeRequest cycle job st
      let transferred := signalBit st "wd_valid" && signalBit st "wd_ready"
      let current :=
        match pending with
        | none => []
        | some q =>
            if signalBit st "wd_valid" then
              [{ cycle := cycle, requestCycle := q.requestCycle, job := q.job,
                 row := q.row + q.beat / 2 ^ p.2.1,
                 beat := q.beat % 2 ^ p.2.1, index := q.beat, data := signalNat st "wd_data" }]
            else []
      let afterBeat :=
        match pending with
        | none => none
        | some q =>
            if transferred then
              if q.beat + 1 = q.total then none else some { q with beat := q.beat + 1 }
            else some q
      let afterRequest :=
        match afterBeat with
        | some q => some q
        | none =>
            if accepted && rq.write && rq.region = 2 then
              some { requestCycle := cycle, job := rq.job, row := rq.row, total := rq.count * 2 ^ p.2.1, beat := 0 }
            else none
      current ++ decodeWriteOffersAux p (if signalBit st "job_done" then job + 1 else job)
        (cycle + 1) afterRequest rest

def decodeWriteOffers (p : Params) (tr : List SvState) : List WriteBeat :=
  decodeWriteOffersAux p 0 0 none tr

def noOrphanWriteOffers (p : Params) (tr : List SvState) : Prop :=
  tr.countP (fun st => signalBit st "wd_valid") = (decodeWriteOffers p tr).length

def decodeReadBeatsAux (p : Params) (job cycle : Nat) (pending : Option PendingRead) : List SvState → List ReadBeat
  | [] => []
  | st :: rest =>
      let accepted := signalBit st "rq_valid" && signalBit st "rq_ready"
      let rq := decodeRequest cycle job st
      let transferred := signalBit st "rd_valid" && signalBit st "rd_ready"
      let current :=
        match pending with
        | none => []
        | some q =>
            if transferred then
              [{ cycle := cycle, requestCycle := q.requestCycle, job := q.job, region := q.region,
                 row := q.row + q.beat / 2 ^ p.2.1,
                 beat := q.beat % 2 ^ p.2.1, index := q.beat, data := signalNat st "rd_data" }]
            else []
      let afterBeat :=
        match pending with
        | none => none
        | some q =>
            if transferred then
              if q.beat + 1 = q.total then none else some { q with beat := q.beat + 1 }
            else some q
      let afterRequest :=
        match afterBeat with
        | some q => some q
        | none =>
            if accepted && !rq.write then
              some { (pendingReadOf rq) with total := rq.count * 2 ^ p.2.1 }
            else none
      current ++ decodeReadBeatsAux p (if signalBit st "job_done" then job + 1 else job) (cycle + 1)
        afterRequest rest

def decodeReadBeats (p : Params) (tr : List SvState) : List ReadBeat :=
  decodeReadBeatsAux p 0 0 none tr

/- Decode every `rd_valid` offer, including offers the design does not accept.
   The environment must offer only a beat belonging to a live read request and
   never before that beat's absolute due cycle. -/
def decodeReadOffersAux (p : Params) (job cycle : Nat) (pending : Option PendingRead) : List SvState → List ReadBeat
  | [] => []
  | st :: rest =>
      let accepted := signalBit st "rq_valid" && signalBit st "rq_ready"
      let rq := decodeRequest cycle job st
      let transferred := signalBit st "rd_valid" && signalBit st "rd_ready"
      let current :=
        match pending with
        | none => []
        | some q =>
            if signalBit st "rd_valid" then
              [{ cycle := cycle, requestCycle := q.requestCycle, job := q.job, region := q.region,
                 row := q.row + q.beat / 2 ^ p.2.1,
                 beat := q.beat % 2 ^ p.2.1, index := q.beat, data := signalNat st "rd_data" }]
            else []
      let afterBeat :=
        match pending with
        | none => none
        | some q =>
            if transferred then
              if q.beat + 1 = q.total then none else some { q with beat := q.beat + 1 }
            else some q
      let afterRequest :=
        match afterBeat with
        | some q => some q
        | none => if accepted && !rq.write then
            some { (pendingReadOf rq) with total := rq.count * 2 ^ p.2.1 }
          else none
      current ++ decodeReadOffersAux p (if signalBit st "job_done" then job + 1 else job) (cycle + 1)
        afterRequest rest

def decodeReadOffers (p : Params) (tr : List SvState) : List ReadBeat :=
  decodeReadOffersAux p 0 0 none tr

def noOrphanReadOffers (p : Params) (tr : List SvState) : Prop :=
  tr.countP (fun st => signalBit st "rd_valid") = (decodeReadOffers p tr).length

def readOfferTiming (e : Environment p l) (t : Trace) : Prop :=
  ∀ rdb ∈ decodeReadOffers p t.states, ∃ r ∈ t.requests,
    r.cycle = rdb.requestCycle ∧ r.job = rdb.job ∧ ¬ r.write ∧ r.region = rdb.region ∧
      rdb.cycle ≥ r.cycle + absoluteBeatOffset e.periodPs rdb.index

def transferredWriteBeats (tr : List SvState) : Nat :=
  tr.countP (fun st => signalBit st "wd_valid" && signalBit st "wd_ready")

def transferredReadBeats (tr : List SvState) : Nat :=
  tr.countP (fun st => signalBit st "rd_valid" && signalBit st "rd_ready")

def noOrphanWriteBeats (p : Params) (tr : List SvState) : Prop :=
  transferredWriteBeats tr = (decodeWriteBeats p tr).length

def noOrphanReadBeats (p : Params) (tr : List SvState) : Prop :=
  transferredReadBeats tr = (decodeReadBeats p tr).length

def onePortTransfer (tr : List SvState) : Prop :=
  ∀ st ∈ tr, !(signalBit st "rd_valid" && signalBit st "rd_ready" &&
    signalBit st "wd_valid" && signalBit st "wd_ready")

def bitAt (states : List SvState) (cycle : Nat) (name : String) : Bool :=
  (states[cycle]?).map (fun st => signalBit st name) |>.getD false

def acceptedJobIndex (stim : List SvState) (t : Trace) (cycle : Nat) : Nat :=
  (List.range cycle).countP (fun c => bitAt stim c "job_valid" && bitAt t.states c "job_ready")

def doneJobIndex (t : Trace) (cycle : Nat) : Nat :=
  (List.range cycle).countP (fun c => bitAt t.states c "job_done")

def requestLifetime (e : Environment p l) (stim : List SvState) (t : Trace) : Prop :=
  ∀ r ∈ t.requests,
    r.job < e.jobs.length ∧
    r.cycle < stim.length ∧
    (bitAt t.states r.cycle "rq_valid" && bitAt t.states r.cycle "rq_ready") ∧
    (!(bitAt stim r.cycle "job_valid")) ∧ (!(bitAt t.states r.cycle "job_done")) ∧
    acceptedJobIndex stim t r.cycle > r.job ∧
    doneJobIndex t r.cycle = r.job

def stimulusRealizes (e : Environment p l) (stim : List SvState) (t : Trace) : Prop :=
  stim.length = t.states.length ∧
  (List.range stim.length).countP (fun c => bitAt stim c "job_valid" && bitAt t.states c "job_ready") ≤
    e.jobs.length ∧
  (∀ (c : Nat) (st : SvState), stim[c]? = some st →
    bitAt stim c "job_valid" && bitAt t.states c "job_ready" →
      ∃ h : acceptedJobIndex stim t c < e.jobs.length,
        decodeJob st = e.jobs.get ⟨acceptedJobIndex stim t c, h⟩)

def jobControlSafety (e : Environment p l) (stim : List SvState) (t : Trace) : Prop :=
  requestLifetime e stim t ∧
  (∀ (c : Nat) (st : SvState), stim[c]? = some st →
    signalBit st "job_valid" →
      let k := acceptedJobIndex stim t c
      k = 0 ∨ ∃ d < c, bitAt t.states d "job_done" ∧
          doneJobIndex t d + 1 = k) ∧
  (∀ (c : Nat) (st : SvState), stim[c]? = some st →
    signalBit st "job_valid" && bitAt t.states c "job_ready" →
      let k := acceptedJobIndex stim t c
      k = 0 ∨ ∃ d < c, bitAt t.states d "job_done" ∧
          doneJobIndex t d + 1 = k) ∧
  (∀ (c : Nat) (st : SvState), stim[c]? = some st →
    (signalBit st "job_valid" && bitAt t.states c "job_ready" →
      doneJobIndex t c = acceptedJobIndex stim t c ∧
      ∃ h : acceptedJobIndex stim t c < e.jobs.length,
        decodeJob st = e.jobs.get ⟨acceptedJobIndex stim t c, h⟩) ∧
    (bitAt t.states c "job_done" → doneJobIndex t c < acceptedJobIndex stim t c))

def writeTiming (e : Environment p l) (t : Trace) : Prop :=
  ∀ w ∈ t.writes, ∃ r ∈ t.requests,
    r.cycle = w.requestCycle ∧ r.job = w.job ∧ r.write ∧ r.region = 2 ∧
      w.cycle ≥ r.cycle + absoluteBeatOffset e.periodPs w.index

def readTiming (e : Environment p l) (t : Trace) : Prop :=
  ∀ rdb ∈ t.reads, ∃ r ∈ t.requests,
    r.cycle = rdb.requestCycle ∧ r.job = rdb.job ∧ ¬ r.write ∧ r.region = rdb.region ∧
      rdb.cycle ≥ r.cycle + absoluteBeatOffset e.periodPs rdb.index

def validHeld (tr : List SvState) (valid ready payload : String) : Prop :=
  ∀ c st, tr[c]? = some st → signalBit st valid && !signalBit st ready →
    tr[c + 1]? = none ∨
      ∃ st', tr[c + 1]? = some st' ∧ signalBit st' valid ∧
        signalNat st' payload = signalNat st payload

def requestBeatCount (p : Params) (r : Request) : Nat := r.count * 2 ^ p.2.1

def requestComplete (p : Params) (t : Trace) (r : Request) : Prop :=
  if r.write then
    (t.writes.filter (fun w => decide (w.job = r.job ∧ w.requestCycle = r.cycle))).length =
        requestBeatCount p r ∧
      ∀ i < requestBeatCount p r, ∃ w ∈ t.writes,
        w.job = r.job ∧ w.index = i ∧
        w.requestCycle = r.cycle ∧
        w.row = r.row + i / 2 ^ p.2.1 ∧ w.beat = i % 2 ^ p.2.1
  else
    (t.reads.filter (fun rd => decide (rd.job = r.job ∧ rd.requestCycle = r.cycle))).length =
        requestBeatCount p r ∧
      ∀ i < requestBeatCount p r, ∃ rd ∈ t.reads,
        rd.job = r.job ∧ rd.region = r.region ∧ rd.index = i ∧
        rd.requestCycle = r.cycle ∧
        rd.row = r.row + i / 2 ^ p.2.1 ∧ rd.beat = i % 2 ^ p.2.1

def requestReadBeatOverlaps (r : Request) (rd : ReadBeat) : Prop :=
  ¬ r.write ∧ r.region ≠ 2 ∧ rd.job = r.job ∧ rd.region = r.region ∧
    r.row ≤ rd.row ∧ rd.row < r.row + r.count

def offeredRequestSafe (p : Params) (l : Layout p) (e : Environment p l)
    (stim : List SvState) (t : Trace) (r : Request) : Prop :=
  requestInRegion p l e r ∧
    acceptedJobIndex stim t (r.cycle + 1) > r.job ∧
    (∀ hd : r.job < t.doneCycles.length, r.cycle < t.doneCycles.get ⟨r.job, hd⟩) ∧
    ((¬ r.write ∧ r.region ≠ 2) →
      ¬ ∃ old ∈ t.requests,
        old.job = r.job ∧ old.write = r.write ∧ old.region = r.region ∧
        old.row = r.row ∧ old.count = r.count ∧ old.cycle < r.cycle) ∧
    ¬ ∃ rd ∈ decodeReadBeats p t.states, requestReadBeatOverlaps r rd

def offeredRequestsSafe (p : Params) (l : Layout p) (e : Environment p l)
    (stim : List SvState) (t : Trace) : Prop :=
  ∀ r ∈ decodeOfferedRequests t.states, offeredRequestSafe p l e stim t r

def offeredWriteSafe (p : Params) (l : Layout p) (e : Environment p l)
    (t : Trace) (wb : WriteBeat) : Prop :=
  ∃ r ∈ t.requests,
    r.cycle = wb.requestCycle ∧ r.job = wb.job ∧ r.write ∧ r.region = 2 ∧
    wb.index < requestBeatCount p r ∧
    (∀ hd : wb.job < t.doneCycles.length, wb.cycle < t.doneCycles.get ⟨wb.job, hd⟩)

def offeredWritesSafe (p : Params) (l : Layout p) (e : Environment p l)
    (t : Trace) : Prop :=
  ∀ wb ∈ decodeWriteOffers p t.states, offeredWriteSafe p l e t wb

def requestsSerial (t : Trace) : Prop :=
  ∀ r₁ ∈ t.requests, ∀ r₂ ∈ t.requests, r₁.cycle < r₂.cycle →
    (∀ w ∈ t.writes, w.requestCycle = r₁.cycle → w.cycle < r₂.cycle) ∧
    (∀ r ∈ t.reads, r.requestCycle = r₁.cycle → r.cycle < r₂.cycle)

/-- The rules say that "the environment's pauses and a clock slower than the beat
 never add" to the hold count, and refuse a run above **2**.  We count the
 design's held cycles directly. -/
def jobAtCycle (t : Trace) (cycle : Nat) : Nat :=
  (t.doneCycles.take cycle).length

def nominalWriteBeatDue (p : Params) (l : Layout p) (e : Environment p l) (t : Trace) (cycle : Nat) : Bool :=
  t.requests.any (fun r =>
    r.write && (List.range (requestBeatCount p r)).any (fun i =>
      r.cycle + absoluteBeatOffset e.periodPs i = cycle))

def heldReadCycles (t : Trace) (job : Nat) : Nat :=
  (List.zip (List.range t.states.length) t.states).countP (fun pair =>
    let (cycle, st) := pair
    jobAtCycle t cycle = job && signalBit st "rd_valid" && !signalBit st "rd_ready")

def heldWriteCycles (p : Params) (l : Layout p) (e : Environment p l) (t : Trace) (job : Nat) : Nat :=
  (List.zip (List.range t.states.length) t.states).countP (fun pair =>
    let (cycle, st) := pair
    jobAtCycle t cycle = job && signalBit st "wd_ready" &&
      !signalBit st "wd_valid" && nominalWriteBeatDue p l e t cycle)

def aggregateHoldBound (p : Params) (l : Layout p) (e : Environment p l) (t : Trace) : Prop :=
  ∀ h, h < e.jobs.length →
    heldReadCycles t h ≤ 2 ∧ heldWriteCycles p l e t h ≤ 2

def inputValidHeld (stim states : List SvState) (valid ready payload : String) : Prop :=
  ∀ c st out, stim[c]? = some st → states[c]? = some out →
    signalBit st valid && !signalBit out ready →
      stim[c + 1]? = none ∨ states[c + 1]? = none ∨
        ∃ st' out', stim[c + 1]? = some st' ∧ states[c + 1]? = some out' ∧
          signalBit st' valid ∧ signalNat st' payload = signalNat st payload

def environmentDuties (p : Params) (l : Layout p) (e : Environment p l)
    (stim : List SvState) (t : Trace) : Prop :=
  stimulusRealizes e stim t ∧
  readDataCorrect p l e t ∧
  writeTiming e t ∧
  readTiming e t ∧
  noOrphanReadOffers p t.states ∧
  readOfferTiming e t ∧
  inputValidHeld stim t.states "job_valid" "job_ready" "job" ∧
  inputValidHeld stim t.states "rd_valid" "rd_ready" "rd_data"

def safetyClauses (p : Params) (l : Layout p) (e : Environment p l)
    (d : Design2) (stim : List SvState) (t : Trace) : Prop :=
  jobControlSafety e stim t ∧
  requestsSerial t ∧
  (∀ r ∈ t.requests, requestInRegion p l e r) ∧
  noOrphanWriteBeats p t.states ∧
  noOrphanReadBeats p t.states ∧
  onePortTransfer t.states ∧
  writesBeforeDone e t ∧
  readsBeforeDone t ∧
  aggregateHoldBound p l e t ∧
  validHeld t.states "rq_valid" "rq_ready" "rq" ∧
  validHeld t.states "wd_valid" "wd_ready" "wd_data" ∧
  offeredRequestsSafe p l e stim t ∧
  noOrphanWriteOffers p t.states ∧
  offeredWritesSafe p l e t ∧
  outputsRegistered d ∧ XSafe d ∧ run2ClockGuard d = .ok ()

def acceptedJobCount (stim : List SvState) (t : Trace) : Nat :=
  (List.range stim.length).countP (fun c => bitAt stim c "job_valid" && bitAt t.states c "job_ready")

def allJobsAccepted (e : Environment p l) (stim : List SvState) (t : Trace) : Prop :=
  acceptedJobCount stim t = e.jobs.length

def progressBound (p : Params) (jobs : List Job) : Nat :=
  jobs.foldl (fun acc j => acc + (j.batch * 2 ^ (jobN j - p.1)) + 1) 0

def progressClauses (p : Params) (l : Layout p) (e : Environment p l)
    (stim : List SvState) (t : Trace) (dumps : List ResultDump) : Prop :=
  allJobsAccepted e stim t ∧
  (∀ r ∈ t.requests, requestComplete p t r) ∧
  t.doneCycles.length = e.jobs.length ∧
  resultCorrect p l e t ∧
  resultDumpsCorrect p l e t dumps

def acceptedAt (stim : List SvState) (t : Trace) (cycle : Nat) : Prop :=
  bitAt stim cycle "job_valid" && bitAt t.states cycle "job_ready"

/-- Progress is promised only after all jobs are accepted and the claimed number
of cycles not held up by the environment has elapsed.  A finite prefix need not
contain a completion. -/
def environmentHeldUp (e : Environment p l) (t : Trace) (cycle : Nat) : Bool :=
  match t.states[cycle]? with
  | none => false
  | some st =>
      (signalBit st "job_valid" && !signalBit st "job_ready") ||
      (signalBit st "rq_valid" && !signalBit st "rq_ready") ||
      (signalBit st "wd_valid" && !signalBit st "wd_ready") ||
      (!signalBit st "rd_valid" && t.requests.any (fun r =>
        (!r.write && (List.range (requestBeatCount p r)).any (fun i =>
          r.cycle + absoluteBeatOffset e.periodPs i = cycle)))) ||
      (!signalBit st "wd_valid" && t.requests.any (fun r =>
        (r.write && (List.range (requestBeatCount p r)).any (fun i =>
          r.cycle + absoluteBeatOffset e.periodPs i = cycle))))

def acceptedJobCountUpTo (stim : List SvState) (t : Trace) (cycle : Nat) : Nat :=
  (List.range (cycle + 1)).countP (fun c =>
    bitAt stim c "job_valid" && bitAt t.states c "job_ready")

def nonHeldCyclesAfterAcceptance (e : Environment p l) (stim : List SvState)
    (t : Trace) : Nat :=
  let total := acceptedJobCount stim t
  (List.range t.states.length).countP (fun c =>
    total = acceptedJobCountUpTo stim t c &&
      !(bitAt stim c "job_valid" && bitAt t.states c "job_ready") &&
      !environmentHeldUp e t c)

def enoughEnvironmentCycles (e : Environment p l) (stim : List SvState)
    (t : Trace) (bound : Nat) : Prop :=
  allJobsAccepted e stim t ∧ nonHeldCyclesAfterAcceptance e stim t ≥ bound

def controlSignature (st : SvState) :
    Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  (signalNat st "job_valid", signalNat st "job_ready", signalNat st "job_done",
    signalNat st "rq_valid", signalNat st "rq_ready", signalNat st "rd_valid",
    signalNat st "rd_ready", signalNat st "wd_valid", signalNat st "wd_ready")

def sameControl (a b : List SvState) : Prop :=
  a.map controlSignature = b.map controlSignature ∧
  a.map (fun st => if signalBit st "rq_valid" then signalNat st "rq" else 0) =
    b.map (fun st => if signalBit st "rq_valid" then signalNat st "rq" else 0)

def sameRequests (a b : List SvState) : Prop :=
  (decodeRequests a).map (fun r => (r.cycle, r.job, r.write, r.region, r.row, r.count)) =
    (decodeRequests b).map (fun r => (r.cycle, r.job, r.write, r.region, r.row, r.count))

def sameWriteLocations (p : Params) (a b : List SvState) : Prop :=
  (decodeWriteBeats p a).map (fun w => (w.cycle, w.requestCycle, w.job, w.row, w.beat, w.index)) =
    (decodeWriteBeats p b).map (fun w => (w.cycle, w.requestCycle, w.job, w.row, w.beat, w.index))

def sameReadLocations (p : Params) (a b : List SvState) : Prop :=
  (decodeReadBeats p a).map (fun r => (r.cycle, r.requestCycle, r.job, r.region, r.row, r.beat, r.index)) =
    (decodeReadBeats p b).map (fun r => (r.cycle, r.requestCycle, r.job, r.region, r.row, r.beat, r.index))

def eraseData (st : SvState) : SvState :=
  st.filter fun pair => pair.1 != "rd_data"

def sameExceptData (a b : List SvState) : Prop :=
  a.map eraseData = b.map eraseData

def dataIndependent (p : Params) (d : Design2) : Prop :=
  ∀ st₀, PowerUp d st₀ → ∀ σ stim₁ stim₂ tr₁ tr₂,
    KnownStim d stim₁ → KnownStim d stim₂ →
    sameExceptData stim₁ stim₂ →
    RunsAt d σ st₀ stim₁ tr₁ → RunsAt d σ st₀ stim₂ tr₂ →
      sameControl tr₁ tr₂ ∧ sameRequests tr₁ tr₂ ∧
        sameReadLocations p tr₁ tr₂ ∧ sameWriteLocations p tr₁ tr₂

def decodedTrace (p : Params) (tr : List SvState) : Trace where
  states := tr
  requests := decodeRequests tr
  reads := decodeReadBeats p tr
  writes := decodeWriteBeats p tr
  doneCycles := decodeDoneCycles tr

def modelsEnvironment (p : Params) (l : Layout p) (e : Environment p l) (d : Design2) : Prop :=
  (∃ st₀, PowerUp d st₀ ∧ ∃ σ stim tr,
    KnownStim d stim ∧ RunsAt d σ st₀ stim tr ∧
      environmentDuties p l e stim (decodedTrace p tr) ∧
      safetyClauses p l e d stim (decodedTrace p tr)) ∧
  ∃ bound : Nat,
    bound = progressBound p e.jobs ∧
    ModelsPU d (fun stim tr =>
      let t := decodedTrace p tr
      environmentDuties p l e stim t →
        safetyClauses p l e d stim t ∧
        (enoughEnvironmentCycles e stim t bound →
          ∃ dumps, progressClauses p l e stim t dumps))

def Statement (sem : Nat → Nat → Nat → Design2) : Prop :=
  ∀ p, inRange p → ∃ l : Layout p, ∃ image : WeightImage,
    image.published p.1 p.2.1 ∧ ∀ d : Design2, d = sem p.1 p.2.1 p.2.2 →
      interfaceMatches p d ∧ TerminatesPU d ∧ dataIndependent p d ∧
      (∀ e : Environment p l, e.jobs ≠ [] → e.weightImage = image →
        modelsEnvironment p l e d)

theorem identityRectBijection (rows cols : Nat) :
    RectBijection rows cols (fun i j => i * cols + j) := by
  by_cases hc : cols = 0
  · subst hc
    simp [RectBijection]
  · have hc' : 0 < cols := Nat.pos_of_ne_zero hc
    constructor
    · intro i hi j hj
      have hstep : i * cols + j < (i + 1) * cols := by
        rw [Nat.succ_mul]
        exact Nat.add_lt_add_left hj _
      have htop : (i + 1) * cols ≤ rows * cols := by
        exact Nat.mul_le_mul_right cols (Nat.succ_le_of_lt hi)
      exact Nat.lt_of_lt_of_le hstep htop
    constructor
    · intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ h
      have hm₁ : (i₁ * cols + j₁) % cols = j₁ := by
        rw [show i₁ * cols + j₁ = j₁ + cols * i₁ by
          rw [Nat.mul_comm i₁ cols, Nat.add_comm]]
        simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj₁]
      have hm₂ : (i₂ * cols + j₂) % cols = j₂ := by
        rw [show i₂ * cols + j₂ = j₂ + cols * i₂ by
          rw [Nat.mul_comm i₂ cols, Nat.add_comm]]
        simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj₂]
      change i₁ * cols + j₁ = i₂ * cols + j₂ at h
      have hjEq : j₁ = j₂ := by
        calc
          j₁ = (i₁ * cols + j₁) % cols := hm₁.symm
          _ = (i₂ * cols + j₂) % cols := congrArg (fun z => z % cols) h
          _ = j₂ := hm₂
      subst j₂
      have hprod : i₁ * cols = i₂ * cols := Nat.add_right_cancel h
      exact ⟨Nat.mul_right_cancel hc' hprod, rfl⟩
    · intro s hs
      refine ⟨s / cols, ?_, s % cols, Nat.mod_lt _ hc', ?_⟩
      · exact (Nat.div_lt_iff_lt_mul hc').2 (by simpa [Nat.mul_comm] using hs)
      · change (s / cols) * cols + s % cols = s
        simpa [Nat.mul_comm] using Nat.div_add_mod s cols

def identityLayout (p : Params) : Layout p where
  activationSlot := fun n _ b k => b * n + k
  resultSlot := fun n _ b i => b * n + i
  sharedData := by intros; rfl
  activationBijection := fun n batch => identityRectBijection batch n
  resultBijection := fun n batch => identityRectBijection batch n
  activationRegion := by
    intro n batch b k hb hk
    exact (identityRectBijection batch n).1 b hb k hk
  resultRegion := by
    intro n batch b i hb hi
    exact (identityRectBijection batch n).1 b hb i hi

def zeroJob (p : Params) : Job :=
  { lgn := p.1, batch := 1, mul := 0, shift := 0, zp := 0, lo := 0, hi := 0 }

def zeroEnvironmentWithImage (p : Params) (l : Layout p) (image : WeightImage) : Environment p l where
  jobs := [zeroJob p]
  weight := fun _ _ _ => 0
  activation := fun _ _ _ => 0
  initialResult := fun _ _ => 0
  weightImage := image
  legalJobs := by
    intro j hj
    rcases List.mem_singleton.mp hj with rfl
    simp [zeroJob, Job.legal]
  weightBound := by
    intro h hh i k hi hk
    simp
  activationBound := by
    intro h hh b k hb hk
    simp
  initialResultBound := by
    intro h hh address ha
    simp
  periodPs := 1875
  periodPositive := by decide
  memoryTiming := fun _ => (ceilDivNat 40000 1875, ceilDivNat 1875 1875)
  timingPositive := by intro k; simp [ceilDivNat]
  timingLatencyProjection := by intro k; simp [ceilDivNat]
  timingBeatProjection := by intro k; simp [ceilDivNat]

def zeroEnvironment (p : Params) (l : Layout p) : Environment p l :=
  zeroEnvironmentWithImage p l {
    storage := .null
    declaration := .null
    words := fun _ n => n * n
    word := fun _ _ _ => 0
    wordsExact := by intro weight n; simp
    wordBound := by intro weight n addr h; simp }

theorem environment_nonempty (p : Params) (l : Layout p) :
    (zeroEnvironment p l).jobs ≠ [] := by
  simp [zeroEnvironment, zeroEnvironmentWithImage]

theorem environment_nonempty_with_image (p : Params) (l : Layout p) (image : WeightImage) :
    (zeroEnvironmentWithImage p l image).jobs ≠ [] ∧
      (zeroEnvironmentWithImage p l image).weightImage = image := by
  simp [zeroEnvironmentWithImage]

end SvGolf.Tasks.Gemm2

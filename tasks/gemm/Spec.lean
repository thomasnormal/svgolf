import SvGolf.TaskSeq
import tasks.WeightImage

/-!
# Task `gemm`: ranked stream contract

This is the ranked-task statement for `gemm`.  Its four clauses follow `tasks/gemm/RULES.md` and its
mathematical oracle is independent of the simulator.  `Observation.decode` defines the packed-port decoding
used to turn a `Design2` trace into the event trace below.  The statement is checked against the published
checker and oracle at the declaration boundary.


This module states the existential ranked contract for the task. It defines the legal parameter and job ranges, the reference arithmetic, the layouts and event traces used by the contract. The specification covers the result, memory, control and data-independence obligations. It does not prove that an RTL design meets those obligations, and it does not describe synthesis area, timing, routing, or the checker implementation.
-/

namespace SvGolf.Tasks.Gemm

open LeanModels.Sv SvGolf

abbrev Params := Nat × Nat

def inRange (p : Params) : Prop := 2 ≤ p.1 ∧ p.1 ≤ 7 ∧ 1 ≤ p.2 ∧ p.2 ≤ 1024

def entries (p : Params) : Nat := 2 ^ p.1

structure Job where
  lgn : Nat
  batch : Nat
  mul : Nat
  shift : Nat
  zp : Nat
  lo : Nat
  hi : Nat
deriving DecidableEq, Repr

def Job.legal (p : Params) (j : Job) : Prop :=
  p.1 ≤ j.lgn ∧ j.lgn ≤ p.1 + 5 ∧ 1 ≤ j.batch ∧ j.batch ≤ 65535 ∧
    j.batch * 2 ^ (j.lgn - p.1) ≤ 2 ^ 17 ∧ j.mul < 2 ^ 16 ∧ j.shift < 64 ∧
    j.zp < 2 ^ 16 ∧ j.lo ≤ j.hi ∧ j.hi < 2 ^ 16

structure Data where
  weight : Nat → Nat → Nat → Int
  activation : Nat → Nat → Nat → Nat

def roundedScale (acc : Int) (j : Job) : Nat :=
  let product := acc * j.mul
  let rounded := if j.shift = 0 then product else (product + 2 ^ (j.shift - 1)) / 2 ^ j.shift
  Int.toNat (max (j.lo : Int) (min (j.hi : Int) (rounded + j.zp)))

def oracle (p : Params) (j : Job) (d : Data) (b i : Nat) : Nat :=
  roundedScale
    ((List.range (2 ^ j.lgn)).foldl (fun acc k => acc + d.weight 0 i k * d.activation 0 b k) 0)
    j

structure Request where
  cycle : Nat
  job : Nat
  addr : Nat
  len : Nat
deriving DecidableEq, Repr

structure StoreRead where
  cycle : Nat
  job : Nat
  vector : Nat
  segment : Nat
deriving DecidableEq, Repr

structure StoreWrite where
  cycle : Nat
  job : Nat
  vector : Nat
  segment : Nat
  value : Nat
deriving DecidableEq, Repr

structure WeightBeat where
  cycle : Nat
  requestCycle : Nat
  job : Nat
  addr : Nat
  index : Nat
  data : Nat
deriving DecidableEq, Repr

structure Control where
  job : Nat
  cycle : Nat
  jobReady : Bool
  jobValid : Bool
  jobDone : Bool
  rqValid : Bool
  rqReady : Bool
  rdValid : Bool
  rdReady : Bool
  xRd : Bool
  yWr : Bool
  rqAddr : Nat
  rqLen : Nat
  xVector : Nat
  xSegment : Nat
  yVector : Nat
  ySegment : Nat
  yData : Nat
deriving DecidableEq, Repr

structure EventTrace where
  requests : List Request
  reads : List StoreRead
  writes : List StoreWrite
  controls : List Control
deriving Repr

/- The checker has exactly these three declaration forms.  The formula parser and
   the per-size bijection/index checks live at the declaration boundary.  The
   semantic statement retains their common result: a weight-only image of exactly
   N*N bounded words, with placement included in `word`. -/
inductive WeightStorage
  | null
  | where
  | image
deriving DecidableEq, Repr

structure WeightImage where
  storage : WeightStorage
  declaration : WeightDeclaration
  words : (Nat → Nat → Nat → Int) → Nat → Nat
  word : (Nat → Nat → Nat → Int) → Nat → Nat → Nat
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

def WeightImage.published (entryLog : Nat) (image : WeightImage) : Prop :=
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
            mod16 (weight 0 i j)
  | .where formula =>
      ∀ lgn, entryLog ≤ lgn → lgn ≤ entryLog + 5 → ∀ weight i j,
        let n := 2 ^ lgn
        let e := 2 ^ entryLog
        i < n → j < n →
        formula.safeAt (whereEnv i j n e 1) ∧
        0 ≤ formula.eval (whereEnv i j n e 1) ∧ formula.eval (whereEnv i j n e 1) < n * n ∧
        image.word weight n (formula.eval (whereEnv i j n e 1)).toNat = mod16 (weight 0 i j) ∧
        (∀ i₁ < n, ∀ j₁ < n, ∀ i₂ < n, ∀ j₂ < n,
          formula.eval (whereEnv i₁ j₁ n e 1) = formula.eval (whereEnv i₂ j₂ n e 1) →
            i₁ = i₂ ∧ j₁ = j₂) ∧
        (∀ addr < n * n, ∃ i' < n, ∃ j' < n,
          formula.eval (whereEnv i' j' n e 1) = addr)
  | .image formula =>
      ∀ lgn, entryLog ≤ lgn → lgn ≤ entryLog + 5 → ∀ weight,
        (∀ i j, -(2 ^ 15 : Int) ≤ weight 0 i j ∧ weight 0 i j < 2 ^ 15) → ∀ p,
        let n := 2 ^ lgn
        let e := 2 ^ entryLog
        p < n * n →
        formula.indexSafeAt (imageEnv p n e 1) ∧
        formula.indicesBoundAt (imageEnv p n e 1) n ∧
        formula.safeAt (imageEnv p n e 1) (fun i j => weight 0 i j) ∧
        image.word weight n p = mod16 (formula.eval (imageEnv p n e 1) (fun i j => weight 0 i j)))

structure Environment (p : Params) where
  jobs : List Job
  data : Nat → Data
  weightImage : WeightImage
  latency : Nat → Nat
  beatSpacing : Nat → Nat
  legalJobs : ∀ j, j ∈ jobs → j.legal p
  weightBound : ∀ h : Nat, ∀ hh : h < jobs.length, ∀ i k,
    i < 2 ^ (jobs.get ⟨h, hh⟩).lgn → k < 2 ^ (jobs.get ⟨h, hh⟩).lgn →
    -(2 ^ 15 : Int) ≤ (data h).weight 0 i k ∧ (data h).weight 0 i k < 2 ^ 15
  activationBound : ∀ h : Nat, ∀ hh : h < jobs.length, ∀ b k,
    b < (jobs.get ⟨h, hh⟩).batch → k < 2 ^ (jobs.get ⟨h, hh⟩).lgn →
    0 ≤ (data h).activation 0 b k ∧ (data h).activation 0 b k < 2 ^ 16
  legalTiming : ∀ n, latency n = p.2 ∧ 1 ≤ beatSpacing n

def Environment.nonempty (p : Params) : Prop := ∃ e : Environment p, e.jobs ≠ []

def ceilDiv (value width : Nat) : Nat :=
  if value = 0 then 0 else (value + width - 1) / width

def weightBeats (p : Params) (e : Environment p) (h : Nat) (j : Job) : Nat :=
  ceilDiv (e.weightImage.words (e.data h).weight (2 ^ j.lgn)) (2 ^ p.1)

def requestInImage (p : Params) (e : Environment p) (r : Request) : Prop :=
  ∃ h : r.job < e.jobs.length,
    r.len > 0 ∧ r.addr + r.len ≤ weightBeats p e r.job (e.jobs.get ⟨r.job, h⟩)

def readInJob (p : Params) (e : Environment p) (r : StoreRead) : Prop :=
  ∃ h : r.job < e.jobs.length,
    r.vector < (e.jobs.get ⟨r.job, h⟩).batch ∧
    r.segment < 2 ^ ((e.jobs.get ⟨r.job, h⟩).lgn - p.1)

def writeInJob (p : Params) (e : Environment p) (w : StoreWrite) : Prop :=
  ∃ h : w.job < e.jobs.length,
    w.vector < (e.jobs.get ⟨w.job, h⟩).batch ∧
    w.segment < 2 ^ ((e.jobs.get ⟨w.job, h⟩).lgn - p.1)

def expectedWrite (p : Params) (e : Environment p) (w : StoreWrite) : Prop :=
  ∃ h : w.job < e.jobs.length, ∃ b < (e.jobs.get ⟨w.job, h⟩).batch,
    ∃ s < 2 ^ ((e.jobs.get ⟨w.job, h⟩).lgn - p.1),
      w.vector = b ∧ w.segment = s ∧
      w.value = (List.range (2 ^ p.1)).foldl
        (fun acc k => acc + (oracle p (e.jobs.get ⟨w.job, h⟩) (e.data w.job) b
          (s * 2 ^ p.1 + k) * 2 ^ (16 * k))) 0

def outputRegistered (d : Design2) : Prop :=
  ∀ n ∈ d.outputNames.toList,
    (∃ proc ∈ d.processes.toList, n ∈ processDataNames proc) ∧
    (∀ proc ∈ d.processes.toList, n ∈ processDataNames proc → edgeClock proc ≠ none)

def oneDonePerJob (e : Environment p) (t : EventTrace) : Prop :=
  ∀ h : Nat, h < e.jobs.length → t.controls.countP (fun c => c.job = h ∧ c.jobDone) = 1

def acceptedJobs (t : EventTrace) : List Nat :=
  (t.controls.filter (fun c => c.jobValid && c.jobReady)).map Control.job

def doneJobs (t : EventTrace) : List Nat :=
  (t.controls.filter (fun c => c.jobDone)).map Control.job

def acceptedBefore (t : EventTrace) (job cycle : Nat) : Prop :=
  ∃ (c : Control), c ∈ t.controls ∧ c.job = job ∧ c.jobValid = true ∧ c.jobReady = true ∧ c.cycle < cycle

def doneAfter (t : EventTrace) (job cycle : Nat) : Prop :=
  ∃ (c : Control), c ∈ t.controls ∧ c.job = job ∧ c.jobDone ∧ cycle ≤ c.cycle

def jobProtocol (e : Environment p) (t : EventTrace) : Prop :=
  acceptedJobs t = List.range e.jobs.length ∧
  doneJobs t = List.range e.jobs.length ∧
  (∀ c ∈ t.controls, c.jobDone → acceptedBefore t c.job c.cycle) ∧
  (∀ c ∈ t.controls, c.jobValid && c.jobReady →
    (t.controls.take c.cycle).countP (fun q => q.jobValid && q.jobReady) =
      (t.controls.take c.cycle).countP (fun q => q.jobDone))

def allResultsWritten (p : Params) (e : Environment p) (t : EventTrace) : Prop :=
  ∀ h : Nat, ∀ hj : h < e.jobs.length, ∀ b < (e.jobs.get ⟨h, hj⟩).batch,
    ∀ s < 2 ^ ((e.jobs.get ⟨h, hj⟩).lgn - p.1),
      ∃ w ∈ t.writes, ∃ c ∈ t.controls,
        w.job = h ∧ w.vector = b ∧ w.segment = s ∧ expectedWrite p e w ∧
        c.job = h ∧ c.jobDone ∧ w.cycle ≤ c.cycle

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

def Observation.control (job cycle : Nat) (st : SvState) : Control :=
  { job := job
    cycle := cycle
    jobReady := signalBit st "job_ready"
    jobValid := signalBit st "job_valid"
    jobDone := signalBit st "job_done"
    rqValid := signalBit st "rq_valid"
    rqReady := signalBit st "rq_ready"
    rdValid := signalBit st "rd_valid"
    rdReady := signalBit st "rd_ready"
    xRd := signalBit st "x_rd"
    yWr := signalBit st "y_wr"
    rqAddr := signalNat st "rq" / 2 ^ 24
    rqLen := signalNat st "rq" % 2 ^ 24
    xVector := signalNat st "x_addr" / 2 ^ 5
    xSegment := signalNat st "x_addr" % 2 ^ 5
    yVector := signalNat st "y_addr" / 2 ^ 5
    ySegment := signalNat st "y_addr" % 2 ^ 5
    yData := signalNat st "y_data" }

def Observation.decodeAux (job cycle : Nat) : List SvState → EventTrace
  | [] => { requests := [], reads := [], writes := [], controls := [] }
  | st :: rest =>
      let c := control job cycle st
      let tail := decodeAux (if c.jobDone then job + 1 else job) (cycle + 1) rest
      { requests := (if c.rqValid && c.rqReady then [{ cycle := cycle, job := job, addr := c.rqAddr, len := c.rqLen }] else []) ++ tail.requests
        reads := (if c.xRd then [{ cycle := cycle, job := job, vector := c.xVector, segment := c.xSegment }] else []) ++ tail.reads
        writes := (if c.yWr then [{ cycle := cycle, job := job, vector := c.yVector, segment := c.ySegment, value := c.yData }] else []) ++ tail.writes
        controls := c :: tail.controls }

def Observation.decode (_ : Design2) (tr : List SvState) : EventTrace :=
  decodeAux 0 0 tr

structure PendingWeight where
  requestCycle : Nat
  job : Nat
  addr : Nat
  len : Nat
  beat : Nat

def decodeWeightBeatsAux (job cycle : Nat) (pending : Option PendingWeight) : List SvState → List WeightBeat
  | [] => []
  | st :: rest =>
      let accepted := signalBit st "rq_valid" && signalBit st "rq_ready"
      let addr := signalNat st "rq" / 2 ^ 24
      let len := signalNat st "rq" % 2 ^ 24
      let transferred := signalBit st "rd_valid" && signalBit st "rd_ready"
      let current :=
        match pending with
        | none => []
        | some q =>
            if transferred then
              [{ cycle := cycle, requestCycle := q.requestCycle, job := q.job, addr := q.addr + q.beat,
                 index := q.beat, data := signalNat st "rd_data" }]
            else []
      let afterBeat :=
        match pending with
        | none => none
        | some q =>
            if transferred then
              if q.beat + 1 = q.len then none else some { q with beat := q.beat + 1 }
            else some q
      let afterRequest :=
        match afterBeat with
        | some q => some q
        | none => if accepted then some { requestCycle := cycle, job := job, addr := addr, len := len, beat := 0 } else none
      current ++ decodeWeightBeatsAux (if signalBit st "job_done" then job + 1 else job) (cycle + 1)
        afterRequest rest

def decodeWeightBeats (tr : List SvState) : List WeightBeat :=
  decodeWeightBeatsAux 0 0 none tr

def transferredWeightBeats (states : List SvState) : Nat :=
  states.countP (fun st => signalBit st "rd_valid" && signalBit st "rd_ready")

def noOrphanWeightBeats (states : List SvState) : Prop :=
  transferredWeightBeats states = (decodeWeightBeats states).length

def weightDataCorrect (p : Params) (e : Environment p) (states : List SvState) : Prop :=
  ∀ wb ∈ decodeWeightBeats states, ∃ h : wb.job < e.jobs.length,
    let j := e.jobs.get ⟨wb.job, h⟩
    ∀ entry < 2 ^ p.1,
      let address := wb.addr * 2 ^ p.1 + entry
      if address < e.weightImage.words (e.data wb.job).weight (2 ^ j.lgn) then
        wb.data / 2 ^ (16 * entry) % 2 ^ 16 =
          e.weightImage.word (e.data wb.job).weight (2 ^ j.lgn) address
      else wb.data / 2 ^ (16 * entry) % 2 ^ 16 = 0

def weightTiming (e : Environment p) (t : EventTrace) (states : List SvState) : Prop :=
  ∀ wb ∈ decodeWeightBeats states, ∃ r ∈ t.requests,
    r.cycle = wb.requestCycle ∧ r.job = wb.job ∧
      wb.cycle ≥ r.cycle + e.latency wb.job + wb.index * e.beatSpacing wb.job

def weightRequestComplete (t : EventTrace) (states : List SvState) : Prop :=
  ∀ r ∈ t.requests, ∀ i < r.len, ∃ wb ∈ decodeWeightBeats states,
    wb.requestCycle = r.cycle ∧ wb.job = r.job ∧ wb.addr = r.addr + i ∧ wb.index = i

def weightRequestsSerial (t : EventTrace) (states : List SvState) : Prop :=
  ∀ r₁ ∈ t.requests, ∀ r₂ ∈ t.requests, r₁.cycle < r₂.cycle →
    ∀ wb ∈ decodeWeightBeats states, wb.requestCycle = r₁.cycle → wb.cycle < r₂.cycle

def dueWeightBeatsAt (p : Params) (e : Environment p) (t : EventTrace) (cycle : Nat) : Nat :=
  t.requests.foldl (fun total r =>
    total + (List.range r.len).countP (fun i =>
      r.cycle + e.latency r.job + i * e.beatSpacing r.job ≤ cycle)) 0

def receivedWeightBeatsAt (states : List SvState) (cycle : Nat) : Nat :=
  (decodeWeightBeats states).countP (fun wb => wb.cycle ≤ cycle)

def weightHoldBound (p : Params) (e : Environment p) (t : EventTrace) (states : List SvState) : Prop :=
  ∀ cycle, dueWeightBeatsAt p e t cycle ≤ receivedWeightBeatsAt states cycle + 2

def validHeld (states : List SvState) (valid ready payload : String) : Prop :=
  ∀ c st, states[c]? = some st → signalBit st valid && !signalBit st ready →
    ∃ st', states[c + 1]? = some st' ∧ signalBit st' valid ∧
      signalNat st' payload = signalNat st payload

def inputValidHeld (stim states : List SvState) (valid ready payload : String) : Prop :=
  ∀ c st out, stim[c]? = some st → states[c]? = some out →
    signalBit st valid && !signalBit out ready →
      ∃ st' out', stim[c + 1]? = some st' ∧ states[c + 1]? = some out' ∧
        signalBit st' valid ∧ signalNat st' payload = signalNat st payload

def packedActivation (p : Params) (e : Environment p) (job b s : Nat) : Nat :=
  (List.range (2 ^ p.1)).foldl
    (fun acc k => acc + (e.data job).activation 0 b (s * 2 ^ p.1 + k) * 2 ^ (16 * k)) 0

def acceptedJobIndex (t : EventTrace) (cycle : Nat) : Nat :=
  (t.controls.take cycle).countP (fun c => c.jobValid && c.jobReady)

def stimulusRealizes (e : Environment p) (stim : List SvState) (t : EventTrace) : Prop :=
  stim.length = t.controls.length ∧
  ∀ c (st : SvState) (ctrl : Control), stim[c]? = some st → t.controls[c]? = some ctrl →
    ctrl.cycle = c ∧
      (ctrl.jobValid →
        ∃ h : acceptedJobIndex t c < e.jobs.length,
          decodeJob st = e.jobs.get ⟨acceptedJobIndex t c, h⟩) ∧
      (0 < c → ∀ prev (ctrlPrev : Control), stim[c - 1]? = some prev →
        t.controls[c - 1]? = some ctrlPrev → ctrlPrev.xRd →
          ∃ h : ctrlPrev.job < e.jobs.length,
            signalNat st "x_data" = packedActivation p e ctrlPrev.job ctrlPrev.xVector ctrlPrev.xSegment)

def environmentDuties (p : Params) (e : Environment p) (stim : List SvState)
    (states : List SvState) (t : EventTrace) : Prop :=
  stimulusRealizes e stim t ∧
  weightDataCorrect p e states ∧
  weightTiming e t states ∧
  weightRequestComplete t states ∧
  weightRequestsSerial t states ∧
  inputValidHeld stim states "job_valid" "job_ready" "job" ∧
  inputValidHeld stim states "rd_valid" "rd_ready" "rd_data"

def jobSafety (e : Environment p) (t : EventTrace) : Prop :=
  (∀ c ∈ t.controls, c.jobDone → acceptedBefore t c.job c.cycle) ∧
  (∀ c ∈ t.controls, c.jobValid && c.jobReady →
    (t.controls.take c.cycle).countP (fun q => q.jobValid && q.jobReady) =
      (t.controls.take c.cycle).countP (fun q => q.jobDone)) ∧
  (∀ h, h < e.jobs.length → t.controls.countP (fun c => c.job = h ∧ c.jobDone) ≤ 1)

def safetyClauses (p : Params) (e : Environment p) (states : List SvState)
    (t : EventTrace) (d : Design2) : Prop :=
  jobSafety e t ∧
  noOrphanWeightBeats states ∧
  weightHoldBound p e t states ∧
  validHeld states "rq_valid" "rq_ready" "rq" ∧
  (∀ r ∈ t.requests, requestInImage p e r ∧ acceptedBefore t r.job r.cycle ∧ doneAfter t r.job r.cycle) ∧
  (∀ r ∈ t.reads, readInJob p e r ∧ acceptedBefore t r.job r.cycle ∧ doneAfter t r.job r.cycle) ∧
  (∀ w ∈ t.writes, writeInJob p e w ∧ expectedWrite p e w ∧
    acceptedBefore t w.job w.cycle ∧ doneAfter t w.job w.cycle) ∧
  run2ClockGuard d = .ok () ∧
  outputRegistered d ∧ XSafe d

def progressClauses (p : Params) (e : Environment p) (t : EventTrace) : Prop :=
  oneDonePerJob e t ∧ allResultsWritten p e t

def enoughEnvironmentCycles (e : Environment p) (stim : List SvState) : Prop :=
  stim.length ≥ e.jobs.length ∧
    stim.countP (fun st => signalBit st "job_valid") = e.jobs.length

def sameControl (a b : EventTrace) : Prop :=
  a.controls.map (fun c =>
    (c.job, c.cycle, c.jobReady, c.jobValid, c.jobDone, c.rqValid, c.rqReady, c.rdValid, c.rdReady,
      c.xRd, c.yWr, if c.rqValid then c.rqAddr else 0, if c.rqValid then c.rqLen else 0,
      if c.xRd then c.xVector else 0, if c.xRd then c.xSegment else 0,
      if c.yWr then c.yVector else 0, if c.yWr then c.ySegment else 0)) =
    b.controls.map (fun c =>
    (c.job, c.cycle, c.jobReady, c.jobValid, c.jobDone, c.rqValid, c.rqReady, c.rdValid, c.rdReady,
      c.xRd, c.yWr, if c.rqValid then c.rqAddr else 0, if c.rqValid then c.rqLen else 0,
      if c.xRd then c.xVector else 0, if c.xRd then c.xSegment else 0,
      if c.yWr then c.yVector else 0, if c.yWr then c.ySegment else 0))

def sameTraffic (a b : EventTrace) : Prop :=
  a.requests = b.requests ∧ a.reads = b.reads ∧
    a.writes.map (fun w => (w.cycle, w.job, w.vector, w.segment)) =
      b.writes.map (fun w => (w.cycle, w.job, w.vector, w.segment))

def eraseData (st : SvState) : SvState :=
  st.filter fun pair => pair.1 != "rd_data" && pair.1 != "x_data"

def sameExceptData (a b : List SvState) : Prop :=
  a.map eraseData = b.map eraseData

def dataIndependent (d : Design2) : Prop :=
  ∀ st₀, PowerUp d st₀ → ∀ σ stim₁ stim₂ tr₁ tr₂,
    KnownStim d stim₁ → KnownStim d stim₂ →
    sameExceptData stim₁ stim₂ →
    RunsAt d σ st₀ stim₁ tr₁ → RunsAt d σ st₀ stim₂ tr₂ →
    let a := Observation.decode d tr₁
    let b := Observation.decode d tr₂
    sameControl a b ∧ sameTraffic a b

def modelsEnvironment (p : Params) (e : Environment p) (d : Design2) : Prop :=
  (∃ st₀, PowerUp d st₀ ∧ ∃ σ stim tr,
    KnownStim d stim ∧ RunsAt d σ st₀ stim tr ∧
      environmentDuties p e stim tr (Observation.decode d tr) ∧
      safetyClauses p e tr (Observation.decode d tr) d) ∧
  ModelsPU d (fun stim tr =>
    let t := Observation.decode d tr
    environmentDuties p e stim tr t →
      safetyClauses p e tr t d ∧
      (enoughEnvironmentCycles e stim → progressClauses p e t))

def Statement (sem : Nat → Nat → Design2) : Prop :=
  ∀ p, inRange p →
    ∃ image : WeightImage,
    image.published p.1 ∧ TerminatesPU (sem p.1 p.2) ∧
    (∀ e : Environment p, e.jobs ≠ [] → e.weightImage = image →
      modelsEnvironment p e (sem p.1 p.2)) ∧
    dataIndependent (sem p.1 p.2)

def zeroJob (p : Params) : Job :=
  { lgn := p.1, batch := 1, mul := 0, shift := 0, zp := 0, lo := 0, hi := 0 }

def zeroData : Data where
  weight := fun _ _ _ => 0
  activation := fun _ _ _ => 0

def witnessWithImage (p : Params) (image : WeightImage) : Environment p where
  jobs := [zeroJob p]
  data := fun _ => zeroData
  weightImage := image
  latency := fun _ => p.2
  beatSpacing := fun _ => 1
  legalJobs := by
    intro j' hj
    rcases List.mem_singleton.mp hj with rfl
    simp [zeroJob, Job.legal]
  weightBound := by
    intro h hh i k hi hk
    simp [zeroData]
  activationBound := by
    intro h hh b k hb hk
    simp [zeroData]
  legalTiming := by intro n; simp

def witness (p : Params) : Environment p :=
  witnessWithImage p {
    storage := .null
    declaration := .null
    words := fun _ n => n * n
    word := fun _ _ _ => 0
    wordsExact := by intro weight n; simp
    wordBound := by intro weight n addr h; simp }

theorem environment_nonempty (p : Params) :
    (witness p).jobs ≠ [] := by
  simp [witness, witnessWithImage]

theorem environment_nonempty_with_image (p : Params) (image : WeightImage) :
    (witnessWithImage p image).jobs ≠ [] ∧ (witnessWithImage p image).weightImage = image := by
  simp [witnessWithImage]

example : roundedScale 0 { lgn := 2, batch := 1, mul := 0, shift := 0, zp := 0, lo := 0, hi := 0 } = 0 := by
  decide

end SvGolf.Tasks.Gemm

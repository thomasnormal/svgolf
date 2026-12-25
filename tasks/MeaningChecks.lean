import tasks.gemm.Spec
import tasks.gemm2.Spec

set_option maxRecDepth 100000

/-!
  Small semantic checks for the ranked statements.  These are independent of any RTL.
  The paused witnesses are nonempty one-job environments.  Their held-valid traces
  exercise the acceptance relation used by `stimulusRealizes` and
  `enoughEnvironmentCycles`.
-/

namespace SvGolf.Tasks

open LeanModels.Sv SvGolf

theorem absoluteBeatOffset_example :
    absoluteBeatOffset 1500 1 = 28 ∧
      (Gemm.ceilDiv 40000 1500 + Gemm.ceilDiv 1875 1500) = 29 := by
  decide

/-- The only possible indices of a two-cycle witness. -/
theorem getElem2_cases {α : Type} (x y : α) {c : Nat} {z : α}
    (h : [x, y][c]? = some z) :
    (c = 0 ∧ x = z) ∨ (c = 1 ∧ y = z) := by
  by_cases h0 : c = 0
  · left
    subst c
    simp at h
    exact ⟨rfl, h⟩
  by_cases h1 : c = 1
  · right
    subst c
    simp at h
    exact ⟨rfl, h⟩
  have h2 : 2 ≤ c := by omega
  simp [h2] at h

namespace Gemm

open SvGolf.Tasks.Gemm

def emptyEventTrace : EventTrace :=
  { requests := [], reads := [], writes := [], controls := [] }

def pausedJobWord (p : Params) : Nat := 2 ^ 86 * p.1 + 2 ^ 70

def pausedJobStimulus (p : Params) : List SvState :=
  let word := LVec.ofNat 90 (pausedJobWord p)
  [ [("job_valid", LVec.ofNat 1 1), ("job", word)]
  , [("job_valid", LVec.ofNat 1 1), ("job", word)] ]

def pausedJobStates : List SvState :=
  [ [("job_ready", LVec.ofNat 1 0)]
  , [("job_ready", LVec.ofNat 1 1)] ]

def pausedJobTrace : EventTrace :=
  { requests := [], reads := [], writes := []
    , controls :=
      [ { job := 0, cycle := 0, jobReady := false, jobValid := true, jobDone := false
          rqValid := false, rqReady := false, rdValid := false, rdReady := false
          xRd := false, yWr := false, rqAddr := 0, rqLen := 0
          xVector := 0, xSegment := 0, yVector := 0, ySegment := 0, yData := 0 },
        { job := 0, cycle := 1, jobReady := true, jobValid := true, jobDone := false
          rqValid := false, rqReady := false, rdValid := false, rdReady := false
          xRd := false, yWr := false, rqAddr := 0, rqLen := 0
          xVector := 0, xSegment := 0, yVector := 0, ySegment := 0, yData := 0 } ] }

def pausedJobCut (n : Nat) : EventTrace :=
  { pausedJobTrace with controls := pausedJobTrace.controls.take n }

def earlyDoneTrace : EventTrace :=
  { pausedJobTrace with
    controls :=
      [ { job := 0, cycle := 0, jobReady := true, jobValid := true, jobDone := false
          rqValid := false, rqReady := false, rdValid := false, rdReady := false
          xRd := false, yWr := false, rqAddr := 0, rqLen := 0
          xVector := 0, xSegment := 0, yVector := 0, ySegment := 0, yData := 0 },
        { job := 0, cycle := 1, jobReady := false, jobValid := false, jobDone := true
          rqValid := false, rqReady := false, rdValid := false, rdReady := false
          xRd := false, yWr := false, rqAddr := 0, rqLen := 0
          xVector := 0, xSegment := 0, yVector := 0, ySegment := 0, yData := 0 } ] }

theorem empty_run_has_environment_duties (p : Params) :
    environmentDuties p (witness p) [] [] emptyEventTrace := by
  simp only [environmentDuties]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [stimulusRealizes, emptyEventTrace]
  · intro wb h
    have : False := by simpa [decodeWeightBeats, decodeWeightBeatsAux] using h
    contradiction
  · intro wb h
    have : False := by simpa [decodeWeightBeats, decodeWeightBeatsAux] using h
    contradiction
  · change 0 = 0
    rfl
  · intro wb h
    have : False := by simpa [decodeWeightOffers, decodeWeightOffersAux] using h
    contradiction
  · simp [inputValidHeld]
  · simp [inputValidHeld]

theorem pausedJob_inputHeld (p : Params) :
    inputValidHeld (pausedJobStimulus p) pausedJobStates "job_valid" "job_ready" "job" := by
  intro c st out hs ho h
  rcases getElem2_cases _ _ hs with ⟨hc, hst⟩ | ⟨hc, hst⟩
  · subst c; subst st
    simp [pausedJobStates] at ho
    subst out
    apply Or.inr
    apply Or.inr
    refine ⟨[("job_valid", LVec.ofNat 1 1),
        ("job", LVec.ofNat 90 (pausedJobWord p))],
      [("job_ready", LVec.ofNat 1 1)], ?_, ?_, ?_, ?_⟩
    · simp [pausedJobStimulus]
    · simp [pausedJobStates]
    · simp [signalBit, signalNat, SvState.lookup]
    · rfl
  · subst c; subst st
    simp [pausedJobStates] at ho
    subst out
    simp [signalBit, signalNat, SvState.lookup] at h

theorem pausedJob_witness (p : Params) (hp : inRange p) :
    (witness p).jobs ≠ [] ∧
      pausedJobTrace.controls.countP (fun c => c.jobValid && c.jobReady) =
        (witness p).jobs.length ∧
      inputValidHeld (pausedJobStimulus p) pausedJobStates "job_valid" "job_ready" "job" := by
  refine ⟨environment_nonempty p, ?_, pausedJob_inputHeld p⟩
  rfl

theorem progress_rejects_wrong_result
    (p : Params) (e : Environment p) (t : EventTrace)
    (hwrong : ¬ allResultsWritten p e t) :
    ¬ progressClauses p e [] t := by
  intro h
  exact hwrong h.2.2.2

theorem progress_rejects_never_finishing
    (p : Params) (e : Environment p) (t : EventTrace)
    (hjobs : e.jobs ≠ []) (hnever : t.controls = []) :
    ¬ progressClauses p e [] t := by
  intro h
  rcases h with ⟨_, _, hdone, _⟩
  cases hlist : e.jobs with
  | nil => exact hjobs (by simp [hlist])
  | cons j js =>
      have hone := hdone 0 (by simp [hlist])
      simp [hnever] at hone

theorem early_done_is_rejected (p : Params) :
    ¬ progressClauses p (witness p) [] earlyDoneTrace := by
  apply progress_rejects_wrong_result
  intro hcorrect
  have h := hcorrect 0 (by simp [witness, witnessWithImage]) 0 (by
    simp [witness, witnessWithImage, zeroJob])
  have hs : 0 < 2 ^ (((witness p).jobs.get ⟨0, by simp [witness, witnessWithImage]⟩).lgn - p.1) := by
    simp [witness, witnessWithImage, zeroJob]
  obtain ⟨w, hw, _⟩ := h 0 hs
  have hw' : w ∈ ([] : List StoreWrite) := by simpa [earlyDoneTrace, pausedJobTrace] using hw
  simpa using hw'

theorem interface_rejects_wrong_name (p : Params) (d : Design2)
    (hwrong : d.name ≠ "gemm") : ¬ interfaceMatches p d := by
  intro h
  exact hwrong h.1

theorem one_cycle_cutoff_is_not_enough (p : Params) :
    ¬ enoughEnvironmentCycles (witness p)
      [[("job_valid", LVec.ofNat 1 1)]] [] emptyEventTrace 1 := by
  intro h
  have hh := h.1
  simp [allJobsAccepted, acceptedJobCount, emptyEventTrace] at hh
  have hj : (witness p).jobs.length ≠ 0 := by simp [witness, witnessWithImage]
  exact hj hh.symm


theorem prefix_cut_preserves_input_hold (p : Params) :
    inputValidHeld (List.take 1 (pausedJobStimulus p)) (List.take 1 (pausedJobStates))
      "job_valid" "job_ready" "job" := by
  intro c st out hs ho h
  have hc : c < (List.take 1 (pausedJobStimulus p)).length := by
    by_cases hlt : c < (List.take 1 (pausedJobStimulus p)).length
    · exact hlt
    · have hle : (List.take 1 (pausedJobStimulus p)).length ≤ c := by omega
      have hn := (List.getElem?_eq_none_iff).2 hle
      simp [hn] at hs
  have hc0 : c = 0 := by
    simpa [pausedJobStimulus] using hc
  subst c
  simp [pausedJobStimulus, pausedJobStates] at hs ho
  subst st
  subst out
  apply Or.inl
  apply (List.getElem?_eq_none_iff).2
  simp [List.length_take]
  omega

theorem paused_job_cut_input_hold (p : Params) (n : Nat) (hn : n ≤ 2) :
    inputValidHeld (pausedJobStimulus p |>.take n) (pausedJobStates.take n)
      "job_valid" "job_ready" "job" := by
  by_cases h0 : n = 0
  · subst n
    simp [inputValidHeld]
  by_cases h1 : n = 1
  · subst n
    exact prefix_cut_preserves_input_hold p
  have h2 : n = 2 := by omega
  subst n
  simpa [pausedJobStimulus, pausedJobStates] using pausedJob_inputHeld p

def acceptedControl : Control :=
  { job := 0, cycle := 0, jobReady := true, jobValid := true, jobDone := false
    rqValid := false, rqReady := false, rdValid := false, rdReady := false
    xRd := false, yWr := false, rqAddr := 0, rqLen := 0
    xVector := 0, xSegment := 0, yVector := 0, ySegment := 0, yData := 0 }

def pointlessOfferControl : Control :=
  { acceptedControl with
    cycle := 1
    jobReady := false
    jobValid := false
    rqValid := true
    rqReady := false
    rqAddr := 0
    rqLen := 0 }

def duplicateOfferControl : Control :=
  { acceptedControl with
    cycle := 2
    jobReady := false
    jobValid := false
    rqValid := true
    rqReady := false
    rqAddr := 1
    rqLen := 1 }

def duplicateRequest : Request :=
  { cycle := 1, job := 0, addr := 1, len := 1 }

theorem witness_weightbeats_ge_two (p : Params) (hp : inRange p) :
    2 ≤ ceilDiv (2 ^ p.1 * 2 ^ p.1) (2 ^ p.1) := by
  have h : 0 < 2 ^ p.1 := Nat.pow_pos (by decide)
  have heq : ceilDiv (2 ^ p.1 * 2 ^ p.1) (2 ^ p.1) = 2 ^ p.1 := by
    unfold ceilDiv
    have hnn : 2 ^ p.1 * 2 ^ p.1 ≠ 0 := Nat.mul_ne_zero (Nat.ne_of_gt h) (Nat.ne_of_gt h)
    rw [if_neg hnn]
    apply Nat.div_eq_of_lt_le
    · omega
    · have hs : 2 ^ p.1 * 2 ^ p.1 + 2 ^ p.1 - 1 < 2 ^ p.1 * 2 ^ p.1 + 2 ^ p.1 :=
        Nat.sub_lt (by omega) (by decide)
      calc
        2 ^ p.1 * 2 ^ p.1 + 2 ^ p.1 - 1 < 2 ^ p.1 * 2 ^ p.1 + 2 ^ p.1 := hs
        _ = (2 ^ p.1 + 1) * 2 ^ p.1 := by simp [Nat.add_mul]
  rw [heq]
  have hh := Nat.pow_le_pow_right (n := 2) (by decide : 2 > 0) hp.1
  omega

theorem pointless_read_offer_is_rejected (p : Params) (e : Environment p) :
    ¬ offeredRequestsSafe p e []
      { emptyEventTrace with controls := [acceptedControl, pointlessOfferControl] } := by
  intro h
  have ho := h ({ cycle := 1, job := 0, addr := 0, len := 0 } : Request)
    (by native_decide)
  have hfalse : ¬ requestInImage p e ({ cycle := 1, job := 0, addr := 0, len := 0 } : Request) := by
    simp [requestInImage]
  exact hfalse ho.1

theorem needed_read_offered_twice_is_allowed (p : Params) (hp : inRange p) :
    offeredRequestSafe p (witness p) []
      { emptyEventTrace with
        controls := [acceptedControl,
          { acceptedControl with
            cycle := 1
            jobReady := true
            jobValid := false
            rqValid := true
            rqReady := true
            rqAddr := 1
            rqLen := 1 },
          duplicateOfferControl]
        requests := [duplicateRequest] }
      ({ cycle := 2, job := 0, addr := 1, len := 1 } : Request) := by
  unfold offeredRequestSafe
  constructor
  · simpa [requestInImage, witness, witnessWithImage, weightBeats, zeroJob] using
      witness_weightbeats_ge_two p hp
  constructor
  · simp [acceptedBy, acceptedControl, duplicateOfferControl]
  · simp [beforeDone, acceptedControl, duplicateOfferControl]

def overlapRequestStates : List SvState :=
  [ [ ("rq_valid", LVec.ofNat 1 1), ("rq_ready", LVec.ofNat 1 1),
      ("rq", LVec.ofNat 56 (1 * 2 ^ 24 + 2)) ],
    [ ("rd_valid", LVec.ofNat 1 1), ("rd_ready", LVec.ofNat 1 1) ],
    [ ("rq_valid", LVec.ofNat 1 1), ("rq_ready", LVec.ofNat 1 0),
      ("rq", LVec.ofNat 56 (1 * 2 ^ 24 + 1)) ] ]

def overlapRequestControl : Control :=
  { acceptedControl with
    cycle := 2
    rqValid := true
    rqReady := false
    rqAddr := 1
    rqLen := 1 }

def overlapRequestTrace : EventTrace :=
  { emptyEventTrace with
    requests := [{ cycle := 0, job := 0, addr := 1, len := 2 }]
    controls := [acceptedControl, { acceptedControl with cycle := 1 }, overlapRequestControl] }

theorem transferred_range_overlap_is_allowed (p : Params) (hp : inRange p) :
    offeredRequestSafe p (witness p) overlapRequestStates overlapRequestTrace
      ({ cycle := 2, job := 0, addr := 1, len := 1 } : Request) := by
  unfold offeredRequestSafe
  constructor
  · simpa [requestInImage, witness, witnessWithImage, weightBeats, zeroJob] using
      witness_weightbeats_ge_two p hp
  constructor
  · simp [acceptedBy, overlapRequestTrace, acceptedControl, overlapRequestControl]
  · simp [beforeDone, overlapRequestTrace, acceptedControl, overlapRequestControl]

def changingOfferStates : List SvState :=
  [ [("job_ready", LVec.ofNat 1 1)],
    [("rq_valid", LVec.ofNat 1 1), ("rq_ready", LVec.ofNat 1 0),
      ("rq", LVec.ofNat 56 (1 * 2 ^ 24 + 1))],
    [("rq_valid", LVec.ofNat 1 1), ("rq_ready", LVec.ofNat 1 0),
      ("rq", LVec.ofNat 56 (2 * 2 ^ 24 + 1))] ]

theorem request_address_change_while_waiting_is_rejected :
    ¬ validHeld changingOfferStates "rq_valid" "rq_ready" "rq" := by
  intro h
  have hh := h 1 (changingOfferStates.get ⟨1, by native_decide⟩)
    (by native_decide) (by native_decide)
  simp [changingOfferStates, signalBit, signalNat, SvState.lookup] at hh

end Gemm

namespace Gemm2

open SvGolf.Tasks.Gemm2

def exampleParams : Params := (2, (0, 1))
def emptyEnvironment : Environment exampleParams (identityLayout exampleParams) :=
  { (zeroEnvironment exampleParams (identityLayout exampleParams)) with
    jobs := []
    legalJobs := by simp
    weightBound := by simp
    activationBound := by simp
    initialResultBound := by simp }

def pausedStimulus : List SvState :=
  let word := LVec.ofNat 90 (2 * 2 ^ 86 + 2 ^ 70)
  [ [("job_valid", LVec.ofNat 1 1), ("job", word)]
  , [("job_valid", LVec.ofNat 1 1), ("job", word)] ]

def pausedStates : List SvState :=
  [ [("job_ready", LVec.ofNat 1 0)]
  , [("job_ready", LVec.ofNat 1 1)] ]

def pausedTrace : Trace :=
  { states := pausedStates, requests := [], reads := [], writes := [], doneCycles := [] }

def earlyDoneTrace : Trace :=
  { states := pausedStates, requests := [], reads := [], writes := [], doneCycles := [1] }

theorem pausedStimulus_inputHeld :
    inputValidHeld pausedStimulus pausedStates "job_valid" "job_ready" "job" := by
  intro c st out hs ho h
  rcases getElem2_cases _ _ hs with ⟨hc, hst⟩ | ⟨hc, hst⟩
  · subst c; subst st
    simp [pausedStates] at ho
    subst out
    apply Or.inr
    apply Or.inr
    refine ⟨[("job_valid", LVec.ofNat 1 1),
        ("job", LVec.ofNat 90 (2 * 2 ^ 86 + 2 ^ 70))],
      [("job_ready", LVec.ofNat 1 1)], ?_, ?_, ?_, ?_⟩
    · simp [pausedStimulus]
    · simp [pausedStates]
    · simp [signalBit, signalNat, SvState.lookup]
    · rfl
  · subst c; subst st
    simp [pausedStates] at ho
    subst out
    simp [signalBit, signalNat, SvState.lookup] at h

theorem paused_witness :
    (zeroEnvironment exampleParams (identityLayout exampleParams)).jobs ≠ [] ∧
      (List.range pausedStimulus.length).countP
        (fun c => bitAt pausedStimulus c "job_valid" && bitAt pausedStates c "job_ready") =
        (zeroEnvironment exampleParams (identityLayout exampleParams)).jobs.length ∧
      inputValidHeld pausedStimulus pausedStates "job_valid" "job_ready" "job" := by
  refine ⟨environment_nonempty exampleParams (identityLayout exampleParams), ?_, pausedStimulus_inputHeld⟩
  native_decide

theorem progress_rejects_wrong_result
    (p : Params) (l : Layout p) (e : Environment p l)
    (t : Trace) (dumps : List ResultDump)
    (hwrong : ¬ resultCorrect p l e t) :
    ¬ progressClauses p l e [] t dumps := by
  intro h
  exact hwrong h.2.2.2.1

theorem progress_rejects_never_finishing
    (p : Params) (l : Layout p) (e : Environment p l)
    (t : Trace) (dumps : List ResultDump)
    (hjobs : e.jobs ≠ []) (hnever : t.doneCycles = []) :
    ¬ progressClauses p l e [] t dumps := by
  intro h
  rcases h with ⟨_, _, hcount, _⟩
  simp [hnever] at hcount
  cases hlist : e.jobs with
  | nil => exact hjobs (by simp [hlist])
  | cons j js => simp [hlist] at hcount

theorem early_done_is_rejected :
    ¬ progressClauses exampleParams (identityLayout exampleParams)
      (zeroEnvironment exampleParams (identityLayout exampleParams)) [] earlyDoneTrace [] := by
  apply progress_rejects_wrong_result
  intro hcorrect
  have h := hcorrect 0 (by simp [zeroEnvironment, zeroEnvironmentWithImage]) 0 (by
    simp [zeroEnvironment, zeroEnvironmentWithImage, zeroJob])
  have hi : 0 < jobN ((zeroEnvironment exampleParams (identityLayout exampleParams)).jobs.get
      ⟨0, by simp [zeroEnvironment, zeroEnvironmentWithImage]⟩) := by
    simp [jobN, zeroEnvironment, zeroEnvironmentWithImage, zeroJob, exampleParams]
  obtain ⟨w, hw, _⟩ := h 0 hi
  have hw' : w ∈ ([] : List WriteBeat) := by simpa [earlyDoneTrace] using hw
  simpa using hw'


theorem prefix_cut_preserves_input_hold :
    inputValidHeld (List.take 1 pausedStimulus) (List.take 1 pausedStates)
      "job_valid" "job_ready" "job" := by
  intro c st out hs ho h
  have hc : c < (List.take 1 pausedStimulus).length := by
    by_cases hlt : c < (List.take 1 pausedStimulus).length
    · exact hlt
    · have hle : (List.take 1 pausedStimulus).length ≤ c := by omega
      have hn := (List.getElem?_eq_none_iff).2 hle
      simp [hn] at hs
  have hc0 : c = 0 := by
    simpa [pausedStimulus] using hc
  subst c
  simp [pausedStimulus, pausedStates] at hs ho
  subst st
  subst out
  apply Or.inl
  apply (List.getElem?_eq_none_iff).2
  simp [List.length_take]
  omega


end Gemm2

end SvGolf.Tasks

namespace SvGolf.Tasks.Gemm

open LeanModels.Sv SvGolf
open SvGolf.Tasks.Gemm

def heldReadControl : Control :=
  { job := 0, cycle := 0, jobReady := false, jobValid := true, jobDone := false
    rqValid := false, rqReady := false, rdValid := true, rdReady := false
    xRd := false, yWr := false, rqAddr := 0, rqLen := 0
    xVector := 0, xSegment := 0, yVector := 0, ySegment := 0, yData := 0 }

def silentReadState : SvState :=
  [("rd_valid", LVec.ofNat 1 0), ("rd_ready", LVec.ofNat 1 0)]

def offeredReadState : SvState :=
  [("rd_valid", LVec.ofNat 1 1), ("rd_ready", LVec.ofNat 1 0)]

theorem silent_memory_pause_100_cycles_satisfies_hold (p : Params) (e : Environment p) :
    weightHoldBound p e
      { requests := [], reads := [], writes := [],
        controls := List.replicate 100 heldReadControl }
      (List.replicate 100 silentReadState) := by
  intro h hh
  by_cases hz : h = 0
  · subst h
    native_decide
  · simp [heldWeightReadCycles, heldReadControl, silentReadState, signalBit, signalNat, hz, Ne.symm hz]

theorem design_read_hold_over_allowance (p : Params) (e : Environment p)
    (he : e.jobs ≠ []) :
    ¬ weightHoldBound p e
      { requests := [], reads := [], writes := [],
        controls := List.replicate 3 heldReadControl }
      (List.replicate 3 offeredReadState) := by
  intro hb
  have hlen : e.jobs.length ≠ 0 := by simpa using he
  have h0 : 0 < e.jobs.length := Nat.pos_of_ne_zero hlen
  have h := hb 0 (by omega)
  have hc : heldWeightReadCycles
      { requests := [], reads := [], writes := [], controls := List.replicate 3 heldReadControl }
      (List.replicate 3 offeredReadState) 0 = 3 := by native_decide
  rw [hc] at h
  omega

theorem early_read_offer_without_request_is_rejected :
    ¬ noOrphanWeightOffers
      (List.replicate 3 offeredReadState) := by
  intro h
  have hcount : (List.replicate 3 offeredReadState).countP
      (fun st => signalBit st "rd_valid") = 3 := by native_decide
  have hoffers : (decodeWeightOffers (List.replicate 3 offeredReadState)).length = 0 := by
    native_decide
  simp only [noOrphanWeightOffers] at h
  rw [hcount, hoffers] at h
  omega

theorem early_read_offer_rejects_environment_duties (p : Params) :
    ¬ environmentDuties p (witness p) [] (List.replicate 3 offeredReadState)
      emptyEventTrace := by
  intro h
  exact early_read_offer_without_request_is_rejected h.2.2.2.1


end SvGolf.Tasks.Gemm

namespace SvGolf.Tasks.Gemm2

open LeanModels.Sv SvGolf
open SvGolf.Tasks.Gemm2

def silentMemoryState : SvState :=
  [("rd_valid", LVec.ofNat 1 0), ("rd_ready", LVec.ofNat 1 0),
   ("wd_valid", LVec.ofNat 1 0), ("wd_ready", LVec.ofNat 1 0)]

def offeredReadMemoryState : SvState :=
  [("rd_valid", LVec.ofNat 1 1), ("rd_ready", LVec.ofNat 1 0),
   ("wd_valid", LVec.ofNat 1 0), ("wd_ready", LVec.ofNat 1 0)]

def heldWriteMemoryState : SvState :=
  [("rd_valid", LVec.ofNat 1 0), ("rd_ready", LVec.ofNat 1 0),
   ("wd_valid", LVec.ofNat 1 0), ("wd_ready", LVec.ofNat 1 1)]

def oneWriteRequest : Request :=
  { cycle := 0, job := 0, write := true, region := 2, row := 0, count := 3, payload := 0 }

def heldWriteTrace : Trace :=
  { states := List.replicate 26 heldWriteMemoryState
    requests := [oneWriteRequest], reads := [], writes := [], doneCycles := [] }

theorem silent_memory_pause_100_cycles_satisfies_hold :
    aggregateHoldBound exampleParams (identityLayout exampleParams)
      (zeroEnvironment exampleParams (identityLayout exampleParams))
      { states := List.replicate 100 silentMemoryState
        requests := [], reads := [], writes := [], doneCycles := [] } := by
  intro h hh
  constructor
  · by_cases hz : h = 0
    · subst h
      native_decide
    · simp [heldReadCycles, jobAtCycle, hz, Ne.symm hz]
  · by_cases hz : h = 0
    · subst h
      native_decide
    · simp [heldWriteCycles, jobAtCycle, hz, Ne.symm hz]

theorem design_read_hold_over_allowance :
    heldReadCycles
      { states := List.replicate 3 offeredReadMemoryState
        requests := [], reads := [], writes := [], doneCycles := [] } 0 = 3 := by
  native_decide

theorem early_read_offer_without_request_is_rejected :
    ¬ noOrphanReadOffers exampleParams
      (List.replicate 3 offeredReadMemoryState) := by
  intro h
  have hcount : (List.replicate 3 offeredReadMemoryState).countP
      (fun st => signalBit st "rd_valid") = 3 := by native_decide
  have hoffers : (decodeReadOffers exampleParams (List.replicate 3 offeredReadMemoryState)).length = 0 := by
    native_decide
  simp only [noOrphanReadOffers] at h
  rw [hcount, hoffers] at h
  omega


theorem design_write_hold_over_allowance :
    heldWriteCycles exampleParams (identityLayout exampleParams)
      (zeroEnvironment exampleParams (identityLayout exampleParams)) heldWriteTrace 0 = 3 := by
  native_decide

theorem design_write_hold_rejects_bound :
    ¬ aggregateHoldBound exampleParams (identityLayout exampleParams)
      (zeroEnvironment exampleParams (identityLayout exampleParams)) heldWriteTrace := by
  intro hb
  have h := hb 0 (by simp [zeroEnvironment, zeroEnvironmentWithImage])
  have hc : heldWriteCycles exampleParams (identityLayout exampleParams)
      (zeroEnvironment exampleParams (identityLayout exampleParams)) heldWriteTrace 0 = 3 := by
    native_decide
  rw [hc] at h
  omega

def pointlessWriteStates : List SvState :=
  [ [ ("job_ready", LVec.ofNat 1 1),
      ("wd_valid", LVec.ofNat 1 1), ("wd_ready", LVec.ofNat 1 0),
      ("wd_data", LVec.ofNat 64 0) ] ]

theorem pointless_write_offer_is_rejected :
    ¬ noOrphanWriteOffers exampleParams pointlessWriteStates := by
  intro h
  have hc : pointlessWriteStates.countP (fun st => signalBit st "wd_valid") = 1 := by
    native_decide
  have ho : (decodeWriteOffers exampleParams pointlessWriteStates).length = 0 := by
    native_decide
  simp only [noOrphanWriteOffers] at h
  rw [hc, ho] at h
  omega

def overlapRequestStates : List SvState :=
  [ [ ("job_ready", LVec.ofNat 1 1),
      ("rq_valid", LVec.ofNat 1 1), ("rq_ready", LVec.ofNat 1 1),
      ("rq", LVec.ofNat 67 (1 * 2 ^ 32 + 2)) ],
    [ ("rd_valid", LVec.ofNat 1 1), ("rd_ready", LVec.ofNat 1 1) ],
    [ ("rq_valid", LVec.ofNat 1 1), ("rq_ready", LVec.ofNat 1 0),
      ("rq", LVec.ofNat 67 (1 * 2 ^ 32 + 1)) ] ]

def overlapRequestTrace : Trace :=
  { states := overlapRequestStates
    requests := [{ cycle := 0, job := 0, write := false, region := 0, row := 1, count := 2, payload := 0 }]
    reads := []
    writes := []
    doneCycles := [] }

theorem transferred_range_overlap_is_allowed :
    offeredRequestSafe exampleParams (identityLayout exampleParams)
      (zeroEnvironment exampleParams (identityLayout exampleParams))
      pausedStimulus overlapRequestTrace
      ({ cycle := 2, job := 0, write := false, region := 0, row := 1, count := 1, payload := 1 * 2 ^ 32 + 1 } : Request) := by
  unfold offeredRequestSafe
  constructor
  · simp [requestInRegion, overlapRequestTrace, exampleParams, zeroEnvironment,
      zeroEnvironmentWithImage, zeroJob, rowsFor, rowWords, jobN]
  constructor
  · native_decide
  · simp [overlapRequestTrace]

theorem needed_read_offered_twice_is_allowed :
    offeredRequestSafe exampleParams (identityLayout exampleParams)
      (zeroEnvironment exampleParams (identityLayout exampleParams))
      pausedStimulus overlapRequestTrace
      ({ cycle := 2, job := 0, write := false, region := 0, row := 1, count := 2,
          payload := 1 * 2 ^ 32 + 2 } : Request) := by
  unfold offeredRequestSafe
  constructor
  · simp [requestInRegion, overlapRequestTrace, exampleParams, zeroEnvironment,
      zeroEnvironmentWithImage, zeroJob, rowsFor, rowWords, jobN]
  constructor
  · native_decide
  · simp [overlapRequestTrace]

def resultRowRequest (cycle : Nat) (write : Bool) : Request :=
  { cycle := cycle, job := 0, write := write, region := 2, row := 0, count := 1,
    payload := (if write then 1 else 0) * 2 ^ 66 + 2 ^ 64 + 1 }

def resultReuseStimulus : List SvState :=
  [ [ ("job_valid", LVec.ofNat 1 1) ]
  , []
  , []
  , [] ]

def resultReuseTrace : Trace :=
  { states := [ [ ("job_ready", LVec.ofNat 1 1) ]
              , [ ("job_ready", LVec.ofNat 1 1) ]
              , [ ("job_ready", LVec.ofNat 1 1) ]
              , [ ("job_ready", LVec.ofNat 1 1) ] ]
    requests := [resultRowRequest 1 false, resultRowRequest 2 true,
      resultRowRequest 3 false]
    reads := [], writes := [], doneCycles := [] }

theorem result_row_read_write_read_is_allowed :
    offeredRequestSafe exampleParams (identityLayout exampleParams)
      (zeroEnvironment exampleParams (identityLayout exampleParams))
      resultReuseStimulus resultReuseTrace (resultRowRequest 1 false) ∧
    offeredRequestSafe exampleParams (identityLayout exampleParams)
      (zeroEnvironment exampleParams (identityLayout exampleParams))
      resultReuseStimulus resultReuseTrace (resultRowRequest 2 true) ∧
    offeredRequestSafe exampleParams (identityLayout exampleParams)
      (zeroEnvironment exampleParams (identityLayout exampleParams))
      resultReuseStimulus resultReuseTrace (resultRowRequest 3 false) := by
  have hregion (cycle : Nat) (write : Bool) :
      requestInRegion exampleParams (identityLayout exampleParams)
        (zeroEnvironment exampleParams (identityLayout exampleParams))
        (resultRowRequest cycle write) := by
    refine ⟨by simp [resultRowRequest, zeroEnvironment, zeroEnvironmentWithImage,
      zeroJob, exampleParams], ?_⟩
    simp [resultRowRequest, zeroEnvironment, zeroEnvironmentWithImage,
      zeroJob, exampleParams, rowsFor, rowWords, jobN]
  constructor
  · unfold offeredRequestSafe
    constructor
    · exact hregion _ _
    constructor
    · native_decide
    · simp [resultReuseTrace]
  constructor
  · unfold offeredRequestSafe
    constructor
    · exact hregion _ _
    constructor
    · native_decide
    · simp [resultReuseTrace]
  · unfold offeredRequestSafe
    constructor
    · exact hregion _ _
    constructor
    · native_decide
    · simp [resultReuseTrace]

theorem result_row_second_write_is_allowed :
    offeredRequestSafe exampleParams (identityLayout exampleParams)
      (zeroEnvironment exampleParams (identityLayout exampleParams))
      resultReuseStimulus resultReuseTrace (resultRowRequest 2 true) := by
  have hregion : requestInRegion exampleParams (identityLayout exampleParams)
      (zeroEnvironment exampleParams (identityLayout exampleParams))
      (resultRowRequest 2 true) := by
    refine ⟨by simp [resultRowRequest, zeroEnvironment, zeroEnvironmentWithImage,
      zeroJob, exampleParams], ?_⟩
    simp [resultRowRequest, zeroEnvironment, zeroEnvironmentWithImage,
      zeroJob, exampleParams, rowsFor, rowWords, jobN]
  unfold offeredRequestSafe
  constructor
  · exact hregion
  constructor
  · native_decide
  · simp [resultReuseTrace]

end SvGolf.Tasks.Gemm2

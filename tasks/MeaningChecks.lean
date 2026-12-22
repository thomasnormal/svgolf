import tasks.gemm.Spec
import tasks.gemm2.Spec

/-!
  Small semantic checks for the ranked statements.  These are deliberately
  independent of any RTL.  They show that the environment hypothesis has a
  witness, while the progress conclusion rejects a missing result and a run
  that never finishes.
-/

namespace SvGolf.Tasks

namespace Gemm

open LeanModels.Sv SvGolf
open SvGolf.Tasks.Gemm

def emptyEventTrace : EventTrace :=
  { requests := [], reads := [], writes := [], controls := [] }

theorem environmentDuties_witness (p : Params) :
    environmentDuties p (witness p) [] [] emptyEventTrace := by
  simp [environmentDuties, emptyEventTrace, stimulusRealizes,
    weightDataCorrect, weightTiming, weightRequestComplete,
    weightRequestsSerial, inputValidHeld, decodeWeightBeats,
    decodeWeightBeatsAux]

theorem progress_rejects_wrong_result
    (p : Params) (e : Environment p) (t : EventTrace)
    (hwrong : ¬ allResultsWritten p e t) :
    ¬ progressClauses p e t := by
  intro h
  exact hwrong h.2

theorem progress_rejects_never_finishing
    (p : Params) (e : Environment p) (t : EventTrace)
    (hjobs : e.jobs ≠ []) (hnever : t.controls = []) :
    ¬ progressClauses p e t := by
  intro h
  rcases h with ⟨hdone, _⟩
  cases hlist : e.jobs with
  | nil => exact hjobs (by simp [hlist])
  | cons j js =>
      have hone := hdone 0 (by simp [hlist])
      simp [hnever] at hone

end Gemm

namespace Gemm2

open LeanModels.Sv SvGolf
open SvGolf.Tasks.Gemm2

def exampleParams : Params := (2, (0, 1))

def emptyEnvironment : Environment exampleParams (identityLayout exampleParams) :=
  { (zeroEnvironment exampleParams (identityLayout exampleParams)) with
    jobs := []
    legalJobs := by simp
    weightBound := by simp
    activationBound := by simp
    initialResultBound := by simp }

def exampleStimulus : List SvState := []

def exampleOutput : List SvState := []

def exampleTrace : Trace :=
  { states := exampleOutput
    requests := []
    reads := []
    writes := []
    doneCycles := [] }

theorem environmentDuties_witness :
    environmentDuties exampleParams (identityLayout exampleParams)
      emptyEnvironment
      exampleStimulus exampleTrace := by
  simp [environmentDuties, stimulusRealizes, exampleTrace, exampleStimulus,
    exampleOutput, emptyEnvironment, requestLifetime, readDataCorrect,
    requestComplete, requestsSerial, writeTiming, readTiming, inputValidHeld]

theorem progress_rejects_wrong_result
    (p : Params) (l : Layout p) (e : Environment p l)
    (t : Trace) (dumps : List ResultDump)
    (hwrong : ¬ resultCorrect p l e t) :
    ¬ progressClauses p l e t dumps := by
  intro h
  exact hwrong h.2.1

theorem progress_rejects_never_finishing
    (p : Params) (l : Layout p) (e : Environment p l)
    (t : Trace) (dumps : List ResultDump)
    (hjobs : e.jobs ≠ []) (hnever : t.doneCycles = []) :
    ¬ progressClauses p l e t dumps := by
  intro h
  rcases h with ⟨hcount, _⟩
  simp [hnever] at hcount
  cases hlist : e.jobs with
  | nil => exact hjobs (by simp [hlist])
  | cons j js => simp [hlist] at hcount

end Gemm2

end SvGolf.Tasks

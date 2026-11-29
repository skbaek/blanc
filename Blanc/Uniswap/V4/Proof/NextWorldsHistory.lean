import Blanc.Uniswap.V4.Proof.NextWorldsReturn
import Blanc.Uniswap.V4.Proof.SegmentLocksStep
import Blanc.Uniswap.V4.Proof.SolvencyBook
import Blanc.Uniswap.V4.Proof.OwedSizes
import Blanc.Lift.UniswapV4.PoolManager.WalkFacts

/-! All adjacent transitions used by the solvency induction. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain

private theorem finish_of_kept_halt {hist : History} {a : hist.Place} {v : Frame.Run.Visit}
    {out : Except Fault Frame.Exit} (hv : (hist.pt a).visit = some v) (kept : (hist.pt a).kept = true)
    (head : v.node.head = .halt out) : IsFinishNode v.node = true := by
  have finish := history_kept_visit_finishes hv kept
  have eq : ∀ n : Frame.Run.Node, n.head = .halt out → n.exit = out := by
    rintro ⟨r, e, t⟩ hh
    cases t <;> cases hh <;> rfl
  rw [eq v.node head] at finish
  obtain ⟨o, st, rfl⟩ := rawFinished_form finish
  unfold IsFinishNode
  rw [head]

/-- Classify the actual step from the left boundary. A frame that finishes leads to its raw
outcome or a kept return. A spawned child starts at the next point even if it later rolls back. -/
theorem nextWorlds_history : NextWorldsStatement := by
  intro hist p a b h coded
  have cont (entry : ∃ v, (hist.pt b).visit = some v ∧ v.frameStart = false) : NextWorlds hist a b := by
    obtain ⟨v, hv, fs⟩ := entry
    exact .inl (h.worlds_cont coded hv fs)
  cases hv : (hist.pt a).visit with
  | none =>
    cases closes : (hist.pt a).closes with
    | true => exact cont (h.pair.closes closes h.kept)
    | false =>
      have frame : (hist.pt a).frame = none := by
        cases hf : (hist.pt a).frame with
        | none => rfl
        | some ctx =>
          obtain ⟨v, hit⟩ := (point_shape hist a).frameVisit ctx hf closes
          rw [hv] at hit
          cases hit
      exact h.worlds_outer coded (.inr ⟨hv, h.kept, frame, closes, (point_shape hist a).markerFrames hv closes⟩)
  | some v =>
    cases head : v.node.head with
    | next pc s => exact cont (h.pair.stays v hv (by unfold StaysIn; rw [head]))
    | callDone f res pc s => exact cont (h.pair.stays v hv (by unfold StaysIn; rw [head]))
    | callRan f cr raw pc s => exact .inl (h.worlds_child coded hv head)
    | callDoneEnd f res out =>
      have he := kept_not_endsOnCall hist a hv h.kept
      simp only [EndsOnCall, head, Bool.true_eq_false] at he
    | callRanEnd f cr raw out =>
      have he := kept_not_endsOnCall hist a hv h.kept
      simp only [EndsOnCall, head, Bool.true_eq_false] at he
    | halt out =>
      obtain ⟨j, place, kept, shape⟩ := history_finish_successor hv (finish_of_kept_halt hv h.kept head) h.kept
      have same : j = b := Fin.ext (place.trans h.next.symm)
      subst j
      cases closes : (hist.pt b).closes with
      | true => exact .inl (h.worlds_return coded closes kept)
      | false =>
        have noFrame := shape.resolve_right fun claim => by rw [closes] at claim; cases claim.1
        have noVisit : (hist.pt b).visit = none := by
          cases hb : (hist.pt b).visit with
          | none => rfl
          | some w =>
            have frame := (point_shape hist b).visitFrame w hb
            rw [noFrame] at frame
            cases frame
        exact h.worlds_marker coded noVisit closes

/-- The concrete same-manager token step, including a restored step. -/
theorem stepSame_token_history (price : PriorKeepsPriceStatement) : StepSegmentTokenStatement :=
  stepSame_token_of_storedCode Owed.manager_stored_code_statement price

/-- The concrete same-manager ether step, including a restored step. -/
theorem stepSame_ether_history (price : PriorKeepsPriceStatement) : StepSegmentEtherStatement :=
  stepSame_ether_of_storedCode Owed.manager_stored_code_statement price

/-- The code and history conditions owed by the solvency induction hold for the deployed manager. -/
theorem solvency_owed_facts : OwedFacts :=
  ⟨⟨Owed.manager_code_statement, Blanc.Lift.UniswapV4.PoolManager.solvency_entryNotCall,
    Blanc.Lift.UniswapV4.PoolManager.solvency_resumeNotCall⟩, Owed.history_owed_facts⟩

/-- Token solvency reduced to the outermost return lock and the deployed interface. -/
theorem solvent_of_returns (locks : OuterReturnLockedStatement) (rules : SegmentRulesDone)
    (price : PriorKeepsPriceStatement) : Blanc.V4.v4_solvent :=
  solvent_of_parts (stepSame_token_of_segments Owed.manager_stored_code_statement price) stepUndo_token
    (stepOther_token (Owed.manager_frames Owed.manager_code_statement) nextWorlds_history locks)
    obligations_le_book rules solvency_owed_facts

/-- Ether solvency also accounts for the value carried by a call. -/
theorem solvent_ether_of_returns (locks : OuterReturnLockedStatement) (value : EtherNextStatement)
    (rules : SegmentRulesDone) (price : PriorKeepsPriceStatement) : Blanc.V4.v4_solvent_ether :=
  solvent_ether_of_parts (stepSame_ether_of_segments Owed.manager_stored_code_statement price) stepUndo_ether
    (stepOther_ether (Owed.manager_frames Owed.manager_code_statement) nextWorlds_history locks value)
    obligations_le_book rules solvency_owed_facts

end Blanc.V4.Proof

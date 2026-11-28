import Blanc.Uniswap.V4.Proof.OuterReturnLockCaller
import Blanc.Uniswap.V4.Proof.SolvencyStepAssembly

/-! The stack's no-open-frame lock fact when an outermost manager frame returns. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

/-- The only adjacent step that removes the last active manager frame leaves its kept finishing
visit, keeps its enclosing frames, and transfers the finishing lock word to the return place. -/
def OutermostFinishExitStatement : Prop :=
  ∀ (hist : History) (p a b : hist.Place), OtherConfig hist p a b → ManagerCoded hist a →
    (∀ ctx ∈ (hist.pt b).openFrames, RunsAs manager ctx = false) →
    (∃ ctx ∈ (hist.pt a).openFrames, RunsAs manager ctx = true) →
    ∃ v : Frame.Run.Visit, (hist.pt a).visit = some v ∧ IsFinishNode v.node = true ∧
      (hist.pt b).openFrames = v.enclosing ∧ (Locked (hist.world a) → Locked (hist.world b))

/-- A return from the outermost manager frame leaves the manager locked. -/
theorem outerReturnLocked_of_finish (transition : OutermostFinishExitStatement)
    (code : ManagerCodeStatement) (rule : FinishLocked) : OuterReturnLockedStatement := by
  intro hist tok bal p a b h locks coded outside active
  obtain ⟨v, hv, hfin, openB, preserves⟩ := transition hist p a b h coded outside active
  have enclosing : ∀ ctx ∈ v.enclosing, RunsAs manager ctx = false := by rwa [← openB]
  obtain ⟨ctx, hctx, hrun⟩ := active
  rw [visit_point hist a.val (hist.pt a) v (getElem?_pt hist a) hv] at hctx
  rcases List.mem_cons.mp hctx with rfl | inside
  · exact preserves (outer_finishing_visit_locked h.rooted h.pa hv h.kept hrun hfin enclosing locks code rule)
  · rw [enclosing ctx inside] at hrun
    cases hrun

end Blanc.V4.Proof

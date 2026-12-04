import Blanc.Chain.HistoryFrames
import Blanc.Uniswap.V4.Proof.FeeAccrual
import Blanc.Uniswap.V4.Proof.OwedStatic
import Blanc.Uniswap.V4.Proof.SolvencyStepOther

/-!
# The manager's frame obligations

The history supplies fresh entry and fork provenance. The code identity comes from
`ManagerCodeStatement`. For fee accrual, a kept entry in a committing root also
finished, and its static calls preserve protected accounts.
-/

namespace Blanc.V4.Proof.Owed

open Jaune Blanc.Chain

/-- A frame entered as the manager satisfies the interface under its code identity assumption. -/
theorem manager_frames (hcode : ManagerCodeStatement) : ManagerFramesStatement := by
  intro hist hcov p j v hroot hp hv hstart hmanager
  obtain ⟨r, hrun, root, hr, hn, hs⟩ := hist.frame_start_mem_roots hcov.noStateGas hv hstart
  exact ⟨hmanager, hcode hist hcov p j v hroot hp hv hmanager,
    (hist.frames_run_entered (List.mem_flatMap.mpr ⟨r, hrun, hr⟩) _ hn).2, hs⟩

/-- At a kept manager entry, the frame also finished and its static calls keep protected accounts. -/
theorem kept_manager_frames (hframes : ManagerFramesStatement) : KeptManagerFramesStatement := by
  intro hist hcov p j v hroot hentry
  obtain ⟨hp, pt, hj, hv, hstart, hkept, hcommit, hmanager⟩ := hentry
  obtain ⟨hjlt, _⟩ := List.getElem?_eq_some_iff.mp hj
  let q : hist.Place := ⟨j, hjlt⟩
  have hpt : hist.pt q = pt := pt_of_getElem? hj hjlt
  rw [← hpt] at hv hcommit
  exact ⟨hframes hist hcov p q v hroot hp hv hstart hmanager, hist.kept_visit_finished hv hkept hcommit,
    allStaticProtectedKept v.node⟩

end Blanc.V4.Proof.Owed

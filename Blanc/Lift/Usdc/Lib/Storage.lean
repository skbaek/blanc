import Blanc.Lift.SpinePred
import Blanc.Lift.Store
import Blanc.Lift.Usdc.Lib.CheckTrie

/-! # Storage behavior of the deployed USDC SignatureChecker -/

namespace Blanc.Lift.Usdc

open Jaune Blanc.Chain

private def libAllowed (pc : Nat) (_ : UInt8) : Bool :=
  match getOpT 11 Lib.codeTrie.bytes pc with
  | some (.next (.plain .sstore)) => false
  | _ => true

private theorem libAllowed_checked :
    startsAllAt libAllowed 0 (starts Lib.code.data.toList 0) Lib.code.data.toList = true := by
  decide +kernel

/-- SignatureChecker has no persistent store at an instruction start. This holds also for
unfinished frames, so a caller can use it before the library returns. -/
theorem library_noStore {F : Frame.Run.Node} (hcode : F.start.context.code = Lib.code)
    (hpc : F.start.pc = 0) (x : Frame.Run.Node) (hx : x ∈ Frame.Run.spine F.run) :
    ¬ IsSStoreNode x := by
  have closed : StartClosed Lib.code := by constructor <;> decide +kernel
  obtain ⟨hc, hs⟩ := frame_spine_startAt closed hcode hpc x hx
  rintro ⟨op, _⟩
  rw [hc] at op
  have inside : x.start.pc < Lib.code.size := by
    by_contra past
    rw [getOp_of_size_le (Nat.le_of_not_lt past)] at op
    cases op
  have permitted := startsAllAt_at libAllowed_checked hs inside
  unfold libAllowed at permitted
  rw [getOpT_eq Lib.codeTrie, op] at permitted
  cases permitted

end Blanc.Lift.Usdc

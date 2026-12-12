import Blanc.Lift.StaticReadFrame
import Blanc.Lift.Store
import Blanc.Lift.Usdc.Lib.CheckTrie

/-! # Storage behavior of the deployed USDC SignatureChecker -/

namespace Blanc.Lift.Usdc

open Jaune Blanc.Chain

private def allowed : Option Op → Bool
  | some (.next (.plain .sstore)) => false
  | some (.next (.message .staticcall)) => true
  | op => localStorageOp op

private def libAllowed (pc : Nat) (_ : UInt8) : Bool :=
  allowed (getOpT 11 Lib.codeTrie.bytes pc)

private theorem libAllowed_checked :
    startsAllAt libAllowed 0 (starts Lib.code.data.toList 0) Lib.code.data.toList = true := by
  decide +kernel

/-- At every executed instruction, SignatureChecker can only send static
calls. It never writes persistent storage or destroys an account. -/
theorem library_staticRead {F : Frame.Run.Node} (hcode : F.start.context.code = Lib.code)
    (hpc : F.start.pc = 0) : SpineAll StaticRead F := by
  intro x hx
  have closed : StartClosed Lib.code := by constructor <;> decide +kernel
  obtain ⟨hc, hs⟩ := frame_spine_startAt closed hcode hpc x hx
  have ok : allowed x.start.getOp = true := by
    unfold Frame.Running.getOp
    rw [hc]
    by_cases inside : x.start.pc < Lib.code.size
    · have permitted := startsAllAt_at libAllowed_checked hs inside
      unfold libAllowed at permitted
      rw [getOpT_eq Lib.codeTrie] at permitted
      exact permitted
    · rw [getOp_of_size_le (Nat.le_of_not_lt inside)]
      rfl
  constructor
  · rintro ⟨store, _⟩
    change x.start.getOp = _ at store
    rw [store] at ok
    cases ok
  · unfold allowed at ok
    split at ok
    · cases ok
    · exact .inr (by assumption)
    · exact .inl ok

/-- SignatureChecker has no persistent store at an instruction start. This holds also for
unfinished frames, so a caller can use it before the library returns. -/
theorem library_noStore {F : Frame.Run.Node} (hcode : F.start.context.code = Lib.code)
    (hpc : F.start.pc = 0) (x : Frame.Run.Node) (hx : x ∈ Frame.Run.spine F.run) :
    ¬ IsSStoreNode x := by
  exact (library_staticRead hcode hpc x hx).1

end Blanc.Lift.Usdc

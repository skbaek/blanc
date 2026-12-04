import Blanc.Lift.SpineStoreCount
import Blanc.Lift.UniswapV4.PoolManager.DispatchSpine
import Blanc.Lift.UniswapV4.PoolManager.PositionWriteSlice

/-! The packed tick stores occur at most once on the deployed modify-liquidity spine. -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

private def liquidityEntries : List Nat :=
  [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 44, 46,
    52, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81,
    82, 118, 119, 120, 128, 129, 133, 134, 135, 136, 138, 139, 143, 153, 157, 160, 161,
    162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 173, 174, 178, 179, 180, 181, 182,
    184, 191, 193, 195, 198, 199, 200, 201, 204, 205, 206, 222]

private def liquidityStoreBudget (entriesWithStore : List Nat) (i : Nat) : Option Nat :=
  if liquidityEntries.contains i then some (if entriesWithStore.contains i then 1 else 0) else none

private def lowerPackMark : NextOp → SFunc → Bool
  | .plain .sstore, .next (.push [0x20] _) _ => true
  | _, _ => false

private def upperPackMark : NextOp → SFunc → Bool
  | .plain .sstore, .next (.plain .and) _ => true
  | _, _ => false

private def lowerPackBudget := liquidityStoreBudget [16, 26, 30, 31, 32, 33, 34, 222]
private def upperPackBudget := liquidityStoreBudget [16, 26, 27, 30, 31, 32, 33, 34, 222]

private theorem lowerPackChecked : StoreCountBounds cert lowerPackMark lowerPackBudget :=
  StoreCountBounds.of_check (by decide +kernel)
private theorem upperPackChecked : StoreCountBounds cert upperPackMark upperPackBudget :=
  StoreCountBounds.of_check (by decide +kernel)

/-- A store with a specified immediate successor instruction on the caller spine. -/
def storeFollowedBy (following : NextOp) (n : Frame.Run.Node) : Bool :=
  decide (spineNextOp n = some (.plain .sstore)) &&
    decide (n.parentNext.bind spineNextOp = some following)

private theorem nextTree_of_atOp {c : Cert} {n : Frame.Run.Node} {f : SFunc}
    {endN : Option Frame.Run.Node} (run : SFunc.RunSpine c n f endN) {op : NextOp}
    (atOp : n.start.getOp = some (.next op))
    (notPc : op ≠ .plain .pc) : ∃ tail, f = .next op tail := by
  cases run <;>
    simp_all only [Frame.Running.getOp, NextOp.At, HaltOp.At, Option.some.injEq,
      Op.next.injEq, reduceCtorEq]
  exact ⟨_, rfl⟩

private theorem storeFollowedBy_isStore {following : NextOp} {n : Frame.Run.Node}
    (seen : storeFollowedBy following n = true) :
    n.start.getOp = some (.next (.plain .sstore)) := by
  have op : spineNextOp n = some (.plain .sstore) :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp seen).1
  unfold spineNextOp at op
  split at op
  · rename_i o h
    cases Option.some.inj op
    exact h
  · cases op

private theorem storeFollowedBy_markNext {c : Cert} {following : NextOp} {mark : NextOp → SFunc → Bool}
    (notPc : following ≠ .plain .pc)
    (marked : ∀ tail, mark (.plain .sstore) (.next following tail) = true)
    {n u : Frame.Run.Node} {op : NextOp} {tail : SFunc} {ending : Option Frame.Run.Node}
    (seen : storeFollowedBy following n = true) (next : n.parentNext = some u)
    (run : SFunc.RunSpine c n (.next op tail) ending) : mark op tail = true := by
  have successor : u.start.getOp = some (.next following) := by
    have op : n.parentNext.bind spineNextOp = some following :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp seen).2
    rw [next, Option.bind_some] at op
    unfold spineNextOp at op
    split at op
    · rename_i o h
      cases Option.some.inj op
      exact h
    · cases op
  cases run with
  | next atOp _ actualNext _ tailRun =>
    have sameOp := Op.next.inj (Option.some.inj (atOp.symm.trans (storeFollowedBy_isStore seen)))
    cases sameOp
    cases Option.some.inj (next.symm.trans actualNext)
    obtain ⟨tail, rfl⟩ := nextTree_of_atOp tailRun successor notPc
    exact marked tail

private theorem count_modify_store {mark : NextOp → SFunc → Bool} {budget : Nat → Option Nat}
    (checked : StoreCountBounds cert mark budget) (one : t_144f_c222.storeCountBound mark budget = some 1)
    {following : NextOp} (notPc : following ≠ .plain .pc)
    (marked : ∀ tail, mark (.plain .sstore) (.next following tail) = true)
    {F : Frame.Run.Node} (frame : V4.Proof.ManagerFrame F) (finished : Frame.rawFinished F.exit = true)
    (sized : V4.Proof.FrameSized F) (selector : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda) :
    (Frame.Run.spine F.run).countP (storeFollowedBy following) ≤ 1 := by
  let R : Frame.Run.Node → Option Frame.Run.Node → Prop :=
    fun n _ => (Frame.Run.spine n.run).countP (storeFollowedBy following) ≤ 1
  let _ : SpineStep R := ⟨by
    intro n u op ending hOp _ noStore resumes h
    have notMarked : storeFollowedBy following n = false := Bool.eq_false_iff.mpr fun yes =>
      noStore (Option.some.inj (hOp.symm.trans (storeFollowedBy_isStore yes)))
    unfold R at h ⊢
    rw [spine_of_parentNext_some resumes]
    simpa only [List.countP_cons, notMarked, Bool.false_eq_true, ite_false, Nat.add_zero] using h⟩
  refine manager_frame_selectSpine (R := R) (idx := 222) (fuel := 31)
    frame finished sized selector (by decide) (by decide +kernel) (by rfl) ?_
  intro n run _ _ _ _
  exact run.count_stores_le_of_stop checked (fun _ => storeFollowedBy_isStore)
    (storeFollowedBy_markNext notPc marked) one

/-- At most one store is followed by the lower packed update's successor instruction. -/
theorem modifyLiquidity_lowerPack_count {F : Frame.Run.Node} (frame : V4.Proof.ManagerFrame F)
    (finished : Frame.rawFinished F.exit = true) (sized : V4.Proof.FrameSized F)
    (selector : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda) :
    (Frame.Run.spine F.run).countP (storeFollowedBy (.push [0x20] (by decide))) ≤ 1 :=
  count_modify_store lowerPackChecked (by decide +kernel) (by decide) (fun _ => rfl) frame finished sized selector

/-- At most one store is followed by the upper packed update's successor instruction. -/
theorem modifyLiquidity_upperPack_count {F : Frame.Run.Node} (frame : V4.Proof.ManagerFrame F)
    (finished : Frame.rawFinished F.exit = true) (sized : V4.Proof.FrameSized F)
    (selector : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda) :
    (Frame.Run.spine F.run).countP (storeFollowedBy (.plain .and)) ≤ 1 :=
  count_modify_store upperPackChecked (by decide +kernel) (by decide) (fun _ => rfl) frame finished sized selector

theorem storeFollowedBy_of_tickStoreFollows {n : Frame.Run.Node} {first second : NextOp}
    (seen : tickStoreFollows n first second = true) : storeFollowedBy first n = true :=
  (Bool.and_eq_true_iff.mp seen).1

/-- The clearing suffix cannot revisit either packed update. -/
theorem clearTickStore_noPack {w : Frame.Run.Node} {target : Nat}
    (clear : target = 163 ∨ target = 168)
    (run : SFunc.RunSpine cert w (clearTickStoreTree target) none)
    {u : Frame.Run.Node} (member : u ∈ Frame.Run.spine w.run) :
    tickPackedLower u = false ∧ tickPackedUpper u = false := by
  have lower : (clearTickStoreTree target).storeCountBound lowerPackMark lowerPackBudget = some 0 := by
    rcases clear with rfl | rfl <;> decide +kernel
  have upper : (clearTickStoreTree target).storeCountBound upperPackMark upperPackBudget = some 0 := by
    rcases clear with rfl | rfl <;> decide +kernel
  have noLower := run.count_stores_le_of_stop lowerPackChecked (fun _ => storeFollowedBy_isStore)
    (storeFollowedBy_markNext (following := .push [0x20] (by decide)) (by decide) (fun _ => rfl)) lower
  have noUpper := run.count_stores_le_of_stop upperPackChecked (fun _ => storeFollowedBy_isStore)
    (storeFollowedBy_markNext (following := .plain .and) (by decide) (fun _ => rfl)) upper
  exact ⟨Bool.eq_false_iff.mpr fun yes => (List.countP_eq_zero.mp (Nat.eq_zero_of_le_zero noLower) _ member)
      (storeFollowedBy_of_tickStoreFollows yes),
    Bool.eq_false_iff.mpr fun yes => (List.countP_eq_zero.mp (Nat.eq_zero_of_le_zero noUpper) _ member)
      (storeFollowedBy_of_tickStoreFollows yes)⟩

end Blanc.Lift.UniswapV4.PoolManager

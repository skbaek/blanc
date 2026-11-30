import Blanc.Lift.UniswapV4.PoolManager.HookOriginIn

/-! # Checked entry into the remove-liquidity guard -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

private def afterLiquidityGuardOk (pc : Nat) (a : List AVal) : Bool :=
  jumpInAt decT 0x393b [0x388f] pc a && (pc != 0x385b || decide (8 ≤ a.length))

private theorem afterLiquidityGuard_b0 :
    scanClosedOnB cert afterLiquidityGuardOk allEntries (List.range' 0 19) = true := by
  decide +kernel

private theorem afterLiquidityGuard_b1 :
    scanClosedOnB cert afterLiquidityGuardOk allEntries (List.range' 19 48) = true := by
  decide +kernel

private theorem afterLiquidityGuard_b2 :
    scanClosedOnB cert afterLiquidityGuardOk allEntries (List.range' 67 18) = true := by
  decide +kernel

private theorem afterLiquidityGuard_b3 :
    scanClosedOnB cert afterLiquidityGuardOk allEntries (List.range' 85 2) = true := by
  decide +kernel

private theorem afterLiquidityGuard_b4 :
    scanClosedOnB cert afterLiquidityGuardOk allEntries (List.range' 87 2) = true := by
  decide +kernel

private theorem afterLiquidityGuard_b5 :
    scanClosedOnB cert afterLiquidityGuardOk allEntries (List.range' 89 3) = true := by
  decide +kernel

private theorem afterLiquidityGuard_b6 :
    scanClosedOnB cert afterLiquidityGuardOk allEntries (List.range' 92 7) = true := by
  decide +kernel

private theorem afterLiquidityGuard_b7 :
    scanClosedOnB cert afterLiquidityGuardOk allEntries (List.range' 99 55) = true := by
  decide +kernel

private theorem afterLiquidityGuard_b8 :
    scanClosedOnB cert afterLiquidityGuardOk allEntries (List.range' 154 21) = true := by
  decide +kernel

private theorem afterLiquidityGuard_b9 :
    scanClosedOnB cert afterLiquidityGuardOk allEntries (List.range' 175 15) = true := by
  decide +kernel

private theorem afterLiquidityGuard_b10 :
    scanClosedOnB cert afterLiquidityGuardOk allEntries (List.range' 190 32) = true := by
  decide +kernel

private theorem afterLiquidityGuard_b11 :
    scanClosedOnB cert afterLiquidityGuardOk allEntries (List.range' 222 16) = true := by
  decide +kernel


private theorem afterLiquidityGuard_closed :
    ScanClosed cert (fun pc a => afterLiquidityGuardOk pc a = true) allEntries := by
  refine scanClosed_of_batches _ allEntries_batches ?_
  intro batch member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · exact afterLiquidityGuard_b0
  · exact afterLiquidityGuard_b1
  · exact afterLiquidityGuard_b2
  · exact afterLiquidityGuard_b3
  · exact afterLiquidityGuard_b4
  · exact afterLiquidityGuard_b5
  · exact afterLiquidityGuard_b6
  · exact afterLiquidityGuard_b7
  · exact afterLiquidityGuard_b8
  · exact afterLiquidityGuard_b9
  · exact afterLiquidityGuard_b10
  · exact afterLiquidityGuard_b11

/-- The after-liquidity dispatcher is entered with eight arguments. -/
theorem afterLiquidity_dispatch_length {F dispatch : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hd : dispatch ∈ Frame.Run.spine F.run) (hp : dispatch.start.pc = 0x385b) :
    8 ≤ dispatch.start.state.stack.length := by
  obtain ⟨a, _, words, base, checked, stack, matched⟩ :=
    frame_spine_scan cert_check afterLiquidityGuard_closed (by decide) hcode hpc dispatch hd
  simp only [afterLiquidityGuardOk, hp, bne_self_eq_false, Bool.false_or,
    Bool.and_eq_true, decide_eq_true_eq] at checked
  have count := matched.length
  rw [stack, List.length_append]
  omega

/-- The remove-liquidity flag branch follows the actual sign test. -/
theorem jumpIn_393b_pred {F arm : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (ha : arm ∈ Frame.Run.spine F.run) (hp : arm.start.pc = 0x393b) :
    ∃ sign ∈ Frame.Run.spine F.run, sign.start.pc = 0x388f ∧ sign.parentNext = some arm := by
  have scan : ScanClosed cert (fun pc a => jumpInAt decT 0x393b [0x388f] pc a = true) allEntries := by
    intro k hk e g he hg
    have checked := afterLiquidityGuard_closed k hk e g he hg
    refine ⟨fun pa hp => ?_, checked.2⟩
    have h := checked.1 pa hp
    simp only [afterLiquidityGuardOk, Bool.and_eq_true] at h
    exact h.1
  obtain ⟨sign, hs, next, site, _⟩ :=
    spine_jumpIn cert_check decT_apply scan (by decide) hcode hpc ha hp (by decide)
  simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at site
  exact ⟨sign, hs, site, next⟩

end Blanc.Lift.UniswapV4.PoolManager

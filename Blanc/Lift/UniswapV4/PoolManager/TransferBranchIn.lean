import Blanc.Lift.UniswapV4.PoolManager.TransferBranchIn3

/-!
# The way into `CurrencyLibrary.transfer`'s ERC-20 branch

The census batches (`TransferBranchIn0`..`3`) assembled: every entry of the certificate scans in
the jump-in census at `0x32ea` with the single site `0x3218`, and a node at `0x32ea` follows the
`JUMPI` there.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

/-- The batches cover every entry. -/
theorem allEntries_batches : ∀ k ∈ allEntries, ∃ Ks ∈ [List.range' 0 19, List.range' 19 48,
    List.range' 67 18, List.range' 85 2, List.range' 87 2, List.range' 89 3, List.range' 92 7,
    List.range' 99 55, List.range' 154 21, List.range' 175 15, List.range' 190 32,
    List.range' 222 16], k ∈ Ks := by
  decide +kernel

/-- **The census at `0x32ea`** over the whole certificate. -/
theorem transferIn_closed : ScanClosed cert (fun p a => transferIn p a = true) allEntries := by
  refine scanClosed_of_batches _ allEntries_batches ?_
  intro Ks hKs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hKs
  rcases hKs with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · exact transferIn_b0
  · exact transferIn_b1
  · exact transferIn_b2
  · exact transferIn_b3
  · exact transferIn_b4
  · exact transferIn_b5
  · exact transferIn_b6
  · exact transferIn_b7
  · exact transferIn_b8
  · exact transferIn_b9
  · exact transferIn_b10
  · exact transferIn_b11

/-- **The way into the ERC-20 branch**: in every run of a manager frame, a node at `0x32ea` follows
the `JUMPI` at `0x3218`, which jumped there on a nonzero condition. -/
theorem transferBranch_pred {F x : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = 0x32ea) :
    ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some x ∧ y.start.pc = 0x3218 ∧
      ∃ t w rest, y.start.state.stack = t :: w :: rest ∧ t.toNat = 0x32ea ∧ w ≠ 0 := by
  obtain ⟨y, hy, hyx, hsite, hj⟩ := spine_jumpIn cert_check decT_apply transferIn_closed
    (by decide) hcode hpc hx hxp (by decide)
  have hyp : y.start.pc = 0x3218 := by
    simpa only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] using hsite
  refine ⟨y, hy, hyx, hyp, ?_⟩
  rcases hj with ⟨hop, -⟩ | ⟨-, h⟩
  · have hj : code.getOp 0x3218 = some (.jump .jumpi) := op_jump (by decide +kernel)
    rw [hyp, hj] at hop
    cases hop
  · exact h

end Blanc.Lift.UniswapV4.PoolManager

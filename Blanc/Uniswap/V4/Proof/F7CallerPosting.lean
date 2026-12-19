import Blanc.Uniswap.V4.Proof.F7CallerPost
import Blanc.Uniswap.V4.Proof.LiquidityPostings
import Blanc.Uniswap.V4.Proof.SwapDeltaParts
import Blanc.Lift.UniswapV4.PoolManager.CallerPostPc

/-!
# F7: what the tail posts to the caller is the caller's delta

`F7Statement`'s third conjunct reads the caller's posting as the change of the caller's delta from
the program point `callerPostPc` to the frame's last node (`callerPosted`). For a liquidity tail
(`LiquidityPosted`) ending at the frame's last node, `callerPosted_tail` identifies that program
point with the tail's node `pn` between the two postings (`callerPostNode_eq_of_stack`, with its
counter from `callerPost_pc`), and reads the caller's two checked steps from `pn` to the end at the
caller's delta in each side's currency (`deltaPosting_point`): the change is that side of the
caller's delta. The read cell's preimage is listed (`read`): the steps' slots are apart from it
only for listed preimages. `liquidityReturned_tail` reads the frame's two returned words, under the
tail's room condition, as the caller's delta and the fees.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager Blanc.V4

/-- Two checked postings, read at one listed delta. -/
theorem deltaPosting_two {T : List Bytes} (apart : PreApart (T ++ constantPres))
    {t cur0 cur1 : Address} {a0 a1 : U256} {w w1 w2 : World}
    (hmem0 : a0 ≠ 0 → deltaPre t cur0 ∈ T) (hmem1 : a1 ≠ 0 → deltaPre t cur1 ∈ T)
    (s0 : DonateTStoreStep manager (deltaSlotU256 t.toU256 cur0.toU256) a0 w w1)
    (s1 : DonateTStoreStep manager (deltaSlotU256 t.toU256 cur1.toU256) a1 w1 w2)
    {c : Address} (hx : deltaPre t c ∈ T) :
    delta w2 t c = delta w t c + (if c = cur0 then a0.toInt else 0) + (if c = cur1 then a1.toInt else 0) := by
  rw [deltaPosting_point apart hmem1 s1 hx, deltaPosting_point apart hmem0 s0 hx]
  simp only [true_and]

/-- **The caller's posting, at the frame level.** For a liquidity tail from `first` that ends at
the frame's last node, with the key's two currency words naming the frame key's (distinct)
currencies, every nonzero caller half listed and the read cell listed: the caller's posting site
is the tail's node between the postings, and what the frame posts to the caller on side `i` is
that side of the caller's delta. -/
theorem callerPosted_tail {F first last : Frame.Run.Node} {W : World} {hook : Address}
    {c0 c1 hookDelta callerDelta fees : U256} {ok : Prop} {T : List Bytes}
    (posted : LiquidityPosted F.start.context first last W hook c0 c1 hookDelta callerDelta fees ok)
    (firstF : first ∈ Frame.Run.spine F.run) (hcode : F.start.context.code = Blanc.Lift.UniswapV4.PoolManager.code)
    (recipient : F.start.context.recipient = manager) (final : finalNode F = some last)
    (cur0 : c0.toAddress = (frameKey F).currency0) (cur1 : c1.toAddress = (frameKey F).currency1)
    (distinct : (frameKey F).currency0 ≠ (frameKey F).currency1)
    (apart : PreApart (T ++ constantPres))
    (hashed0 : deltaHigh callerDelta ≠ 0 → deltaPre F.start.context.caller c0.toAddress ∈ T)
    (hashed1 : deltaLow callerDelta ≠ 0 → deltaPre F.start.context.caller c1.toAddress ∈ T)
    (read : ∀ i, deltaPre F.start.context.caller (sideCurrency (frameKey F) i) ∈ T) :
    ∃ pn, callerPostNode F = some pn ∧ ∀ i, callerPosted F i = balanceDeltaPart callerDelta.toNat i := by
  obtain ⟨pn, q1, -, run, cx, ⟨j, s0, rest, st⟩, -, steps⟩ := posted.post
  have pnF : pn ∈ Frame.Run.spine F.run := mem_spine_trans firstF (q1.suffix.subset (spine_self_mem pn))
  have pcode : pn.start.context.code = Blanc.Lift.UniswapV4.PoolManager.code := by rw [cx]; exact hcode
  rw [show Bytes.toU256 [0x18, 0x60] = Nat.toU256 0x1860 by decide] at st
  have site := callerPostNode_eq_of_stack pnF pcode (callerPost_pc pcode run) st
  refine ⟨pn, site, fun i => ?_⟩
  have count {c : U256} (h : deltaPre F.start.context.caller c.toAddress ∈ T) :
      deltaSlotU256 F.start.context.caller.toU256 c ≠ countSlotU256 := by
    apply deltaSlotU256_ne_count apart
    rw [mask160_and_toAddress_toU256, toAddress_toU256]
    exact h
  obtain ⟨w3, t0, t1⟩ := steps (fun nz => count (hashed0 nz)) (fun nz => count (hashed1 nz))
  rw [recipient, deltaSlotU256_toAddress _ c0, cur0] at t0
  rw [recipient, deltaSlotU256_toAddress _ c1, cur1] at t1
  rw [cur0] at hashed0
  rw [cur1] at hashed1
  have two := deltaPosting_two apart hashed0 hashed1 t0 t1 (read i)
  unfold callerPosted deltaAtNode
  rw [final, site]
  change delta last.start.state.world _ _ - delta pn.start.state.world _ _ = _
  rw [two]
  unfold sideCurrency
  by_cases h : i = 0
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right distinct, ← deltaHigh_toInt]
    ring
  · have h1 : i = 1 := by omega
    subst h1
    rw [ite_eq_right h, ite_eq_right (Ne.symm distinct), ite_eq_left rfl, ← deltaLow_toInt]
    ring

/-- **The values the call returns, from the tail.** For a finished frame whose last node ends a
liquidity tail whose room condition holds, the first returned word is the caller's delta and the
second the fees. -/
theorem liquidityReturned_tail {F first last : Frame.Run.Node} {ctx : CallContext} {W : World}
    {hook : Address} {c0 c1 hookDelta callerDelta fees : U256} {ok : Prop}
    (posted : LiquidityPosted ctx first last W hook c0 c1 hookDelta callerDelta fees ok) (room : ok)
    (finished : Frame.rawFinished F.exit = true) (final : finalNode F = some last) (i : Fin 2) :
    liquidityReturned F 0 i = balanceDeltaPart callerDelta.toNat i ∧
      liquidityReturned F 1 i = balanceDeltaPart fees.toNat i := by
  have lastF : last ∈ Frame.Run.spine F.run := List.mem_of_getLast? final
  obtain ⟨_, same, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F last).mpr lastF
  obtain ⟨out, sf, ex⟩ := exit_of_spine_finished (F := F) (nd := F) finished List.suffix_rfl
  have hout := posted.returns room out sf (same.trans ex)
  have w0 : replyWord (callerDelta.toBytes ++ fees.toBytes) 0 = callerDelta.toNat := by
    unfold replyWord
    rw [Nat.mul_zero, List.drop_zero, List.append_assoc, List.take_left' (U256.length_toBytes _),
      U256.toU256_toBytes]
  have w1 : replyWord (callerDelta.toBytes ++ fees.toBytes) 1 = fees.toNat := by
    unfold replyWord
    rw [show 32 * 1 = callerDelta.toBytes.length from (U256.length_toBytes _).symm, List.drop_left' rfl,
      List.take_left' (U256.length_toBytes _), U256.toU256_toBytes]
  unfold liquidityReturned
  rw [ex, hout]
  exact ⟨congrArg (balanceDeltaPart · i) w0, congrArg (balanceDeltaPart · i) w1⟩

end Blanc.V4.Proof

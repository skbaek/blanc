import Blanc.Uniswap.V4.Proof.F7CallerPosting

/-!
# F7: what the tail posts to the hook is the hook's delta

`F7Statement`'s fifth conjunct reads the hook's posting as the change of the hook's delta from the
start of the hook's posting window (`hookPostStart`) to the caller's posting site `callerPostNode`.
For a liquidity tail (`LiquidityPosted`) ending at the frame's last node, the caller's posting site
is the tail's node `pn` between the postings (as for `callerPosted_tail`), and the tail's first two
checked steps, from the tail's entry world `W` to `pn`, post the hook's delta in each currency. So
when the window's start reads the hook's delta in each side's currency as `W` does,
`hookPosted_tail` gives that side of the hook's delta. The two read cells are listed (`read`): the
steps' slots are apart from them only for listed preimages.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager Blanc.V4

/-- A listed delta preimage's slot, at a raw currency word, is not the count slot. -/
theorem deltaSlotU256_ne_count_of_listed {T : List Bytes} (apart : PreApart (T ++ constantPres))
    {t : Address} {c : U256} (h : deltaPre t c.toAddress ∈ T) :
    deltaSlotU256 t.toU256 c ≠ countSlotU256 := by
  apply deltaSlotU256_ne_count apart
  rw [mask160_and_toAddress_toU256, toAddress_toU256]
  exact h

/-- The caller's posting site of a liquidity tail ending at the frame's last node is the tail's
node between the postings, with the hook's two checked steps into it from the tail's entry world. -/
theorem _root_.Blanc.Lift.UniswapV4.PoolManager.LiquidityPosted.callerPostNode_hookSteps {F first last : Frame.Run.Node} {W : World} {hook : Address}
    {c0 c1 hookDelta callerDelta fees : U256} {ok : Prop}
    (posted : LiquidityPosted F.start.context first last W hook c0 c1 hookDelta callerDelta fees ok)
    (firstF : first ∈ Frame.Run.spine F.run) (hcode : F.start.context.code = Blanc.Lift.UniswapV4.PoolManager.code) :
    ∃ pn, callerPostNode F = some pn ∧
      ((hookDelta.arithmeticShiftRight (Bytes.toU256 [128]).toNat ≠ 0 →
          deltaSlotU256 hook.toU256 c0 ≠ countSlotU256) →
        ((Bytes.toU256 [15]).signextend hookDelta ≠ 0 → deltaSlotU256 hook.toU256 c1 ≠ countSlotU256) →
        ∃ w1, DonateTStoreStep F.start.context.recipient (deltaSlotU256 hook.toU256 c0)
            (hookDelta.arithmeticShiftRight (Bytes.toU256 [128]).toNat) W w1 ∧
          DonateTStoreStep F.start.context.recipient (deltaSlotU256 hook.toU256 c1)
            ((Bytes.toU256 [15]).signextend hookDelta) w1 pn.start.state.world) := by
  obtain ⟨pn, q1, -, run, cx, ⟨j, s0, rest, st⟩, steps, -⟩ := posted.post
  have pnF : pn ∈ Frame.Run.spine F.run := mem_spine_trans firstF (q1.suffix.subset (spine_self_mem pn))
  have pcode : pn.start.context.code = Blanc.Lift.UniswapV4.PoolManager.code := by rw [cx]; exact hcode
  rw [show Bytes.toU256 [0x18, 0x60] = Nat.toU256 0x1860 by decide] at st
  exact ⟨pn, callerPostNode_eq_of_stack pnF pcode (callerPost_pc pcode run) st, steps⟩

/-- **The hook's posting, at the frame level.** For a liquidity tail from `first` that ends at the
frame's last node, posting to the frame key's hook, with the key's two currency words naming the
frame key's (distinct) currencies, every nonzero hook half listed and the read cells listed: when
the hook's posting window starts at a node `s` that reads the hook's delta in each side's currency
as the tail's entry world `W` does, what the frame posts to the hook on side `i` is that side of
the hook's delta. -/
theorem hookPosted_tail {F first last s : Frame.Run.Node} {W : World} {hook : Address}
    {c0 c1 hookDelta callerDelta fees : U256} {ok : Prop} {T : List Bytes}
    (posted : LiquidityPosted F.start.context first last W hook c0 c1 hookDelta callerDelta fees ok)
    (firstF : first ∈ Frame.Run.spine F.run) (hcode : F.start.context.code = Blanc.Lift.UniswapV4.PoolManager.code)
    (recipient : F.start.context.recipient = manager) (hookIs : hook = (frameKey F).hooks)
    (cur0 : c0.toAddress = (frameKey F).currency0) (cur1 : c1.toAddress = (frameKey F).currency1)
    (distinct : (frameKey F).currency0 ≠ (frameKey F).currency1)
    (apart : PreApart (T ++ constantPres))
    (hashed0 : hookDelta.arithmeticShiftRight (Bytes.toU256 [128]).toNat ≠ 0 →
      deltaPre (frameKey F).hooks c0.toAddress ∈ T)
    (hashed1 : (Bytes.toU256 [15]).signextend hookDelta ≠ 0 → deltaPre (frameKey F).hooks c1.toAddress ∈ T)
    (read : ∀ i, deltaPre (frameKey F).hooks (sideCurrency (frameKey F) i) ∈ T)
    (start : hookPostStart F = some s)
    (startW : ∀ i, delta (nodeWorldN s) (frameKey F).hooks (sideCurrency (frameKey F) i) =
      delta W (frameKey F).hooks (sideCurrency (frameKey F) i)) :
    ∀ i, hookPosted F i = balanceDeltaPart hookDelta.toNat i := by
  subst hookIs
  obtain ⟨pn, site, steps⟩ := posted.callerPostNode_hookSteps firstF hcode
  intro i
  obtain ⟨w1, t0, t1⟩ := steps (fun nz => deltaSlotU256_ne_count_of_listed apart (hashed0 nz))
    (fun nz => deltaSlotU256_ne_count_of_listed apart (hashed1 nz))
  rw [recipient, deltaSlotU256_toAddress _ c0, cur0] at t0
  rw [recipient, deltaSlotU256_toAddress _ c1, cur1] at t1
  rw [cur0] at hashed0
  rw [cur1] at hashed1
  have two := deltaPosting_two apart hashed0 hashed1 t0 t1 (read i)
  unfold hookPosted deltaAtNode
  rw [site, start]
  change delta (nodeWorldN pn) _ _ - delta (nodeWorldN s) _ _ = _
  rw [startW i]
  change delta pn.start.state.world _ _ - delta W _ _ = _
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

end Blanc.V4.Proof

import Blanc.Composition.Lift.UniswapV4.PositionManager.SubscribeFrame
import Blanc.Composition.Uniswap.V4.Proof.IntegrityHandlerRules
import Blanc.Composition.Uniswap.V4.Proof.IntegrityUnlockEntryRows

/-!
# F1: only `modifyLiquidities` sends the manager `unlock`

Goal `blanc-uniswap-line-v1`. `posmUnlockEntry` closes `PosmUnlockEntry`
(`IntegrityRequestReach.lean`) from `posmUnlockEntry_of_rows` with its two premises: row B2d's,
proved here from the subscription walk (every call's data begins with `0xf1`, `0x8d` or `0xaf`,
not `unlock`'s `0x48`), and row B2f's `handlersSendNoUnlock`.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.V4 Blanc.V4.Headline

namespace UnlockEntry

/-! ### Row B2d: the lock query and the notifications -/

open Blanc.Lift.UniswapV4.PositionManager.SubscribeSites Blanc.Lift.UniswapV4.PositionManager.SubscribeWalk in
theorem subscribe_sends {F : Frame.Run.Node} (frame : PosmFrame F) (e : SubscribeEntry)
    (word : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      e.selector) : SendsNoUnlock F := by
  have walk : ∀ x ∈ Frame.Run.spine F.run,
      (IsSStoreNode x → SubWrite F x) ∧ ∀ s, nodeSpawn x = some s → SubCall x s :=
    dispatchWalk e frame.noStateGas word (entry_prefix frame) rfl frame.entered.stack
      (entry_memory frame) rfl List.suffix_rfl
  apply of_each
  intro c s member spawn
  right
  have head : s.child.message.context.calldata.headD 0 ∈ ([0xf1, 0x8d, 0xaf] : List UInt8) :=
    (walk c member).2 s spawn
  rw [unlock_bytes]
  refine calldataSelector_ne_of_head rfl fun first => ?_
  rw [first] at head
  exact absurd head (by decide)

/-- **Row B2d sends no `unlock`.** -/
theorem rowB2d_sendsNoUnlock : RowB2dSendsNoUnlock := by
  intro F frame member
  simp only [rowB2d, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h
  · exact subscribe_sends frame .subscribe (entry_word h (by decide +kernel) (by decide +kernel))
  · exact subscribe_sends frame .unsubscribe (entry_word h (by decide +kernel) (by decide +kernel))

end UnlockEntry

/-- **F1: only `modifyLiquidities` sends `unlock`.** -/
theorem posmUnlockEntry : PosmUnlockEntry :=
  posmUnlockEntry_of_rows UnlockEntry.rowB2d_sendsNoUnlock handlersSendNoUnlock

end Blanc.V4.Proof

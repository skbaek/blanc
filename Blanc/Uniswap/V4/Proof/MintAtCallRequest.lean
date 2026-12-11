import Blanc.Uniswap.V4.Proof.MintSparesRequest
import Blanc.Uniswap.V4.Proof.LiquidityCallData

/-! # A mint at its liquidity call

Goal `blanc-uniswap-line-v1`, an internal lemma of the addition headline. In a frame of the position
manager entered with a mint request `pay.before ++ ⟨0x02, mintParams key lo hi owner ask⟩ ::
pay.after` (as `modifyLiquiditiesWithoutUnlock`, or as `unlockCallback` called back with it), whose
payment only settles, every spawn of the frame that selects the manager's `modifyLiquidity` is
described against the node `y` of the mint's first store (`nextTokenId`, slot `8`), before which the
frame stores nothing, `T` the next number in `y`'s world (`mintAtCallBase`):

* the call's bytes are the addition call for the position the mint asks for, salt `T`;
* at some node of the frame the token `T` has no owner (solmate's `ALREADY_MINTED` check).
-/

namespace Blanc.V4.Proof.MintAtCallRequest

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Headline Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager.HandlerKit (StaticPrefix)
open Blanc.Lift.UniswapV4.PositionManager.HandlerMint (MintAt MintSlotOf)
open Blanc.V4.Proof.MintSparesRequest (request_mintSpares)
open Blanc.V4.Proof.LiquidityCallData (request_mintCall)

/-- The next number in a world is slot `8` of the position manager, as the frame's account reads it. -/
theorem nextPositionNumber_eq {F : Frame.Run.Node} (frame : PosmFrame F) (W : World) :
    nextPositionNumber W =
      (W.state.get F.start.context.recipient).storage.get (Bytes.toU256 [8]) := by
  have recip : F.start.context.recipient = Posm.addr := beq_iff_eq.mp frame.runsAs
  rw [recip, nextPositionNumber, sload, toU256_toNat]
  rfl

/-- **A mint at its liquidity call: the call's bytes and the unminted token.** For a frame of the
position manager holding code where it starts, entered with a mint request's actions (as
`modifyLiquiditiesWithoutUnlock`, or as `unlockCallback` called back with them), whose payment only
settles, with call data shorter than `2^32` bytes, that finished: at every spawn `x` of its spine
that selects `modifyLiquidity` there is a node `y` of the frame (the mint's store of `nextTokenId`),
with no store on the spine before it, such that, `T` the next number in `y`'s world, the call
carries `addCalldata ⟨key, Posm.addr, lo, hi, T⟩ ask` and at some node of the frame `T` has no
owner. -/
theorem mintAtCallBase : ∀ (F : Frame.Run.Node) (pay : Payment) (key : PoolKey) (lo hi : TickIndex)
    (owner : Address) (ask : AddAsk),
    PosmFrame F → FrameSized F → (F.start.state.world.state.get Posm.addr).code.size ≠ 0 →
    pay.Settles →
    (F.start.context.calldata =
        actionsRequest .withoutUnlock (pay.before ++ ⟨0x02, mintParams key lo hi owner ask⟩ :: pay.after) ∨
      F.start.context.calldata =
        callbackRequest (pay.before ++ ⟨0x02, mintParams key lo hi owner ask⟩ :: pay.after)) →
    F.start.context.calldata.length < 2 ^ 32 → Frame.rawFinished F.exit = true →
    ∀ x ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = selModifyLiquidity →
      ∃ (pre : List Frame.Run.Node) (y : Frame.Run.Node),
        pre ++ Frame.Run.spine y.run = Frame.Run.spine F.run ∧ (∀ w ∈ pre, ¬ IsSStoreNode w) ∧
        s.child.message.context.calldata =
          addCalldata ⟨key, Posm.addr, lo, hi, nextPositionNumber (nodeWorldN y)⟩ ask ∧
        ∃ g ∈ Frame.Run.spine F.run, Lp.owner (nodeWorldN g) (nextPositionNumber (nodeWorldN y)) = 0 := by
  intro F pay key lo hi owner ask frame sized _ settles data short _ x hx s sp sel
  obtain ⟨g, T, y, y', mintAt, -, gsuf, -, w8, slotOf, pre, eq, noStore⟩ :=
    request_mintSpares frame sized .withoutUnlock settles rfl data short x hx s sp sel
  have hT : nextPositionNumber (nodeWorldN y) = T := by
    rw [nextPositionNumber_eq frame]
    exact slotOf.2.2.2.1
  have recip : F.start.context.recipient = Posm.addr := beq_iff_eq.mp frame.runsAs
  refine ⟨pre, y, eq, noStore, ?_, g, gsuf.subset (spine_self_mem _), ?_⟩
  · exact request_mintCall frame sized .withoutUnlock settles data short hx sp sel
      (W0 := nodeWorldN y) (by rw [hT]; exact w8)
  · rw [hT, Lp.owner_eq, Posm.word, ← recip]
    exact mintAt.2

end Blanc.V4.Proof.MintAtCallRequest

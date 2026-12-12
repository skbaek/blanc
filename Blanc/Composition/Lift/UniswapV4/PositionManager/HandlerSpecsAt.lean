import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerIncDecSpec
import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerEntryBurn

/-! # The handlers as plug-ins, with the token their arguments carry

Goal `blanc-uniswap-line-v1`, W2. `HandlerIncDecSpec` and `HandlerEntryBurn` state the increase,
decrease, increase-from-deltas and burn handlers' walks at every token: the liquidity obligation
`C` must hold for a call with any salt, and the burn's stores for any token. Here each is stated
with the token its first argument carries: the action loop hands a handler the words of its
parameter slice (`HandlerEntry.incDecList`, `burnList`), whose first is the word at the slice's
offset (`incDecList_head`, `burnList_head`), so the obligations need hold only at that token.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.HandlerSpecsAt

open Jaune Blanc.Lift Blanc.Chain
open ApprovalWalk SubscribeWalk HandlerKit HandlerFmp HandlerBurn HandlerBurnNotify HandlerIncDec
  HandlerIncDecDeltas HandlerEntry

variable {F : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}

/-- The liquidity obligation at the token `x0`: a `modifyLiquidity` call with salt `x0`, made after
the check's node for `x0` with only static calls between, meets `C`. -/
def LiqAt (F : Frame.Run.Node) (C : Frame.Run.Node → Spawn → Prop) (x0 : U256) : Prop :=
  ∀ g x s, GuardAt F g x0 → Frame.Run.spine g.run <:+ Frame.Run.spine F.run →
    StaticPrefix g x → nodeSpawn x = some s →
    calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
    calldataWord s.child.message.context.calldata 8 = x0.toNat → C x s

/-- The increase and decrease handlers' first argument is the word at the slice's offset. -/
theorem incDecList_head (cd : Bytes) (p off len : U256) :
    (incDecList cd p off len).headD 0 = Bytes.toU256 (cd.sliceD p.toNat 32 0) := rfl

/-- The burn handler's first argument is the word at the slice's offset. -/
theorem burnList_head (cd : Bytes) (p off len : U256) :
    (burnList cd p off len).headD 0 = Bytes.toU256 (cd.sliceD p.toNat 32 0) := rfl

/-- The increase-from-deltas handler is handed the increase's list without its last-but-one word;
its first argument is the word at the slice's offset too. -/
theorem incDecArgs_head {cd : Bytes} {p : U256} {args : List U256} (h : IncDecArgs cd p args) :
    args.headD 0 = Bytes.toU256 (cd.sliceD p.toNat 32 0) := by
  obtain ⟨off, len, _, rfl⟩ := h
  rfl

theorem incDecArgs_last {cd : Bytes} {p : U256} {args : List U256} (h : IncDecArgs cd p args) :
    (args.getLastD 0).toNat < 2 ^ 64 := by
  obtain ⟨off, len, lt, rfl⟩ := h
  exact lt

theorem burnArgs_head {cd : Bytes} {p : U256} {args : List U256} (h : BurnArgs cd p args) :
    args.headD 0 = Bytes.toU256 (cd.sliceD p.toNat 32 0) := by
  obtain ⟨off, len, _, rfl⟩ := h
  rfl

theorem burnArgs_last {cd : Bytes} {p : U256} {args : List U256} (h : BurnArgs cd p args) :
    (args.getLastD 0).toNat < 2 ^ 64 := by
  obtain ⟨off, len, lt, rfl⟩ := h
  exact lt

/-- **Decrease's spec at its token**: the decrease handler meets `BodySpec` on arguments whose
first word `x0` has the liquidity obligation at `x0` and whose last is below `2^64`. -/
theorem decreaseSpecAt (rules : F.start.context.block.rules.stateGas = none)
    (hNotify : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xd8 →
      C x s) :
    BodySpec F S C t_4a0e_c265 6 fun args => LiqAt F C (args.headD 0) ∧ (args.getLastD 0).toNat < 2 ^ 64 := by
  intro nd ek M args ret rest len pre fmp hs hc hst hm k
  match args, len, pre, hst with
  | [x0, x1, x2, x3, x4, x5], _, pre, hst =>
    exact decreaseWalk rules pre.1 hNotify fmp pre.2 hs hc hst hm rfl k

/-- **Increase's spec at its token** (`decreaseSpecAt`'s shape). -/
theorem increaseSpecAt (rules : F.start.context.block.rules.stateGas = none)
    (hNotify : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xd8 →
      C x s) :
    BodySpec F S C t_4b63_c262 6 fun args => LiqAt F C (args.headD 0) ∧ (args.getLastD 0).toNat < 2 ^ 64 := by
  intro nd ek M args ret rest len pre fmp hs hc hst hm k
  match args, len, pre, hst with
  | [x0, x1, x2, x3, x4, x5], _, pre, hst =>
    exact increaseWalk rules pre.1 hNotify fmp pre.2 hs hc hst hm rfl k

/-- **Increase-from-deltas' spec at its token** (`decreaseSpecAt`'s shape). -/
theorem deltasSpecAt (rules : F.start.context.block.rules.stateGas = none) (safe : SendsSafe C)
    (hNotify : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xd8 →
      C x s) :
    BodySpec F S C t_4a79_c264 5 fun args => LiqAt F C (args.headD 0) ∧ (args.getLastD 0).toNat < 2 ^ 64 := by
  intro nd ek M args ret rest len pre fmp hs hc hst hm k
  match args, len, pre, hst with
  | [x0, x1, x2, x3, x4], _, pre, hst =>
    exact deltasWalk rules safe pre.1 hNotify fmp pre.2 hs hc hst hm rfl k

/-- **Burn's spec at its token**: the burn handler meets `BodySpec` on arguments whose first word
`x0` has the liquidity obligation at `x0`, whose stores for `x0` meet `S`, and whose last is below
`2^64`. -/
theorem burnSpecAt (rules : F.start.context.block.rules.stateGas = none) (safe : SendsSafe C)
    (hNotify : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xb1 →
      C x s) :
    BodySpec F S C t_41c1_c272 5 fun args => LiqAt F C (args.headD 0) ∧
      (∀ x, BurnStoreOf F (args.headD 0) x → S x) ∧ (∀ x, BurnSubStoreOf F (args.headD 0) x → S x) ∧
      (args.getLastD 0).toNat < 2 ^ 64 := by
  intro nd ek M args ret rest len pre fmp hs hc hst hm k
  match args, len, pre, hst with
  | [x0, x1, x2, x3, x4], _, pre, hst =>
    exact burnWalkAt rules pre.2.1 pre.2.2.1 safe
      (fun g x s guard _ loc before sp sel salt _ => pre.1 g x s guard loc before sp sel salt)
      hNotify fmp pre.2.2.2 hs hc hst hm rfl k

end Blanc.Lift.UniswapV4.PositionManager.HandlerSpecsAt

import Blanc.Lift.UniswapV4.PositionManager.HandlerSpecsAt
import Blanc.Lift.UniswapV4.PositionManager.HandlerMintCall

/-! # The handlers' `modifyLiquidity` call data, word by word, from their arguments

Goal `blanc-uniswap-line-v1`, the identity lemmas. `HandlerSpecsAt` states the increase, decrease
and increase-from-deltas handlers at the token their first argument carries (word `8` of the
manager call, the salt). Here the same handlers are stated with more of the call's data pinned to
their arguments (`HandlerIncDec.decreaseWalkL`, `increaseWalkL`, `HandlerIncDecDeltas.deltasWalkL`,
from `HandlerModifyCall.modify295L`):

* word `7`, the liquidity change: `0 - x1` (two's complement, `Bytes.toU256 [] - x1`) for the
  decrease and `x1` for the increase, where `x1` is the parameter slice's word `1` (the liquidity,
  `incDecArgs_liq`); the increase from deltas computes its liquidity, so its word `7` is left open;
* word `10` and the bytes from `0x164`: the hook data's length `len` and the frame's call data
  `sliceD off len`, where `off` and `len` are the handler's last two arguments (the decoder's hook
  data offset and length).

The mint (`mintWalkAt`, `mintSpecArgs`, from `HandlerMint.mintFrontAt` and
`HandlerMintCall.mintCallL`): its manager call carries the parameter slice's word `7` (the
liquidity, the handler's fourth argument `a3`) as word `7`, the token `T` as word `8`, and the hook
data `a7`/`a8`; the token `T` is the word in slot `8` (`nextTokenId`) of the handler's start world.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.HandlerArgsAt

open Jaune Blanc.Lift Blanc.Chain
open ApprovalWalk SubscribeWalk HandlerKit HandlerFmp HandlerBurn HandlerIncDec HandlerIncDecDeltas HandlerEntry
  HandlerSpecsAt HandlerMint

variable {F : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}

/-- **The hook data's place in the call**: the call data's word `10` is the length `len`, and its
`len` bytes from `0x164` are the frame's call data at `off`. -/
def HookAt (F : Frame.Run.Node) (cd : Bytes) (off len : U256) : Prop :=
  calldataWord cd 10 = len.toNat ∧ (cd.drop 0x164).take len.toNat = F.start.context.calldata.sliceD off.toNat len.toNat 0

/-- **The liquidity obligation with the liquidity word and the hook data**: a `modifyLiquidity`
call with salt `x0`, liquidity word `w7` and hook data `off`/`len`, made after the check's node for
`x0` with only static calls between, meets `C`. -/
def LiqArgsAt (F : Frame.Run.Node) (C : Frame.Run.Node → Spawn → Prop) (w7 : Nat) (x0 off len : U256) :
    Prop :=
  ∀ g x s, GuardAt F g x0 → Frame.Run.spine g.run <:+ Frame.Run.spine F.run →
    StaticPrefix g x → nodeSpawn x = some s →
    calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
    calldataWord s.child.message.context.calldata 7 = w7 →
    calldataWord s.child.message.context.calldata 8 = x0.toNat →
    HookAt F s.child.message.context.calldata off len → C x s

/-- **The liquidity obligation with the hook data** (no liquidity word). -/
def LiqHookAt (F : Frame.Run.Node) (C : Frame.Run.Node → Spawn → Prop) (x0 off len : U256) : Prop :=
  ∀ g x s, GuardAt F g x0 → Frame.Run.spine g.run <:+ Frame.Run.spine F.run →
    StaticPrefix g x → nodeSpawn x = some s →
    calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
    calldataWord s.child.message.context.calldata 8 = x0.toNat →
    HookAt F s.child.message.context.calldata off len → C x s

/-- The token-only obligation gives the one with the liquidity word and the hook data. -/
theorem LiqAt.args {w7 : Nat} {x0 off len : U256} (h : LiqAt F C x0) : LiqArgsAt F C w7 x0 off len :=
  fun g x s gd loc pre sp sel _ word _ => h g x s gd loc pre sp sel word

/-- The token-only obligation gives the one with the hook data. -/
theorem LiqAt.hook {x0 off len : U256} (h : LiqAt F C x0) : LiqHookAt F C x0 off len :=
  fun g x s gd loc pre sp sel word _ => h g x s gd loc pre sp sel word

/-- **The increase's and decrease's second argument is the slice's word `1`** (the liquidity). -/
theorem incDecArgs_liq {cd : Bytes} {p : U256} {args : List U256} (h : IncDecArgs cd p args) :
    args.getD 1 0 = Bytes.toU256 (cd.sliceD (p + Bytes.toU256 [32]).toNat 32 0) := by
  obtain ⟨off, len, _, rfl⟩ := h
  rfl

/-- **Decrease's spec with its call data**: the decrease handler meets `BodySpec` on arguments
`[x0, x1, x2, x3, off, len]` with the obligation at liquidity word `0 - x1`, salt `x0` and hook
data `off`/`len`, and `len` below `2^64`. -/
theorem decreaseSpecArgs (rules : F.start.context.block.rules.stateGas = none)
    (hNotify : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xd8 →
      C x s) :
    BodySpec F S C t_4a0e_c265 6 fun args =>
      LiqArgsAt F C (Bytes.toU256 [] - args.getD 1 0).toNat (args.headD 0) (args.getD 4 0) (args.getD 5 0) ∧
        (args.getLastD 0).toNat < 2 ^ 64 := by
  intro nd ek M args ret rest len pre fmp hs hc hst hm k
  match args, len, pre, hst with
  | [x0, x1, x2, x3, x4, x5], _, pre, hst =>
    exact decreaseWalkL rules (fun g x s gd loc pre' sp sel liq word hl hd =>
      pre.1 g x s gd loc pre' sp sel liq word ⟨hl, hd⟩) hNotify fmp pre.2 hs hc hst hm rfl k

/-- **Increase's spec with its call data** (`decreaseSpecArgs`'s shape, liquidity word `x1`). -/
theorem increaseSpecArgs (rules : F.start.context.block.rules.stateGas = none)
    (hNotify : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xd8 →
      C x s) :
    BodySpec F S C t_4b63_c262 6 fun args =>
      LiqArgsAt F C (args.getD 1 0).toNat (args.headD 0) (args.getD 4 0) (args.getD 5 0) ∧
        (args.getLastD 0).toNat < 2 ^ 64 := by
  intro nd ek M args ret rest len pre fmp hs hc hst hm k
  match args, len, pre, hst with
  | [x0, x1, x2, x3, x4, x5], _, pre, hst =>
    exact increaseWalkL rules (fun g x s gd loc pre' sp sel liq word hl hd =>
      pre.1 g x s gd loc pre' sp sel liq word ⟨hl, hd⟩) hNotify fmp pre.2 hs hc hst hm rfl k

/-- **Increase-from-deltas' spec with its hook data**: arguments `[x0, x1, x2, off, len]`, the
obligation at salt `x0` and hook data `off`/`len`. -/
theorem deltasSpecArgs (rules : F.start.context.block.rules.stateGas = none) (safe : SendsSafe C)
    (hNotify : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xd8 →
      C x s) :
    BodySpec F S C t_4a79_c264 5 fun args =>
      LiqHookAt F C (args.headD 0) (args.getD 3 0) (args.getD 4 0) ∧ (args.getLastD 0).toNat < 2 ^ 64 := by
  intro nd ek M args ret rest len pre fmp hs hc hst hm k
  match args, len, pre, hst with
  | [x0, x1, x2, x3, x4], _, pre, hst =>
    exact deltasWalkL rules safe (fun g x s gd loc pre' sp sel word hl hd =>
      pre.1 g x s gd loc pre' sp sel word ⟨hl, hd⟩) hNotify fmp pre.2 hs hc hst hm rfl k

/-- **The mint's fourth argument is the slice's word `7`** (the liquidity); its pool key is the five
words at its first argument `p`, its tick range words `5` and `6` (`mintList`). -/
theorem mintArgs_liq {cd : Bytes} {p : U256} {args : List U256} (h : MintArgs cd p args) :
    args.getD 3 0 = Bytes.toU256 (cd.sliceD (p + Bytes.toU256 [224]).toNat 32 0) := by
  obtain ⟨m, off, len, _, rfl⟩ := h
  rfl

/-- **The mint from its entry `0x478a`, with its call data**: every store is a `MintStore`; its one
message that is not static is the manager's `modifyLiquidity`, after the `ALREADY_MINTED` check's
node `g` for a token `T` with only static calls between, where `T` is the word in slot `8`
(`nextTokenId`) of the handler's start world `W`, with liquidity word `a3`, salt `T` and hook data
`a7`/`a8` (`hCall`). -/
theorem mintWalkAt (rules : F.start.context.block.rules.stateGas = none) (hS : ∀ x, MintStore F x → S x)
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} {W : World}
    {a0 a1 a2 a3 a4 a5 a6 a7 a8 ret : U256} {rest : List U256}
    (hCall : ∀ g (T : U256) x s, MintAt F g T → T.toBytes ++ (2 : U256).toBytes ∈ hashed F →
      (W.state.get F.start.context.recipient).storage.get (Bytes.toU256 [8]) = T →
      Frame.Run.spine g.run <:+ Frame.Run.spine F.run → StaticPrefix g x → nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 7 = a3.toNat →
      calldataWord s.child.message.context.calldata 8 = T.toNat →
      HookAt F s.child.message.context.calldata a7 a8 → C x s)
    (len : a8.toNat < 2 ^ 64) (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_478a_c268 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      Ahead F S C mid none) :
    Ahead F S C nd ek :=
  mintFrontAt hS hs hc hst hm hw fmp fun _ g T _ _ _ _ mintAt seen2 hs hc hst hm hw f low h8 hL =>
    HandlerMintCall.mintCallL rules (fun x s loc pre sp sel liq word hl hd =>
      hCall g T x s mintAt seen2 h8 loc pre sp sel (by rw [← hL]; exact liq) word ⟨hl, hd⟩) len low f hs hc hst
      hm hw k

/-- **The mint's spec with its call data**: on arguments `[p, a1, a2, a3, a4, a5, m, off, len]`,
the obligation at liquidity word `a3`, the token, and hook data `off`/`len`. -/
theorem mintSpecArgs (rules : F.start.context.block.rules.stateGas = none) (hS : ∀ x, MintStore F x → S x) :
    BodySpec F S C t_478a_c268 9 fun args =>
      (∀ g (T : U256) x s, MintAt F g T → T.toBytes ++ (2 : U256).toBytes ∈ hashed F →
        Frame.Run.spine g.run <:+ Frame.Run.spine F.run → StaticPrefix g x → nodeSpawn x = some s →
        calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
        calldataWord s.child.message.context.calldata 7 = (args.getD 3 0).toNat →
        calldataWord s.child.message.context.calldata 8 = T.toNat →
        HookAt F s.child.message.context.calldata (args.getD 7 0) (args.getD 8 0) → C x s) ∧
      (args.getLastD 0).toNat < 2 ^ 64 := by
  intro nd ek M args ret rest hlen pre fmp hs hc hst hm k
  match args, hlen, pre, hst with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8], _, pre, hst =>
    exact mintWalkAt rules hS (fun g T x s mintAt seen2 _ loc pre' sp sel liq word hk =>
      pre.1 g T x s mintAt seen2 loc pre' sp sel liq word hk) pre.2 fmp hs hc hst hm rfl k

end Blanc.Lift.UniswapV4.PositionManager.HandlerArgsAt

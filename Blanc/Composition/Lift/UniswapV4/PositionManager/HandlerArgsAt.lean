import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerSpecsAt
import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerMintCall
import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerSlippageWalks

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
open HandlerModifyCall (ReplyOf)
open HandlerSlippage (PrincipalFits MinOut MaxIn principal)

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

/-- **The mint from its entry `0x478a`, with its call data**: every store is a `MintStoreOf F a6` (the owner word carrying the owner `a6`); its one
message that is not static is the manager's `modifyLiquidity`, after the `ALREADY_MINTED` check's
node `g` for a token `T` with only static calls between, where `T` is the word in slot `8`
(`nextTokenId`) of the handler's start world `W`, with liquidity word `a3`, salt `T` and hook data
`a7`/`a8` (`hCall`). -/
theorem mintWalkAtOf (rules : F.start.context.block.rules.stateGas = none)
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} {W : World}
    {a0 a1 a2 a3 a4 a5 a6 a7 a8 ret : U256} {rest : List U256} (hS : ∀ x, MintStoreOf F a6 x → S x)
    (hCall : ∀ g (T : U256) x s, MintAt F g T → T.toBytes ++ (2 : U256).toBytes ∈ hashed F →
      (W.state.get F.start.context.recipient).storage.get (Bytes.toU256 [8]) = T →
      Frame.Run.spine g.run <:+ Frame.Run.spine F.run → StaticPrefix g x → nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 5 = ((Bytes.toU256 [2]).signextend a1).toNat →
      calldataWord s.child.message.context.calldata 6 = ((Bytes.toU256 [2]).signextend a2).toNat →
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
  mintFrontAtOf hS hs hc hst hm hw fmp fun _ g T _ _ _ _ mintAt seen2 hs hc hst hm hw f low t8 t32 h8 hL =>
    HandlerMintCall.mintCallT rules (fun x s loc pre sp sel w5 w6 liq word hl hd =>
      hCall g T x s mintAt seen2 h8 loc pre sp sel (by rw [w5, signextend_two_twice t8])
        (by rw [w6, signextend_two_twice t32]) (by rw [← hL]; exact liq) word ⟨hl, hd⟩) len low f hs hc hst
      hm hw k

/-- **The mint from its entry `0x478a`, with its call data**: every store is a `MintStore`; its one
message that is not static is the manager's `modifyLiquidity`, after the `ALREADY_MINTED` check's
node `g` for a token `T` with only static calls between, where `T` is the word in slot `8`
(`nextTokenId`) of the handler's start world `W`, with tick words `SIGNEXTEND 2` of `a1` and of `a2` (words `5`, `6`; the
decoder `266` reads `a1`, `a2` as raw call data words, with no `int24` check, and the record keeps
their low 24 bits), liquidity word `a3`, salt `T` and hook data `a7`/`a8` (`hCall`). -/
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
  mintWalkAtOf rules (fun x h => hS x h.weak)
    (fun g T x s mintAt seen2 h8 loc pre sp sel _ _ liq word hk => hCall g T x s mintAt seen2 h8 loc pre sp sel
      liq word hk) len fmp hs hc hst hm hw k

/-- **The mint's spec with its call data and its owner**: every store a `MintStoreOf` of the
seventh argument `m` (the owner); on arguments `[p, a1, a2, a3, a4, a5, m, off, len]`,
the obligation at liquidity word `a3`, the token, and hook data `off`/`len`. -/
theorem mintSpecArgsOf (rules : F.start.context.block.rules.stateGas = none) :
    BodySpec F S C t_478a_c268 9 fun args =>
      (∀ x, MintStoreOf F (args.getD 6 0) x → S x) ∧
      (∀ g (T : U256) x s, MintAt F g T → T.toBytes ++ (2 : U256).toBytes ∈ hashed F →
        Frame.Run.spine g.run <:+ Frame.Run.spine F.run → StaticPrefix g x → nodeSpawn x = some s →
        calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
        calldataWord s.child.message.context.calldata 5 = ((Bytes.toU256 [2]).signextend (args.getD 1 0)).toNat →
        calldataWord s.child.message.context.calldata 6 = ((Bytes.toU256 [2]).signextend (args.getD 2 0)).toNat →
        calldataWord s.child.message.context.calldata 7 = (args.getD 3 0).toNat →
        calldataWord s.child.message.context.calldata 8 = T.toNat →
        HookAt F s.child.message.context.calldata (args.getD 7 0) (args.getD 8 0) → C x s) ∧
      (args.getLastD 0).toNat < 2 ^ 64 := by
  intro nd ek M args ret rest hlen pre fmp hs hc hst hm k
  match args, hlen, pre, hst with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8], _, pre, hst =>
    exact mintWalkAtOf rules pre.1 (fun g T x s mintAt seen2 _ loc pre' sp sel w5 w6 liq word hk =>
      pre.2.1 g T x s mintAt seen2 loc pre' sp sel w5 w6 liq word hk) pre.2.2 fmp hs hc hst hm rfl k

/-- **The mint's spec with its call data**: on arguments `[p, a1, a2, a3, a4, a5, m, off, len]`,
the obligation at tick words `SIGNEXTEND 2` of `a1`, `a2`, liquidity word `a3`, the token, and hook
data `off`/`len`. -/
theorem mintSpecArgs (rules : F.start.context.block.rules.stateGas = none) (hS : ∀ x, MintStore F x → S x) :
    BodySpec F S C t_478a_c268 9 fun args =>
      (∀ g (T : U256) x s, MintAt F g T → T.toBytes ++ (2 : U256).toBytes ∈ hashed F →
        Frame.Run.spine g.run <:+ Frame.Run.spine F.run → StaticPrefix g x → nodeSpawn x = some s →
        calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
        calldataWord s.child.message.context.calldata 7 = (args.getD 3 0).toNat →
        calldataWord s.child.message.context.calldata 8 = T.toNat →
        HookAt F s.child.message.context.calldata (args.getD 7 0) (args.getD 8 0) → C x s) ∧
      (args.getLastD 0).toNat < 2 ^ 64 :=
  (mintSpecArgsOf rules).mono fun _ h => ⟨fun x hx => hS x hx.weak,
    fun g T x s mintAt seen2 loc pre sp sel _ _ liq word hk => h.1 g T x s mintAt seen2 loc pre sp sel liq word hk,
    h.2⟩

/-! ### The hook data as the parameters' own `bytes` field

With the decoders' exact arguments (`HandlerEntry.IncDecArgsH` and its siblings), the hook data
`off`/`len` the manager call carries is the action parameters' last field, read the ABI way
(`HandlerEntry.hookOff`, `hookLen`): the call's word `10` is that field's length word and its bytes
from `0x164` are the field's bytes. -/

/-- The increase's and decrease's hook arguments are the parameters' `bytes` field (word `4`). -/
theorem incDecArgsH_hook {cd : Bytes} {p : U256} {args : List U256} (h : IncDecArgsH cd p args) :
    args.getD 4 0 = hookOff cd p (Bytes.toU256 [128]) ∧ args.getD 5 0 = hookLen cd p (Bytes.toU256 [128]) ∧
      (args.getLastD 0).toNat < 2 ^ 64 := by
  rw [h]
  exact ⟨rfl, rfl, hookLen_lt _ _ _⟩

/-- The burn's and increase-from-deltas' hook arguments are the parameters' `bytes` field (word `3`). -/
theorem burnArgsH_hook {cd : Bytes} {p : U256} {args : List U256} (h : BurnArgsH cd p args) :
    args.getD 3 0 = hookOff cd p (Bytes.toU256 [96]) ∧ args.getD 4 0 = hookLen cd p (Bytes.toU256 [96]) ∧
      (args.getLastD 0).toNat < 2 ^ 64 := by
  rw [h]
  exact ⟨rfl, rfl, hookLen_lt _ _ _⟩

/-- The mint's hook arguments are the parameters' `bytes` field (word `11`). -/
theorem mintArgsH_hook {cd : Bytes} {p : U256} {args : List U256} (h : MintArgsH cd p args) :
    args.getD 7 0 = hookOff cd p (Bytes.toU256 [1, 96]) ∧ args.getD 8 0 = hookLen cd p (Bytes.toU256 [1, 96]) ∧
      (args.getLastD 0).toNat < 2 ^ 64 := by
  obtain ⟨m, rfl⟩ := h
  exact ⟨rfl, rfl, hookLen_lt _ _ _⟩

/-- The mint-from-deltas' hook arguments are the parameters' `bytes` field (word `10`). -/
theorem mintDeltasArgsH_hook {cd : Bytes} {p : U256} {args : List U256} (h : MintDeltasArgsH cd p args) :
    args.getD 6 0 = hookOff cd p (Bytes.toU256 [1, 64]) ∧
      args.getD 7 0 = hookLen cd p (Bytes.toU256 [1, 64]) ∧ (args.getLastD 0).toNat < 2 ^ 64 := by
  obtain ⟨m, rfl⟩ := h
  exact ⟨rfl, rfl, hookLen_lt _ _ _⟩

/-- **Decrease's spec for the decoder's exact arguments**: the obligation at liquidity word
`0 - x1`, salt `x0` and the parameters' own hook data field. -/
theorem decreaseSpecField (rules : F.start.context.block.rules.stateGas = none)
    (hNotify : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xd8 →
      C x s) {p : U256}
    (obl : ∀ args, IncDecArgsH F.start.context.calldata p args →
      LiqArgsAt F C (Bytes.toU256 [] - args.getD 1 0).toNat (args.headD 0)
        (hookOff F.start.context.calldata p (Bytes.toU256 [128]))
        (hookLen F.start.context.calldata p (Bytes.toU256 [128]))) :
    BodySpec F S C t_4a0e_c265 6 (IncDecArgsH F.start.context.calldata p) :=
  (decreaseSpecArgs rules hNotify).mono fun args h => by
    obtain ⟨e4, e5, last⟩ := incDecArgsH_hook h
    rw [e4, e5]
    exact ⟨obl args h, last⟩

/-- **Increase's spec for the decoder's exact arguments** (`decreaseSpecField`'s shape, liquidity
word `x1`). -/
theorem increaseSpecField (rules : F.start.context.block.rules.stateGas = none)
    (hNotify : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xd8 →
      C x s) {p : U256}
    (obl : ∀ args, IncDecArgsH F.start.context.calldata p args →
      LiqArgsAt F C (args.getD 1 0).toNat (args.headD 0)
        (hookOff F.start.context.calldata p (Bytes.toU256 [128]))
        (hookLen F.start.context.calldata p (Bytes.toU256 [128]))) :
    BodySpec F S C t_4b63_c262 6 (IncDecArgsH F.start.context.calldata p) :=
  (increaseSpecArgs rules hNotify).mono fun args h => by
    obtain ⟨e4, e5, last⟩ := incDecArgsH_hook h
    rw [e4, e5]
    exact ⟨obl args h, last⟩

/-- **Increase-from-deltas' spec for the decoder's exact arguments**: the obligation at salt `x0`
and the parameters' own hook data field. -/
theorem deltasSpecField (rules : F.start.context.block.rules.stateGas = none) (safe : SendsSafe C)
    (hNotify : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xd8 →
      C x s) {p : U256}
    (obl : ∀ args, BurnArgsH F.start.context.calldata p args →
      LiqHookAt F C (args.headD 0) (hookOff F.start.context.calldata p (Bytes.toU256 [96]))
        (hookLen F.start.context.calldata p (Bytes.toU256 [96]))) :
    BodySpec F S C t_4a79_c264 5 (BurnArgsH F.start.context.calldata p) :=
  (deltasSpecArgs rules safe hNotify).mono fun args h => by
    obtain ⟨e3, e4, last⟩ := burnArgsH_hook h
    rw [e3, e4]
    exact ⟨obl args h, last⟩

/-- **The mint's spec for the decoder's exact arguments**: the obligation at liquidity word `a3`,
the token, and the parameters' own hook data field. -/
theorem mintSpecField (rules : F.start.context.block.rules.stateGas = none) (hS : ∀ x, MintStore F x → S x)
    {p : U256}
    (obl : ∀ args, MintArgsH F.start.context.calldata p args →
      ∀ g (T : U256) x s, MintAt F g T → T.toBytes ++ (2 : U256).toBytes ∈ hashed F →
        Frame.Run.spine g.run <:+ Frame.Run.spine F.run → StaticPrefix g x → nodeSpawn x = some s →
        calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
        calldataWord s.child.message.context.calldata 7 = (args.getD 3 0).toNat →
        calldataWord s.child.message.context.calldata 8 = T.toNat →
        HookAt F s.child.message.context.calldata (hookOff F.start.context.calldata p (Bytes.toU256 [1, 96]))
          (hookLen F.start.context.calldata p (Bytes.toU256 [1, 96])) → C x s) :
    BodySpec F S C t_478a_c268 9 (MintArgsH F.start.context.calldata p) :=
  (mintSpecArgs rules hS).mono fun args h => by
    obtain ⟨e7, e8, last⟩ := mintArgsH_hook h
    rw [e7, e8]
    exact ⟨obl args h, last⟩

/-! ### The specs with the manager's reply checked at the frame's end

The `E` forms below hand the liquidity obligation one more premise: if the frame finished, the
manager's reply words pass the handler's slippage check (`HandlerSlippageWalks.decreaseWalkE`,
`increaseWalkE`, `HandlerMintCall.mintCallE`). -/

/-- **The reply's check at the frame's end**: if the frame `F` finished, every pair of reply words
of the spawn `s` (`ReplyOf`) meets `Q`. -/
def AtEnd (F : Frame.Run.Node) (s : Spawn) (Q : U256 → U256 → Prop) : Prop :=
  Frame.rawFinished F.exit = true → ∀ v1 v2, ReplyOf s v1 v2 → Q v1 v2

/-- **The liquidity obligation with the liquidity word, the hook data and the reply's check**: as
`LiqArgsAt`, the call also handed `AtEnd F s Q`. -/
def LiqArgsAtE (F : Frame.Run.Node) (C : Frame.Run.Node → Spawn → Prop) (w7 : Nat) (x0 off len : U256)
    (Q : U256 → U256 → Prop) : Prop :=
  ∀ g x s, GuardAt F g x0 → Frame.Run.spine g.run <:+ Frame.Run.spine F.run →
    StaticPrefix g x → nodeSpawn x = some s →
    calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
    calldataWord s.child.message.context.calldata 7 = w7 →
    calldataWord s.child.message.context.calldata 8 = x0.toNat →
    HookAt F s.child.message.context.calldata off len → AtEnd F s Q → C x s

/-- **Decrease's spec with its call data and its minima**: as `decreaseSpecArgs`, the obligation
also handed that at the frame's end the reply words fit and pass the minima `x2`, `x3`. -/
theorem decreaseSpecArgsE (rules : F.start.context.block.rules.stateGas = none)
    (hNotify : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xd8 →
      C x s) :
    BodySpec F S C t_4a0e_c265 6 fun args =>
      LiqArgsAtE F C (Bytes.toU256 [] - args.getD 1 0).toNat (args.headD 0) (args.getD 4 0) (args.getD 5 0)
        (fun v1 v2 => PrincipalFits v1 v2 ∧ MinOut (principal v1 v2) (args.getD 2 0) (args.getD 3 0)) ∧
        (args.getLastD 0).toNat < 2 ^ 64 := by
  intro nd ek M args ret rest len pre fmp hs hc hst hm k
  match args, len, pre, hst with
  | [x0, x1, x2, x3, x4, x5], _, pre, hst =>
    exact HandlerSlippageWalks.decreaseWalkE rules (fun g x s gd loc pre' sp sel liq word hl hd fin =>
      pre.1 g x s gd loc pre' sp sel liq word ⟨hl, hd⟩ fin) hNotify fmp pre.2 hs hc hst hm rfl
      fun mid M' same hc hst hm f _ => k mid M' same hc hst hm f

/-- **Increase's spec with its call data and its maxima** (`decreaseSpecArgsE`'s shape, liquidity
word `x1`, the maxima check). -/
theorem increaseSpecArgsE (rules : F.start.context.block.rules.stateGas = none)
    (hNotify : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xd8 →
      C x s) :
    BodySpec F S C t_4b63_c262 6 fun args =>
      LiqArgsAtE F C (args.getD 1 0).toNat (args.headD 0) (args.getD 4 0) (args.getD 5 0)
        (fun v1 v2 => PrincipalFits v1 v2 ∧ MaxIn (principal v1 v2) (args.getD 2 0) (args.getD 3 0)) ∧
        (args.getLastD 0).toNat < 2 ^ 64 := by
  intro nd ek M args ret rest len pre fmp hs hc hst hm k
  match args, len, pre, hst with
  | [x0, x1, x2, x3, x4, x5], _, pre, hst =>
    exact HandlerSlippageWalks.increaseWalkE rules (fun g x s gd loc pre' sp sel liq word hl hd fin =>
      pre.1 g x s gd loc pre' sp sel liq word ⟨hl, hd⟩ fin) hNotify fmp pre.2 hs hc hst hm rfl
      fun mid M' same hc hst hm f _ => k mid M' same hc hst hm f

/-- **The mint from its entry `0x478a`, with its call data and its maxima**: as `mintWalkAtOf`,
`hCall` also handed that at the frame's end the reply's first word passes the maxima `a4`, `a5`
(`HandlerMintCall.mintCallE`), and the token number's slot (`HandlerMint.MintSlotAt`: `T` was
`nextTokenId`'s word where the mint's first store set it to `T + 1`). -/
theorem mintWalkAtOfE (rules : F.start.context.block.rules.stateGas = none)
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} {W : World}
    {a0 a1 a2 a3 a4 a5 a6 a7 a8 ret : U256} {rest : List U256} (hS : ∀ x, MintStoreOf F a6 x → S x)
    (hCall : ∀ g (T : U256) x s, MintAt F g T → T.toBytes ++ (2 : U256).toBytes ∈ hashed F →
      (W.state.get F.start.context.recipient).storage.get (Bytes.toU256 [8]) = T →
      Frame.Run.spine g.run <:+ Frame.Run.spine F.run → StaticPrefix g x → nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 5 = ((Bytes.toU256 [2]).signextend a1).toNat →
      calldataWord s.child.message.context.calldata 6 = ((Bytes.toU256 [2]).signextend a2).toNat →
      calldataWord s.child.message.context.calldata 7 = a3.toNat →
      calldataWord s.child.message.context.calldata 8 = T.toNat →
      HookAt F s.child.message.context.calldata a7 a8 → AtEnd F s (fun _ v2 => MaxIn v2 a4 a5) →
      MintSlotAt F g T → C x s)
    (len : a8.toNat < 2 ^ 64) (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_478a_c268 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      Ahead F S C mid none) :
    Ahead F S C nd ek :=
  mintFrontAtOfN hS hs hc hst hm hw fmp fun _ g T _ _ _ _ mintAt seen2 hs hc hst hm hw f low t8 t32 h8 hL slot =>
    HandlerMintCall.mintCallE rules (fun x s loc pre sp sel w5 w6 liq word hl hd fin =>
      hCall g T x s mintAt seen2 h8 loc pre sp sel (by rw [w5, signextend_two_twice t8])
        (by rw [w6, signextend_two_twice t32]) (by rw [← hL]; exact liq) word ⟨hl, hd⟩ fin slot) len low f hs hc
      hst hm hw k

/-- **The mint's spec with its call data, its owner and its maxima**: as `mintSpecArgsOf`, the
obligation also handed that at the frame's end the reply's first word passes the maxima (the
arguments `a4`, `a5`, the parameter slice's words `8` and `9`), and the token number slot
(`MintSlotAt`: `T` was `nextTokenId`'s word, which the mint's first store set to `T + 1`). -/
theorem mintSpecArgsOfE (rules : F.start.context.block.rules.stateGas = none) :
    BodySpec F S C t_478a_c268 9 fun args =>
      (∀ x, MintStoreOf F (args.getD 6 0) x → S x) ∧
      (∀ g (T : U256) x s, MintAt F g T → T.toBytes ++ (2 : U256).toBytes ∈ hashed F →
        Frame.Run.spine g.run <:+ Frame.Run.spine F.run → StaticPrefix g x → nodeSpawn x = some s →
        calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
        calldataWord s.child.message.context.calldata 5 = ((Bytes.toU256 [2]).signextend (args.getD 1 0)).toNat →
        calldataWord s.child.message.context.calldata 6 = ((Bytes.toU256 [2]).signextend (args.getD 2 0)).toNat →
        calldataWord s.child.message.context.calldata 7 = (args.getD 3 0).toNat →
        calldataWord s.child.message.context.calldata 8 = T.toNat →
        HookAt F s.child.message.context.calldata (args.getD 7 0) (args.getD 8 0) →
        AtEnd F s (fun _ v2 => MaxIn v2 (args.getD 4 0) (args.getD 5 0)) → MintSlotAt F g T → C x s) ∧
      (args.getLastD 0).toNat < 2 ^ 64 := by
  intro nd ek M args ret rest hlen pre fmp hs hc hst hm k
  match args, hlen, pre, hst with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8], _, pre, hst =>
    exact mintWalkAtOfE rules pre.1 (fun g T x s mintAt seen2 _ loc pre' sp sel w5 w6 liq word hk fin slot =>
      pre.2.1 g T x s mintAt seen2 loc pre' sp sel w5 w6 liq word hk fin slot) pre.2.2 fmp hs hc hst hm rfl k

end Blanc.Lift.UniswapV4.PositionManager.HandlerArgsAt

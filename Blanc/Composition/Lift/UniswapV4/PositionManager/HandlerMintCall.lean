import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerMint
import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerEntry
import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerSlippage

/-! # The mint's call to the manager's `modifyLiquidity`, and its return

Row B2f of goal `blanc-uniswap-line-v1`. After the front of the mint (`HandlerMint.mintFront`,
up to `0x4917`), the mint decodes the pool key a second time (`0x44d0`) and calls
`_modifyLiquidity` (`0x56fc`): it allocates the four parameter words `P` (tick bounds read from
the record word, the liquidity, the salt = the token id), writes the selector `0x5a6bcfda` at the
free pointer `Q₀ = P + 0x80`, encodes the pool key, the parameters and the hook data after it
(`0x43f9`, `0x444a`, `0x23c0`, as the burn does), and calls the manager (`0x5762`); it decodes the
two returned deltas, skips the subscriber notification (the record word's low byte is zero), and
checks the deltas against the caller's maxima (`0x57de`, static), then returns.

`mintCall` walks this stretch. The call's data carries the selector of `modifyLiquidity` and the
token as its ninth word (the salt), by the burn's write chain (`HandlerBurnCall.Packet`).
-/

namespace Blanc.Lift.UniswapV4.PositionManager.HandlerMintCall

open Jaune Blanc.Lift Blanc.Chain
open ApprovalWalk SubscribeWalk HandlerKit HandlerFmp HandlerBurn HandlerBurnCall HandlerMint
open HandlerModifyCall (LiqP LiqQ LenQ DataQ ReplyOf post5762C)
open HandlerSlippage (validate296R MaxIn)
open TailKit

section

variable {F g : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}


/-- **The mint after its call, from `0x4925`, over any tail walk**: the maxima check (`0x57de`,
`validate296R`) on the reply's first word `d1` against `a4`, `a5`, and the return. -/
theorem mintTailR {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [TailWalk R]
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {ctx : CallContext} {M : Memory} {W : World}
    {d0 d1 a4 a5 ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_4925_c319 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d0 :: d1 :: a4 :: a5 :: Bytes.toU256 [2, 181] :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx → mid.start.state.stack = rest →
      mid.start.state.memory.ByteEq M → MaxIn d1 a4 a5 → R mid none) :
    R nd ek := by
  dsimp only [t_4925_c319] at hs
  step_spine_all
  refine cpsPre_enterCall (fun _ _ _ h => TailWalk.irr h)
    (show cert.prog[296]? = some t_57de_c296 from rfl) hs hc hst hm hw ?_
  intro nx e1 hs hc hst hm hw cont
  refine validate296R hs hc hst hm hw ?_
  intro mid same hc hst hm hw p0 p1
  have hs := cont mid same
  refine TailWalk.irr (e := ek) ?_
  dsimp only [t_02b5_c319] at hs
  step_spine_all
  refine cpsPre_ret (R := R) hs hc hst hm hw ?_
  intro mid same hc hst hm _
  exact TailWalk.irr (k mid same hc hst hm ⟨p0, p1⟩)

/-- The record word's low byte (the subscriber flag) is zero when its low 8 bits are. -/
theorem lowByte_and {I : U256} (h : I.toNat % 2 ^ 8 = 0) : (Bytes.toU256 [255]).and I = 0 := by
  apply U256.toNat_inj
  rw [U256.toNat_and, show (Bytes.toU256 [255]).toNat = 2 ^ 8 - 1 from rfl, Nat.land_comm,
    Nat.and_two_pow_sub_one_eq_mod, h]
  rfl

/-- **The pool-key words of the mint's call, from the call data**: the encoder's words (`keyAt`)
of the key the decoder at `0x44d0` copies from the call data at `off` (`KeyCd`). -/
def cdKey (cd : Bytes) (off : U256) : List U256 :=
  [(Bytes.toU256 (cd.sliceD off.toNat 32 0)).and HandlerModifyCall.mask160,
    (Bytes.toU256 (cd.sliceD (off + Bytes.toU256 [32]).toNat 32 0)).and HandlerModifyCall.mask160,
    (Bytes.toU256 (cd.sliceD (off + Bytes.toU256 [64]).toNat 32 0)).and (Bytes.toU256 [255, 255, 255]),
    (Bytes.toU256 [2]).signextend (Bytes.toU256 (cd.sliceD (off + Bytes.toU256 [96]).toNat 32 0)),
    (Bytes.toU256 (cd.sliceD (off + Bytes.toU256 [128]).toNat 32 0)).and HandlerModifyCall.mask160]

/-- The encoder's words of the key the decoder lays are `cdKey`. -/
theorem keyAt_keyCd {M : Memory} {p off : U256} {cd : Bytes} (h : KeyCd M p cd off) :
    HandlerModifyCall.keyAt M p = cdKey cd off := by
  unfold HandlerModifyCall.keyAt cdKey
  rw [h.w0, h.w1, h.w2, h.w3, h.w4]

/-- **The mint from `0x4917` to its return, with every byte of its call** (`mintCallG`, by
`HandlerModifyCall.modify295P`): `hCall` also gets the call's data as `callBytes` over the key
words of the pool key in the call data at `a0` (`cdKey`), the ticks of the record word `I`, the
liquidity `L`, the salt `T` and the hook data. -/
theorem mintCallP (rules : F.start.context.block.rules.stateGas = none)
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} {W : World}
    {L I a0 T a7 a8 a4 a5 ret : U256} {rest : List U256}
    (hCall : ∀ x s, Frame.Run.spine g.run <:+ Frame.Run.spine F.run → StaticPrefix g x →
      nodeSpawn x = some s → calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 5 = ((Bytes.toU256 [2]).signextend ((Bytes.toU256 [2]).signextend (I >>> (Bytes.toU256 [8]).toNat))).toNat →
      calldataWord s.child.message.context.calldata 6 = ((Bytes.toU256 [2]).signextend ((Bytes.toU256 [2]).signextend (I >>> (Bytes.toU256 [32]).toNat))).toNat →
      calldataWord s.child.message.context.calldata 7 = L.toNat →
      calldataWord s.child.message.context.calldata 8 = T.toNat →
      calldataWord s.child.message.context.calldata 10 = a8.toNat →
      (s.child.message.context.calldata.drop 0x164).take a8.toNat =
        F.start.context.calldata.sliceD a7.toNat a8.toNat 0 →
      s.child.message.context.calldata = HandlerModifyCall.callBytes (cdKey F.start.context.calldata a0)
        (HandlerModifyCall.tickWord I (Bytes.toU256 [8]).toNat)
        (HandlerModifyCall.tickWord I (Bytes.toU256 [32]).toNat) L T
        (F.start.context.calldata.sliceD a7.toNat a8.toNat 0) →
      (Frame.rawFinished F.exit = true → ∀ v1 v2, ReplyOf s v1 v2 → MaxIn v2 a4 a5) →
      (∀ (G : Frame.Run.Node → Spawn → Prop) (R : Frame.Run.Node → Option Frame.Run.Node → Prop)
        [TailWalk R] [TailCall G R],
        (∀ y t, nodeSpawn y = some t → t.child.message.context.calldata.headD 0 = 0xd8 → G y t) →
        (∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
          mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' → R mid none) →
        ∀ nx, x.parentNext = some nx → R nx none) → C x s)
    (len : a8.toNat < 2 ^ 64) (low : I.toNat % 2 ^ 8 = 0) (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_4917_c319 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = L :: Bytes.toU256 [73, 31] :: I :: a0 :: T :: a7 :: a8 ::
      Bytes.toU256 [73, 37] :: a4 :: a5 :: Bytes.toU256 [2, 181] :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid M', ek = some mid → mid.start.context = F.start.context → mid.start.state.stack = rest →
      mid.start.state.memory.ByteEq M' → FmpOk M' → Ahead F S C mid none) :
    SAhead F g S C nd ek := by
  dsimp only [t_4917_c319] at hs
  step_spine_all
  step_spine_input
  generalize CallContext.calldata _ = cdata at hst
  step_spine_all
  refine SAhead.enterCall (show cert.prog[302]? = some t_44d0_c302 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  refine decodeKeyV fmp hs hc hst hm hw ?_
  intro mid K M1 same hc hst hm hw f1 kb1 kb2 kcd
  have hs := cont mid same
  clear * - rules hCall len low hs hc hst hm hw f1 k kb1 kb2 kcd
  show SAhead F g S C mid ek
  dsimp only [t_491f_c319] at hs
  step_spine_all
  refine SAhead.enterCall (show cert.prog[295]? = some t_56fc_c295 from rfl) hs hc hst hm hw ?_
  intro nx e295 _ _ hs hc hst hm hw c295
  refine HandlerModifyCall.modify295P rules
    (fun x s loc pre sp sel liq word hl hd t5 t6 ⟨_, full, kq⟩ T TG =>
      hCall x s loc pre sp sel t5 t6 liq word hl hd
        (by rw [full, kq ⟨kb1, kb2⟩, keyAt_keyCd kcd])
        (fun fin => (T _ (fun mid _ _ M' same hc hst hm _ rep => Ends.irr (mintTailR (c295 mid same)
          hc hst hm rfl fun _ _ _ _ _ maxs => Ends.of_true fun _ _ rep' => by
            obtain ⟨-, rfl⟩ := rep.unique rep'
            exact maxs))).apply pre.mem loc fin)
        (fun G R _ _ hN H => TG G R hN fun mid _ _ M' same hc hst hm f _ => TailWalk.irr
          (mintTailR (c295 mid same) hc hst hm rfl fun mid' same' hc hst hm _ => H mid' M' same' hc hst hm f)))
    (fun nz => absurd (lowByte_and low) nz) len f1 hs hc hst hm hw ?_
  intro mid _ _ M' same hc hst hm f _
  show EAhead F g S C mid ek
  exact mintTailR (c295 mid same) hc hst hm rfl fun mid' same' hc hst hm _ =>
    EAhead.drop (k mid' M' same' hc hst hm f)

/-- **The mint from `0x4917` to its return, with the tail walk at the manager's call**: as
`mintCallE`, and `hCall` may also walk the rest of the frame from the call's next node in any tail
walk `R` passing notifications' calls, from the mint's return. -/
theorem mintCallG (rules : F.start.context.block.rules.stateGas = none)
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} {W : World}
    {L I a0 T a7 a8 a4 a5 ret : U256} {rest : List U256}
    (hCall : ∀ x s, Frame.Run.spine g.run <:+ Frame.Run.spine F.run → StaticPrefix g x →
      nodeSpawn x = some s → calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 5 = ((Bytes.toU256 [2]).signextend ((Bytes.toU256 [2]).signextend (I >>> (Bytes.toU256 [8]).toNat))).toNat →
      calldataWord s.child.message.context.calldata 6 = ((Bytes.toU256 [2]).signextend ((Bytes.toU256 [2]).signextend (I >>> (Bytes.toU256 [32]).toNat))).toNat →
      calldataWord s.child.message.context.calldata 7 = L.toNat →
      calldataWord s.child.message.context.calldata 8 = T.toNat →
      calldataWord s.child.message.context.calldata 10 = a8.toNat →
      (s.child.message.context.calldata.drop 0x164).take a8.toNat =
        F.start.context.calldata.sliceD a7.toNat a8.toNat 0 →
      (Frame.rawFinished F.exit = true → ∀ v1 v2, ReplyOf s v1 v2 → MaxIn v2 a4 a5) →
      (∀ (G : Frame.Run.Node → Spawn → Prop) (R : Frame.Run.Node → Option Frame.Run.Node → Prop)
        [TailWalk R] [TailCall G R],
        (∀ y t, nodeSpawn y = some t → t.child.message.context.calldata.headD 0 = 0xd8 → G y t) →
        (∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
          mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' → R mid none) →
        ∀ nx, x.parentNext = some nx → R nx none) → C x s)
    (len : a8.toNat < 2 ^ 64) (low : I.toNat % 2 ^ 8 = 0) (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_4917_c319 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = L :: Bytes.toU256 [73, 31] :: I :: a0 :: T :: a7 :: a8 ::
      Bytes.toU256 [73, 37] :: a4 :: a5 :: Bytes.toU256 [2, 181] :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid M', ek = some mid → mid.start.context = F.start.context → mid.start.state.stack = rest →
      mid.start.state.memory.ByteEq M' → FmpOk M' → Ahead F S C mid none) :
    SAhead F g S C nd ek :=
  mintCallP rules (fun x s loc pre sp sel t5 t6 liq word hl hd _ fin TG =>
    hCall x s loc pre sp sel t5 t6 liq word hl hd fin TG) len low fmp hs hc hst hm hw k

/-- **The mint from `0x4917` to its return, with the tick range** (words `5` and `6`: `SIGNEXTEND 2`
twice of the record word `I` shifted right by `8` and by `32`). It calls the manager once (at `0x577e`), with the
selector of `modifyLiquidity`, the liquidity `L` as word 7, the token `T` as the ninth word and the hook
data `a7`/`a8` (length word 10, bytes from `0x164`), from the check's node with only
static calls between (`hCall` turns that into `C`); every other node neither stores nor spawns
but static calls. It returns with a valid free-memory pointer. `len` (the hook data's length is
below `2^64`) is the action decoder's; `low` (the record word's low byte is zero) is the front's. -/
theorem mintCallE (rules : F.start.context.block.rules.stateGas = none)
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} {W : World}
    {L I a0 T a7 a8 a4 a5 ret : U256} {rest : List U256}
    (hCall : ∀ x s, Frame.Run.spine g.run <:+ Frame.Run.spine F.run → StaticPrefix g x →
      nodeSpawn x = some s → calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 5 = ((Bytes.toU256 [2]).signextend ((Bytes.toU256 [2]).signextend (I >>> (Bytes.toU256 [8]).toNat))).toNat →
      calldataWord s.child.message.context.calldata 6 = ((Bytes.toU256 [2]).signextend ((Bytes.toU256 [2]).signextend (I >>> (Bytes.toU256 [32]).toNat))).toNat →
      calldataWord s.child.message.context.calldata 7 = L.toNat →
      calldataWord s.child.message.context.calldata 8 = T.toNat →
      calldataWord s.child.message.context.calldata 10 = a8.toNat →
      (s.child.message.context.calldata.drop 0x164).take a8.toNat =
        F.start.context.calldata.sliceD a7.toNat a8.toNat 0 →
      (Frame.rawFinished F.exit = true → ∀ v1 v2, ReplyOf s v1 v2 → MaxIn v2 a4 a5) → C x s)
    (len : a8.toNat < 2 ^ 64) (low : I.toNat % 2 ^ 8 = 0) (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_4917_c319 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = L :: Bytes.toU256 [73, 31] :: I :: a0 :: T :: a7 :: a8 ::
      Bytes.toU256 [73, 37] :: a4 :: a5 :: Bytes.toU256 [2, 181] :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid M', ek = some mid → mid.start.context = F.start.context → mid.start.state.stack = rest →
      mid.start.state.memory.ByteEq M' → FmpOk M' → Ahead F S C mid none) :
    SAhead F g S C nd ek :=
  mintCallG rules (fun x s loc pre sp sel w5 w6 liq word hl hd fin _ =>
    hCall x s loc pre sp sel w5 w6 liq word hl hd fin) len low fmp hs hc hst hm hw k

/-- **The mint from `0x4917` to its return, with the tick range** (`mintCallE` without the frame's
end at the manager's call). -/
theorem mintCallT (rules : F.start.context.block.rules.stateGas = none)
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} {W : World}
    {L I a0 T a7 a8 a4 a5 ret : U256} {rest : List U256}
    (hCall : ∀ x s, Frame.Run.spine g.run <:+ Frame.Run.spine F.run → StaticPrefix g x →
      nodeSpawn x = some s → calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 5 = ((Bytes.toU256 [2]).signextend ((Bytes.toU256 [2]).signextend (I >>> (Bytes.toU256 [8]).toNat))).toNat →
      calldataWord s.child.message.context.calldata 6 = ((Bytes.toU256 [2]).signextend ((Bytes.toU256 [2]).signextend (I >>> (Bytes.toU256 [32]).toNat))).toNat →
      calldataWord s.child.message.context.calldata 7 = L.toNat →
      calldataWord s.child.message.context.calldata 8 = T.toNat →
      calldataWord s.child.message.context.calldata 10 = a8.toNat →
      (s.child.message.context.calldata.drop 0x164).take a8.toNat =
        F.start.context.calldata.sliceD a7.toNat a8.toNat 0 → C x s)
    (len : a8.toNat < 2 ^ 64) (low : I.toNat % 2 ^ 8 = 0) (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_4917_c319 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = L :: Bytes.toU256 [73, 31] :: I :: a0 :: T :: a7 :: a8 ::
      Bytes.toU256 [73, 37] :: a4 :: a5 :: Bytes.toU256 [2, 181] :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid M', ek = some mid → mid.start.context = F.start.context → mid.start.state.stack = rest →
      mid.start.state.memory.ByteEq M' → FmpOk M' → Ahead F S C mid none) :
    SAhead F g S C nd ek :=
  mintCallE rules (fun x s loc pre sp sel t5 t6 liq word hl hd _ =>
    hCall x s loc pre sp sel t5 t6 liq word hl hd) len low fmp hs hc hst hm hw k

/-- **The mint from `0x4917` to its return.** It calls the manager once (at `0x577e`), with the
selector of `modifyLiquidity`, the liquidity `L` as word 7, the token `T` as the ninth word and the hook
data `a7`/`a8` (length word 10, bytes from `0x164`), from the check's node with only
static calls between (`hCall` turns that into `C`); every other node neither stores nor spawns
but static calls. It returns with a valid free-memory pointer. `len` (the hook data's length is
below `2^64`) is the action decoder's; `low` (the record word's low byte is zero) is the front's. -/
theorem mintCallL (rules : F.start.context.block.rules.stateGas = none)
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} {W : World}
    {L I a0 T a7 a8 a4 a5 ret : U256} {rest : List U256}
    (hCall : ∀ x s, Frame.Run.spine g.run <:+ Frame.Run.spine F.run → StaticPrefix g x →
      nodeSpawn x = some s → calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 7 = L.toNat →
      calldataWord s.child.message.context.calldata 8 = T.toNat →
      calldataWord s.child.message.context.calldata 10 = a8.toNat →
      (s.child.message.context.calldata.drop 0x164).take a8.toNat =
        F.start.context.calldata.sliceD a7.toNat a8.toNat 0 → C x s)
    (len : a8.toNat < 2 ^ 64) (low : I.toNat % 2 ^ 8 = 0) (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_4917_c319 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = L :: Bytes.toU256 [73, 31] :: I :: a0 :: T :: a7 :: a8 ::
      Bytes.toU256 [73, 37] :: a4 :: a5 :: Bytes.toU256 [2, 181] :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid M', ek = some mid → mid.start.context = F.start.context → mid.start.state.stack = rest →
      mid.start.state.memory.ByteEq M' → FmpOk M' → Ahead F S C mid none) :
    SAhead F g S C nd ek :=
  mintCallT rules (fun x s loc pre sp sel _ _ liq word hl hd => hCall x s loc pre sp sel liq word hl hd)
    len low fmp hs hc hst hm hw k

/-- **The mint from `0x4917`** (`mintCallL` without the liquidity word and the hook data). -/
theorem mintCall (rules : F.start.context.block.rules.stateGas = none)
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} {W : World}
    {L I a0 T a7 a8 a4 a5 ret : U256} {rest : List U256}
    (hCall : ∀ x s, Frame.Run.spine g.run <:+ Frame.Run.spine F.run → StaticPrefix g x →
      nodeSpawn x = some s → calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 8 = T.toNat → C x s)
    (len : a8.toNat < 2 ^ 64) (low : I.toNat % 2 ^ 8 = 0) (fmp : FmpOk M)
    (hs : SFunc.RunPrefix cert nd t_4917_c319 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = L :: Bytes.toU256 [73, 31] :: I :: a0 :: T :: a7 :: a8 ::
      Bytes.toU256 [73, 37] :: a4 :: a5 :: Bytes.toU256 [2, 181] :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid M', ek = some mid → mid.start.context = F.start.context → mid.start.state.stack = rest →
      mid.start.state.memory.ByteEq M' → FmpOk M' → Ahead F S C mid none) :
    SAhead F g S C nd ek :=
  mintCallL rules (fun x s loc pre sp sel _ word _ _ => hCall x s loc pre sp sel word) len low fmp hs hc hst hm hw k



end

/-! ### The mint body as a handler

`mintSpec` states the mint body's walk in the action loop's shape (`HandlerEntry.HandlerSpec`). -/

/-- **The mint body (`0x478a`, action `0x02`) walks to its return**: every store is a
`MintStore`; its one message that is not static is the manager's `modifyLiquidity`, with the token
`T` as the salt, made after the `ALREADY_MINTED` check's node `g` for `T` with only static calls
between (`hCall`). -/
theorem mintSpec {F : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}
    (rules : F.start.context.block.rules.stateGas = none) (hS : ∀ x, MintStore F x → S x)
    (hCall : ∀ g (T : U256) x s, MintAt F g T → T.toBytes ++ (2 : U256).toBytes ∈ hashed F →
      Frame.Run.spine g.run <:+ Frame.Run.spine F.run → StaticPrefix g x → nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 8 = T.toNat → C x s) :
    HandlerEntry.HandlerSpec F S C t_478a_c268 9 := by
  intro nd ek M args ret rest hlen pre fmp hs hc hst hm k
  match args, hlen, pre, hst with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8], _, pre, hst =>
    exact mintFront hS hs hc hst hm rfl fmp fun _ g T _ _ _ _ mintAt seen2 hs hc hst hm hw f low =>
      mintCall rules (hCall g T · · mintAt seen2) pre low f hs hc hst hm hw k

end Blanc.Lift.UniswapV4.PositionManager.HandlerMintCall

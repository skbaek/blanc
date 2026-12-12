import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerMintCall
import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerIncDecDeltas

/-! # The deployed `MINT_POSITION_FROM_DELTAS` handler

Row B2f of goal `blanc-uniswap-line-v1`, family (B). The handler at `0x4543` (entry 270, action
`0x05`, eight arguments: the pool key's offset in call data, the two ticks, the two maxima, the
owner, the hook data's offset and length) decodes the pool key into memory (`0x44d0`, as the mint
does), hashes it, reads the pool's `slot0` from the manager (`0x5264`), computes the two ticks'
prices (`0x5303`, pure), reads the two currencies' deltas (`0x4ddd`, after the address checks at
`0x0295`) and the liquidity they buy (`0x564f`, pure), all as `increaseLiquidityFromDeltas` does
(`HandlerDeltasReads`, `HandlerMemKeep`), and then runs the mint body (`0x478a`, entry 268) on
the key's offset, the ticks, the liquidity (masked to 128 bits) and its own last five arguments,
returning through `0x02b5`.

The stretch before the mint body stores nothing and spawns only static calls, so `mintDeltasSpec`
is `HandlerMintCall.mintSpec`'s statement for entry 270: the same store obligation (`MintStore`),
the same call obligation (`hCall`), and `SendsSafe` for the static reads (their data begins with
`extsload`'s `0x1e` or `exttload`'s `0xf1`).
-/

namespace Blanc.Lift.UniswapV4.PositionManager.HandlerMintDeltas

open Jaune Blanc.Lift Blanc.Chain
open ApprovalWalk SubscribeWalk HandlerKit HandlerFmp HandlerBurn HandlerMint HandlerMintCall
  HandlerMemKeep HandlerDeltasReads

variable {F : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}

/-- **`mintFromDeltas`, from entry to return**: with a free-memory pointer in bounds and a
hook-data length below `2 ^ 64`, every store of the handler's run is a `MintStore`, its reads of
the manager are static calls, and its one other message is the mint body's `modifyLiquidity`
call, made after the `ALREADY_MINTED` check (`hCall`, as for `mintSpec`); it returns with
`FmpOk`. -/
theorem mintDeltasWalkWithMint (rules : F.start.context.block.rules.stateGas = none)
    (safe : SendsSafe C)
    (body : HandlerEntry.HandlerSpec F S C t_478a_c268 9)
    {x0 x1 x2 x3 x4 x5 x6 x7 ret : U256}
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} {W : World} {rest : List U256}
    (fmp : FmpOk M) (len : x7.toNat < 2 ^ 64)
    (hs : SFunc.RunPrefix cert nd t_4543_c270 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      Ahead F S C mid none) :
    Ahead F S C nd ek := by
  refine SAhead.start fun g0 _ => ?_
  dsimp only [t_4543_c270] at hs
  step_spine_all
  step_spine_input
  step_spine_all
  refine SAhead.enterCall (show cert.prog[302]? = some t_44d0_c302 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  refine decodeKeyS fmp hs hc hst hm hw ?_
  intro mid K M1 same hc hst hm hw f1
  have hs := cont mid same
  clear * - rules safe body k hs hc hst hm hw f1 len
  show SAhead F g0 S C mid ek
  dsimp only [t_4571_c270] at hs
  step_spine_all
  refine SAhead.enterCall (show cert.prog[297]? = some t_5264_c297 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  refine slot0S rules safe f1 hs hc hst hm hw ?_
  intro mid v0 v1 v2 v3 M2 same hc hst hm f2
  have hs := cont mid same
  clear * - rules safe body k hs hc hst hm f2 len
  have hw : mid.start.state.world = mid.start.state.world := rfl
  show SAhead F g0 S C mid ek
  dsimp only [t_4598_c270] at hs
  step_spine_all
  refine SAhead.staticOverMem (show cert.prog[298]? = some t_5303_c298 from rfl)
    (show cert.entries[298]? = some ⟨0x5303, [.unk, .ret], 1⟩ from rfl) (by decide +kernel)
    hs hc hst hm ?_
  intro mid out ol hc hst hm hs
  obtain ⟨t0, rfl⟩ := List.length_eq_one_iff.mp ol
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, List.drop_succ_cons, List.drop_zero,
    List.singleton_append] at hst
  have hw : mid.start.state.world = mid.start.state.world := rfl
  show SAhead F g0 S C mid ek
  dsimp only [t_45a4_c270] at hs
  step_spine_all
  refine SAhead.staticOverMem (show cert.prog[298]? = some t_5303_c298 from rfl)
    (show cert.entries[298]? = some ⟨0x5303, [.unk, .ret], 1⟩ from rfl) (by decide +kernel)
    hs hc hst hm ?_
  intro mid out ol hc hst hm hs
  obtain ⟨t1, rfl⟩ := List.length_eq_one_iff.mp ol
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, List.drop_succ_cons, List.drop_zero,
    List.singleton_append] at hst
  have hw : mid.start.state.world = mid.start.state.world := rfl
  show SAhead F g0 S C mid ek
  dsimp only [t_45ad_c270] at hs
  step_spine_all
  cd_step
  step_spine_all
  refine SAhead.enterCall (show cert.prog[155]? = some t_0295_c155 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  refine check155 hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  clear cont same
  show SAhead F g0 S C mid ek
  dsimp only [t_45bb_c270] at hs
  step_spine_all
  refine SAhead.enterCall (show cert.prog[299]? = some t_4ddd_c299 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  refine deltaS rules safe f2 hs hc hst hm hw ?_
  intro mid d0 M3 same hc hst hm f3
  have hs := cont mid same
  clear * - rules safe body k hs hc hst hm f3 len
  have hw : mid.start.state.world = mid.start.state.world := rfl
  show SAhead F g0 S C mid ek
  dsimp only [t_45c0_c270] at hs
  step_spine_all
  cd_step
  step_spine_all
  refine SAhead.enterCall (show cert.prog[155]? = some t_0295_c155 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  refine check155 hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  clear cont same
  show SAhead F g0 S C mid ek
  dsimp only [t_45bb_c270_1] at hs
  step_spine_all
  refine SAhead.enterCall (show cert.prog[299]? = some t_4ddd_c299 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  refine deltaS rules safe f3 hs hc hst hm hw ?_
  intro mid d1 M4 same hc hst hm f4
  have hs := cont mid same
  clear * - rules safe body k hs hc hst hm f4 len
  have hw : mid.start.state.world = mid.start.state.world := rfl
  show SAhead F g0 S C mid ek
  dsimp only [t_45d2_c270] at hs
  step_spine_all
  refine SAhead.staticOverMem (show cert.prog[300]? = some t_564f_c300 from rfl)
    (show cert.entries[300]? = some ⟨0x564f, [.unk, .unk, .unk, .unk, .unk, .ret], 1⟩ from rfl)
    (by decide +kernel) hs hc hst hm ?_
  intro mid out ol hc hst hm hs
  obtain ⟨l0, rfl⟩ := List.length_eq_one_iff.mp ol
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, List.drop_succ_cons,
    List.singleton_append] at hst
  have hw : mid.start.state.world = mid.start.state.world := rfl
  show SAhead F g0 S C mid ek
  dsimp only [t_45d8_c270] at hs
  step_spine_all
  try simp only [List.set] at hst
  refine SAhead.enterCall (show cert.prog[268]? = some t_478a_c268 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  refine SAhead.drop (body nx ek' M4 [_, _, _, _, _, _, _, _, x7] _ _ rfl len f4 hs hc
    (by rw [hst]; rfl) hm ?_)
  intro mid M' same hc hst hm f
  have hs := cont mid same
  have hw : mid.start.state.world = mid.start.state.world := rfl
  show Ahead F S C mid ek
  dsimp only [t_02b5_c270] at hs
  step_spine_all
  refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
  intro mid same hc hst hm _
  exact k mid M' same hc hst hm f

/-- The delta mint walk with the ordinary mint-body specification. -/
theorem mintDeltasWalk (rules : F.start.context.block.rules.stateGas = none)
    (hS : ∀ x, MintStore F x → S x)
    (safe : SendsSafe C)
    (hCall : ∀ g (T : U256) x s, MintAt F g T → T.toBytes ++ (2 : U256).toBytes ∈ hashed F →
      Frame.Run.spine g.run <:+ Frame.Run.spine F.run → StaticPrefix g x → nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 8 = T.toNat → C x s)
    {x0 x1 x2 x3 x4 x5 x6 x7 ret : U256}
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} {W : World} {rest : List U256}
    (fmp : FmpOk M) (len : x7.toNat < 2 ^ 64)
    (hs : SFunc.RunPrefix cert nd t_4543_c270 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      Ahead F S C mid none) :
    Ahead F S C nd ek :=
  mintDeltasWalkWithMint rules safe (mintSpec rules hS hCall) fmp len hs hc hst hm hw k

/-- **The `mintFromDeltas` body (`0x4543`, action `0x05`) as a handler**: on its eight words, the
last the hook data's length, it meets `HandlerSpec` with `mintSpec`'s obligations and static reads
of the manager. -/
theorem mintDeltasSpec (rules : F.start.context.block.rules.stateGas = none)
    (hS : ∀ x, MintStore F x → S x)
    (safe : SendsSafe C)
    (hCall : ∀ g (T : U256) x s, MintAt F g T → T.toBytes ++ (2 : U256).toBytes ∈ hashed F →
      Frame.Run.spine g.run <:+ Frame.Run.spine F.run → StaticPrefix g x → nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 8 = T.toNat → C x s) :
    HandlerEntry.HandlerSpec F S C t_4543_c270 8 := by
  intro nd ek M args ret rest hlen pre fmp hs hc hst hm k
  match args, hlen, pre, hst with
  | [x0, x1, x2, x3, x4, x5, x6, x7], _, pre, hst =>
    exact mintDeltasWalk rules hS safe hCall fmp pre hs hc hst hm rfl k

end Blanc.Lift.UniswapV4.PositionManager.HandlerMintDeltas

import Blanc.Composition.Uniswap.V4.Usdc.V1SupplyLedger
import Blanc.Composition.Uniswap.V4.Usdc.V1TransferBody

/-! # USDC V1 mint updates supply, the recipient's balance and the minter's quota -/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.Usdc.ImplV1 Blanc.V4.Headline V1Walk

def V1MintEffect (F : Frame.Run.Node) (a minter : Address) (before after : World) : Prop :=
  ∃ post, V1SupplyEffect F a before post ∧ V1QuotaEffect F minter post after

private theorem mint_quota {F nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {target : Address} {amount quota remaining ret : U256} {rest : List U256}
    {mem : Memory} {w : World}
    (hs : SFunc.RunPrefix cert nd t_1c75_c19 endN)
    (hc : nd.start.context = ctx) (asUsdc : ctx.recipient = usdc)
    (hst : nd.start.state.stack =
      remaining :: target.toU256 :: ctx.caller.toU256 :: quota :: 0 ::
        amount :: target.toU256 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w) :
    Returns F (fun mid => V1QuotaEffect F ctx.caller w mid.start.state.world) nd endN := by
  dsimp only [t_1c75_c19] at hs
  iterate 18 step_spine
  change Memory.ByteEq _ ((mem.write 0 (encodedMask &&& (encodedMask &&& ctx.caller.toU256)).toBytes).write 32
    (13 : U256).toBytes) at hm
  rw [twice_mask] at hm
  refine hashPair hs hc asUsdc hst hm hw
    (show _ = mapPre (addrWord ctx.caller) 13 from readMapping mem ctx.caller.toU256 13) ?_
  intro nx hs hc hst hm hw hash
  step_spine_all
  refine storeMapping hs hc asUsdc (mapPre_length ctx.caller 13) (hashSlot_zero _).symm hash hst hm hw ?_
  intro nx hs hc hst hm store
  obtain ⟨post, hw⟩ : ∃ post, nx.start.state.world = post := ⟨_, rfl⟩
  rw [hw] at store
  step_spine_all
  refine logThree hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  step_spine_all
  refine logThree hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  step_spine_all
  refine cpsPre_ret hs hc hst hm hw ?_
  intro resumed ended _ _ _ hw _
  refine ⟨fun after => after _ ended, ?_⟩
  intro mid same
  cases Option.some.inj (ended.symm.trans same)
  rw [hw]
  exact ⟨hash, _, store⟩

private theorem mint_balance {F nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {target : Address} {amount quota credit ret : U256} {rest : List U256}
    {mem : Memory} {w : World}
    (hs : SFunc.RunPrefix cert nd t_1c1f_c19 endN)
    (hc : nd.start.context = ctx) (asUsdc : ctx.recipient = usdc)
    (hst : nd.start.state.stack =
      credit :: target.toU256 :: ctx.caller.toU256 :: quota :: 0 ::
        amount :: target.toU256 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w) :
    Returns F (fun mid => ∃ post, V1BalanceStore target credit.toNat w post ∧
      (mapPre (addrWord target) 9, 0) ∈ usdcFrameRefs F ∧ V1QuotaEffect F ctx.caller post mid.start.state.world) nd endN := by
  dsimp only [t_1c1f_c19] at hs
  iterate 18 step_spine
  change Memory.ByteEq _ ((mem.write 0 (encodedMask &&& (encodedMask &&& target.toU256)).toBytes).write 32
    (9 : U256).toBytes) at hm
  rw [twice_mask] at hm
  refine hashPair hs hc asUsdc hst hm hw (v1MappingInput mem target) ?_
  intro nx hs hc hst hm hw hash
  step_spine_all
  refine storeMapping hs hc asUsdc (mapPre_length target 9) (v1BalanceKey_toNat target) hash hst hm hw ?_
  intro nx hs hc hst hm store
  obtain ⟨post, hw⟩ : ∃ post, nx.start.state.world = post := ⟨_, rfl⟩
  rw [hw] at store
  step_spine_all
  refine transfer_call (show cert.prog[44]? = some t_2e12_c44 from rfl) rfl hs hc hst hm hw ?_
  intro inner resumed run innerCtx inStack inMem inWorld resumedCtx cont
  obtain ⟨_, outStack, outMem, outWorld⟩ :=
    transfer_debit_return run innerCtx inStack inMem inWorld
  intro loc
  obtain ⟨stores, effect⟩ := mint_quota (F := F) cont resumedCtx asUsdc outStack outMem outWorld loc
  exact ⟨stores, fun endpoint eq => ⟨post, ⟨store.writes, store.other⟩, hash, effect endpoint eq⟩⟩

private theorem mint_supply {F nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {target : Address} {amount quota supply ret : U256} {rest : List U256}
    {mem : Memory} {w : World}
    (hs : SFunc.RunPrefix cert nd t_1bc7_c19 endN)
    (hc : nd.start.context = ctx) (asUsdc : ctx.recipient = usdc)
    (hst : nd.start.state.stack =
      supply :: target.toU256 :: ctx.caller.toU256 :: quota :: 0 ::
        amount :: target.toU256 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w)
    (increase : supply.toNat = sload usdc w 11 + amount.toNat) :
    Returns F (fun mid => V1MintEffect F target ctx.caller w mid.start.state.world) nd endN := by
  dsimp only [t_1bc7_c19] at hs
  step_spine_all
  refine storeSupply hs hc asUsdc rfl hst hm hw ?_
  intro nx hs hc hst hm first
  obtain ⟨mid, hw⟩ : ∃ mid, nx.start.state.world = mid := ⟨_, rfl⟩
  rw [hw] at first
  iterate 20 step_spine
  change Memory.ByteEq _ ((mem.write 0 (encodedMask &&& (encodedMask &&& target.toU256)).toBytes).write 32
    (9 : U256).toBytes) at hm
  rw [twice_mask] at hm
  refine hashPair hs hc asUsdc hst hm hw (v1MappingInput mem target) ?_
  intro nx hs hc hst hm hw _
  step_spine_all
  refine transfer_call (show cert.prog[45]? = some t_2e2b_c45 from rfl) rfl hs hc hst hm hw ?_
  intro inner resumed run innerCtx inStack inMem inWorld resumedCtx cont
  rw [asUsdc] at inStack
  obtain ⟨more, outStack, outMem, outWorld⟩ :=
    transfer_credit_return run innerCtx inStack inMem inWorld
  rw [sload_balance] at more
  intro loc
  obtain ⟨stores, writes⟩ := mint_balance (F := F) cont resumedCtx asUsdc outStack outMem outWorld loc
  refine ⟨stores, ?_⟩
  intro endpoint ended
  obtain ⟨post, second, seen, quotaWrite⟩ := writes endpoint ended
  refine ⟨post, ⟨mid, _, _, first, second, seen, ?_⟩, quotaWrite⟩
  intro diff
  have same : usdcWord mid target = usdcWord w target :=
    first.other _ (Nat.mod_lt _ (by decide)) (Ne.symm diff)
  rw [same] at more
  omega

private theorem mint_start {F nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {target : Address} {amount quota ret : U256} {rest : List U256}
    {mem : Memory} {w : World}
    (hs : SFunc.RunPrefix cert nd t_1bb2_c19 endN)
    (hc : nd.start.context = ctx) (asUsdc : ctx.recipient = usdc)
    (hst : nd.start.state.stack =
      target.toU256 :: ctx.caller.toU256 :: quota :: 0 ::
        amount :: target.toU256 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w) :
    Returns F (fun mid => V1MintEffect F target ctx.caller w mid.start.state.world) nd endN := by
  dsimp only [t_1bb2_c19] at hs
  step_spine_all
  refine transfer_call (show cert.prog[45]? = some t_2e2b_c45 from rfl) rfl hs hc hst hm hw ?_
  intro inner resumed run innerCtx inStack inMem inWorld resumedCtx cont
  rw [asUsdc] at inStack
  obtain ⟨more, outStack, outMem, outWorld⟩ :=
    transfer_credit_return run innerCtx inStack inMem inWorld
  exact mint_supply cont resumedCtx asUsdc outStack outMem outWorld more

/-- All successful returns from the V1 mint body increase the supply and
the recipient's balance equally and record a quota update. -/
theorem v1Mint_prefix {F nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {target : Address} {amount ret : U256} {rest : List U256}
    {mem : Memory} {w : World}
    (hs : SFunc.RunPrefix cert nd t_19d8_c19 endN)
    (hc : nd.start.context = ctx) (asUsdc : ctx.recipient = usdc)
    (hst : nd.start.state.stack = amount :: target.toU256 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w) :
    Returns F (fun mid => V1MintEffect F target ctx.caller w mid.start.state.world) nd endN := by
  v1_require t_19d8_c19 else t_19f3_c19
  v1_require t_19f7_c19 else t_1a52_c19
  v1_require t_1a56_c19 else t_1ab2_c19
  v1_require t_1ab6_c19 else t_1b12_c19
  v1_require t_1b16_c19 else t_1b4e_c19
  v1_require t_1b52_c19 else t_1b5d_c19
  v1_require t_1b61_c19 else t_1bae_c19
  exact mint_start hs hc asUsdc hst hm hw

end Blanc.V4.Usdc

import Blanc.Composition.Uniswap.V4.Usdc.V1SupplyLedger
import Blanc.Composition.Uniswap.V4.Usdc.V1TransferBody

/-! # USDC V1 burn decreases the supply and caller's balance by the same amount -/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.Usdc.ImplV1 Blanc.V4.Headline V1Walk

private theorem burn_balance {F nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {amount balance debit ret : U256} {rest : List U256}
    {mem : Memory} {w : World}
    (hs : SFunc.RunPrefix cert nd t_1ee5_c20 endN)
    (hc : nd.start.context = ctx) (asUsdc : ctx.recipient = usdc)
    (hst : nd.start.state.stack =
      debit :: ctx.caller.toU256 :: balance :: amount :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w) :
    Returns F (fun mid => V1BalanceStore ctx.caller debit.toNat w mid.start.state.world ∧
      (mapPre (addrWord ctx.caller) 9, 0) ∈ usdcFrameRefs F) nd endN := by
  dsimp only [t_1ee5_c20] at hs
  iterate 18 step_spine
  change Memory.ByteEq _ ((mem.write 0 (encodedMask &&& (encodedMask &&& ctx.caller.toU256)).toBytes).write 32
    (9 : U256).toBytes) at hm
  rw [twice_mask] at hm
  refine hashPair hs hc asUsdc hst hm hw (v1MappingInput mem ctx.caller) ?_
  intro nx hs hc hst hm hw hash
  step_spine_all
  refine storeMapping hs hc asUsdc (mapPre_length ctx.caller 9) (v1BalanceKey_toNat ctx.caller) hash hst hm hw ?_
  intro nx hs hc hst hm store
  obtain ⟨post, hw⟩ : ∃ post, nx.start.state.world = post := ⟨_, rfl⟩
  rw [hw] at store
  step_spine_all
  refine logTopics (topics := [_, _]) hs hc hst rfl hm hw ?_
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
  exact ⟨⟨store.writes, store.other⟩, hash⟩

private theorem burn_supply {F nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {amount balance supply ret : U256} {rest : List U256}
    {mem : Memory} {w : World}
    (hs : SFunc.RunPrefix cert nd t_1ecc_c20 endN)
    (hc : nd.start.context = ctx) (asUsdc : ctx.recipient = usdc)
    (hst : nd.start.state.stack =
      supply :: ctx.caller.toU256 :: balance :: amount :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w)
    (initial : balance.toNat = usdcWord w ctx.caller)
    (decrease : supply.toNat + amount.toNat = sload usdc w 11) :
    Returns F (fun mid => V1SupplyEffect F ctx.caller w mid.start.state.world) nd endN := by
  dsimp only [t_1ecc_c20] at hs
  step_spine_all
  refine storeSupply hs hc asUsdc rfl hst hm hw ?_
  intro nx hs hc hst hm first
  obtain ⟨mid, hw⟩ : ∃ mid, nx.start.state.world = mid := ⟨_, rfl⟩
  rw [hw] at first
  step_spine_all
  refine transfer_call (show cert.prog[44]? = some t_2e12_c44 from rfl) rfl hs hc hst hm hw ?_
  intro inner resumed run innerCtx inStack inMem inWorld resumedCtx cont
  obtain ⟨less, outStack, outMem, outWorld⟩ :=
    transfer_debit_return run innerCtx inStack inMem inWorld
  intro loc
  obtain ⟨stores, effect⟩ := burn_balance (F := F) cont resumedCtx asUsdc outStack outMem outWorld loc
  refine ⟨stores, ?_⟩
  intro endpoint ended
  obtain ⟨second, hash⟩ := effect endpoint ended
  refine ⟨mid, _, _, first, second, hash, ?_⟩
  intro _
  omega

private theorem burn_start {F nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {amount balance ret : U256} {rest : List U256}
    {mem : Memory} {w : World}
    (hs : SFunc.RunPrefix cert nd t_1eb7_c20 endN)
    (hc : nd.start.context = ctx) (asUsdc : ctx.recipient = usdc)
    (hst : nd.start.state.stack =
      ctx.caller.toU256 :: balance :: amount :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w)
    (initial : balance.toNat = usdcWord w ctx.caller) :
    Returns F (fun mid => V1SupplyEffect F ctx.caller w mid.start.state.world) nd endN := by
  dsimp only [t_1eb7_c20] at hs
  step_spine_all
  refine transfer_call (show cert.prog[44]? = some t_2e12_c44 from rfl) rfl hs hc hst hm hw ?_
  intro inner resumed run innerCtx inStack inMem inWorld resumedCtx cont
  rw [asUsdc] at inStack
  obtain ⟨less, outStack, outMem, outWorld⟩ :=
    transfer_debit_return run innerCtx inStack inMem inWorld
  exact burn_supply cont resumedCtx asUsdc outStack outMem outWorld initial less

theorem v1Burn_prefix {F nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {amount ret : U256} {rest : List U256}
    {mem : Memory} {w : World}
    (hs : SFunc.RunPrefix cert nd t_1d7a_c20 endN)
    (hc : nd.start.context = ctx) (asUsdc : ctx.recipient = usdc)
    (hst : nd.start.state.stack = amount :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w) :
    Returns F (fun mid => V1SupplyEffect F ctx.caller w mid.start.state.world) nd endN := by
  v1_require t_1d7a_c20 else t_1d94_c20
  v1_require t_1d98_c20 else t_1df3_c20
  v1_require t_1df7_c20 else t_1e53_c20
  dsimp only [t_1e57_c20] at hs
  iterate 18 step_spine
  change Memory.ByteEq _ ((Memory.write _ 0 (encodedMask &&& (encodedMask &&& ctx.caller.toU256)).toBytes).write
    32 (9 : U256).toBytes) at hm
  rw [twice_mask] at hm
  refine hashPair hs hc asUsdc hst hm hw (v1MappingInput _ ctx.caller) ?_
  intro nx hs hc hst hm hw _
  step_spine_all
  refine cpsPre_branch hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_1ea4_c20] at hs
    step_spine_all
    exact reverted hs
  intro nx _ hs hc hst hm hw
  v1_require t_1ea8_c20 else t_1eb3_c20
  rw [asUsdc] at hst
  exact burn_start hs hc asUsdc hst hm hw (sload_balance w ctx.caller)

end Blanc.V4.Usdc

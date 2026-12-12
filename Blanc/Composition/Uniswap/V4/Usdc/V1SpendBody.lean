import Blanc.Composition.Uniswap.V4.Usdc.V1ApproveBody
import Blanc.Composition.Uniswap.V4.Usdc.V1TransferBody
import Blanc.Composition.Uniswap.V4.Usdc.V1BalancePreservation

/-! # The V1 transferFrom balance writes followed by the allowance debit -/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.Usdc.ImplV1 Blanc.V4.Headline V1Walk

/-- The allowance is read after the two balance writes. Each read refers to
the intermediate world at the actual point of the read. -/
def V1SpendEffect (F : Frame.Run.Node) (before after : World)
    (source target spender : Address) (amount : Nat) : Prop :=
  ∃ mid value, V1TransferEffect F before mid source target amount ∧
    AllowanceStore F source spender value mid after ∧
    value + amount = usdcBook.allowance mid source spender

namespace V1SpendEffect

variable {F : Frame.Run.Node} {w before : World} {source target caller : Address} {amount : Nat}

/-- The raw balance reader is shared by V1, V2 and V2.1. -/
theorem ledger (effect : V1SpendEffect F before w source target caller amount)
    (apart : ∀ a : Address, UsdcFrameApart F [(mapPre (addrWord a) 9, 0)])
    (covered : BalancesWithin usdcRawToken before (sload usdc before 11)) :
    BalancesWithin usdcRawToken w (sload usdc w 11) := by
  obtain ⟨_, _, transfer, allowance, _⟩ := effect
  exact allowance.ledger (I := .v1) apart (transfer.preserves apart covered)

theorem allowance (effect : V1SpendEffect F before w source target caller amount)
    {owner spender : Address}
    (apart : UsdcFrameApart F [(mapPre (addrWord owner) 10, 0), (usdcAllowancePre owner spender, 0)])
    (zero : usdcBook.allowance before owner spender = 0) :
    usdcBook.allowance w owner spender = 0 := by
  obtain ⟨_, _, transfer, allowance, less⟩ := effect
  exact allowance.keeps_zero apart (Nat.le.intro less)
    ((transfer.keeps_allowance apart).trans zero)

end V1SpendEffect

theorem sload_allowance (w : World) (a b : Address) :
    ((w.state.get usdc).storage.get (usdcAllowancePre a b).keccak).toNat =
      usdcBook.allowance w a b := by
  change _ = ((w.state.get usdc).storage.get (hashSlot (usdcAllowancePre a b) 0).toU256).toNat
  rw [hashSlot_zero, keccakN, toU256_toNat]

private theorem spend_write {F nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {source target : Address} {amount remaining ret : U256} {rest : List U256}
    {mem : Memory} {w : World}
    (hs : SFunc.RunPrefix cert nd t_1463_c13 endN)
    (hc : nd.start.context = ctx) (asUsdc : ctx.recipient = usdc)
    (hst : nd.start.state.stack =
      remaining :: source.toU256 :: ctx.caller.toU256 :: target.toU256 :: 0 ::
        amount :: target.toU256 :: source.toU256 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w) :
    Returns F (fun mid => AllowanceStore F source ctx.caller remaining.toNat w mid.start.state.world) nd endN := by
  dsimp only [t_1463_c13] at hs
  iterate 18 step_spine
  change Memory.ByteEq _ ((mem.write 0 (encodedMask &&& (encodedMask &&& source.toU256)).toBytes).write
    32 (10 : U256).toBytes) at hm
  rw [twice_mask] at hm
  refine hashPair hs hc asUsdc hst hm hw
    (show _ = mapPre (addrWord source) 10 from readMapping mem source.toU256 10) ?_
  intro nx hs hc hst hm hw ownerHash
  iterate 16 step_spine
  let m := (mem.write 0 source.toU256.toBytes).write 32 (10 : U256).toBytes
  change Memory.ByteEq _ ((m.write 0 (encodedMask &&& (encodedMask &&& ctx.caller.toU256)).toBytes).write
    32 (mapPre (addrWord source) 10).keccak.toBytes) at hm
  rw [twice_mask] at hm
  refine hashPair hs hc asUsdc hst hm hw (allowanceInput m source ctx.caller) ?_
  intro nx hs hc hst hm hw slotHash
  step_spine_all
  have size : (usdcAllowancePre source ctx.caller).length = 64 := by
    exact mapPre_length ctx.caller _
  refine storeMapping hs hc asUsdc size (hashSlot_zero _).symm slotHash hst hm hw ?_
  intro nx hs hc hst hm stored
  obtain ⟨post, hw⟩ : ∃ post, nx.start.state.world = post := ⟨_, rfl⟩
  rw [hw] at stored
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
  exact ⟨ownerHash, slotHash, stored⟩

private theorem spend_credit {F nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {source target : Address} {amount credit ret : U256} {rest : List U256}
    {mem : Memory} {w : World}
    (hs : SFunc.RunPrefix cert nd t_1391_c13 endN)
    (hc : nd.start.context = ctx) (asUsdc : ctx.recipient = usdc)
    (hst : nd.start.state.stack =
      credit :: source.toU256 :: ctx.caller.toU256 :: target.toU256 :: 0 ::
        amount :: target.toU256 :: source.toU256 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w) :
    Returns F (fun mid => ∃ post value,
      V1BalanceStore target credit.toNat w post ∧
      (mapPre (addrWord target) 9, 0) ∈ usdcFrameRefs F ∧
      AllowanceStore F source ctx.caller value post mid.start.state.world ∧
      value + amount.toNat = usdcBook.allowance post source ctx.caller) nd endN := by
  dsimp only [t_1391_c13] at hs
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
  let start := (mem.write 0 target.toU256.toBytes).write 32 (9 : U256).toBytes
  cases endN
  all_goals
    iterate 20 step_spine
    change Memory.ByteEq _ ((start.write 0 (encodedMask &&& (encodedMask &&& source.toU256)).toBytes).write
      32 (10 : U256).toBytes) at hm
    rw [twice_mask] at hm
    refine hashPair hs hc asUsdc hst hm hw
      (show _ = mapPre (addrWord source) 10 from readMapping start source.toU256 10) ?_
    intro nx hs hc hst hm hw _
    iterate 16 step_spine
    let m := (start.write 0 source.toU256.toBytes).write 32 (10 : U256).toBytes
    change Memory.ByteEq _ ((m.write 0 (encodedMask &&& (encodedMask &&& ctx.caller.toU256)).toBytes).write
      32 (mapPre (addrWord source) 10).keccak.toBytes) at hm
    rw [twice_mask] at hm
    refine hashPair hs hc asUsdc hst hm hw (allowanceInput m source ctx.caller) ?_
    intro nx hs hc hst hm hw _
    step_spine_all
    refine transfer_call (show cert.prog[44]? = some t_2e12_c44 from rfl) rfl hs hc hst hm hw ?_
    intro inner resumed run innerCtx inStack inMem inWorld resumedCtx cont
    rw [asUsdc] at inStack
    obtain ⟨less, outStack, outMem, outWorld⟩ :=
      transfer_debit_return run innerCtx inStack inMem inWorld
    rw [sload_allowance] at less
    intro loc
    obtain ⟨checks, writes⟩ :=
      spend_write (F := F) cont resumedCtx asUsdc outStack outMem outWorld loc
    exact ⟨checks, fun mid eq =>
      ⟨post, _, ⟨store.writes, store.other⟩, hash, writes mid eq, less⟩⟩

private theorem spend_debit {F nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {source target : Address} {amount debit ret : U256} {rest : List U256}
    {mem : Memory} {w : World}
    (hs : SFunc.RunPrefix cert nd t_12fc_c13 endN)
    (hc : nd.start.context = ctx) (asUsdc : ctx.recipient = usdc)
    (hst : nd.start.state.stack =
      debit :: source.toU256 :: ctx.caller.toU256 :: target.toU256 :: 0 ::
        amount :: target.toU256 :: source.toU256 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w)
    (less : debit.toNat + amount.toNat = usdcWord w source) :
    Returns F (fun mid => V1SpendEffect F w mid.start.state.world source target ctx.caller amount.toNat) nd endN := by
  dsimp only [t_12fc_c13] at hs
  iterate 18 step_spine
  change Memory.ByteEq _ ((mem.write 0 (encodedMask &&& (encodedMask &&& source.toU256)).toBytes).write 32
    (9 : U256).toBytes) at hm
  rw [twice_mask] at hm
  refine hashPair hs hc asUsdc hst hm hw (v1MappingInput mem source) ?_
  intro nx hs hc hst hm hw sourceHash
  step_spine_all
  refine storeMapping hs hc asUsdc (mapPre_length source 9) (v1BalanceKey_toNat source) sourceHash hst hm hw ?_
  intro nx hs hc hst hm store
  obtain ⟨mid, hw⟩ : ∃ mid, nx.start.state.world = mid := ⟨_, rfl⟩
  rw [hw] at store
  iterate 20 step_spine
  let m := (mem.write 0 source.toU256.toBytes).write 32 (9 : U256).toBytes
  change Memory.ByteEq _ ((m.write 0 (encodedMask &&& (encodedMask &&& target.toU256)).toBytes).write 32
    (9 : U256).toBytes) at hm
  rw [twice_mask] at hm
  refine hashPair hs hc asUsdc hst hm hw (v1MappingInput m target) ?_
  intro nx hs hc hst hm hw _
  step_spine_all
  refine transfer_call (show cert.prog[45]? = some t_2e2b_c45 from rfl) rfl hs hc hst hm hw ?_
  intro inner resumed run innerCtx inStack inMem inWorld resumedCtx cont
  rw [asUsdc] at inStack
  obtain ⟨more, outStack, outMem, outWorld⟩ :=
    transfer_credit_return run innerCtx inStack inMem inWorld
  rw [sload_balance] at more
  intro loc
  obtain ⟨checks, writes⟩ :=
    spend_credit (F := F) cont resumedCtx asUsdc outStack outMem outWorld loc
  refine ⟨checks, ?_⟩
  intro endpoint ended
  obtain ⟨post, value, second, targetHash, allowance, debitEq⟩ := writes endpoint ended
  exact ⟨post, value, ⟨⟨mid, _, _, ⟨store.writes, store.other⟩, second, less, more⟩,
    sourceHash, targetHash⟩, allowance, debitEq⟩

private theorem spend_start {F nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {source target : Address} {amount ret : U256} {rest : List U256}
    {mem : Memory} {w : World}
    (hs : SFunc.RunPrefix cert nd t_12aa_c13 endN)
    (hc : nd.start.context = ctx) (asUsdc : ctx.recipient = usdc)
    (hst : nd.start.state.stack =
      source.toU256 :: ctx.caller.toU256 :: target.toU256 :: 0 ::
        amount :: target.toU256 :: source.toU256 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w) :
    Returns F (fun mid => V1SpendEffect F w mid.start.state.world source target ctx.caller amount.toNat) nd endN := by
  dsimp only [t_12aa_c13] at hs
  iterate 20 step_spine
  change Memory.ByteEq _ ((mem.write 0 (encodedMask &&& (encodedMask &&& source.toU256)).toBytes).write 32
    (9 : U256).toBytes) at hm
  rw [twice_mask] at hm
  refine hashPair hs hc asUsdc hst hm hw (v1MappingInput mem source) ?_
  intro nx hs hc hst hm hw _
  step_spine_all
  refine transfer_call (show cert.prog[44]? = some t_2e12_c44 from rfl) rfl hs hc hst hm hw ?_
  intro inner resumed run innerCtx inStack inMem inWorld resumedCtx cont
  rw [asUsdc] at inStack
  obtain ⟨less, outStack, outMem, outWorld⟩ :=
    transfer_debit_return run innerCtx inStack inMem inWorld
  rw [sload_balance] at less
  exact spend_debit cont resumedCtx asUsdc outStack outMem outWorld less

/-- The allowance debit follows the debit and credit of the balances. All
three stores are classified even on an interrupted run. -/
theorem v1Spend_prefix {F nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {source target : Address} {amount ret : U256} {rest : List U256}
    {mem : Memory} {w : World}
    (hs : SFunc.RunPrefix cert nd t_1057_c13 endN)
    (hc : nd.start.context = ctx) (asUsdc : ctx.recipient = usdc)
    (hst : nd.start.state.stack = amount :: target.toU256 :: source.toU256 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w) :
    Returns F (fun mid =>
      V1SpendEffect F w mid.start.state.world source target ctx.caller amount.toNat) nd endN := by
  v1_require t_1057_c13 else t_1071_c13
  v1_require t_1075_c13 else t_10d1_c13
  v1_require t_10d5_c13 else t_1131_c13
  v1_require t_1135_c13 else t_1191_c13
  v1_require t_1195_c13 else t_11cd_c13
  v1_require t_11d1_c13 else t_121b_c13
  v1_require t_121f_c13 else t_12a6_c13
  exact spend_start hs hc asUsdc hst hm hw

end Blanc.V4.Usdc

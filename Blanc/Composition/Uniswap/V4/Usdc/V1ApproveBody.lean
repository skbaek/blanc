import Blanc.Composition.Uniswap.V4.Usdc.V1WriteWalk
import Blanc.Composition.Uniswap.V4.Usdc.AllowanceStore

/-! # The V1 approval body writes the caller's allowance for its spender -/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.Usdc.ImplV1 Blanc.V4.Headline V1Walk

theorem allowanceInput (mem : Memory) (owner spender : Address) :
    (((mem.write 0 spender.toU256.toBytes).write 32 (mapPre (addrWord owner) 10).keccak.toBytes).read
      0 64).1 = usdcAllowancePre owner spender := by
  rw [readMapping, usdcAllowancePre, hashSlot_zero]
  change _ = spender.toU256.toBytes ++ (mapPre (addrWord owner) 10).keccak.toNat.toU256.toBytes
  rw [toU256_toNat]

private theorem approveStore {F nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {spender : Address} {amount ret : U256} {rest : List U256}
    {mem : Memory} {w : World} (hs : SFunc.RunPrefix cert nd t_0e61_c10 endN)
    (hc : nd.start.context = ctx) (asUsdc : ctx.recipient = usdc)
    (hst : nd.start.state.stack =
      spender.toU256 :: ctx.caller.toU256 :: 0 :: amount :: spender.toU256 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w) :
    Returns F (fun mid => AllowanceStore F ctx.caller spender amount.toNat w mid.start.state.world) nd endN := by
  dsimp only [t_0e61_c10] at hs
  iterate 19 step_spine
  change Memory.ByteEq _ ((mem.write 0 (encodedMask &&& (encodedMask &&& ctx.caller.toU256)).toBytes).write
    32 (10 : U256).toBytes) at hm
  rw [twice_mask] at hm
  refine hashPair hs hc asUsdc hst hm hw
    (show _ = mapPre (addrWord ctx.caller) 10 from readMapping mem ctx.caller.toU256 10) ?_
  intro nx hs hc hst hm hw ownerHash
  iterate 16 step_spine
  let m := (mem.write 0 ctx.caller.toU256.toBytes).write 32 (10 : U256).toBytes
  change Memory.ByteEq _ ((m.write 0 (encodedMask &&& (encodedMask &&& spender.toU256)).toBytes).write
    32 (mapPre (addrWord ctx.caller) 10).keccak.toBytes) at hm
  rw [twice_mask] at hm
  refine hashPair hs hc asUsdc hst hm hw (allowanceInput m ctx.caller spender) ?_
  intro nx hs hc hst hm hw slotHash
  step_spine_all
  have size : (usdcAllowancePre ctx.caller spender).length = 64 := by
    exact mapPre_length spender _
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

/-- Every prefix satisfies the storage classification. An internal return supplies the
actual nested mapping write, including the amount supplied to the handler. -/
theorem v1Approve_prefix {F nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {ctx : CallContext} {spender : Address}
    {amount ret : U256} {rest : List U256} {mem : Memory} {w : World}
    (hs : SFunc.RunPrefix cert nd t_0d83_c10 endN)
    (loc : (⟨some F⟩ : SpineOrigin).At nd)
    (hc : nd.start.context = ctx) (asUsdc : ctx.recipient = usdc)
    (hst : nd.start.state.stack = amount :: spender.toU256 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w) :
    StoresToReturn (UsdcStoreKind F) nd endN ∧
      ∀ mid, endN = some mid → AllowanceStore F ctx.caller spender amount.toNat w mid.start.state.world := by
  suffices walk : Returns F (fun returned =>
      AllowanceStore F ctx.caller spender amount.toNat w returned.start.state.world) nd endN from
    walk loc
  dsimp only [t_0d83_c10] at hs
  step_spine_all
  refine exponent hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  step_spine_all
  refine cpsPre_branch hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_0d9d_c10] at hs
    step_spine_all
    exact reverted hs
  · intro nx _ hs hc hst hm hw
    dsimp only [t_0da1_c10] at hs
    step_spine_all
    refine exponent hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    step_spine_all
    refine cpsPre_branch hs hc hst hm hw ?_ ?_
    · intro nx _ hs hc hst hm hw
      dsimp only [t_0dfd_c10] at hs
      step_spine_all
      exact reverted hs
    · intro nx _ hs hc hst hm hw
      dsimp only [t_0e01_c10] at hs
      step_spine_all
      refine exponent hs hc hst hm hw ?_
      intro nx hs hc hst hm hw
      step_spine_all
      refine cpsPre_branch hs hc hst hm hw ?_ ?_
      · intro nx _ hs hc hst hm hw
        dsimp only [t_0e5d_c10] at hs
        step_spine_all
        exact reverted hs
      · intro nx _ hs hc hst hm hw
        exact approveStore hs hc asUsdc hst hm hw

end Blanc.V4.Usdc

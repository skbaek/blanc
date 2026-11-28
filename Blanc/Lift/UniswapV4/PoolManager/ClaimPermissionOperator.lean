import Blanc.Lift.UniswapV4.PoolManager.ClaimPermissionDecode
import Blanc.Lift.UniswapV4.PoolManager.ClaimPermissionHash
import Blanc.Uniswap.V4.Proof.ClaimPermissionSlot

/-! The deployed ERC-6909 operator body hashes and writes the caller's operator flag. -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Proof

def operatorFinalPre (ctx : CallContext) : Bytes :=
  mapPre (addrWord (permissionSpender ctx)) (hashSlot (operatorInnerPre ctx.caller) 0)

def operatorWriteOb (ctx : CallContext) : NodeOb :=
  permissionWriteOb [operatorInnerPre ctx.caller] (operatorFinalPre ctx)

private theorem operator_owner_pair (ctx : CallContext) :
    mapPre ctx.caller.toU256.toBytes (Bytes.toU256 [0x03]).toNat = operatorInnerPre ctx.caller :=
  rfl

private theorem operator_spender_pair (ctx : CallContext) :
    mapPre ((permissionAddressWord ctx).and mask160).toBytes (hashSlot (operatorInnerPre ctx.caller) 0) =
      operatorFinalPre ctx := by
  change mapPre (permissionAddressWord ctx &&& mask160).toBytes _ = _
  rw [mask160_and_toAddress_toU256]
  rfl

private theorem operator_body {nd : Frame.Run.Node} {ctx : CallContext} {flag : U256} {rest : List U256}
    {mem : Memory} {H : List Bytes}
    (hs : SFunc.RunSpine cert nd t_20c1_c220 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = permissionAddressWord ctx :: flag :: rest)
    (hm : nd.start.state.memory.ByteEq mem) :
    SpineSegH (operatorWriteOb ctx) (fun _ _ => False) H nd none := by
  dsimp only [t_20c1_c220] at hs
  step_clear_spine_all
  clear * - hs hc hst hm
  apply cpsH_keccak256 hs hc hst hm
  intro nd hs hc hst hm
  simp only [permissionMaskWord_eq, permissionZeroIndex, permissionWordIndex, permissionHashSize,
    permission_map_preimage, operator_owner_pair] at hst ⊢
  step_clear_spine_all
  clear * - hs hc hst hm
  apply cpsH_keccak256 hs hc hst hm
  intro nd hs hc hst hm
  simp only [permissionZeroIndex, permissionWordIndex, permissionHashSize, permission_map_preimage,
    permission_hash_toNat, operator_spender_pair] at hst ⊢
  step_clear_spine_all
  apply cpsH_sload hs hc hst hm
  intro nd _ hs hc hst hm
  step_clear_spine_all
  clear * - hs hst
  refine permission_sstore hs (by decide +kernel) ?_ ?_
  · rw [hst, List.headD_cons]
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    simp only [List.mem_append, List.mem_singleton]
    rcases hp with last | owner
    · exact Or.inr last
    · exact Or.inl (Or.inr owner)

private def operatorDecodeMask : List Bool := (List.range cert.prog.length).map (· == 126)

private theorem operatorDecodeMask_checked : entriesQuietH cert.prog operatorDecodeMask = true := by
  decide +kernel

/-- The selected operator branch writes only its exact operator slot. It has no child or
transient store, and hashes the owner and final operator input before returning. -/
theorem c220_permission_spine {nd : Frame.Run.Node} {ctx : CallContext} {stack : List U256}
    {mem : Memory} {H : List Bytes}
    (hs : SFunc.RunSpine cert nd t_207b_c220 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = stack) (hm : nd.start.state.memory.ByteEq mem) :
    SpineSegH (operatorWriteOb ctx) (fun _ _ => False) H nd none := by
  dsimp only [t_207b_c220] at hs
  step_clear_spine_all
  apply cpsH_branch hs hc hst hm
  · intro nd _ hs hc hst hm
    dsimp only [t_2081_c220] at hs
    step_clear_spine_all
    apply cpsH_branch hs hc hst hm
    · intro nd _ hs hc hst hm
      dsimp only [t_20ab_c220] at hs
      step_clear_spine_all
      refine cpsH_callNext operatorDecodeMask_checked (by decide +kernel) hs hc hst hm
        (Qk := fun _ mid => mid.start.state.stack = permissionAddressWord ctx :: stack ∧
          mid.start.state.memory.ByteEq mem) ?_ ?_
      · intro nd g mid found run context stk memEq
        obtain ⟨rfl⟩ := Option.some.inj (found.symm.trans (show cert.prog[126]? = some t_2d3f_c126 from rfl))
        exact operator_decode_rest run context stk memEq
      · intro _ nd _ _ _ _ _ _ hc ⟨hst, hm⟩ hs
        dsimp only [t_20b2_c220] at hs
        step_clear_spine_all
        apply cpsH_branch hs hc hst hm
        · intro nd _ hs hc hst hm
          exact operator_body hs hc hst hm
        · intro nd _ hs hc hst hm
          dsimp only [t_0330_c220] at hs
          step_clear_spine_all
          exact cpsH_last_revert hs
    · intro nd _ hs hc hst hm
      dsimp only [t_0330_c220] at hs
      step_clear_spine_all
      exact cpsH_last_revert hs
  · intro nd _ hs hc hst hm
    dsimp only [t_0330_c220] at hs
    step_clear_spine_all
    exact cpsH_last_revert hs

end Blanc.Lift.UniswapV4.PoolManager

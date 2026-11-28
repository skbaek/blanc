import Blanc.Lift.UniswapV4.PoolManager.ClaimPermissionDecode
import Blanc.Lift.UniswapV4.PoolManager.ClaimPermissionHash
import Blanc.Uniswap.V4.Proof.ClaimPermissionSlot

/-! The deployed ERC-6909 approval body hashes and writes the caller's allowance. -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Proof

def approveFinalPre (ctx : CallContext) : Bytes :=
  mapPre (approveIdWord ctx).toBytes (hashSlot (allowanceSpenderPre ctx.caller (permissionSpender ctx)) 0)

def approveWriteOb (ctx : CallContext) : NodeOb :=
  permissionWriteOb [allowanceOwnerPre ctx.caller, allowanceSpenderPre ctx.caller (permissionSpender ctx)]
    (approveFinalPre ctx)

private theorem approve_owner_pair (ctx : CallContext) :
    mapPre ctx.caller.toU256.toBytes (Bytes.toU256 [0x05]).toNat = allowanceOwnerPre ctx.caller :=
  rfl

private theorem approve_spender_pair (ctx : CallContext) :
    mapPre ((permissionAddressWord ctx).and mask160).toBytes (hashSlot (allowanceOwnerPre ctx.caller) 0) =
      allowanceSpenderPre ctx.caller (permissionSpender ctx) := by
  change mapPre (permissionAddressWord ctx &&& mask160).toBytes _ = _
  rw [mask160_and_toAddress_toU256]
  rfl

private theorem approve_body {nd : Frame.Run.Node} {ctx : CallContext} {rest : List U256}
    {mem : Memory} {H : List Bytes}
    (hs : SFunc.RunSpine cert nd t_2518_c217 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = calldataWord ctx.calldata 0x44 :: approveIdWord ctx ::
      permissionAddressWord ctx :: mask160 :: rest) (hm : nd.start.state.memory.ByteEq mem) :
    SpineSegH (approveWriteOb ctx) (fun _ _ => False) H nd none := by
  dsimp only [t_2518_c217] at hs
  step_clear_spine_all
  clear * - hs hc hst hm
  apply cpsH_keccak256 hs hc hst hm
  intro nd hs hc hst hm
  simp only [permissionZeroIndex, permissionWordIndex, permissionHashSize, permission_map_preimage, approve_owner_pair] at hst ⊢
  step_clear_spine_all
  clear * - hs hc hst hm
  apply cpsH_keccak256 hs hc hst hm
  intro nd hs hc hst hm
  simp only [permissionZeroIndex, permissionWordIndex, permissionHashSize, permission_map_preimage, permission_hash_toNat,
    approve_spender_pair] at hst ⊢
  step_clear_spine_all
  clear * - hs hc hst hm
  apply cpsH_keccak256 hs hc hst hm
  intro nd hs hc hst hm
  simp only [permissionZeroIndex, permissionWordIndex, permissionHashSize, permission_map_preimage, permission_hash_toNat] at hst ⊢
  change SpineSegH (approveWriteOb ctx) (fun _ _ => False)
    (H ++ [allowanceOwnerPre ctx.caller] ++ [allowanceSpenderPre ctx.caller (permissionSpender ctx)] ++
      [approveFinalPre ctx]) nd none
  refine permission_sstore hs (by decide +kernel) ?_ ?_
  · rw [hst, List.headD_cons]
    rfl
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    simp only [List.mem_append, List.mem_singleton]
    rcases hp with last | owner | spender
    · exact Or.inr last
    · exact Or.inl (Or.inl (Or.inr owner))
    · exact Or.inl (Or.inr spender)

private def approveDecodeMask : List Bool := (List.range cert.prog.length).map (· == 122)

private theorem approveDecodeMask_checked : entriesQuietH cert.prog approveDecodeMask = true := by
  decide +kernel

/-- The selected approval branch writes only its exact allowance slot. It has no child or
transient store, and hashes the owner, spender, and final id input before returning. -/
theorem c217_permission_spine {nd : Frame.Run.Node} {ctx : CallContext} {stack : List U256}
    {mem : Memory} {H : List Bytes}
    (hs : SFunc.RunSpine cert nd t_24f5_c217 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = stack) (hm : nd.start.state.memory.ByteEq mem) :
    SpineSegH (approveWriteOb ctx) (fun _ _ => False) H nd none := by
  dsimp only [t_24f5_c217] at hs
  step_clear_spine_all
  apply cpsH_branch hs hc hst hm
  · intro nd _ hs hc hst hm
    dsimp only [t_24fb_c217] at hs
    step_clear_spine_all
    rw [permissionMaskWord_eq] at hst
    refine cpsH_callNext approveDecodeMask_checked (by decide +kernel) hs hc hst hm
      (Qk := fun _ mid => mid.start.state.stack = calldataWord ctx.calldata 0x44 :: approveIdWord ctx ::
        permissionAddressWord ctx :: mask160 :: stack ∧ mid.start.state.memory.ByteEq mem) ?_ ?_
    · intro nd g mid found run context stk memEq
      obtain ⟨rfl⟩ := Option.some.inj (found.symm.trans (show cert.prog[122]? = some t_2d85_c122 from rfl))
      exact approve_decode_rest run context stk memEq
    · intro _ nd _ _ _ _ _ _ hc ⟨hst, hm⟩ hs
      exact approve_body hs hc hst hm
  · intro nd _ hs hc hst hm
    dsimp only [t_0330_c217] at hs
    step_clear_spine_all
    exact cpsH_last_revert hs

end Blanc.Lift.UniswapV4.PoolManager

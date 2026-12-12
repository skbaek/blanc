import Blanc.Composition.Uniswap.V4.Usdc.V2Roles
import Blanc.Composition.Uniswap.V4.Usdc.V1Admin

/-! # Administrative store classification from the actual USDC frame hashes -/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.Lift.Keys Blanc.V4.Headline

variable {F x : Frame.Run.Node} {codes : UsdcCodes} {fork : Fork} {v : UsdcVersion}

/-- The symbolic checker's preimages occur in this implementation frame's
history, under the USDC recipient. -/
theorem frameHashSeen (asUsdc : RunsAs usdc F.start.context = true) {pre : Bytes}
    (seen : pre ∈ (Frame.Run.spine F.run).flatMap nodePre) : (pre, 0) ∈ usdcFrameRefs F := by
  obtain ⟨n, mem, hash⟩ := List.mem_flatMap.mp seen
  have recipient : RunsAs usdc n.start.context = true := by
    rw [spine_context F.run n mem]
    exact asUsdc
  have hashed : pre ∈ hashedBy usdc (did F.run) := by
    refine List.mem_filterMap.mpr
      ⟨.step n.start, mem_everywhere (spine_step_mem_did F.run n mem), ?_⟩
    change (if RunsAs usdc n.start.context = true then hashInput? n.start else none) = _
    rw [ite_eq_left recipient]
    unfold nodePre opPre at hash
    unfold hashInput? Frame.Running.getOp
    change (match n.start.context.code.getOp n.start.pc, n.start.state.stack with
      | some (.next (.plain .keccak256)), i :: sz :: _ =>
        some (n.start.state.memory.read i.toNat sz.toNat).1
      | _, _ => none) = _
    split at hash
    · rename_i _ _ _ op stack
      rw [op, stack]
      exact congrArg some (List.mem_singleton.mp hash).symm
    · cases hash
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (f := (·, 0)) hashed))

/-- A two-word hash in the storage analysis names the same mapping entry
as the frame's storage model, including its actual preimage. -/
theorem frameMapping (asUsdc : RunsAs usdc F.start.context = true) {key b : U256}
    (seen : key.toBytes ++ b.toBytes ∈ (Frame.Run.spine F.run).flatMap nodePre)
    (store : SStoreKey x = keccakTwoWords key b) :
    UsdcStoreKind F x ∧ (mapPre key.toBytes b.toNat, 0) ∈ usdcFrameRefs F ∧
      (SStoreKey x).toNat = hashSlot (mapPre key.toBytes b.toNat) 0 := by
  let pre := mapPre key.toBytes b.toNat
  have eq : pre = key.toBytes ++ b.toBytes := by
    unfold pre mapPre wordOf
    rw [toU256_toNat]
  have used : (pre, 0) ∈ usdcFrameRefs F := frameHashSeen asUsdc (eq.symm ▸ seen)
  have size : pre.length = 64 := by
    rw [eq, List.length_append, U256.length_toBytes, U256.length_toBytes]
  have address : (SStoreKey x).toNat = hashSlot pre 0 := by
    rw [store, hashSlot_zero, eq]
    rfl
  exact ⟨.mapping pre size used address, used, address⟩

private theorem roleStore (asUsdc : RunsAs usdc F.start.context = true)
    (accepted : Accepted F roleKey x) :
    UsdcStoreKind F x ∧
      (V1AdminKey F x ∨ ((SStoreKey x).toNat < usdcPlainSlots ∧ (SStoreKey x).toNat ≠ 11)) := by
  obtain ⟨v, ok, hit⟩ := accepted
  unfold roleKey at ok
  split at ok
  · rename_i k
    change SStoreKey x = k at hit
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    have small : (SStoreKey x).toNat < usdcPlainSlots := by
      rw [hit]
      unfold usdcPlainSlots
      omega
    refine ⟨.plain small ?_ ?_, .inr ⟨small, by rw [hit]; omega⟩⟩
    · rw [hit]
      intro eq
      omega
    · simp only [hit, usdcStringSlots, List.mem_cons, List.not_mem_nil, or_false]
      intro mem
      omega
  · rename_i a b d
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, List.mem_cons,
      List.not_mem_nil, or_false] at ok
    obtain ⟨rfl, bases⟩ := ok
    rw [SVal.Matches] at hit
    obtain ⟨key, slot, _, atBase, seen, store⟩ := hit
    change slot = b at atBase
    subst slot
    rw [U256.add_zero] at store
    obtain ⟨kind, used, address⟩ := frameMapping asUsdc seen store
    exact ⟨kind, .inl (.mapping key b.toNat
      (by unfold usdcPlainSlots; omega) (by omega) used address)⟩
  · cases ok

/-- All role stores preserve the proxy wiring and initializer invariants. -/
theorem RoleFrame.kinds (roles : RoleFrame F) (frame : UsdcRuns codes v fork F) :
    SpineSStoreP F (UsdcStoreKind F) :=
  fun x mem st => (roleStore frame.runsAs (roles.writes x mem st)).1

/-- Both the raw and masked ledger and each watched allowance are covered
by `AdminFrame.ledger` and `AdminFrame.allowance`. -/
theorem RoleFrame.admin (roles : RoleFrame F) (frame : UsdcRuns codes v fork F) :
    AdminFrame F :=
  ⟨roles.internal, fun x mem st => (roleStore frame.runsAs (roles.writes x mem st)).2⟩

end Blanc.V4.Usdc

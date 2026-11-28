import Blanc.Lift.UniswapV4.PoolManager.ClearDispatchSpine
import Blanc.Lift.UniswapV4.PoolManager.ClearDelta
import Blanc.Lift.UniswapV4.PoolManager.LayoutBridge

/-! The typed storage-write and hash obligations shared by the ERC-6909 permission bodies. -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

/-- The exact path of mapping preimages used by a permission write, with the final word at offset
zero. A finishing node has seen every preimage, and the path never opens a child or writes transient
storage. -/
def permissionWriteOb (parents : List Bytes) (final : Bytes) : NodeOb where
  sstore := fun H w => (SStoreKey w).toNat = hashSlot final 0 ∧ ∀ p ∈ final :: parents, p ∈ H
  tstore := fun _ _ => False
  call := fun _ _ => False
  finish := fun H _ => ∀ p ∈ final :: parents, p ∈ H

private def permissionTail : SFunc → Bool
  | .next op rest => OpQuietH (some (.next op)) && permissionTail rest
  | .last .return_ => true
  | _ => false

private theorem permission_tail {n : Frame.Run.Node} {H : List Bytes} {f : SFunc}
    {parents : List Bytes} {final : Bytes}
    (run : SFunc.RunSpine cert n f none) (check : permissionTail f = true)
    (known : ∀ p ∈ final :: parents, p ∈ H) :
    SpineHist (permissionWriteOb parents final) H n := by
  induction f generalizing n with
  | next op f ih =>
    obtain ⟨quiet, tail⟩ := Bool.and_eq_true_iff.mp check
    cases run with
    | next hop _ next _ rest =>
      exact spineHist_cons_quiet next (by rw [hop]; exact quiet) (ih rest tail)
  | last op =>
    cases run with
    | last hop _ next _ =>
      have decodes : n.start.context.code.getOp n.start.pc = some (.halt op) := hop
      unfold SpineHist
      rw [spine_of_parentNext_none next]
      refine ⟨⟨fun hs => ?_, fun ht => ?_, fun hc => ?_, fun _ => known⟩, trivial⟩
      · rw [hs.1] at decodes
        cases decodes
      · rw [show n.start.context.code.getOp n.start.pc = _ from ht] at decodes
        cases decodes
      · obtain ⟨msg, hmsg⟩ := isCallNode_getOp hc
        rw [hmsg] at decodes
        cases decodes
  | _ => cases check

theorem permissionMaskWord_eq :
    Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] = mask160 :=
  rfl

theorem permissionZeroIndex : (Bytes.toU256 []).toNat = 0 := rfl
theorem permissionWordIndex : (Bytes.toU256 [0x20]).toNat = 32 := rfl
theorem permissionHashSize : (Bytes.toU256 [0x40]).toNat = 64 := rfl

theorem permission_hash_toNat (pre : Bytes) : (keccakBytes pre).toNat = hashSlot pre 0 := by
  unfold hashSlot keccakN
  rw [Nat.add_zero, Nat.mod_eq_of_lt (U256.toNat_lt _)]
  rfl

theorem permission_map_preimage (mem : Memory) (key base : U256) :
    (((mem.write 0 key.toBytes).write 32 base.toBytes).read 0 64).1 =
      mapPre key.toBytes base.toNat := by
  rw [clear_delta_preimage, mapPre, wordOf_toNat]

/-- The actual store has the key given by the hash of the recorded final mapping input. A checked
linear tail reaches the return without any further writes or hashes. -/
theorem permission_sstore {nd : Frame.Run.Node} {f : SFunc} {H : List Bytes}
    {parents : List Bytes} {final : Bytes}
    (run : SFunc.RunSpine cert nd (.next (.plain .sstore) f) none) (check : permissionTail f = true)
    (key : nd.start.state.stack.headD 0 = keccakBytes final)
    (known : ∀ p ∈ final :: parents, p ∈ H) :
    SpineSegH (permissionWriteOb parents final) (fun _ _ => False) H nd none := by
  cases run with
  | next hop _ next _ tail =>
    refine ⟨H, fun _ => spineHist_cons next ⟨fun _ => ?_, fun ht => ?_, fun hc => ?_, fun hf => ?_⟩
      ?_, fun _ h => by cases h⟩
    · exact ⟨(congrArg U256.toNat key).trans (permission_hash_toNat final), known⟩
    · have eq : nd.start.context.code.getOp nd.start.pc = _ := ht
      rw [hop] at eq
      cases eq
    · obtain ⟨msg, eq⟩ := isCallNode_getOp hc
      rw [hop] at eq
      cases eq
    · obtain ⟨halt, eq⟩ := isFinishNode_getOp hf
      rw [hop] at eq
      cases eq
    · rw [nodeHash_of_ne (by rw [hop]; intro eq; cases eq), List.append_nil]
      exact permission_tail tail check known

end Blanc.Lift.UniswapV4.PoolManager

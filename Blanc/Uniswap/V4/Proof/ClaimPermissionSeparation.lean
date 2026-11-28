import Blanc.Uniswap.V4.Proof.ClaimPermissionSlot
import Blanc.Uniswap.V4.Proof.SolvencyTransport

/-! The permission mapping namespaces are disjoint from pool records, claims and protocol fees. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain

private inductive PermissionParent (S : List Bytes) : Bytes → Prop where
  | operator (owner : Address) (seen : operatorInnerPre owner ∈ S) : PermissionParent S (operatorInnerPre owner)
  | allowance (owner spender : Address) (root : allowanceOwnerPre owner ∈ S)
      (seen : allowanceSpenderPre owner spender ∈ S) : PermissionParent S (allowanceSpenderPre owner spender)

private theorem PermissionParent.mem {S : List Bytes} {p : Bytes} (parent : PermissionParent S p) : p ∈ S := by
  cases parent <;> assumption

private theorem PermissionParent.ne_claim {S : List Bytes} {p : Bytes} (parent : PermissionParent S p)
    (apart : PreApart (S ++ constantPres)) (h : Address) : p ≠ claimInnerPre h := by
  intro eq
  cases parent with
  | operator owner _ =>
    have : (3 : Nat) = 4 := mapPre_base_eq (U256.length_toBytes _) (U256.length_toBytes _) (by decide) (by decide) eq
    omega
  | allowance owner spender root _ =>
    have slot : hashSlot (allowanceOwnerPre owner) 0 = 4 :=
      mapPre_base_eq (U256.length_toBytes _) (U256.length_toBytes _) (hashSlot_lt _ _) (by decide) eq
    exact apart.2 _ (List.mem_append_left _ root) _ (mem_slotOffsets (by decide)) 4 (by decide) slot

private theorem ClaimPermissionSlot.separate {S : List Bytes} (apart : PreApart (S ++ constantPres))
    {w : Bytes} (width : w.length = 32) {base : Nat} (bound : base < 2 ^ 256)
    (record : mapPre w base ∈ S) {j : Nat} (offset : j < 8)
    (disjoint : ∀ p, PermissionParent S p → hashSlot p 0 ≠ base) :
    ¬ ClaimPermissionSlot S (hashSlot (mapPre w base) j) := by
  have branch (p : Bytes) (parent : PermissionParent S p) (index : U256)
      (seen : mapPre index.toBytes (hashSlot p 0) ∈ S)
      (e : hashSlot (mapPre index.toBytes (hashSlot p 0)) 0 = hashSlot (mapPre w base) j) : False := by
    have same := (apart.1 _ (List.mem_append_left _ seen) _ (List.mem_append_left _ record)
      _ (mem_slotOffsets (by decide)) _ (mem_slotOffsets offset) e).1
    exact disjoint p parent (mapPre_base_eq (U256.length_toBytes _) width (hashSlot_lt _ _) bound same)
  intro slot
  generalize eq : hashSlot (mapPre w base) j = k at slot
  cases slot with
  | operator owner index root seen => exact branch _ (.operator owner root) index seen eq.symm
  | allowance owner spender index root middle seen => exact branch _ (.allowance owner spender root middle) index seen eq.symm

/-- A permission word cannot be a tracked record in a top-level Solidity mapping. -/
theorem ClaimPermissionSlot.not_plain_mapping {S : List Bytes} (apart : PreApart (S ++ constantPres))
    {w : Bytes} (width : w.length = 32) {base : Nat} (small : base < plainSlots)
    (record : mapPre w base ∈ S) {j : Nat} (offset : j < 8) : ¬ ClaimPermissionSlot S (hashSlot (mapPre w base) j) :=
  separate apart width (lt_trans small (by decide)) record offset fun p parent =>
    apart.2 p (List.mem_append_left _ parent.mem) 0 (mem_slotOffsets (by decide)) base small

/-- A claim's inner record has a different mapping base from either permission parent. -/
theorem ClaimPermissionSlot.not_claim {S : List Bytes} (apart : PreApart (S ++ constantPres))
    {h c : Address} (holder : claimInnerPre h ∈ S) (record : claimOuterPre h c ∈ S) {j : Nat} (offset : j < 8) :
    ¬ ClaimPermissionSlot S (hashSlot (claimOuterPre h c) j) := by
  unfold claimOuterPre at record ⊢
  rw [← hashSlot_zero_eq_keccakN] at record ⊢
  apply separate apart (U256.length_toBytes _) (hashSlot_lt _ _) record offset
  intro p parent eq
  exact parent.ne_claim apart h (apart.1 _ (List.mem_append_left _ parent.mem) _ (List.mem_append_left _ holder)
    _ (mem_slotOffsets (by decide)) _ (mem_slotOffsets (by decide)) eq).1

/-- A pool's tick, bitmap or position mapping starts at a positive offset of a tracked pool base. -/
theorem ClaimPermissionSlot.not_pool_mapping {S : List Bytes} (apart : PreApart (S ++ constantPres))
    {key : PoolKey} (pool : poolPre key ∈ S) {lane : Nat} (positive : 0 < lane) (small : lane < 8)
    {w : Bytes} (width : w.length = 32) (record : mapPre w ((poolBase key + lane) % 2 ^ 256) ∈ S)
    {j : Nat} (offset : j < 8) : ¬ ClaimPermissionSlot S (hashSlot (mapPre w ((poolBase key + lane) % 2 ^ 256)) j) := by
  rw [poolBase_add] at record ⊢
  apply separate apart width (hashSlot_lt _ _) record offset
  intro p parent eq
  have same := (apart.1 _ (List.mem_append_left _ parent.mem) _ (List.mem_append_left _ pool)
    _ (mem_slotOffsets (by decide)) _ (mem_slotOffsets small) eq).2
  omega

end Blanc.V4.Proof

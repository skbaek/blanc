import Blanc.Composition.Uniswap.V4.Usdc.TraceSlots
import Blanc.Composition.Uniswap.V4.Usdc.V2ApprovalFrame
import Blanc.Composition.Uniswap.V4.Usdc.V2AuthorizationStores
import Blanc.Composition.Uniswap.V4.Usdc.V2GrantOwner

/-! # Manager allowances on the USDC trace

Each manager allowance is compared against preimages observed on the trace.
For nested keys the inner and outer observations identify the root and both
addresses. -/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.BinaryDispatch
  Blanc.Lift.Keys Blanc.V4.Headline Authorization
open Blanc.V4.Proof (mapPre_base_eq)
open Blanc.Lift.UniswapV4.PoolManager (mask160 mask160_and_toAddress_toU256)

variable {hist : History} {run : List Item} {r spender owner other : Address}
  {F x : Frame.Run.Node} {act : Action}

private theorem managerOwner_mem :
    mapPre (addrWord manager) 10 ∈ keys hist run r spender :=
  List.mem_append_right _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self))

private theorem managerAllowance_mem :
    usdcAllowancePre manager spender ∈ keys hist run r spender :=
  List.mem_append_right _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ List.mem_cons_self)))

private theorem observedMapping_mem (t : Tracks hist run F) {key : Bytes} {base : Nat}
    (width : key.length = 32) (seen : (mapPre key base, 0) ∈ usdcFrameRefs F) :
    mapPre key base ∈ keys hist run r spender :=
  List.mem_append_left _ (t.seen (by rw [mapPre, List.length_append, width, wordOf,
    U256.length_toBytes]) seen)

variable (apart : UsdcSlotsApart hist run r) (t : Tracks hist run F)
include apart

theorem allowance_plain {slot : Nat} (small : slot < usdcPlainSlots) :
    hashSlot (usdcAllowancePre manager spender) 0 ≠ slot :=
  outside apart (managerAllowance_mem (spender := spender)) small

include t

theorem allowance_smallMapping {key : Bytes} {base : Nat} (width : key.length = 32)
    (small : base < usdcPlainSlots) (seen : (mapPre key base, 0) ∈ usdcFrameRefs F) :
    hashSlot (usdcAllowancePre manager spender) 0 ≠ hashSlot (mapPre key base) 0 := by
  intro eq
  have outer := same apart (managerAllowance_mem (spender := spender))
    (observedMapping_mem t width seen) eq
  exact outside apart (managerOwner_mem (spender := spender)) small
    (mapPre_base_eq (addrWord_length spender) width (Nat.mod_lt _ (by decide))
      (lt_trans small (by decide)) outer)

/-- A shared storage key forces equality of the inner and outer preimages. -/
theorem allowance_nested_pre_eq {key ownerKey : Bytes} {root : Nat}
    (width : key.length = 32) (ownerWidth : ownerKey.length = 32)
    (ownerSeen : (mapPre ownerKey root, 0) ∈ usdcFrameRefs F)
    (slotSeen : (mapPre key (hashSlot (mapPre ownerKey root) 0), 0) ∈ usdcFrameRefs F)
    (eq : hashSlot (usdcAllowancePre manager spender) 0 =
      hashSlot (mapPre key (hashSlot (mapPre ownerKey root) 0)) 0) :
    mapPre (addrWord manager) 10 = mapPre ownerKey root ∧
      usdcAllowancePre manager spender = mapPre key (hashSlot (mapPre ownerKey root) 0) := by
  have outer := same apart (managerAllowance_mem (spender := spender))
    (observedMapping_mem t width slotSeen) eq
  have base := mapPre_base_eq (addrWord_length spender) width
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) outer
  exact ⟨same apart (managerOwner_mem (spender := spender))
    (observedMapping_mem t ownerWidth ownerSeen) base, outer⟩

/-- An observed nested mapping under a different word-sized root spares every
manager allowance. In particular, this applies to the replay table at 16. -/
theorem allowance_nested_ne {key ownerKey : Bytes} {root : Nat}
    (width : key.length = 32) (ownerWidth : ownerKey.length = 32)
    (bound : root < 2 ^ 256) (different : root ≠ 10)
    (ownerSeen : (mapPre ownerKey root, 0) ∈ usdcFrameRefs F)
    (slotSeen : (mapPre key (hashSlot (mapPre ownerKey root) 0), 0) ∈ usdcFrameRefs F) :
    hashSlot (usdcAllowancePre manager spender) 0 ≠
      hashSlot (mapPre key (hashSlot (mapPre ownerKey root) 0)) 0 := by
  intro eq
  have inner := (allowance_nested_pre_eq apart t width ownerWidth ownerSeen slotSeen eq).1
  exact different (mapPre_base_eq (addrWord_length manager) ownerWidth (by decide) bound inner).symm

theorem allowance_identifies (path : AllowancePath F owner other)
    (eq : hashSlot (usdcAllowancePre manager spender) 0 =
      hashSlot (usdcAllowancePre owner other) 0) :
    manager = owner ∧ spender = other := by
  obtain ⟨inner, outer⟩ := allowance_nested_pre_eq apart t (addrWord_length other)
    (addrWord_length owner) path.ownerSeen path.slotSeen eq
  exact ⟨mapPre_addr_eq inner, mapPre_addr_eq outer⟩

/-- The store uses a key distinct from every manager allowance. -/
def AllowanceSpared (x : Frame.Run.Node) : Prop :=
  ∀ spender, hashSlot (usdcAllowancePre manager spender) 0 ≠ (SStoreKey x).toNat

theorem adminAllowanceSpared (writes : AdminFrame F) :
    SpineSStoreP F AllowanceSpared := by
  intro x mem st spender
  rcases writes.stores x mem st with kind | ⟨small, _⟩
  · cases kind with
    | plain below => exact allowance_plain apart (lt_trans below (by decide))
    | mapping key base small _ seen eq =>
      rw [eq]
      exact allowance_smallMapping apart t (U256.length_toBytes key) small seen
  · exact allowance_plain apart small

theorem approvalAllowanceSpared (writes : AllowanceWrites F owner) (different : owner ≠ manager) :
    SpineSStoreP F AllowanceSpared := by
  intro x mem st spender eq
  obtain ⟨other, path, key⟩ := writes x mem st
  exact different (allowance_identifies apart t path (eq.trans key)).1.symm

/-- The cancellation and payment paths write only replay markers or balances. -/
theorem signedAllowanceSpared (noGrant : act ≠ .grant) (path : Authorization.Path F x act) :
    AllowanceSpared x := by
  intro spender
  obtain ⟨key, base, _, seen, eq, kind⟩ := path
  rw [eq]
  rcases kind with ⟨_, rfl⟩ | ⟨grant, _⟩ | ⟨owner, root, kind, inner, rfl⟩
  · exact allowance_smallMapping apart t (U256.length_toBytes key) (by decide) seen
  · exact (noGrant grant).elim
  · rcases kind with rfl | ⟨grant, _⟩
    · exact allowance_nested_ne apart t (U256.length_toBytes key) (U256.length_toBytes owner)
        (by decide) (by decide) inner seen
    · exact (noGrant grant).elim

private theorem grantAllowanceOwner (asUsdc : RunsAs usdc F.start.context = true)
    (accepted : AcceptedAt (calldataWord F.start.context 4) F Grant.key x)
    (eq : hashSlot (usdcAllowancePre manager spender) 0 = (SStoreKey x).toNat) :
    manager = Grant.owner F := by
  obtain ⟨shape, ok, hit⟩ := accepted
  unfold Grant.key at ok
  split at ok
  · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨rfl, rfl⟩, kind⟩ := ok
    simp only [SVal.Matches, U256.add_zero] at hit
    obtain ⟨key, slot, _, ⟨who, base, arg, fixed, inner, address⟩, outer, store⟩ := hit
    subst slot
    obtain ⟨_, slotSeen, storeEq⟩ := frameMapping asUsdc outer store
    have ownerSeen : (mapPre who.toBytes base.toNat, 0) ∈ usdcFrameRefs F := by
      unfold mapPre wordOf
      rw [toU256_toNat]
      exact frameHashSeen asUsdc inner
    have baseEq : (keccakTwoWords who base).toNat = hashSlot (mapPre who.toBytes base.toNat) 0 := by
      rw [hashSlot_zero, mapPre, wordOf, toU256_toNat]
      rfl
    rw [baseEq] at slotSeen storeEq
    have pre := (allowance_nested_pre_eq apart t (U256.length_toBytes key)
      (U256.length_toBytes who) ownerSeen slotSeen (eq.trans storeEq)).1
    rcases kind with rfl | ⟨rfl, rfl⟩
    · have ten := mapPre_base_eq (addrWord_length manager) (U256.length_toBytes who)
        (by decide) (U256.toNat_lt _) pre
      rw [fixed] at ten
      cases ten
    · simp only [Grant.ownerWord, SVal.Matches, U256.add_zero] at arg
      obtain ⟨_, ⟨_, rfl, rfl⟩, rfl⟩ := arg
      rw [show Nat.toU256 (2 ^ 160 - 1) = mask160 from rfl, mask160_and_toAddress_toU256,
        mask160_and_toAddress_toU256, toAddress_toU256, fixed] at pre
      exact mapPre_addr_eq pre
  · simp only [Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    simp only [SVal.Matches, U256.add_zero] at hit
    obtain ⟨key, _, _, fixed, outer, store⟩ := hit
    obtain ⟨_, seen, storeEq⟩ := frameMapping asUsdc outer store
    rw [fixed] at seen storeEq
    exact (allowance_smallMapping apart t (U256.length_toBytes key) (by decide) seen
      (eq.trans storeEq)).elim
  · cases ok

theorem grantAllowanceSpared (asUsdc : RunsAs usdc F.start.context = true)
    (writes : Grant.Writes F) (different : Grant.owner F ≠ manager) :
    SpineSStoreP F AllowanceSpared :=
  fun x mem st _ eq => different (grantAllowanceOwner apart t asUsdc (writes x mem st) eq).symm

end Blanc.V4.Usdc.Trace

import Blanc.Lift.StepFacts
import Blanc.Composition.Uniswap.V4.Usdc.FrameInterface

/-! # Storage reads across the long-string stores of a USDC initializer -/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Headline

/-- A word in the tail of an initializer string, at either end of this frame, is among
the slot references covered by the per-frame separation premise. -/
theorem stringTail_mem_frameRefs {F : Frame.Run.Node} {w : World} {p i : Nat}
    (endpoint : w = F.start.state.world ∨ exitWorld? F.exit = some w)
    (field : p ∈ usdcStringSlots) (index : i < tailWords (sload usdc w p)) :
    (wordOf p, i) ∈ usdcFrameRefs F := by
  have tail : (wordOf p, i) ∈ usdcStringTails w :=
    List.mem_flatMap.mpr ⟨p, field, List.mem_map.mpr ⟨i, List.mem_range.mpr index, rfl⟩⟩
  rcases endpoint with rfl | finish
  · exact List.mem_append_left _ (List.mem_append_right _ tail)
  · unfold usdcFrameRefs
    rw [finish]
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨w, by simp only [Option.toList_some,
      List.mem_singleton], tail⟩)

private theorem stringTail_read_other {p i : Nat} {ctx : CallContext} {s s' : Frame.State}
    {key value : U256} {rest : List U256}
    (recipient : ctx.recipient = usdc) (keyRead : key.toNat = hashSlot (wordOf p) i)
    (stack : s.stack = key :: value :: rest) (run : NextOp.Run ctx s (.plain .sstore) s')
    (n : Nat) (bound : n < 2 ^ 256) (different : n ≠ hashSlot (wordOf p) i) :
    sload usdc s'.world n = sload usdc s.world n := by
  obtain ⟨_, _, _, _, other, _, _⟩ := step_sstore_world stack run
  rw [recipient] at other
  have distinct : n.toU256 ≠ key := by
    intro eq
    exact different (by simpa only [U256.toNat_toU256_of_lt bound, keyRead] using congrArg U256.toNat eq)
  unfold sload
  rw [other _ distinct]

/-- An executed store in an old or new long-string tail preserves every plain field, and
every watched hash with a preimage distinct from the string slot's encoding. -/
theorem stringTail_store_preserves {F : Frame.Run.Node} {w : World} {p i : Nat}
    {watched : List (Bytes × Nat)} (apart : UsdcFrameApart F watched)
    (endpoint : w = F.start.state.world ∨ exitWorld? F.exit = some w)
    (field : p ∈ usdcStringSlots) (index : i < tailWords (sload usdc w p))
    {ctx : CallContext} {s s' : Frame.State} {key value : U256} {rest : List U256}
    (recipient : ctx.recipient = usdc) (keyRead : key.toNat = hashSlot (wordOf p) i)
    (stack : s.stack = key :: value :: rest) (run : NextOp.Run ctx s (.plain .sstore) s') :
    (∀ n < usdcPlainSlots, sload usdc s'.world n = sload usdc s.world n) ∧
    (∀ ref ∈ watched, ref.1 ≠ wordOf p →
      sload usdc s'.world (hashSlot ref.1 ref.2) = sload usdc s.world (hashSlot ref.1 ref.2)) := by
  have tail := stringTail_mem_frameRefs endpoint field index
  have listed := List.mem_append_left watched tail
  have keep := stringTail_read_other recipient keyRead stack run
  constructor
  · intro n hn
    exact keep n (lt_trans hn (by decide : usdcPlainSlots < 2 ^ 256))
      (Ne.symm (apart.2 _ listed n hn))
  · intro ref hRef distinct
    apply keep _ (Nat.mod_lt _ (by decide))
    intro eq
    apply distinct
    exact congrArg Prod.fst (apart.1 _ (List.mem_append_right _ hRef) _ listed eq)

/-- The two storage head encodings produced by Solidity's short and long string writes. -/
theorem stringWordOk_short (high length : Nat) (short : length < 32) :
    StringWordOk (high * 256 + 2 * length) := by
  left
  constructor <;> omega

theorem stringWordOk_long (length : Nat) (long : 32 ≤ length) :
    StringWordOk (2 * length + 1) := by
  right
  constructor <;> omega


/-- The hashed names used in the separation premise designate the two actual proxy slots. -/
theorem usdcWiringSlots :
    hashSlot usdcImplSlotName 0 = usdcImplSlot ∧ hashSlot usdcAdminSlotName 0 = usdcAdminSlot := by
  decide +kernel

/-- The three string bases leave a full tail's worth of space before wraparound and avoid
the two proxy slots. This is an arithmetic property of the deployed layout. -/
private theorem stringBases :
    ∀ p ∈ usdcStringSlots,
      let b := keccakN (wordOf p)
      usdcPlainSlots ≤ b ∧ b + 2 ^ 250 ≤ 2 ^ 256 ∧
      (b + 2 ^ 250 ≤ usdcImplSlot ∨ usdcImplSlot < b) ∧
      (b + 2 ^ 250 ≤ usdcAdminSlot ∨ usdcAdminSlot < b) := by
  decide +kernel

/-- The largest possible storage string fits above each string base. -/
theorem stringTail_room {p : Nat} (field : p ∈ usdcStringSlots) :
    keccakN (wordOf p) + 2 ^ 250 ≤ 2 ^ 256 :=
  (stringBases p field).2.1

/-- A 256-bit string header describes at most 2^250 words. Even in a frame that later
reverts, none of these words can be a plain field or a proxy slot. -/
theorem stringTail_slot_bounds {p i : Nat} (field : p ∈ usdcStringSlots)
    {header : U256} (index : i < tailWords header.toNat) :
    usdcPlainSlots ≤ hashSlot (wordOf p) i ∧
      hashSlot (wordOf p) i ≠ usdcImplSlot ∧ hashSlot (wordOf p) i ≠ usdcAdminSlot := by
  have small : i < 2 ^ 250 := by
    have bound := U256.toNat_lt header
    unfold tailWords at index
    split at index <;> omega
  obtain ⟨plain, wrap, impl, admin⟩ := stringBases p field
  unfold hashSlot
  rw [Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega, by omega, by omega⟩

/-- A store to a string tail leaves the initializer fields and both proxy slots unchanged.
No terminal frame or storage separation hypothesis is needed for these six fixed words. -/
theorem stringTail_store_keeps_wiring {p i : Nat} {header : U256}
    (field : p ∈ usdcStringSlots) (index : i < tailWords header.toNat)
    {ctx : CallContext} {s s' : Frame.State} {key value : U256} {rest : List U256}
    (recipient : ctx.recipient = usdc) (keyRead : key.toNat = hashSlot (wordOf p) i)
    (stack : s.stack = key :: value :: rest) (run : NextOp.Run ctx s (.plain .sstore) s')
    (formed : UsdcFrameWellFormed s.world) :
    UsdcFrameWellFormed s'.world ∧
      sload usdc s'.world usdcImplSlot = sload usdc s.world usdcImplSlot ∧
      sload usdc s'.world usdcAdminSlot = sload usdc s.world usdcAdminSlot := by
  obtain ⟨plain, impl, admin⟩ := stringTail_slot_bounds field index
  have fixed (n : Nat) (h : n < usdcPlainSlots) :=
    stringTail_read_other recipient keyRead stack run
      n (lt_trans h (by decide : usdcPlainSlots < 2 ^ 256)) (Nat.ne_of_lt (lt_of_lt_of_le h plain))
  refine ⟨?_, stringTail_read_other recipient keyRead stack run _ (by decide) impl.symm,
    stringTail_read_other recipient keyRead stack run _ (by decide) admin.symm⟩
  unfold UsdcFrameWellFormed at formed ⊢
  rwa [fixed 8 (by decide), fixed 4 (by decide), fixed 5 (by decide), fixed 7 (by decide)]

end Blanc.V4.Usdc

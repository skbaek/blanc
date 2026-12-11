import Blanc.Lift.StepFacts
import Blanc.Uniswap.V4.Usdc.FrameInterface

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
  obtain ⟨_, _, _, _, other, _, _⟩ := step_sstore_world stack run
  rw [recipient] at other
  have keep (n : Nat) (bound : n < 2 ^ 256) (different : n ≠ hashSlot (wordOf p) i) :
      sload usdc s'.world n = sload usdc s.world n := by
    have distinct : n.toU256 ≠ key := by
      intro eq
      exact different (by simpa only [U256.toNat_toU256_of_lt bound, keyRead] using congrArg U256.toNat eq)
    unfold sload
    rw [other _ distinct]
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

end Blanc.V4.Usdc

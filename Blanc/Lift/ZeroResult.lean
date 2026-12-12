import Blanc.Lift.MemFacts
import Jaune.WordFacts

/-! # Writing a false result and reloading the Solidity free pointer -/

namespace Blanc.Lift

open Jaune

private theorem highZero {m : Memory} (low : (m.wordAt 64).toNat < 96)
    {j : Nat} (lo : 64 ≤ j) (hi : j < 95) : m.byteAt j = 0 := by
  have leading : ∀ n : Fin 96, (Nat.toU256 n.val).toBytes.take 31 = List.replicate 31 0 := by
    decide +kernel
  have bytes := leading ⟨_, low⟩
  change (Nat.toU256 (m.wordAt 64).toNat).toBytes.take 31 = _ at bytes
  rw [show Nat.toU256 (m.wordAt 64).toNat = m.wordAt 64 from U256.toNat_inj _ _
    (U256.toNat_toU256_of_lt (U256.toNat_lt _)), ← Memory.read_wordAt_bytes, Memory.read_eq_map] at bytes
  have inside : j - 64 < (((List.range 32).map fun k => m.byteAt (64 + k)).take 31).length := by
    rw [List.length_take, List.length_map, List.length_range]
    omega
  have v := congrArg (fun bs : Bytes => bs.getD (j - 64) 0) bytes
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside, Option.getD_some,
    List.getElem_take, List.getElem_map, List.getElem_range,
    Nat.add_sub_of_le lo, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [List.length_replicate]; omega), Option.getD_some,
    List.getElem_replicate] at v
  exact v

private theorem cleared {m : Memory} {i j : Nat} (lo : i ≤ j) (hi : j < i + 32) :
    (m.write i (0 : U256).toBytes).byteAt j = 0 := by
  rw [Memory.byteAt_write_in lo (by rw [U256.length_toBytes]; omega),
    show (0 : U256).toBytes = List.replicate 32 0 from rfl,
    List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [List.length_replicate]; omega), Option.getD_some, List.getElem_replicate]

/-- The zero written at the old pointer is still the word at the reloaded
pointer. An overlapping write can only keep the pointer or clear it. -/
theorem Memory.zeroResult (m : Memory) (safe : 96 ≤ (m.wordAt 64).toNat ∨ m.wordAt 0 = 0) :
    let n := m.write (m.wordAt 64).toNat (0 : U256).toBytes
    n.wordAt (n.wordAt 64).toNat = 0 := by
  intro n
  by_cases low : (m.wordAt 64).toNat < 96
  · by_cases below : (m.wordAt 64).toNat < 64
    · have same : n.wordAt 64 = m.wordAt 64 := by
        apply Memory.wordAt_eq_of_agreeOn
        intro j lo hi
        by_cases past : (m.wordAt 64).toNat + 32 ≤ j
        · exact Memory.byteAt_write_of_ge (by rw [U256.length_toBytes]; exact past)
        rw [highZero low lo (by omega)]
        exact cleared (by omega) (by omega)
      rw [same]
      exact Memory.wordAt_write_self _ _ _
    have zero : n.wordAt 64 = 0 := by
      refine Eq.trans (Memory.wordAt_eq_of_agreeOn (m₂ := m.write 64 (0 : U256).toBytes) ?_)
        (Memory.wordAt_write_self _ _ _)
      intro j lo hi
      rw [cleared lo hi]
      by_cases before : j < (m.wordAt 64).toNat
      · exact (Memory.byteAt_write_of_lt before).trans (highZero low lo (by omega))
      exact cleared (by omega) (by omega)
    rw [zero]
    change n.wordAt 0 = 0
    exact (Memory.wordAt_write_disjoint _ _ _ _ (.inr (by omega))).trans
      (safe.resolve_left (by omega))
  have same : n.wordAt 64 = m.wordAt 64 := Memory.wordAt_write_disjoint _ _ _ _ (.inr (by omega))
  rw [same]
  exact Memory.wordAt_write_self _ _ _

end Blanc.Lift

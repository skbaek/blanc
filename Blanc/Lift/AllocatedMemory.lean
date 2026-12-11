import Blanc.Lift.MemFacts

/-! Preservation of previously allocated Solidity memory across scratch writes and allocation. -/

namespace Blanc.Lift

open Jaune

/-- The two scratch words below `0x40` keep the word at `0x40`. -/
theorem scratch_wordAt (M : Memory) (a b : U256) :
    ((M.write 0 a.toBytes).write 32 b.toBytes).wordAt 0x40 = M.wordAt 0x40 := by
  rw [Memory.wordAt_eq_of_agreeOn (Memory.agreeOn_write_of_disjoint _ 32 _ _ b.toBytes
    (Or.inl (by rw [U256.length_toBytes]))),
    Memory.wordAt_eq_of_agreeOn (Memory.agreeOn_write_of_disjoint _ 0 _ _ a.toBytes
    (Or.inl (by rw [U256.length_toBytes]; decide)))]

/-- A read preserves the allocated region above the allocator's scratch and the free-memory
pointer can only grow. -/
structure AllocatedMemoryKept (before after : Memory) : Prop where
  grew : (before.wordAt 0x40).toNat ≤ (after.wordAt 0x40).toNat
  bytes : after.AgreeOn 0x60 (before.wordAt 0x40).toNat before

theorem AllocatedMemoryKept.trans {a b c : Memory}
    (ab : AllocatedMemoryKept a b) (bc : AllocatedMemoryKept b c) :
    AllocatedMemoryKept a c :=
  ⟨ab.grew.trans bc.grew, (bc.bytes.mono (Nat.le_refl _) ab.grew).trans ab.bytes⟩

theorem AllocatedMemoryKept.allocate {M : Memory} {n : U256}
    (grew : (M.wordAt 0x40).toNat ≤ n.toNat) :
    AllocatedMemoryKept M (M.write 0x40 n.toBytes) :=
  ⟨by rw [Memory.wordAt_write_self]; exact grew,
    Memory.agreeOn_write_of_disjoint _ _ _ _ _ (Or.inl (by rw [U256.length_toBytes]))⟩

/-- A single scratch word changes neither the free pointer nor the allocated bytes. -/
theorem AllocatedMemoryKept.scratch {M : Memory} {i : Nat} {v : U256} (low : i + 32 ≤ 0x40) :
    AllocatedMemoryKept M (M.write i v.toBytes) := by
  have same := Memory.agreeOn_write_of_disjoint M i 0x40 (0x40 + 32) v.toBytes
    (Or.inl (by rw [U256.length_toBytes]; exact low))
  exact ⟨by rw [Memory.wordAt_eq_of_agreeOn same],
    Memory.agreeOn_write_of_disjoint _ _ _ _ _ (Or.inl (by rw [U256.length_toBytes]; omega))⟩

/-- A previously allocated word has its original value after the operation. -/
theorem AllocatedMemoryKept.word {M M' : Memory} (h : AllocatedMemoryKept M M')
    {i : Nat} (low : 0x60 ≤ i) (high : i + 32 ≤ (M.wordAt 0x40).toNat) :
    M'.wordAt i = M.wordAt i :=
  Memory.wordAt_eq_of_agreeOn (h.bytes.mono low high)

end Blanc.Lift

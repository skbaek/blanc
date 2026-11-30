import Blanc.Lift.UniswapV4.PoolManager.HookFreePtrData2

/-! # Free-pointer and stack-pointer certificate checks, batches 9–11 -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

theorem mem64_b9 : (List.range' 175 15).all checkMem64Entry = true := by decide +kernel
theorem mem64_b10 : (List.range' 190 32).all checkMem64Entry = true := by decide +kernel
theorem mem64_b11 : (List.range' 222 16).all checkMem64Entry = true := by decide +kernel

theorem mem64_allEntries :
    (List.range 238).all checkMem64Entry = true := by
  have hmem : ∀ k ∈ allEntries, checkMem64Entry k = true := by
    intro k hk
    obtain ⟨Ks, hKs, hkKs⟩ := allEntries_batches k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hKs
    rcases hKs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact List.all_eq_true.mp mem64_b0 k hkKs
    · exact List.all_eq_true.mp mem64_b1 k hkKs
    · exact List.all_eq_true.mp mem64_b2 k hkKs
    · exact List.all_eq_true.mp mem64_b3 k hkKs
    · exact List.all_eq_true.mp mem64_b4 k hkKs
    · exact List.all_eq_true.mp mem64_b5 k hkKs
    · exact List.all_eq_true.mp mem64_b6 k hkKs
    · exact List.all_eq_true.mp mem64_b7 k hkKs
    · exact List.all_eq_true.mp mem64_b8 k hkKs
    · exact List.all_eq_true.mp mem64_b9 k hkKs
    · exact List.all_eq_true.mp mem64_b10 k hkKs
    · exact List.all_eq_true.mp mem64_b11 k hkKs
  exact List.all_eq_true.mpr hmem

theorem mem64_entry0_any : (memSpecs[0]?.bind (·.get .any)).isSome = true := by decide +kernel
theorem mem64_live139 : liveEntries.getD 139 false = true := by decide +kernel
theorem mem64_sole139 :
    (List.range 238).all (fun k =>
      match cert.entries[k]? with
      | some e => !(e.pc == 0x3f25) || k == 139
      | none => true) = true := by decide +kernel

end Blanc.Lift.UniswapV4.PoolManager

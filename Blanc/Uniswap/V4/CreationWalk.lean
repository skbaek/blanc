import Blanc.Lift.UniswapV4.PoolManagerCreation.AbsSound
import Blanc.Lift.UniswapV4.PoolManagerCreation.Lift
import Blanc.Uniswap.V4.CreationCodeEq

/-!
# The constructor's walk, abstractly

The abstract interpreter (`Blanc.Lift.Abs.absRun`) run on the lifted creation code from entry 0,
with the call value unknown: two outcomes, a revert, or a return of the 24,009 bytes at memory
`0xc0` after five writes (the free pointer at `0x40`, the argument word copied from code offset
24,194 to `0xa0`, the manager's address at `0x80`, the runtime copied from code offset 185 to
`0xc0`, the manager's address again at `0xc0 + 13,606`). One kernel decision
(`creation_absRun`); the code copies are descriptors, so no 24 KB image is materialised.
-/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.Abs

/-- The interpreter's view of the creation frame: the manager, an unknown value, the creation
code. -/
def creationEnv : Env := ⟨manager, none, managerCreation, 24226⟩

/-- The writes the constructor leaves before its `RETURN`, newest first. -/
def creationWrites : List (Nat × AWrite) :=
  [(0xc0 + immutableOffset, .bytes (addrWord manager)), (0xc0, .code ctorLength runtimeLength),
   (0x80, .bytes (addrWord manager)), (0xa0, .code (ctorLength + runtimeLength) 32),
   (0x40, .bytes (wordOf 0xc0))]

/-- **The constructor, abstractly**: it reverts (two ways), or returns `[0xc0, 0xc0 + 24009)` after
`creationWrites`. -/
theorem creation_absRun :
    absRun creationEnv Blanc.Lift.UniswapV4.PoolManagerCreation.cert.prog 200
      Blanc.Lift.UniswapV4.PoolManagerCreation.t_0000_c0 ⟨[], []⟩ =
      some [.ret 0xc0 runtimeLength creationWrites, .rev, .rev] := by
  decide +kernel

/-! ### The returned window is `returnedRuntime` -/

theorem sliceD_eq_take_drop (xs : ByteArray) (d : UInt8) :
    ∀ (n m : Nat), m + n ≤ xs.size → xs.sliceD m n d = (xs.data.toList.drop m).take n := by
  intro n
  induction n with
  | zero => intro m _; rfl
  | succ n ih =>
    intro m hmn
    have hm : m < xs.size := by omega
    unfold ByteArray.sliceD
    rw [dif_pos hm, ih (m + 1) (by omega)]
    have hl : m < xs.data.toList.length := by
      rw [Array.length_toList]; exact hm
    rw [List.drop_eq_getElem_cons hl, List.take_succ_cons]
    congr 1

theorem range_map_overlay (n a : Nat) (u v : List UInt8) (hv : v.length = n)
    (hu : a + u.length ≤ n) (g : Nat → UInt8)
    (hg : ∀ t < n, g t = if a ≤ t ∧ t < a + u.length then u.getD (t - a) 0 else v.getD t 0) :
    (List.range n).map g = v.take a ++ u ++ v.drop (a + u.length) := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_append, List.length_take,
      List.length_drop, hv]
    omega
  · intro t h1 h2
    simp only [List.length_map, List.length_range] at h1
    rw [List.getElem_map, List.getElem_range, hg t h1]
    by_cases hlo : t < a
    · have hn : ¬ (a ≤ t ∧ t < a + u.length) := by omega
      rw [if_neg hn, List.getElem_append_left (by simp only [List.length_append, List.length_take]; omega),
        List.getElem_append_left (by simp only [List.length_take]; omega), List.getElem_take,
        List.getD_eq_getElem _ _ (by omega)]
    · by_cases hmid : t < a + u.length
      · rw [if_pos ⟨by omega, hmid⟩, List.getElem_append_left (by simp only [List.length_append, List.length_take]; omega),
          List.getElem_append_right (by simp only [List.length_take]; omega)]
        simp only [List.length_take]
        rw [List.getD_eq_getElem _ _ (by omega)]
        congr 1
        omega
      · rw [if_neg (by omega), List.getElem_append_right (by simp only [List.length_append, List.length_take]; omega),
          List.getElem_drop, List.getD_eq_getElem _ _ (by omega)]
        simp only [List.length_append, List.length_take]
        congr 1
        omega

theorem embeddedRuntime_length : embeddedRuntime.length = runtimeLength := by
  unfold embeddedRuntime
  rw [List.length_take, List.length_drop, Array.length_toList]
  rw [show managerCreation.data.size = managerCreation.size from rfl, managerCreation_size]
  rfl

/-- **The window the constructor returns is `returnedRuntime`.** -/
theorem creation_window :
    (List.range runtimeLength).map (fun t => readW creationEnv creationWrites (0xc0 + t)) =
      returnedRuntime := by
  unfold returnedRuntime
  have hlen : (addrWord manager).length = 32 := U256.length_toBytes _
  rw [← hlen]
  refine range_map_overlay runtimeLength immutableOffset (addrWord manager) embeddedRuntime
    embeddedRuntime_length (by rw [hlen]; decide) _ ?_
  intro t ht
  simp only [creationWrites, readW, AWrite.len, AWrite.bytesOf, hlen]
  have hslice : managerCreation.sliceD ctorLength runtimeLength (HaltOp.toUInt8 .stop) =
      embeddedRuntime :=
    sliceD_eq_take_drop _ _ _ _ (by rw [managerCreation_size]; decide)
  by_cases hw : immutableOffset ≤ t ∧ t < immutableOffset + 32
  · have h1 : 192 + immutableOffset ≤ 192 + t ∧ 192 + t < 192 + immutableOffset + 32 := by omega
    refine (if_pos h1).trans ((congrArg (fun i => List.getD (addrWord manager) i 0)
      (by omega : 192 + t - (192 + immutableOffset) = t - immutableOffset)).trans (if_pos hw).symm)
  · have h1 : ¬ (192 + immutableOffset ≤ 192 + t ∧ 192 + t < 192 + immutableOffset + 32) := by
      omega
    have h2 : 192 ≤ 192 + t ∧ 192 + t < 192 + runtimeLength := by omega
    refine (if_neg h1).trans ((if_pos h2).trans (Eq.trans ?_ (if_neg hw).symm))
    rw [Nat.add_sub_cancel_left]
    exact congrArg (fun l => List.getD l t 0) hslice

end Blanc.V4

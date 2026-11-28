import Blanc.Chain.ScanAllow
import Blanc.Chain.ScanUndo

/-!
# One arrival of the token scan that is not an undoing

Goal `blanc-uniswap-line-v1`, unit hist-d6. Contract-neutral. An arrival that is not an undoing
leaves on the stack the entry it opens, if any, above a suffix of the stack before it (entries kept
with their cores: only allowances change, by the charge), and closes only entries of the stack
before it (`arrive_core_suffix`). Facts that read only the entries' sites, spawns and site contexts
(the stack's lock facts) are carried through it by this alone.
-/

namespace Blanc.Chain

open Jaune

/-- **One arrival that is not an undoing**: the stack after is the opened entry (if any) on a list
whose cores are a suffix of the cores before, and every closed entry has the core of an entry of
the stack before. -/
theorem arrive_core_suffix (m tok : Address) (bal : World → Nat) (start : Nat) (s : Scan) (pt : Point)
    (hres : pt.restored = false) :
    ∃ d T, (arrive m tok bal start s pt).stack = (pushedOpen? m tok start s pt T).toList ++ T ∧
      T.map Open.core = (s.stack.map Open.core).drop d ∧
      ∀ e ∈ (arrive m tok bal start s pt).closed, ∃ e0 ∈ s.stack, e.core = e0.core := by
  have hc1 := chargedStack_core bal start s pt
  rw [arrive_eq]
  unfold arriveFrom pushedOpen?
  dsimp only
  generalize chargedStack bal start s pt = st1 at hc1
  have hmem : ∀ x ∈ st1, ∃ e0 ∈ s.stack, x.core = e0.core := fun x hx => by
    have : x.core ∈ s.stack.map Open.core := hc1 ▸ List.mem_map_of_mem hx
    obtain ⟨e0, he0, h⟩ := List.mem_map.mp this
    exact ⟨e0, he0, h.symm⟩
  have hsplit := List.takeWhile_append_dropWhile (p := fun x : Open => x.sp.atEntry) (l := st1)
  have hst2 : (st1.dropWhile fun x => x.sp.atEntry).map Open.core =
      (s.stack.map Open.core).drop (st1.takeWhile fun x => x.sp.atEntry).length := by
    rw [← hc1]
    have h := congrArg (List.map Open.core) hsplit
    rw [List.map_append] at h
    rw [← h, List.drop_left' (by rw [List.length_map])]
  have hMm : ∀ x ∈ st1.takeWhile (fun x => x.sp.atEntry), x ∈ st1 := fun x hx =>
    (List.takeWhile_prefix _).subset hx
  have h2m : ∀ x ∈ st1.dropWhile (fun x => x.sp.atEntry), x ∈ st1 := fun x hx =>
    (List.dropWhile_suffix _).subset hx
  generalize st1.dropWhile (fun x => x.sp.atEntry) = st2 at hst2 h2m
  generalize st1.takeWhile (fun x => x.sp.atEntry) = M at hst2 hMm
  generalize pt.visit = ov
  cases hcl : pt.closes
  · simp only [Bool.false_eq_true, ite_false, List.append_nil]
    refine ⟨M.length, st2, ?_, hst2, fun x hx => hmem x (hMm x hx)⟩
    cases ov with
    | none => rfl
    | some v =>
      dsimp only
      cases spawnOf v <;> rfl
  · simp only [ite_true]
    rcases st2 with _ | ⟨e, es⟩
    · simp only [List.append_nil]
      refine ⟨M.length, [], ?_, hst2, fun x hx => hmem x (hMm x hx)⟩
      cases ov with
      | none => rfl
      | some v =>
        dsimp only
        cases spawnOf v <;> rfl
    · simp only [hres, Bool.false_eq_true, ite_false]
      have hes : es.map Open.core = (s.stack.map Open.core).drop (M.length + 1) := by
        rw [← List.tail_drop, ← hst2, List.map_cons, List.tail_cons]
      refine ⟨M.length + 1, es, ?_, hes, fun x hx => ?_⟩
      · cases ov with
        | none => rfl
        | some v =>
          dsimp only
          cases spawnOf v <;> rfl
      · rcases List.mem_append.mp hx with hx | hx
        · exact hmem x (hMm x hx)
        · rw [List.mem_singleton] at hx
          subst hx
          exact hmem _ (h2m _ List.mem_cons_self)

end Blanc.Chain

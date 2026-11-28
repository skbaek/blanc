import Blanc.Uniswap.V4.Proof.SolvencyStatements
import Blanc.Chain.SpineNodes

/-!
# The node-segment bridge (history part D2, piece 1)

`SegmentNodesStatement` (`Interface.lean`): a segment `[i, k]` of a frame's spine in the history
bridge's index form (`Blanc.Chain.SegStart`, `SegEnd`) is a segment in the interface's node form
(`SegStartAt`, `SegEndN`), with the same start spawn, end spawn, worlds and hashed preimages. The
route is the design's: the spine of the `i`-th node is the spine's `drop i`
(`Blanc.Chain.spine_drop`), so spine nodes are distinct and membership in a node's spine is an index
at or after it.

For the corrected interface (`SegStartDone`, part D's finding 1) the node form's start is read off
`SegStartAt` by `segStartDone_of_segStartAt`: the frame's entry and a resumption keep their `prev`; a
call that finished at entry resumes from itself.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

/-- **The node-segment bridge** (`SegmentNodesStatement`). -/
theorem segment_nodes : SegmentNodesStatement := by
  intro F i k n m hn hm hst hend
  obtain ⟨hik, ⟨m', hm', hflag, hdone⟩, hmid⟩ := hend
  rw [hm, Option.some.injEq] at hm'
  subst hm'
  have hkL := (List.getElem?_eq_some_iff.mp hm).1
  have hiL := (List.getElem?_eq_some_iff.mp hn).1
  have hend' : SegEndN n m := by
    refine ⟨spine_mem_drop F.run hn hm hik, hflag, fun he => ?_, fun x hx hmx hxm => ?_⟩
    · subst he
      exact hdone (spine_index_unique F.run hm hn)
    · obtain ⟨j, hij, hj⟩ := mem_spine_drop F.run hn hx
      obtain ⟨k', hjk', hk'⟩ := mem_spine_drop F.run hj hmx
      have hkk := spine_index_unique F.run hk' hm
      subst hkk
      have hjk : j ≠ k' := fun h => hxm (by rw [h] at hj; rw [hj] at hk'; exact Option.some.inj hk')
      rcases hmid j x hij (by omega) hj with h | ⟨h1, h2⟩
      · exact Or.inl h
      · subst h1
        rw [hn, Option.some.injEq] at hj
        exact Or.inr ⟨hj.symm, h2⟩
  have hpre : segPreN n m = segPre (Frame.Run.spine F.run) i k := by
    unfold segPreN segNodes segPre
    rw [spine_drop F.run i n hn, spine_drop_length F.run hm, List.length_drop]
    congr 2
    omega
  have hwn : nodeWorldN n = nodeWorld (Frame.Run.spine F.run) i := by
    unfold nodeWorld; rw [hn]; rfl
  have hwm : nodeWorldN m = nodeWorld (Frame.Run.spine F.run) k := by
    unfold nodeWorld; rw [hm]; rfl
  have hsm : nodeSpawn m = endSpawn (Frame.Run.spine F.run) k := by
    unfold endSpawn; rw [hm]; rfl
  by_cases hc : ∃ c, 0 < i ∧ (Frame.Run.spine F.run)[i - 1]? = some c ∧ IsRanCall c = true
  · obtain ⟨c, hi0, hcget, hcran⟩ := hc
    refine ⟨some c, Or.inr (Or.inl ⟨c, rfl, List.mem_of_getElem? hcget, hcran, ?_⟩), ?_, hend', hpre, hwn, hwm, hsm⟩
    · have hi1 : i - 1 + 1 = i := Nat.sub_add_cancel hi0
      exact spine_next F.run (i - 1) c n hcget (by rw [hi1]; exact hn)
    · unfold startSpawnN startSpawn
      rw [ite_eq_left_of_eq_true _ _ (eq_true hi0), hcget]
      simp only [hcran, ite_true, Option.bind_some]
  · have hss : startSpawn (Frame.Run.spine F.run) i = none := by
      unfold startSpawn
      by_cases hi0 : 0 < i
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hi0)]
        rcases hg : (Frame.Run.spine F.run)[i - 1]? with _ | c
        · rfl
        · have : IsRanCall c = false := by
            cases h : IsRanCall c
            · rfl
            · exact absurd ⟨c, hi0, hg, h⟩ hc
          simp only [this, Bool.false_eq_true, ite_false]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hi0)]
    refine ⟨none, ?_, by rw [hss]; rfl, hend', hpre, hwn, hwm, hsm⟩
    rcases hst with h0 | ⟨c, hi0, hcget, hcran⟩ | ⟨n', hn', hd⟩
    · subst h0
      rw [spine_zero, Option.some.injEq] at hn
      exact Or.inl ⟨rfl, hn.symm⟩
    · exact absurd ⟨c, hi0, hcget, hcran⟩ hc
    · rw [hn, Option.some.injEq] at hn'
      subst hn'
      exact Or.inr (Or.inr ⟨rfl, List.mem_of_getElem? hn, hd⟩)

/-- **The corrected start from the interface's**: the entry and a resumption are starts of both
forms with the same `prev`; a call that finished at entry is a `SegStartDone` start resuming from
itself. -/
theorem segStartDone_of_segStartAt {F n : Frame.Run.Node} {prev : Option Frame.Run.Node}
    (h : SegStartAt F prev n) :
    SegStartDone F prev n ∨ (n ∈ Frame.Run.spine F.run ∧ IsDoneCall n = true ∧ SegStartDone F (some n) n) := by
  rcases h with h | h | ⟨-, hm, hd⟩
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inr ⟨hm, hd, Or.inr (Or.inr ⟨rfl, hm, hd⟩)⟩

end Blanc.V4.Proof

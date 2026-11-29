import Blanc.Uniswap.V4.Proof.SegmentStart
import Blanc.Lift.UniswapV4.PoolManager.WalkFacts
import Blanc.Lift.UniswapV4.PoolManager.SwapKeyHashed
import Blanc.Lift.SpineStep

/-!
# The segment that ends at a boundary, from the quiet stretch before it

A walk located at a call or finish `m` of a manager frame knows the stretch of instructions that
leads to `m` without a call: from the frame's entry, or from the resumption after a call `c`. That
stretch determines the segment ending at `m`: it starts at the entry, resumed from nothing; or it
resumes from `c`, at the node after `c` when `c` ran code and at `c` itself when `c` finished at
entry. A frame with several calls (a before-hook and an after-hook) classifies each of its
segments this way, with no list of all its calls.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager

private theorem spine_length_le {a x : Frame.Run.Node} (hx : x ∈ Frame.Run.spine a.run) :
    (Frame.Run.spine x.run).length ≤ (Frame.Run.spine a.run).length := by
  obtain ⟨i, hi, at_i⟩ := List.getElem_of_mem hx
  rw [spine_drop_length a.run (by rw [List.getElem?_eq_getElem hi, at_i])]
  omega

/-- Two nodes each on the other's spine are the same node. -/
theorem spine_mem_antisymm {a b : Frame.Run.Node} (ha : a ∈ Frame.Run.spine b.run)
    (hb : b ∈ Frame.Run.spine a.run) : a = b := by
  obtain ⟨i, hi, at_i⟩ := List.getElem_of_mem hb
  have idx : (Frame.Run.spine a.run)[i]? = some b := by rw [List.getElem?_eq_getElem hi, at_i]
  have len := spine_drop_length a.run idx
  have le := spine_length_le ha
  have zero : i = 0 := by omega
  subst zero
  exact Option.some.inj ((spine_zero a.run).symm.trans idx)

/-- Two nodes of a spine are ordered along it. -/
theorem spine_mem_ordered {F a b : Frame.Run.Node} (ha : a ∈ Frame.Run.spine F.run)
    (hb : b ∈ Frame.Run.spine F.run) : b ∈ Frame.Run.spine a.run ∨ a ∈ Frame.Run.spine b.run := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ha
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hb
  by_cases le : i ≤ j
  · exact Or.inl (spine_mem_drop F.run hi hj le)
  · exact Or.inr (spine_mem_drop F.run hj hi (by omega))

/-- A node is not on the spine of its successor. -/
private theorem not_mem_next {c r : Frame.Run.Node} (next : c.parentNext = some r) :
    c ∉ Frame.Run.spine r.run := fun h => by
  have le := spine_length_le h
  rw [spine_of_parentNext_some next, List.length_cons] at le
  omega

/-- A segment's start lies on the frame's spine. -/
theorem SegStartDone.mem {F n : Frame.Run.Node} {prev : Option Frame.Run.Node} (start : SegStartDone F prev n) :
    n ∈ Frame.Run.spine F.run := by
  rcases start with ⟨_, rfl⟩ | ⟨c, _, mem, _, next⟩ | ⟨_, mem, _⟩
  · exact spine_self_mem n
  · refine mem_spine_trans mem ?_
    rw [spine_of_parentNext_some next]
    exact List.mem_cons_of_mem _ (spine_self_mem n)
  · exact mem

/-- **A boundary reached from the entry without a call ends the entry's segment.** -/
theorem segment_from_entry {F n m : Frame.Run.Node} {prev : Option Frame.Run.Node}
    (quiet : QuietPrefix F m) (start : SegStartDone F prev n) (finish : SegEndN n m) :
    prev = none ∧ n = F := by
  rcases start with entry | ⟨c, _, mem, ran, next⟩ | ⟨_, mem, done⟩
  · exact entry
  · have later := quiet.boundary mem (show (IsCallNode c || IsFinishNode c) = true by
      rw [(isRanCall_isCallNode ran).1, Bool.true_or])
    exact (not_mem_next next (mem_spine_trans finish.1 later)).elim
  · have later := quiet.boundary mem (show (IsCallNode n || IsFinishNode n) = true by
      rw [isDoneCall_isCall done, Bool.true_or])
    have same := spine_mem_antisymm finish.1 later
    subst same
    rw [finish.2.2.1 rfl] at done
    cases done

/-- **A boundary reached from the resumption after a call `c` without a further call ends the
segment that resumes from `c`**: the segment starts at the node after `c` when `c` ran code, and at
`c` itself when `c` finished at entry. -/
theorem segment_after_call {F c r n m : Frame.Run.Node} {prev : Option Frame.Run.Node}
    (frame : ManagerFrame F) (inFrame : c ∈ Frame.Run.spine F.run) (call : IsCallNode c = true)
    (next : c.parentNext = some r) (quiet : QuietPrefix r m)
    (start : SegStartDone F prev n) (finish : SegEndN n m) :
    prev = some c ∧ ((IsRanCall c = true ∧ n = r) ∨ (IsDoneCall c = true ∧ n = c)) := by
  have atM : m ∈ Frame.Run.spine r.run := quiet.suffix.subset (spine_self_mem m)
  have afterC : m ∈ Frame.Run.spine c.run := by
    rw [spine_of_parentNext_some next]
    exact List.mem_cons_of_mem _ atM
  have differ : c ≠ m := fun eq => not_mem_next next (eq ▸ atM)
  by_cases before : c ∈ Frame.Run.spine n.run
  · rcases finish.2.2.2 c before afterC differ with quietC | ⟨eq, done⟩
    · rw [call, Bool.true_or] at quietC
      cases quietC
    · subst eq
      rcases start with ⟨_, rfl⟩ | ⟨c', _, mem, ran, nxt⟩ | ⟨eq, _, _⟩
      · rw [managerFrame_entry_not_call frame] at call
        cases call
      · rw [solvency_resumeNotCall F frame c' mem (isRanCall_isCallNode ran).1 c nxt] at call
        cases call
      · exact ⟨eq, Or.inr ⟨done, rfl⟩⟩
  · have beyond {x : Frame.Run.Node} (hx : x ∈ Frame.Run.spine F.run) (ne : x ≠ c)
        (notBefore : c ∉ Frame.Run.spine x.run) : x ∈ Frame.Run.spine r.run := by
      have h := (spine_mem_ordered inFrame hx).resolve_right notBefore
      rw [spine_of_parentNext_some next, List.mem_cons] at h
      exact h.resolve_left ne
    rcases start with ⟨_, rfl⟩ | ⟨c', eq, mem, ran, nxt⟩ | ⟨_, mem, done⟩
    · exact (before inFrame).elim
    · by_cases same : c' = c
      · subst same
        cases Option.some.inj (nxt.symm.trans next)
        exact ⟨eq, Or.inl ⟨ran, rfl⟩⟩
      · have notBefore : c ∉ Frame.Run.spine c'.run := fun h => by
          rw [spine_of_parentNext_some nxt, List.mem_cons] at h
          exact before (h.resolve_left (Ne.symm same))
        have later := quiet.boundary (beyond mem same notBefore)
          (show (IsCallNode c' || IsFinishNode c') = true by rw [(isRanCall_isCallNode ran).1, Bool.true_or])
        exact (not_mem_next nxt (mem_spine_trans finish.1 later)).elim
    · have ne : n ≠ c := fun eq => before (eq ▸ spine_self_mem n)
      have later := quiet.boundary (beyond mem ne before)
        (show (IsCallNode n || IsFinishNode n) = true by rw [isDoneCall_isCall done, Bool.true_or])
      have same := spine_mem_antisymm finish.1 later
      subst same
      rw [finish.2.2.1 rfl] at done
      cases done

end Blanc.V4.Proof

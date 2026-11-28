import Blanc.Chain.SpineBridgeFacts

/-!
# A spine node's own spine is a suffix of the frame's

For a run `t` and its `j`-th spine node `n`, the spine of `n`'s run is the spine's `drop j`; so the
spine nodes are pairwise distinct (their own spines have different lengths), and a node of `n`'s
spine is a node of the frame's spine at an index at or after `j`. Contract-neutral; used to meet the
index form of a segment (`Blanc.Chain.SegStart`, `SegEnd`) with its node form (goal
`blanc-uniswap-line-v1`, history part D2).
-/

namespace Blanc.Chain

open Jaune

/-- **The spine of the `j`-th spine node is the spine's `drop j`.** -/
theorem spine_drop {r : Frame.Running} {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out)) :
    ∀ j n, (Frame.Run.spine t)[j]? = some n → Frame.Run.spine n.run = (Frame.Run.spine t).drop j := by
  suffices aux : ∀ {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e) (out : Except Fault Frame.Exit)
      (he : e = .exit out), ∀ j n, (Frame.Run.spine (he ▸ t))[j]? = some n →
        Frame.Run.spine n.run = (Frame.Run.spine (he ▸ t)).drop j from aux t out rfl
  intro r e t
  induction t with
  | stop => intro out he; cases he
  | halt hs =>
    intro out he j n h; cases he
    rcases j with _ | j
    · rw [spine_zero, Option.some.injEq] at h; subst h; rfl
    · rw [Frame.Run.spine] at h
      simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at h
  | callDoneEnd hs he' hr =>
    intro out he j n h; cases he
    rcases j with _ | j
    · rw [spine_zero, Option.some.injEq] at h; subst h; rfl
    · rw [Frame.Run.spine] at h
      simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at h
  | callRanEnd hs he' child hr ihc =>
    intro out he j n h; cases he
    rcases j with _ | j
    · rw [spine_zero, Option.some.injEq] at h; subst h; rfl
    · rw [Frame.Run.spine] at h
      simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at h
  | next hs rest ih =>
    intro out he j n h; subst he
    rcases j with _ | j
    · rw [spine_zero, Option.some.injEq] at h; subst h; rfl
    · have hsp : Frame.Run.spine (Frame.Run.next hs rest) =
          ⟨_, _, Frame.Run.next hs rest⟩ :: Frame.Run.spine rest := by rw [Frame.Run.spine]
      rw [hsp, List.getElem?_cons_succ] at h
      rw [hsp, List.drop_succ_cons]
      exact ih out rfl j n h
  | callDone hs he' hr rest ih =>
    intro out he j n h; subst he
    rcases j with _ | j
    · rw [spine_zero, Option.some.injEq] at h; subst h; rfl
    · have hsp : Frame.Run.spine (Frame.Run.callDone hs he' hr rest) =
          ⟨_, _, Frame.Run.callDone hs he' hr rest⟩ :: Frame.Run.spine rest := by rw [Frame.Run.spine]
      rw [hsp, List.getElem?_cons_succ] at h
      rw [hsp, List.drop_succ_cons]
      exact ih out rfl j n h
  | callRan hs he' child hr rest ihc ih =>
    intro out he j n h; subst he
    rcases j with _ | j
    · rw [spine_zero, Option.some.injEq] at h; subst h; rfl
    · have hsp : Frame.Run.spine (Frame.Run.callRan hs he' child hr rest) =
          ⟨_, _, Frame.Run.callRan hs he' child hr rest⟩ :: Frame.Run.spine rest := by rw [Frame.Run.spine]
      rw [hsp, List.getElem?_cons_succ] at h
      rw [hsp, List.drop_succ_cons]
      exact ih out rfl j n h

/-- The `j`-th spine node's own spine has `length − j` nodes. -/
theorem spine_drop_length {r : Frame.Running} {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out))
    {j : Nat} {n : Frame.Run.Node} (h : (Frame.Run.spine t)[j]? = some n) :
    (Frame.Run.spine n.run).length = (Frame.Run.spine t).length - j := by
  rw [spine_drop t j n h, List.length_drop]

/-- **Spine nodes are pairwise distinct**: two indices holding the same node are equal. -/
theorem spine_index_unique {r : Frame.Running} {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out))
    {j j' : Nat} {n : Frame.Run.Node} (h : (Frame.Run.spine t)[j]? = some n)
    (h' : (Frame.Run.spine t)[j']? = some n) : j = j' := by
  have l1 := spine_drop_length t h
  have l2 := spine_drop_length t h'
  have b1 := (List.getElem?_eq_some_iff.mp h).1
  have b2 := (List.getElem?_eq_some_iff.mp h').1
  omega

/-- A node of the `j`-th node's spine is a node of the frame's spine at an index at or after `j`. -/
theorem mem_spine_drop {r : Frame.Running} {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out))
    {j : Nat} {n x : Frame.Run.Node} (h : (Frame.Run.spine t)[j]? = some n)
    (hx : x ∈ Frame.Run.spine n.run) : ∃ j', j ≤ j' ∧ (Frame.Run.spine t)[j']? = some x := by
  rw [spine_drop t j n h] at hx
  obtain ⟨i, hi, hix⟩ := List.getElem_of_mem hx
  refine ⟨j + i, Nat.le_add_right _ _, ?_⟩
  rw [← List.getElem?_drop, List.getElem?_eq_getElem hi, hix]

/-- The `k`-th node is in the `j`-th node's spine when `j ≤ k`. -/
theorem spine_mem_drop {r : Frame.Running} {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out))
    {j k : Nat} {n m : Frame.Run.Node} (h : (Frame.Run.spine t)[j]? = some n)
    (hm : (Frame.Run.spine t)[k]? = some m) (hjk : j ≤ k) : m ∈ Frame.Run.spine n.run := by
  rw [spine_drop t j n h]
  have : (List.drop j (Frame.Run.spine t))[k - j]? = some m := by
    rw [List.getElem?_drop, Nat.add_sub_cancel' hjk, hm]
  exact List.mem_of_getElem? this

end Blanc.Chain

import Blanc.Chain.SpineCarry
import Jaune.FrameRun.Calls

/-! # A child's recorded calls also occur in the enclosing frame

A fresh traversal of the child changes visit paths and related metadata.
The site node, child frame and result stay the same, including on rollback. -/

namespace Blanc.Chain.CallView

open Jaune

private def record (c : Frame.Run.Call) := (c.site.node, c.child, c.result)

private theorem same {r out} (t : Frame.Run r (.exit out))
    (p k s e i p' k' s' e' i') :
    (Frame.Run.callsFrom t p k s e i).map record =
      (Frame.Run.callsFrom t p' k' s' e' i').map record := by
  cases t with
  | halt => rw [Frame.Run.callsFrom, Frame.Run.callsFrom]
  | next _ rest => rw [Frame.Run.callsFrom, Frame.Run.callsFrom, same rest _ _ _ _ _ p' k' false e' i']
  | callDone _ _ _ rest =>
    rw [Frame.Run.callsFrom, Frame.Run.callsFrom, List.map_cons, List.map_cons,
      same rest _ _ _ _ _ p' k' false e' (i' + 1)]
    rfl
  | callRan _ _ child _ rest =>
    rw [Frame.Run.callsFrom, Frame.Run.callsFrom, List.map_cons, List.map_cons,
      List.map_append, List.map_append]
    exact congrArg₂ List.cons rfl (congrArg₂ List.append
      (same child _ _ _ _ _ _ _ _ _ _) (same rest _ _ _ _ _ _ _ _ _ _))
  | callDoneEnd => rw [Frame.Run.callsFrom, Frame.Run.callsFrom]; rfl
  | callRanEnd _ _ child _ =>
    rw [Frame.Run.callsFrom, Frame.Run.callsFrom, List.singleton_append, List.singleton_append,
      List.map_cons, List.map_cons]
    exact congrArg₂ List.cons rfl (same child _ _ _ _ _ _ _ _ _ _)
termination_by sizeOf t

private theorem along {r out} (t : Frame.Run r (.exit out)) {x : Frame.Run.Node}
    (p k s e i) (mem : x ∈ Frame.Run.spine t) :
    (Frame.Run.calls x.run).map record ⊆ (Frame.Run.callsFrom t p k s e i).map record := by
  by_cases head : x = (⟨r, out, t⟩ : Frame.Run.Node)
  · subst x
    rw [same t p k s e i [] true true [] 0]
    exact fun _ h => h
  cases t with
  | halt | callDoneEnd | callRanEnd =>
    rw [Frame.Run.spine, List.mem_singleton] at mem
    exact (head mem).elim
  | next _ rest =>
    rw [Frame.Run.spine, List.mem_cons] at mem
    rw [Frame.Run.callsFrom]
    exact along rest _ _ _ _ _ (mem.resolve_left head)
  | callDone _ _ _ rest =>
    rw [Frame.Run.spine, List.mem_cons] at mem
    rw [Frame.Run.callsFrom, List.map_cons]
    exact fun _ h => List.Mem.tail _ (along rest _ _ _ _ _ (mem.resolve_left head) h)
  | callRan _ _ _ _ rest =>
    rw [Frame.Run.spine, List.mem_cons] at mem
    rw [Frame.Run.callsFrom, List.map_cons, List.map_append]
    exact fun _ h => List.Mem.tail _ (List.mem_append_right _
      (along rest _ _ _ _ _ (mem.resolve_left head) h))
termination_by sizeOf t

theorem RanAt.recorded {F : Frame.Run.Node} {i : Nat} (c : RanAt F i)
    {call : Frame.Run.Call} (mem : call ∈ Frame.Run.calls c.childNode.run) :
    ∃ d ∈ Frame.Run.calls F.run,
      d.site.node = call.site.node ∧ d.child = call.child ∧ d.result = call.result := by
  have inner : record call ∈ (Frame.Run.calls c.node.run).map record := by
    unfold RanAt.node Frame.Run.calls
    rw [Frame.Run.callsFrom, List.map_cons, List.map_append]
    apply List.Mem.tail
    apply List.mem_append_left
    rw [same c.child _ _ _ _ _ [] true true [] 0]
    exact List.mem_map_of_mem mem
  obtain ⟨d, found, eq⟩ := List.mem_map.mp (along F.run [] true true [] 0 c.node_mem inner)
  exact ⟨d, found, (Prod.mk.inj eq).1, Prod.mk.inj (Prod.mk.inj eq).2⟩

private theorem within {r out} (t : Frame.Run r (.exit out))
    (p k s e i) {v : Frame.Run.Visit}
    (mem : Frame.Run.Event.visit v ∈ Frame.Run.eventsFrom t p k s e i) :
    (Frame.Run.calls v.node.run).map record ⊆ (Frame.Run.callsFrom t p k s e i).map record := by
  by_cases head : v.node = (⟨r, out, t⟩ : Frame.Run.Node)
  · rw [head, same t p k s e i [] true true [] 0]
    exact fun _ h => h
  cases t with
  | halt | callDoneEnd =>
    rw [Frame.Run.eventsFrom, List.mem_singleton] at mem
    cases mem
    exact (head rfl).elim
  | next _ rest =>
    rw [Frame.Run.eventsFrom, List.mem_cons] at mem
    rw [Frame.Run.callsFrom]
    rcases mem with h | later
    · cases h; exact (head rfl).elim
    exact within rest _ _ _ _ _ later
  | callDone _ _ _ rest =>
    rw [Frame.Run.eventsFrom, List.mem_cons] at mem
    rw [Frame.Run.callsFrom, List.map_cons]
    rcases mem with h | later
    · cases h; exact (head rfl).elim
    exact fun _ h => List.Mem.tail _ (within rest _ _ _ _ _ later h)
  | callRan _ _ child _ rest =>
    rw [Frame.Run.eventsFrom, List.mem_cons, List.mem_append, List.mem_cons] at mem
    rw [Frame.Run.callsFrom, List.map_cons, List.map_append]
    rcases mem with h | inside | impossible | later
    · cases h; exact (head rfl).elim
    · exact fun _ h => List.Mem.tail _ (List.mem_append_left _ (within child _ _ _ _ _ inside h))
    · cases impossible
    exact fun _ h => List.Mem.tail _ (List.mem_append_right _ (within rest _ _ _ _ _ later h))
  | callRanEnd _ _ child _ =>
    rw [Frame.Run.eventsFrom, List.mem_cons, List.mem_append, List.mem_singleton] at mem
    rw [Frame.Run.callsFrom, List.singleton_append, List.map_cons]
    rcases mem with h | inside | impossible
    · cases h; exact (head rfl).elim
    · exact fun _ h => List.Mem.tail _ (within child _ _ _ _ _ inside h)
    cases impossible
termination_by sizeOf t

/-- A call seen below any visit has the same site node, child and result
in the whole run, even if a parent reverted. -/
theorem visit_call_record {r out} {t : Frame.Run r (.exit out)}
    {v : Frame.Run.Visit} (visit : v ∈ Frame.Run.visits t)
    {call : Frame.Run.Call} (mem : call ∈ Frame.Run.calls v.node.run) :
    ∃ d ∈ Frame.Run.calls t,
      d.site.node = call.site.node ∧ d.child = call.child ∧ d.result = call.result := by
  obtain ⟨ev, hev, hit⟩ := List.mem_filterMap.mp visit
  cases ev with
  | exit => cases hit
  | visit u =>
    simp only [Frame.Run.Event.visit?, Option.some.injEq] at hit
    subst v
    have inner : record call ∈ (Frame.Run.calls u.node.run).map record := List.mem_map_of_mem mem
    obtain ⟨d, found, eq⟩ := List.mem_map.mp (within t [] true true [] 0 hev inner)
    exact ⟨d, found, (Prod.mk.inj eq).1, Prod.mk.inj (Prod.mk.inj eq).2⟩

end Blanc.Chain.CallView

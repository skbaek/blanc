import Blanc.Chain.PlaceRange

/-! # Nodes of a frame visited by an enclosing run -/

namespace Blanc.Chain.PlaceCarry

open Jaune Blanc.Chain.CallView

private def nodes (events : List Frame.Run.Event) : List Frame.Run.Node :=
  (events.filterMap Frame.Run.Event.visit?).map Frame.Run.Visit.node

/-- Changing paths, commitment flags and enclosing contexts preserves the node list. -/
private theorem nodes_eq {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (p p' : List Nat) (k k' f f' : Bool)
    (a a' : List CallContext) (i i' : Nat) :
    nodes (Frame.Run.eventsFrom t p k f a i) = nodes (Frame.Run.eventsFrom t p' k' f' a' i') := by
  cases t with
  | halt | callDoneEnd => rw [Frame.Run.eventsFrom, Frame.Run.eventsFrom]; rfl
  | next _ rest | callDone _ _ _ rest =>
    rw [Frame.Run.eventsFrom, Frame.Run.eventsFrom]
    exact congrArg (List.cons _) (nodes_eq rest _ _ _ _ _ _ _ _ _ _)
  | callRan _ _ child _ rest =>
    rw [Frame.Run.eventsFrom, Frame.Run.eventsFrom]
    simp only [nodes, List.filterMap_cons, Frame.Run.Event.visit?, List.filterMap_append,
      List.map_cons, List.map_append]
    exact congrArg (List.cons _) (congrArg₂ List.append
      (nodes_eq child _ _ _ _ _ _ _ _ _ _) (nodes_eq rest _ _ _ _ _ _ _ _ _ _))
  | callRanEnd _ _ child _ =>
    rw [Frame.Run.eventsFrom, Frame.Run.eventsFrom]
    simp only [nodes, List.filterMap_cons, Frame.Run.Event.visit?, List.filterMap_append,
      List.map_cons, List.filterMap_nil, List.append_nil]
    exact congrArg (List.cons _) (nodes_eq child _ _ _ _ _ _ _ _ _ _)
termination_by sizeOf t

/-- Every raw node of a visited frame also occurs in the enclosing run,
including nodes reached before a rollback. -/
theorem VisitIn.rawNodes {T F : Frame.Run.Node} (inside : VisitIn T F) :
    Frame.Run.rawNodes F.run ⊆ Frame.Run.rawNodes T.run := by
  obtain ⟨v, hv, fresh, rfl⟩ := inside
  obtain ⟨ev, hev, evt⟩ := List.mem_filterMap.mp hv
  cases ev with
  | exit => cases evt
  | visit u =>
    simp only [Frame.Run.Event.visit?, Option.some.injEq] at evt
    subst u
    obtain ⟨pre, post, split⟩ := List.append_of_mem hev
    obtain ⟨xs, ys, rfl, eq, -⟩ :=
      eventsFrom_contiguous T.run [] true true [] 0 (fun _ => rfl) pre post v split fresh
    change nodes (Frame.Run.eventsFrom v.node.run [] true true [] 0) ⊆ nodes (Frame.Run.events T.run)
    rw [nodes_eq v.node.run [] v.path true v.kept true true [] v.enclosing 0 0, eq, split]
    simp only [nodes, List.filterMap_append, List.filterMap_cons, Frame.Run.Event.visit?,
      List.map_append, List.map_cons]
    intro n hn
    apply List.mem_append_right
    rcases List.mem_cons.mp hn with rfl | h
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (List.mem_append_left _ h)

private theorem everywhere_tried_of_event {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (path : List Nat) (kept frameStart : Bool)
    (enclosing : List CallContext) (counter : Nat) {v : Frame.Run.Visit}
    (visited : Frame.Run.Event.visit v ∈ Frame.Run.eventsFrom t path kept frameStart enclosing counter) :
    everywhere (tried v.node.run) ⊆ everywhere (tried t) := by
  intro item listed
  cases t with
  | halt | callDoneEnd =>
    rw [Frame.Run.eventsFrom, List.mem_singleton] at visited
    cases visited
    exact listed
  | next _ rest =>
    rw [Frame.Run.eventsFrom] at visited
    rcases List.mem_cons.mp visited with here | inRest
    · cases here
      exact listed
    · rw [tried, everywhere]
      exact List.mem_cons_of_mem _ (everywhere_tried_of_event rest _ _ _ _ _ inRest listed)
  | callDone _ _ _ rest =>
    rw [Frame.Run.eventsFrom] at visited
    rcases List.mem_cons.mp visited with here | inRest
    · cases here
      exact listed
    · rw [tried, everywhere, everywhere, everywhere, List.nil_append]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (everywhere_tried_of_event rest _ _ _ _ _ inRest listed))
  | callRan _ _ child _ rest =>
    rw [Frame.Run.eventsFrom] at visited
    rcases List.mem_cons.mp visited with here | nested
    · cases here
      exact listed
    · rw [tried, everywhere, everywhere]
      refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
      rcases List.mem_append.mp nested with inChild | afterChild
      · exact List.mem_append_left _ (everywhere_tried_of_event child _ _ _ _ _ inChild listed)
      · rcases List.mem_cons.mp afterChild with ended | inRest
        · cases ended
        · exact List.mem_append_right _ (everywhere_tried_of_event rest _ _ _ _ _ inRest listed)
  | callRanEnd _ _ child _ =>
    rw [Frame.Run.eventsFrom] at visited
    rcases List.mem_cons.mp visited with here | nested
    · cases here
      exact listed
    · rcases List.mem_append.mp nested with inChild | ended
      · rw [tried, everywhere, everywhere, everywhere, List.append_nil]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (everywhere_tried_of_event child _ _ _ _ _ inChild listed))
      · rw [List.mem_singleton] at ended
        cases ended
termination_by sizeOf t

/-- What was tried from any visited node on, a frame's first or a later one, is among the
enclosing run's attempts. -/
theorem everywhere_tried_of_visit {T : Frame.Run.Node} {v : Frame.Run.Visit}
    (visited : v ∈ Frame.Run.visits T.run) :
    everywhere (tried v.node.run) ⊆ everywhere (tried T.run) := by
  obtain ⟨event, listed, seen⟩ := List.mem_filterMap.mp visited
  cases event with
  | exit => cases seen
  | visit u =>
    cases seen
    exact everywhere_tried_of_event T.run [] true true [] 0 listed

/-- Every attempted item of a visited frame is among the enclosing run's attempts,
including items reached before a rollback. -/
theorem VisitIn.everywhere_tried {T F : Frame.Run.Node} (inside : VisitIn T F) :
    everywhere (tried F.run) ⊆ everywhere (tried T.run) := by
  obtain ⟨v, visited, _, rfl⟩ := inside
  exact everywhere_tried_of_visit visited

end Blanc.Chain.PlaceCarry

import Blanc.Chain.PlaceRange

/-! # Nodes of a frame visited by an enclosing run -/

namespace Blanc.Chain.PlaceCarry

open Jaune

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

end Blanc.Chain.PlaceCarry

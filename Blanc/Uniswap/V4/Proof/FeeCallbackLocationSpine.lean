import Blanc.Uniswap.V4.Proof.FeeCallbackLocation
import Blanc.Lift.UniswapV4.PoolManager.WalkCore

/-! Agreement between the history and spine readers for a frame's first call. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

private def ownNode (path : List Nat) (visit : Option Frame.Run.Visit) : Option Frame.Run.Node :=
  visit.bind fun v => if v.path = path then some v.node else none

private theorem child_ownNodes_empty {r out} (t : Frame.Run r (.exit out)) (path : List Nat)
    (counter : Nat) (kept : Bool) (enc : List CallContext) :
    ((Frame.Run.eventsFrom t (path ++ [counter]) kept true enc 0).filterMap
      (fun ev => ownNode path ev.visit?)) = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro ev hm
  cases ev with
  | exit v => rfl
  | visit v =>
    have hi := (eventsFrom_paths t _ _ _ _ _ (.visit v) hm).length_le
    change (path ++ [counter]).length ≤ v.path.length at hi
    have hp : v.path ≠ path := by
      intro eq
      rw [eq, List.length_append, List.length_singleton] at hi
      omega
    simp only [Frame.Run.Event.visit?, ownNode, Option.bind_some, ite_eq_right hp]

private theorem events_ownNodes {r out} (t : Frame.Run r (.exit out)) :
    ∀ path kept fs enc ctr, ((Frame.Run.eventsFrom t path kept fs enc ctr).filterMap
      (fun ev => ownNode path ev.visit?)) = Frame.Run.spine t := by
  suffices aux : ∀ {r e} (t : Frame.Run r e) (out : Except Fault Frame.Exit) (he : e = .exit out),
      ∀ path kept fs enc ctr, ((Frame.Run.eventsFrom (he ▸ t) path kept fs enc ctr).filterMap
        (fun ev => ownNode path ev.visit?)) = Frame.Run.spine (he ▸ t) from aux t out rfl
  intro r e t
  induction t with
  | stop => intro out he; cases he
  | halt step | callDoneEnd step enter resume =>
    intro out he path kept fs enc ctr
    cases he
    rw [Frame.Run.eventsFrom, Frame.Run.spine]
    simp only [List.filterMap_cons, List.filterMap_nil, Frame.Run.Event.visit?, ownNode,
      Option.bind_some, ↓reduceIte]
  | next step rest ih | callDone step enter resume rest ih =>
    intro out he path kept fs enc ctr
    subst he
    rw [Frame.Run.eventsFrom, Frame.Run.spine]
    simp only [List.filterMap_cons, Frame.Run.Event.visit?, ownNode, Option.bind_some, ↓reduceIte]
    exact congrArg (List.cons _) (ih _ rfl _ _ _ _ _)
  | callRan step enter child resume rest _ ih =>
    intro out he path kept fs enc ctr
    subst he
    rw [Frame.Run.eventsFrom, Frame.Run.spine, List.filterMap_cons, List.filterMap_append,
      child_ownNodes_empty, List.nil_append, List.filterMap_cons]
    simp only [Frame.Run.Event.visit?, ownNode, Option.bind_some, ↓reduceIte, Option.bind_none]
    exact congrArg (List.cons _) (ih _ rfl _ _ _ _ _)
  | callRanEnd step enter child resume _ =>
    intro out he path kept fs enc ctr
    cases he
    rw [Frame.Run.eventsFrom, Frame.Run.spine, List.filterMap_cons, List.filterMap_append,
      child_ownNodes_empty, List.nil_append]
    simp only [List.filterMap_cons, List.filterMap_nil, Frame.Run.Event.visit?, ownNode,
      Option.bind_some, Option.bind_none, ↓reduceIte]

private theorem eventPoints_ownNodes (b : Nat) (c : Bool) (path : List Nat) :
    ∀ (events : List Frame.Run.Event) (outer : List (List Address)),
      ((eventPoints b c outer events).filterMap fun pt => ownNode path pt.visit) =
        events.filterMap (fun ev => ownNode path ev.visit?)
  | [], _ => rfl
  | ev :: rest, outer => by
    rw [eventPoints, List.filterMap_cons, List.filterMap_cons, eventPoints_ownNodes b c path]
    have h : (eventPoint b c outer ev).1.visit = ev.visit? := by
      cases ev with
      | visit v => rfl
      | exit v => unfold eventPoint; dsimp only; split <;> rfl
    rw [h]

private theorem call_flag (v : Frame.Run.Visit) : IsCallNode v.node = (spawnOf v).isSome := by
  unfold IsCallNode spawnOf
  cases v.node.head <;> rfl

/-- If the entry itself makes no call, the first spine call is the node of the first history call. -/
theorem firstCallNode_of_history {hist : History} {entry : hist.Place} {v : Frame.Run.Visit}
    (hv : (hist.pt entry).visit = some v) (hstart : v.frameStart = true)
    (hquiet : IsCallNode v.node = false) :
    firstCallNode v.node =
      (firstCall hist.points entry.val v.path).bind fun (pt, _) => pt.visit.map Frame.Run.Visit.node := by
  obtain ⟨b, c, outer, inside, _, hevents, hwindow⟩ :=
    frameWindow_at_entry (getElem?_pt hist entry) hv hstart
  have own := events_ownNodes v.node.run v.path v.kept true v.enclosing 0
  rw [hevents, List.filterMap_cons] at own
  simp only [Frame.Run.Event.visit?, ownNode, Option.bind_some, ↓reduceIte] at own
  have frameNodes : ((frameWindow hist.points entry.val v.path).filterMap
      fun p => ownNode v.path p.1.visit) = inside.filterMap (fun ev => ownNode v.path ev.visit?) := by
    rw [hwindow, ← eventPoints_ownNodes b c v.path inside outer]
    let f : Point → Option Frame.Run.Node := fun pt => ownNode v.path pt.visit
    simpa only [List.zipIdx_map_fst, Function.comp_def] using
      (List.filterMap_map (f := Prod.fst) (g := f)
        (l := (eventPoints b c outer inside).zipIdx (entry.val + 1))).symm
  unfold firstCallNode
  rw [← own, List.find?_cons, hquiet]
  change (inside.filterMap (fun ev => ownNode v.path ev.visit?)).find? IsCallNode = _
  rw [← frameNodes, List.find?_filterMap]
  have pred : (fun p : Point × Nat => (ownNode v.path p.1.visit).any IsCallNode) =
      fun p => match p.1.visit with
        | some w => w.path == v.path && (spawnOf w).isSome
        | none => false := by
    funext p
    cases h : p.1.visit with
    | none => rfl
    | some w =>
      by_cases hp : w.path = v.path
      · simp only [ownNode, Option.bind_some, hp, ↓reduceIte, Option.any_some, call_flag,
          beq_self_eq_true, Bool.true_and]
      · have hb : (w.path == v.path) = false := Bool.eq_false_iff.mpr (fun h => hp (beq_iff_eq.mp h))
        simp only [ownNode, Option.bind_some, hp, ↓reduceIte, Option.any_none, hb, Bool.false_and]
  rw [pred]
  change (firstCall hist.points entry.val v.path).bind _ = _
  cases hcall : firstCall hist.points entry.val v.path with
  | none => rfl
  | some pair =>
    have hp := List.find?_some hcall
    change (match pair.1.visit with
      | some w => w.path == v.path && (spawnOf w).isSome
      | none => false) = true at hp
    cases h : pair.1.visit with
    | none => rw [h] at hp; cases hp
    | some w =>
      rw [h, Bool.and_eq_true_iff, beq_iff_eq] at hp
      simp only [Option.bind_some, ownNode, h, hp.1, ↓reduceIte, Option.map_some]


/-- The spine's selector test is applied to the caller and spawn at the first history call. -/
theorem beforeCall_of_history_site {hist : History} {entry : hist.Place} {v caller : Frame.Run.Visit}
    {pt : Point} {k sel : Nat} {sp : Spawn}
    (hv : (hist.pt entry).visit = some v) (hstart : v.frameStart = true)
    (hquiet : IsCallNode v.node = false)
    (hfirst : firstCall hist.points entry.val v.path = some (pt, k))
    (hvisit : pt.visit = some caller) (hspawn : spawnOf caller = some sp) :
    beforeCall v.node sel =
      if calldataSelector sp.child.message.context.calldata = sel then some caller.node else none := by
  unfold beforeCall
  rw [firstCallNode_of_history hv hstart hquiet, hfirst]
  change (match pt.visit.map Frame.Run.Visit.node with
    | some c => match nodeSpawn c with
      | some s => if calldataSelector s.child.message.context.calldata = sel then some c else none
      | none => none
    | none => none) = _
  rw [hvisit]
  change (match spawnOf caller with
    | some s => if calldataSelector s.child.message.context.calldata = sel then some caller.node else none
    | none => none) = _
  rw [hspawn]

/-- The history and Interface return the same optional before-callback spawn and reply. -/
theorem beforeSpawn_of_history {hist : History} {entry : hist.Place} {v : Frame.Run.Visit}
    (hv : (hist.pt entry).visit = some v) (hstart : v.frameStart = true)
    (hquiet : IsCallNode v.node = false) (sel : Nat) :
    (beforeCallback hist.points entry.val v.path sel).map Prod.fst = beforeSpawn v.node sel := by
  unfold beforeCallback beforeSpawn
  cases hfirst : firstCall hist.points entry.val v.path with
  | none =>
    rw [beforeCall, firstCallNode_of_history hv hstart hquiet, hfirst]
    rfl
  | some pair =>
    rcases pair with ⟨pt, k⟩
    change (match pt.visit.bind spawnOf with
      | some sp => if calldataSelector sp.child.message.context.calldata = sel then
          some (sp, returnPlace hist.points entry.val v.path k sp) else none
      | none => none).map Prod.fst = _
    have call := List.find?_some hfirst
    change (match pt.visit with
      | some caller => caller.path == v.path && (spawnOf caller).isSome
      | none => false) = true at call
    cases hvisit : pt.visit with
    | none => rw [hvisit] at call; cases call
    | some caller =>
      rw [hvisit, Bool.and_eq_true_iff] at call
      obtain ⟨sp, hspawn⟩ := Option.isSome_iff_exists.mp call.2
      rw [beforeCall_of_history_site hv hstart hquiet hfirst hvisit hspawn, Option.bind_some, hspawn]
      change (if calldataSelector sp.child.message.context.calldata = sel then
        some (sp, returnPlace hist.points entry.val v.path k sp) else none).map Prod.fst = _
      by_cases hsel : calldataSelector sp.child.message.context.calldata = sel
      · simp only [hsel, ↓reduceIte, Option.map_some, Option.bind_some]
        exact hspawn.symm
      · simp only [hsel, ↓reduceIte, Option.map_none, Option.bind_none]

/-- For the deployed manager, the entry instruction provides the quiet-entry condition. -/
theorem manager_beforeSpawn_of_history {hist : History} {entry : hist.Place} {v : Frame.Run.Visit}
    (hv : (hist.pt entry).visit = some v) (hstart : v.frameStart = true) (hmanager : ManagerFrame v.node)
    (sel : Nat) : (beforeCallback hist.points entry.val v.path sel).map Prod.fst = beforeSpawn v.node sel :=
  beforeSpawn_of_history hv hstart
    (Blanc.Lift.UniswapV4.PoolManager.managerFrame_entry_not_call hmanager) sel

end Blanc.V4.Proof

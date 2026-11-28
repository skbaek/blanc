import Blanc.Chain.SegmentBridgeVisits

/-! A frame's occurrence cannot straddle a point quiet for its storage account. -/

namespace Blanc.Chain

open Jaune

private theorem eventPoint_open {bn c outer} (v : Frame.Run.Visit) (ctx : CallContext)
    (h : ctx ∈ v.node.start.context :: v.enclosing) :
    ctx ∈ (eventPoint bn c outer (.visit v)).1.openFrames ∧
      ctx ∈ (eventPoint bn c outer (.exit v)).1.openFrames := by
  refine ⟨h, ?_⟩
  unfold eventPoint
  dsimp only
  split <;> exact h

/-- Along the events of a frame, both the frame and its enclosing calls stay open. -/
theorem eventsFrom_open {r out} (t : Frame.Run r (.exit out)) (ctx : CallContext) :
    ∀ path kept starts enc counter ev, ctx ∈ r.context :: enc →
      ev ∈ Frame.Run.eventsFrom t path kept starts enc counter →
      ∀ bn c outer, ctx ∈ (eventPoint bn c outer ev).1.openFrames := by
  suffices aux : ∀ {r e} (t : Frame.Run r e) (out : Except Fault Frame.Exit) (he : e = .exit out),
      ∀ path kept starts enc counter ev, ctx ∈ r.context :: enc →
        ev ∈ Frame.Run.eventsFrom (he ▸ t) path kept starts enc counter →
        ∀ bn c outer, ctx ∈ (eventPoint bn c outer ev).1.openFrames
    from aux t out rfl
  intro r e t
  induction t with
  | stop => intro out he; cases he
  | halt step =>
    intro out he path kept starts enc counter ev hctx hev bn c outer
    cases he
    rw [Frame.Run.eventsFrom] at hev
    obtain rfl := List.mem_singleton.mp hev
    exact (eventPoint_open _ ctx hctx).1
  | next step rest ih =>
    intro out he path kept starts enc counter ev hctx hev bn c outer
    subst he
    rw [Frame.Run.eventsFrom] at hev
    rcases List.mem_cons.mp hev with rfl | tail
    · exact (eventPoint_open _ ctx hctx).1
    · exact ih out rfl _ _ _ _ _ ev hctx tail bn c outer
  | callDone step enter resume rest ih =>
    intro out he path kept starts enc counter ev hctx hev bn c outer
    subst he
    rw [Frame.Run.eventsFrom] at hev
    rcases List.mem_cons.mp hev with rfl | tail
    · exact (eventPoint_open _ ctx hctx).1
    · exact ih out rfl _ _ _ _ _ ev hctx tail bn c outer
  | callRan step enter child resume rest ihc ih =>
    intro out he path kept starts enc counter ev hctx hev bn c outer
    subst he
    rw [Frame.Run.eventsFrom] at hev
    rcases List.mem_cons.mp hev with rfl | tail
    · exact (eventPoint_open _ ctx hctx).1
    · rcases List.mem_append.mp tail with within | after
      · exact ihc _ rfl _ _ _ _ _ ev (List.mem_cons_of_mem _ hctx) within bn c outer
      · rcases List.mem_cons.mp after with rfl | later
        · exact (eventPoint_open _ ctx hctx).2
        · exact ih out rfl _ _ _ _ _ ev hctx later bn c outer
  | callDoneEnd step enter resume =>
    intro out he path kept starts enc counter ev hctx hev bn c outer
    cases he
    rw [Frame.Run.eventsFrom] at hev
    obtain rfl := List.mem_singleton.mp hev
    exact (eventPoint_open _ ctx hctx).1
  | callRanEnd step enter child resume ihc =>
    intro out he path kept starts enc counter ev hctx hev bn c outer
    cases he
    rw [Frame.Run.eventsFrom] at hev
    rcases List.mem_cons.mp hev with rfl | tail
    · exact (eventPoint_open _ ctx hctx).1
    · rcases List.mem_append.mp tail with within | after
      · exact ihc _ rfl _ _ _ _ _ ev (List.mem_cons_of_mem _ hctx) within bn c outer
      · obtain rfl := List.mem_singleton.mp after
        exact (eventPoint_open _ ctx hctx).2

/-- If a located spine visit lies after a point that is quiet for its frame's storage account,
its frame entry lies after that quiet point too. -/
theorem entry_le_of_quiet {hist : History} {p entryAt : hist.Place} {v : Frame.Run.Visit}
    {i d : Nat} {n : Frame.Run.Node} {account : Address}
    (hquiet : Quiet account (hist.pt p)) (hctx : v.node.start.context.recipient = account)
    (he : (hist.pt entryAt).visit = some v) (hs : v.frameStart = true)
    (hn : (Frame.Run.spine v.node.run)[i]? = some n) (hd : (spinePos v.node.run)[i]? = some d)
    (hpost : p.val ≤ entryAt.val + d) : p ≤ entryAt := by
  let E := Frame.Run.eventsFrom v.node.run v.path v.kept true v.enclosing 0
  have hev := (spine_events v.node.run v.path v.kept true v.enclosing 0 i n d hn hd).1
  have hlt : d < E.length := (List.getElem?_eq_some_iff.mp hev).1
  change p.val ≤ entryAt.val
  by_contra! early
  have ho : p.val - entryAt.val < E.length := by omega
  let ev := E[p.val - entryAt.val]
  have hget : E[p.val - entryAt.val]? = some ev := List.getElem?_eq_getElem ho
  obtain ⟨bn, c, _, _, bounds⟩ := frame_points (getElem?_pt hist entryAt) he hs
  obtain ⟨outer, hpt⟩ := bounds (p.val - entryAt.val) ev hget
  rw [show entryAt.val + (p.val - entryAt.val) = p.val by omega, getElem?_pt hist p, Option.some.injEq] at hpt
  have hopen := eventsFrom_open v.node.run v.node.start.context v.path v.kept true v.enclosing 0 ev
    List.mem_cons_self (List.mem_of_getElem? hget) bn c outer
  exact hquiet.2.1 v.node.start.context (hpt ▸ hopen) hctx

end Blanc.Chain

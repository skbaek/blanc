import Blanc.Uniswap.V4.Proof.CallTriedFrame
import Blanc.Chain.FrameInProgress

/-!
# A call tried outside an account's frames is reached outside them

Goal `blanc-uniswap-line-v1`, the per-call layer. A call `c` tried in a block's next transaction
whose code ran, with no frame of account `a` in progress where it is made (`NoFrameInProgress a c`),
ran a frame `G` reached from the transaction's own frame outside `a`'s code
(`ReachedOutside a (rootNode execution) c.before G`), with what stood before it being exactly what
`CallTried.before` lists. So what holds where a walk reached outside the manager arrives (the
solvency invariants of `SolvencyInProgressCall.lean`) holds where the call starts.

`callsTried_reached` carries, beside the reach, any property `P` of frames that every entered
child inherits, as `tried_call_frame` does, and the call's frame entry (`ReachedCall`). The call's
code ran, or its message has a property `Q` that no child entered at once from a frame with `P`
has (`notDone`).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-- **The frame a tried call ran, reached outside `a`'s code from `F`**, with `extra` standing
before it: `G` has `P`, it is entered from a child frame `f` whose message is the call's, the call's
result is `G`'s exit settled, `G` starts in the call's start world, and the call lists what `G`
tried. -/
structure ReachedCall (a : Address) (P : Frame.Run.Node → Prop) (F : Frame.Run.Node)
    (extra : List Item) (made : CallMade) (G : Frame.Run.Node) : Prop where
  reached : ReachedOutside a F extra G
  holds : P G
  spawn : ∃ f : Frame, enter f = .run G.start ∧ made.call.message = f.message ∧
    made.call.result = G.exit >>= settle f
  start : made.call.start = G.start.state.world
  inside : made.inside = tried G.run

/-- What a call that ran lists for a later sibling's `before`, read through `keeping`, is what
`did` lists of it. -/
theorem keeping_if_succeeded {cr : Frame.Running} {raw : Except Fault Frame.Exit} (f : Frame)
    (child : Frame.Run cr (.exit raw)) :
    (if succeeded (raw >>= settle f) then keeping (fun _ => False) (tried child) else []) =
      (if succeeded (raw >>= settle f) then did child else []) := by
  by_cases kept : succeeded (raw >>= settle f) = true
  · have same : succeeded (raw >>= settle f) = Frame.settlementCommits f raw := by
      unfold Frame.settlementCommits succeeded
      cases raw >>= settle f with
      | error => rfl
      | ok result => cases result <;> rfl
    have finished : Frame.rawFinished raw = true :=
      Frame.finished_of_settlementCommits (frame := f) (by rw [← same]; exact kept)
    rw [ite_eq_left kept, ite_eq_left kept]
    exact keeping_never_tried child (fun out exited => by cases exited; exact finished)
  · rw [ite_eq_right kept, ite_eq_right kept]

private theorem other_of_mem {a : Address} {before : List Item} {r : Frame.Running}
    (outside : ∀ b, Item.step b ∈ before → RunsAs a b.context = false)
    (mem : Item.step r ∈ before) : r.context.recipient ≠ a := by
  intro same
  have h := outside r mem
  simp only [RunsAs, same, beq_self_eq_true, Bool.true_eq_false] at h

private theorem node_mem_own_spine {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) : (⟨r, out, t⟩ : Frame.Run.Node) ∈ Frame.Run.spine t := by
  rcases t <;> simp only [Frame.Run.spine, List.mem_cons, true_or]

/-- Within a frame `F` with `P`, from a node of its spine: a call that ran, listed among the calls
tried in what the node's run tried after `done`, with no step of `a`'s in what stood before it,
ran a frame reached outside `a` from the node, what stood before it being `done` and the walk's. -/
theorem callsTried_reached_aux {a : Address} {P : Frame.Run.Node → Prop}
    (child : ∀ {F w : Frame.Run.Node} {f : Frame} {p : Pending} {pc : Nat} {cr : Frame.Running}
      {out : Except Fault Frame.Exit} (run : Frame.Run cr (.exit out)), P F →
      w ∈ Frame.Run.spine F.run → step w.start = .ok (.spawn f p pc) → enter f = .run cr →
      P ⟨cr, out, run⟩)
    {Q : Message → Prop}
    (notDone : ∀ {F w : Frame.Run.Node} {f : Frame} {p : Pending} {pc : Nat}
      {res : Except Fault Frame.Result}, P F → w ∈ Frame.Run.spine F.run →
      step w.start = .ok (.spawn f p pc) → enter f = .done res → Q f.message → False)
    (F : Frame.Run.Node) (hP : P F) {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (wMem : (⟨r, out, t⟩ : Frame.Run.Node) ∈ Frame.Run.spine F.run)
    (done : List Item) {c : CallTried} (member : c ∈ callsTried done (tried t))
    (ran : c.made.call.ranCode = true ∨ Q c.made.call.message)
    (outside : ∀ b, Item.step b ∈ c.before → RunsAs a b.context = false) :
    ∃ extra G, c.before = done ++ extra ∧ ReachedCall a P ⟨r, out, t⟩ extra c.made G := by
  cases t with
  | halt hs =>
    rw [tried, callsTried, callsTried] at member
    cases member
  | next hs rest =>
    rw [tried, callsTried] at member
    obtain ⟨extra, G, before, frame⟩ :=
      callsTried_reached_aux child notDone F hP rest (spine_mem_parentNext wMem rfl) _ member ran outside
    have other := other_of_mem (r := r) outside (by rw [before]; simp only [List.mem_append, List.mem_cons, true_or, or_true])
    refine ⟨Item.step r :: extra, G, by rw [before, List.append_assoc, List.singleton_append], ?_⟩
    exact ⟨ReachedOutside.next (n := ⟨r, out, .next hs rest⟩) other rfl frame.reached, frame.holds,
      frame.spawn, frame.start, frame.inside⟩
  | callDone hs hen hres rest =>
    rw [tried, callsTried, callsTried] at member
    rcases List.mem_cons.mp member with rfl | member
    · exact (notDone hP wMem hs hen (ran.resolve_left fun h => nomatch h)).elim
    rcases List.mem_append.mp member with member | member
    · rw [callsTried] at member
      cases member
    obtain ⟨extra, G, before, frame⟩ :=
      callsTried_reached_aux child notDone F hP rest (spine_mem_parentNext wMem rfl) _ member ran outside
    have other := other_of_mem (r := r) outside (by rw [before]; simp only [List.mem_append, List.mem_cons, true_or, or_true])
    refine ⟨headItems ⟨r, out, .callDone hs hen hres rest⟩ ++ extra, G, ?_, ?_⟩
    · rw [before]
      simp only [headItems, keeping, ite_self, List.append_assoc, List.cons_append,
        List.nil_append]
    · exact ⟨ReachedOutside.next other rfl frame.reached, frame.holds, frame.spawn, frame.start,
        frame.inside⟩
  | @callRan _ f pending pc cr raw state _ hs hen childRun hres rest =>
    rw [tried, callsTried, callsTried] at member
    have childP : P ⟨cr, raw, childRun⟩ := child childRun hP wMem hs hen
    rcases List.mem_cons.mp member with rfl | member
    · have other := other_of_mem (r := r) outside (by simp only [List.mem_append, List.mem_cons, true_or, or_true])
      refine ⟨[Item.step r], ⟨cr, raw, childRun⟩, rfl, ?_⟩
      exact ⟨ReachedOutside.enter (n := ⟨r, out, .callRan hs hen childRun hres rest⟩) other rfl
        (.here _), childP, ⟨f, hen, rfl, rfl⟩, rfl, rfl⟩
    rcases List.mem_append.mp member with member | member
    · obtain ⟨extra, G, before, frame⟩ :=
        callsTried_reached_aux child notDone _ childP childRun (node_mem_own_spine childRun) _ member ran
          outside
      have other := other_of_mem (r := r) outside (by rw [before]; simp only [List.mem_append, List.mem_cons, true_or, or_true])
      refine ⟨Item.step r :: extra, G, by rw [before, List.append_assoc, List.singleton_append], ?_⟩
      exact ⟨ReachedOutside.enter (n := ⟨r, out, .callRan hs hen childRun hres rest⟩) other rfl
        frame.reached, frame.holds, frame.spawn, frame.start, frame.inside⟩
    · obtain ⟨extra, G, before, frame⟩ :=
        callsTried_reached_aux child notDone F hP rest (spine_mem_parentNext wMem rfl) _ member ran outside
      have other := other_of_mem (r := r) outside (by rw [before]; simp only [List.mem_append, List.mem_cons, true_or, or_true])
      refine ⟨headItems ⟨r, out, .callRan hs hen childRun hres rest⟩ ++ extra, G, ?_, ?_⟩
      · rw [before]
        simp only [headItems, keeping_if_succeeded f childRun, List.append_assoc, List.cons_append,
          List.nil_append]
      · exact ⟨ReachedOutside.next other rfl frame.reached, frame.holds, frame.spawn, frame.start,
          frame.inside⟩
  | callDoneEnd hs hen hres =>
    rw [tried, callsTried, callsTried] at member
    rcases List.mem_cons.mp member with rfl | member
    · exact (notDone hP wMem hs hen (ran.resolve_left fun h => nomatch h)).elim
    rcases List.mem_append.mp member with member | member
    · rw [callsTried] at member
      cases member
    · rw [callsTried] at member
      cases member
  | @callRanEnd _ f pending pc cr raw _ hs hen childRun hres =>
    rw [tried, callsTried, callsTried] at member
    have childP : P ⟨cr, raw, childRun⟩ := child childRun hP wMem hs hen
    rcases List.mem_cons.mp member with rfl | member
    · have other := other_of_mem (r := r) outside (by simp only [List.mem_append, List.mem_cons, true_or, or_true])
      refine ⟨[Item.step r], ⟨cr, raw, childRun⟩, rfl, ?_⟩
      exact ⟨ReachedOutside.enter (n := ⟨r, out, .callRanEnd hs hen childRun hres⟩) other rfl
        (.here _), childP, ⟨f, hen, rfl, rfl⟩, rfl, rfl⟩
    rcases List.mem_append.mp member with member | member
    · obtain ⟨extra, G, before, frame⟩ :=
        callsTried_reached_aux child notDone _ childP childRun (node_mem_own_spine childRun) _ member ran
          outside
      have other := other_of_mem (r := r) outside (by rw [before]; simp only [List.mem_append, List.mem_cons, true_or, or_true])
      refine ⟨Item.step r :: extra, G, by rw [before, List.append_assoc, List.singleton_append], ?_⟩
      exact ⟨ReachedOutside.enter (n := ⟨r, out, .callRanEnd hs hen childRun hres⟩) other rfl
        frame.reached, frame.holds, frame.spawn, frame.start, frame.inside⟩
    · rw [callsTried] at member
      cases member
termination_by sizeOf t

/-- **A call tried in a transaction outside `a`'s frames is reached outside them.** A call `c`
tried in what the transaction's call tried is the transaction's own call, or, when its code ran (or its message has `Q`, which no child entered
at once has) and no frame of `a` is in progress where it is made, it ran a frame with `P` reached from the
transaction's own frame outside `a`'s code, with exactly `c.before` standing before it
(`ReachedCall`). -/
theorem callsTried_reached {a : Address} {P : Frame.Run.Node → Prop}
    (child : ∀ {F w : Frame.Run.Node} {f : Frame} {p : Pending} {pc : Nat} {cr : Frame.Running}
      {out : Except Fault Frame.Exit} (run : Frame.Run cr (.exit out)), P F →
      w ∈ Frame.Run.spine F.run → step w.start = .ok (.spawn f p pc) → enter f = .run cr →
      P ⟨cr, out, run⟩)
    {Q : Message → Prop}
    (notDone : ∀ {F w : Frame.Run.Node} {f : Frame} {p : Pending} {pc : Nat}
      {res : Except Fault Frame.Result}, P F → w ∈ Frame.Run.spine F.run →
      step w.start = .ok (.spawn f p pc) → enter f = .done res → Q f.message → False)
    {execution : TopLevel.Execution} (hP : P (rootNode execution)) {c : CallTried}
    (member : c ∈ callsTried [] [allTried execution])
    (ran : c.made.call.ranCode = true ∨ Q c.made.call.message)
    (outside : NoFrameInProgress a c) :
    c = ownCall execution ∨ ∃ G, ReachedCall a P (rootNode execution) c.before c.made G := by
  unfold allTried at member
  rw [callsTried] at member
  rcases List.mem_cons.mp member with rfl | member
  · exact .inl rfl
  rcases List.mem_append.mp member with member | member
  · obtain ⟨extra, G, before, frame⟩ := callsTried_reached_aux child notDone (rootNode execution) hP
      execution.run (node_mem_own_spine execution.run) [] member ran outside
    rw [List.nil_append] at before
    rw [before]
    exact .inr ⟨G, frame⟩
  · rw [callsTried] at member
    cases member

end Blanc.V4.Proof

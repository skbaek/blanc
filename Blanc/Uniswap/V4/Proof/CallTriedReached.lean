import Blanc.Uniswap.V4.Headline.WithdrawalCall
import Blanc.Chain.FrameInProgress
import Blanc.Chain.SpineCarry
import Blanc.Chain.DidCallSites
import Blanc.Lift.Store

/-!
# A call tried outside an account's frames is reached outside them

Goal `blanc-uniswap-line-v1`, the per-call layer. A call tried outside an account's frames is
either the transaction's own call, reached at the start of a callee's run (`ReachedCall`), or
reached at the caller's instruction when entry completes immediately (`ReachedDone`). In the
last case, what stood before the call consists of the walk's items and the spawning instruction.
The walk carries any property of frames that every entered child inherits.

`triedInNext_reached` covers all three cases. `callsTried_reached` selects the running case for
nested calls whose code ran or whose message rules out immediate entry completion.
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
  /-- A caller that resumes records its new world. If resumption fails, the trace
  records the entry world, even when the child itself returned successfully. -/
  outcome : (∃ (prior : List Item) (site : Frame.Run.Node) (c : RanAt site 0), extra = prior ++ [.step site.start] ∧
    ReachedOutside a F prior site ∧ site.start.context.recipient ≠ a ∧ c.node = site ∧
    made.call = c.made ∧ G = c.childNode ∧ made.after = c.state.world) ∨
    (made.after = made.call.start ∧ ∃ (prior : List Item) (site : Frame.Run.Node)
        (f : Frame) (p : Pending) (pc : Nat), ReachedOutside a F prior site ∧
      step site.start = .ok (.spawn f p pc) ∧
      resumeCaller site.start.context.block.rules f p made.call.result = .error site.exit ∧
      site.start.context.recipient ≠ a ∧ enteredNode? site = some G ∧
      enter f = .run G.start ∧ made.call.message = f.message)

/-- A call whose entry finished immediately, reached at the spawning instruction. Its recorded
post-world is the resumed caller's world, or the call's entry world if the caller failed to take
the reply. -/
structure ReachedDone (a : Address) (P : Frame.Run.Node → Prop) (F : Frame.Run.Node)
    (before : List Item) (made : CallMade) (site : Frame.Run.Node) : Prop where
  reached : ∃ prior, before = prior ++ [.step site.start] ∧ ReachedOutside a F prior site
  other : site.start.context.recipient ≠ a
  parent : ∃ W, P W ∧ site ∈ Frame.Run.spine W.run
  caller : made.call.caller = some site.start.context
  ranCode : made.call.ranCode = false
  inside : made.inside = []
  spawn : ∃ (f : Frame) (p : Pending) (pc : Nat),
    step site.start = .ok (.spawn f p pc) ∧ enter f = .done made.call.result ∧
    made.call.message = f.message ∧ made.call.start = f.enteredWorld ∧
    ((∃ s, site.head = .callDone f made.call.result pc s ∧
        resumeCaller site.start.context.block.rules f p made.call.result = .ok s ∧
        made.after = s.world) ∨
      (site.head = .callDoneEnd f made.call.result site.exit ∧
        resumeCaller site.start.context.block.rules f p made.call.result = .error site.exit ∧
        made.after = f.enteredWorld))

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

private theorem reached_prepend {a : Address} {P : Frame.Run.Node → Prop} {F w : Frame.Run.Node}
    {items before : List Item} {made : CallMade}
    (extend : ∀ {n prior}, ReachedOutside a w prior n → ReachedOutside a F (items ++ prior) n)
    (reached : (∃ G, ReachedCall a P w before made G) ∨
      (∃ site, ReachedDone a P w before made site)) :
    (∃ G, ReachedCall a P F (items ++ before) made G) ∨
      (∃ site, ReachedDone a P F (items ++ before) made site) := by
  rcases reached with ⟨G, frame⟩ | ⟨site, done⟩
  · refine .inl ⟨G, ⟨extend frame.reached, frame.holds, frame.spawn, frame.start, frame.inside, ?_⟩⟩
    rcases frame.outcome with ⟨prior, site, c, eq, reached, facts⟩ | unchanged
    · exact .inl ⟨items ++ prior, site, c, by rw [eq, List.append_assoc], extend reached, facts⟩
    · obtain ⟨same, prior, site, f, p, pc, walk, rest⟩ := unchanged
      exact .inr ⟨same, items ++ prior, site, f, p, pc, extend walk, rest⟩
  · obtain ⟨prior, beforeEq, walk⟩ := done.reached
    exact .inr ⟨site, ⟨⟨items ++ prior, by rw [beforeEq, List.append_assoc], extend walk⟩,
      done.other, done.parent, done.caller, done.ranCode, done.inside, done.spawn⟩⟩

private theorem callsTried_reached_or_done_aux {a : Address} {P : Frame.Run.Node → Prop}
    (child : ∀ {F w : Frame.Run.Node} {f : Frame} {p : Pending} {pc : Nat} {cr : Frame.Running}
      {out : Except Fault Frame.Exit} (run : Frame.Run cr (.exit out)), P F →
      w ∈ Frame.Run.spine F.run → step w.start = .ok (.spawn f p pc) → enter f = .run cr →
      P ⟨cr, out, run⟩)
    (F : Frame.Run.Node) (hP : P F) {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (wMem : (⟨r, out, t⟩ : Frame.Run.Node) ∈ Frame.Run.spine F.run)
    (done : List Item) {c : CallTried} (member : c ∈ callsTried done (tried t))
    (outside : ∀ b, Item.step b ∈ c.before → RunsAs a b.context = false) :
    ∃ extra, c.before = done ++ extra ∧
      ((∃ G, ReachedCall a P ⟨r, out, t⟩ extra c.made G) ∨
        (∃ site, ReachedDone a P ⟨r, out, t⟩ extra c.made site)) := by
  cases t with
  | halt hs =>
    rw [tried, callsTried, callsTried] at member
    cases member
  | next hs rest =>
    rw [tried, callsTried] at member
    obtain ⟨extra, before, reached⟩ :=
      callsTried_reached_or_done_aux child F hP rest (spine_mem_parentNext wMem rfl) _ member outside
    have other := other_of_mem (r := r) outside (by rw [before]; simp only [List.mem_append, List.mem_cons, true_or, or_true])
    refine ⟨Item.step r :: extra, by rw [before, List.append_assoc, List.singleton_append], ?_⟩
    exact reached_prepend (items := [.step r]) (fun walk => ReachedOutside.next other rfl walk) reached
  | @callDone _ f pending pc res s _ hs hen hres rest =>
    rw [tried, callsTried, callsTried] at member
    rcases List.mem_cons.mp member with rfl | member
    · have other := other_of_mem (r := r) outside (List.mem_append_right _ List.mem_cons_self)
      exact ⟨[.step r], rfl, .inr ⟨_, ⟨⟨[], rfl, .here _⟩, other, ⟨F, hP, wMem⟩, rfl, rfl,
        rfl, ⟨f, pending, pc, hs, hen, rfl, rfl, .inl ⟨s, rfl, hres, rfl⟩⟩⟩⟩⟩
    rcases List.mem_append.mp member with member | member
    · rw [callsTried] at member
      cases member
    obtain ⟨extra, before, reached⟩ :=
      callsTried_reached_or_done_aux child F hP rest (spine_mem_parentNext wMem rfl) _ member outside
    have other := other_of_mem (r := r) outside (by rw [before]; simp only [List.mem_append, List.mem_cons, true_or, or_true])
    refine ⟨headItems ⟨r, out, .callDone hs hen hres rest⟩ ++ extra, ?_, ?_⟩
    · rw [before]
      simp only [headItems, keeping, ite_self, List.append_assoc, List.cons_append,
        List.nil_append]
    · exact reached_prepend (fun walk => ReachedOutside.next other rfl walk) reached
  | @callRan _ f pending pc cr raw state _ hs hen childRun hres rest =>
    rw [tried, callsTried, callsTried] at member
    have childP : P ⟨cr, raw, childRun⟩ := child childRun hP wMem hs hen
    rcases List.mem_cons.mp member with rfl | member
    · have other := other_of_mem (r := r) outside (by simp only [List.mem_append, List.mem_cons, true_or, or_true])
      refine ⟨[Item.step r], rfl, .inl ⟨⟨cr, raw, childRun⟩, ?_⟩⟩
      let site : Frame.Run.Node := ⟨r, out, .callRan hs hen childRun hres rest⟩
      let c : RanAt site 0 :=
        ⟨r, f, pending, pc, cr, raw, state, out, hs, hen, childRun, hres, rest, spine_zero _⟩
      exact ⟨ReachedOutside.enter other rfl (.here _), childP, ⟨f, hen, rfl, rfl⟩, rfl, rfl,
        .inl ⟨[], site, c, rfl, .here _, other, rfl, rfl, rfl, rfl⟩⟩
    rcases List.mem_append.mp member with member | member
    · obtain ⟨extra, before, reached⟩ :=
        callsTried_reached_or_done_aux child _ childP childRun (Blanc.Lift.spine_self_mem _) _ member outside
      have other := other_of_mem (r := r) outside (by rw [before]; simp only [List.mem_append, List.mem_cons, true_or, or_true])
      refine ⟨Item.step r :: extra, by rw [before, List.append_assoc, List.singleton_append], ?_⟩
      exact reached_prepend (items := [.step r]) (fun walk => ReachedOutside.enter other rfl walk) reached
    · obtain ⟨extra, before, reached⟩ :=
        callsTried_reached_or_done_aux child F hP rest (spine_mem_parentNext wMem rfl) _ member outside
      have other := other_of_mem (r := r) outside (by rw [before]; simp only [List.mem_append, List.mem_cons, true_or, or_true])
      refine ⟨headItems ⟨r, out, .callRan hs hen childRun hres rest⟩ ++ extra, ?_, ?_⟩
      · rw [before]
        simp only [headItems, keeping_if_succeeded f childRun, List.append_assoc, List.cons_append,
          List.nil_append]
      · exact reached_prepend (fun walk => ReachedOutside.next other rfl walk) reached
  | @callDoneEnd _ f pending pc res _ hs hen hres =>
    rw [tried, callsTried, callsTried] at member
    rcases List.mem_cons.mp member with rfl | member
    · have other := other_of_mem (r := r) outside (List.mem_append_right _ List.mem_cons_self)
      exact ⟨[.step r], rfl, .inr ⟨_, ⟨⟨[], rfl, .here _⟩, other, ⟨F, hP, wMem⟩, rfl, rfl,
        rfl, ⟨f, pending, pc, hs, hen, rfl, rfl, .inr ⟨rfl, hres, rfl⟩⟩⟩⟩⟩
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
      refine ⟨[Item.step r], rfl, .inl ⟨⟨cr, raw, childRun⟩, ?_⟩⟩
      exact ⟨ReachedOutside.enter other rfl (.here _), childP, ⟨f, hen, rfl, rfl⟩, rfl, rfl,
        .inr ⟨rfl, [], _, f, pending, pc, .here _, hs, hres, other, rfl, hen, rfl⟩⟩
    rcases List.mem_append.mp member with member | member
    · obtain ⟨extra, before, reached⟩ :=
        callsTried_reached_or_done_aux child _ childP childRun (Blanc.Lift.spine_self_mem _) _ member outside
      have other := other_of_mem (r := r) outside (by rw [before]; simp only [List.mem_append, List.mem_cons, true_or, or_true])
      refine ⟨Item.step r :: extra, by rw [before, List.append_assoc, List.singleton_append], ?_⟩
      exact reached_prepend (items := [.step r]) (fun walk => ReachedOutside.enter other rfl walk) reached
    · rw [callsTried] at member
      cases member
termination_by sizeOf t

private theorem callsTried_reached_or_done {a : Address} {P : Frame.Run.Node → Prop}
    (child : ∀ {F w : Frame.Run.Node} {f : Frame} {p : Pending} {pc : Nat} {cr : Frame.Running}
      {out : Except Fault Frame.Exit} (run : Frame.Run cr (.exit out)), P F →
      w ∈ Frame.Run.spine F.run → step w.start = .ok (.spawn f p pc) → enter f = .run cr →
      P ⟨cr, out, run⟩)
    {execution : TopLevel.Execution} (hP : P (rootNode execution)) {c : CallTried}
    (member : c ∈ callsTried [] [allTried execution]) (outside : NoFrameInProgress a c) :
    c = ownCall execution ∨ (∃ G, ReachedCall a P (rootNode execution) c.before c.made G) ∨
      (∃ site, ReachedDone a P (rootNode execution) c.before c.made site) := by
  unfold allTried at member
  rw [callsTried] at member
  rcases List.mem_cons.mp member with rfl | member
  · exact .inl rfl
  rcases List.mem_append.mp member with member | member
  · obtain ⟨extra, before, reached⟩ := callsTried_reached_or_done_aux child (rootNode execution) hP
      execution.run (Blanc.Lift.spine_self_mem (rootNode execution)) [] member outside
    rw [List.nil_append] at before
    rw [before]
    exact .inr reached
  · rw [callsTried] at member
    cases member

/-- A call tried in the next transaction outside account `a`'s frames is the transaction's own
call, a call reached at the start of its callee's run, or an immediate call reached at its caller's
spawning instruction. -/
theorem triedInNext_reached {a : Address} {P : Frame.Run.Node → Prop}
    (child : ∀ {F w : Frame.Run.Node} {f : Frame} {p : Pending} {pc : Nat} {cr : Frame.Running}
      {out : Except Fault Frame.Exit} (run : Frame.Run cr (.exit out)), P F →
      w ∈ Frame.Run.spine F.run → step w.start = .ok (.spawn f p pc) → enter f = .run cr →
      P ⟨cr, out, run⟩)
    {hist : History} {landing : BlockInProgress hist} {tx : Jaune.Transaction}
    {admitted : Transaction.Admitted} {execution : TopLevel.Execution} (hP : P (rootNode execution))
    {c : CallTried} (triedIn : TriedInNext landing tx admitted execution c)
    (outside : NoFrameInProgress a c) :
    c = ownCall execution ∨ (∃ G, ReachedCall a P (rootNode execution) c.before c.made G) ∨
      (∃ site, ReachedDone a P (rootNode execution) c.before c.made site) :=
  callsTried_reached_or_done child hP triedIn.2.2 outside

private theorem ReachedDone.excluded {a : Address} {P : Frame.Run.Node → Prop}
    {F site : Frame.Run.Node} {before : List Item} {made : CallMade} {Q : Message → Prop}
    (done : ReachedDone a P F before made site)
    (notDone : ∀ {F w : Frame.Run.Node} {f : Frame} {p : Pending} {pc : Nat}
      {res : Except Fault Frame.Result}, P F → w ∈ Frame.Run.spine F.run →
      step w.start = .ok (.spawn f p pc) → enter f = .done res → Q f.message → False)
    (ran : made.call.ranCode = true ∨ Q made.call.message) : False := by
  rcases ran with ran | msg
  · exact nomatch done.ranCode.symm.trans ran
  obtain ⟨W, holds, mem⟩ := done.parent
  obtain ⟨f, p, pc, stepped, entered, message, _, _⟩ := done.spawn
  exact notDone holds mem stepped entered (message ▸ msg)

/-- Within a frame `F` with `P`, from a node of its spine: a nested call whose code ran or whose
message rules out immediate completion reached its callee's frame outside `a`, with what stood
before it given by `done` and the walk's items. -/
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
  obtain ⟨extra, before, ⟨G, reached⟩ | ⟨site, reached⟩⟩ :=
    callsTried_reached_or_done_aux child F hP t wMem done member outside
  · exact ⟨extra, G, before, reached⟩
  · exact (reached.excluded notDone ran).elim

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
  rcases callsTried_reached_or_done child hP member outside with own | frame | ⟨_, done⟩
  · exact .inl own
  · exact .inr frame
  · exact (done.excluded notDone ran).elim

end Blanc.V4.Proof

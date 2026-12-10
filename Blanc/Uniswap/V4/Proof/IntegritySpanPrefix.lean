import Blanc.Chain.FrameInProgress
import Blanc.Uniswap.V4.Proof.IntegrityPosmStep

/-!
# The span prefix of the integrity carry (C2, unit U5)

Goal `blanc-uniswap-line-v1`, C2 unit U5. The companion (`SpanCarryStatement`) reads frames that
end in an exceptional halt or revert inside `attempt execution`: `ownCalls` lists the outside calls
a frame of the two contracts made before it halted. `SpineCarry` (`Chain/SpineCarry.lean`) carries
the invariant only along frames that finish. This file gives the prefix form.

**Where the prefix carry stops.** In a frame that does not finish, the deployed `permit` and
`permitForAll` may store an approval or an operator for a stranger and then halt
(`FinishesOrQuietAfter`). After that store the invariant (`KeptAt`, part 3) fails at every node of
the frame. The frame makes no call at or after the store (`NoCallAfter`), so nothing it does
afterwards is a call anyone observes, and no frame is entered from there. So the prefix rule for a
plain step concludes the invariant **or** `NoCallAfter` at the step (`PrefixCarry.next`), and the
prefix carry concludes, at each node of the frame, the invariant up to that node or `NoCallAfter`
there (`PrefixCarry.frame`).

* `Reached P F before n`: `ReachedOutside` with the guard a predicate on the node walked
  (`ReachedOutside.toReached`, `Reached.toOutside`), with `Reached.before_eq` and
  `Reached.steps_tried`.
* `PrefixCarry FrmP Frm Jumped Inv Seen`: the per-node rules for frames `FrmP` of unknown fate. A
  kept call into a frame `Frm` is crossed by `SpineCarry.frame` (the frame-level lemma of the
  block carry, U4), a jumped one by `jumped`, a failed one by `rollback`.
* `PrefixCarry.frame`: in a frame `FrmP`, entered where `Inv` holds: at every node, `Inv` up to it
  or `NoCallAfter` there; every item of `did` is `Seen`.
* `PrefixCarry.reached`: along a walk `Reached Guard` from a node of such a frame, entering only
  frames the rules admit (`enterFrm`): at the place, `Inv` up to it in its frame or `NoCallAfter`;
  every item that stood before it is `Seen`. `PrefixCarry.reached_enter`: the callee a reached call
  node enters starts where `Inv` holds.
* `SpineCarry.toPrefix`: rules for finished frames, with a node-level entry rule, are prefix rules.
* The Posm instance: `PosmPrefixHyps` (`PosmStepHyps` without the frame-level permit exclusion,
  which holds only of a frame that finishes), and the rules `PosmPrefixHyps.next` (the prefix form
  of U3's `next`), `PosmPrefixHyps.callDone`, `PosmPrefixHyps.enter` (node form, from
  `integrityInv_enter`, which holds of any frame where the two contracts have code); `rollback`
  and `callSeen` are U3's `integrityInv_rollback` and `integritySeen_ran`; `step` is `trivial`.
  `PosmPrefixHyps.toStep` gives U3's hypotheses for a frame that finishes, `ofStep` the converse.
-/

namespace Blanc.Chain

open Jaune Blanc.Chain.CallView

/-! ## A place reached along frames a predicate admits -/

/-- **A place reached in frames in progress, each node walked admitted by `P`.**
`ReachedOutside a` is `Reached (·.start.context.recipient ≠ a)`. `before` is what had been done on
the way, as it stood when `n` was reached (`headItems` of each node crossed). -/
inductive Reached (P : Frame.Run.Node → Prop) : Frame.Run.Node → List Item → Frame.Run.Node → Prop
  /-- A node is reached from itself, with nothing done on the way. -/
  | here (n : Frame.Run.Node) : Reached P n [] n
  /-- Through the first step of a frame that goes on, and the call it made, if any. -/
  | next {n resumed m : Frame.Run.Node} {before : List Item}
      (guard : P n) (resumes : n.parentNext = some resumed)
      (rest : Reached P resumed before m) : Reached P n (headItems n ++ before) m
  /-- Into a callee whose code runs, the caller's frame still in progress. -/
  | enter {n callee m : Frame.Run.Node} {before : List Item}
      (guard : P n) (enters : enteredNode? n = some callee)
      (rest : Reached P callee before m) : Reached P n (.step n.start :: before) m

/-- A walk a predicate admits is admitted by a weaker one. -/
theorem Reached.mono {P Q : Frame.Run.Node → Prop} (imp : ∀ n, P n → Q n)
    {F n : Frame.Run.Node} {before : List Item} (reached : Reached P F before n) :
    Reached Q F before n := by
  induction reached with
  | here n => exact .here n
  | next guard resumes _ ih => exact .next (imp _ guard) resumes ih
  | enter guard enters _ ih => exact .enter (imp _ guard) enters ih

/-- `ReachedOutside a` is a walk guarded by "not `a`'s code". -/
theorem ReachedOutside.toReached {a : Address} {F n : Frame.Run.Node} {before : List Item}
    (reached : ReachedOutside a F before n) :
    Reached (fun m => m.start.context.recipient ≠ a) F before n := by
  induction reached with
  | here n => exact .here n
  | next other resumes _ ih => exact .next other resumes ih
  | enter other enters _ ih => exact .enter other enters ih

/-- A walk guarded by "not `a`'s code" is `ReachedOutside a`. -/
theorem Reached.toOutside {a : Address} {F n : Frame.Run.Node} {before : List Item}
    (reached : Reached (fun m => m.start.context.recipient ≠ a) F before n) :
    ReachedOutside a F before n := by
  induction reached with
  | here n => exact .here n
  | next other resumes _ ih => exact .next other resumes ih
  | enter other enters _ ih => exact .enter other enters ih

/-- What stood before a reached place is nothing, the place being the start itself, or starts with
the first step of the walk. -/
theorem Reached.before_eq {P : Frame.Run.Node → Prop} {F n : Frame.Run.Node} {before : List Item}
    (reached : Reached P F before n) :
    (before = [] ∧ n = F) ∨ ∃ rest, before = .step F.start :: rest := by
  induction reached with
  | here n => exact Or.inl ⟨rfl, rfl⟩
  | @next n resumed m before _ _ _ _ =>
    refine Or.inr ?_
    rcases n with ⟨r, out, run⟩
    cases run <;> exact ⟨_, rfl⟩
  | enter _ _ _ _ => exact Or.inr ⟨_, rfl⟩

/-- **What a node's spine tries is what its first step tried, then what the node it resumes at
tries**; the steps of `headItems` are among the first part. -/
theorem tried_parentNext {n resumed : Frame.Run.Node} (resumes : n.parentNext = some resumed) :
    ∃ head, tried n.run = head ++ tried resumed.run ∧
      ∀ b, Item.step b ∈ everywhere (headItems n) → Item.step b ∈ everywhere head := by
  rcases n with ⟨r, out, run⟩
  cases run with
  | halt hs => cases resumes
  | callDoneEnd hs hen hres => cases resumes
  | callRanEnd hs hen child hres => cases resumes
  | @next _ pc state _ hs tail =>
    obtain rfl : (⟨_, out, tail⟩ : Frame.Run.Node) = resumed := Option.some.inj resumes
    refine ⟨[.step r], ?_, fun b seen => seen⟩
    change tried (Frame.Run.next hs tail) = _
    rw [tried]
    rfl
  | @callDone _ f pending pc result state _ hs hen hres tail =>
    obtain rfl : (⟨_, out, tail⟩ : Frame.Run.Node) = resumed := Option.some.inj resumes
    refine ⟨[.step r, .call ⟨some r.context, f.message, false, f.enteredWorld, result⟩ []
      state.world], ?_, fun b seen => seen⟩
    change tried (Frame.Run.callDone hs hen hres tail) = _
    rw [tried]
    rfl
  | @callRan _ f pending pc cr raw state _ hs hen child hres tail =>
    obtain rfl : (⟨_, out, tail⟩ : Frame.Run.Node) = resumed := Option.some.inj resumes
    refine ⟨[.step r, .call ⟨some r.context, f.message, true, cr.state.world, raw >>= settle f⟩
      (tried child) state.world], ?_, fun b seen => ?_⟩
    · change tried (Frame.Run.callRan hs hen child hres tail) = _
      rw [tried]
      rfl
    · have seen' : Item.step b ∈ everywhere [Item.step r,
          Item.call ⟨some r.context, f.message, true, cr.state.world, raw >>= settle f⟩
            (if succeeded (raw >>= settle f) then did child else []) state.world] := seen
      refine step_mem_everywhere_call.mpr ?_
      rcases step_mem_everywhere_call.mp seen' with same | inChild
      · exact Or.inl same
      · by_cases kept : succeeded (raw >>= settle f) = true
        · rw [ite_eq_left kept] at inChild
          exact Or.inr (step_did_tried child b inChild)
        · rw [ite_eq_right kept] at inChild
          simp only [everywhere, List.not_mem_nil] at inChild

/-- **The steps a callee tries are steps its caller's node tries**, as is the calling step. -/
theorem tried_entered {n callee : Frame.Run.Node} (enters : enteredNode? n = some callee) :
    ∀ b, (b = n.start ∨ Item.step b ∈ everywhere (tried callee.run)) →
      Item.step b ∈ everywhere (tried n.run) := by
  intro b inside
  rcases n with ⟨r, out, run⟩
  cases run with
  | halt hs => cases enters
  | next hs tail => cases enters
  | callDone hs hen hres tail => cases enters
  | callDoneEnd hs hen hres => cases enters
  | @callRan _ f pending pc cr raw state _ hs hen child hres tail =>
    obtain rfl : (⟨_, _, child⟩ : Frame.Run.Node) = callee := Option.some.inj enters
    change Item.step b ∈ everywhere (tried (Frame.Run.callRan hs hen child hres tail))
    rw [tried]
    exact (mem_everywhere_append (xs := [Item.step r,
      Item.call ⟨some r.context, f.message, true, cr.state.world, raw >>= settle f⟩
        (tried child) state.world])).mpr (Or.inl (step_mem_everywhere_call.mpr inside))
  | @callRanEnd _ f pending pc cr raw _ hs hen child hres =>
    obtain rfl : (⟨_, _, child⟩ : Frame.Run.Node) = callee := Option.some.inj enters
    change Item.step b ∈ everywhere (tried (Frame.Run.callRanEnd hs hen child hres))
    rw [tried]
    exact step_mem_everywhere_call.mpr inside

/-- **Each step that stood before a reached place is a step the starting node tried**, nested
calls included. -/
theorem Reached.steps_tried {P : Frame.Run.Node → Prop} {F n : Frame.Run.Node} {before : List Item}
    (reached : Reached P F before n) :
    ∀ b, Item.step b ∈ everywhere before → Item.step b ∈ everywhere (tried F.run) := by
  induction reached with
  | here n => intro b seen; simp only [everywhere, List.not_mem_nil] at seen
  | next _ resumes _ ih =>
    intro b seen
    obtain ⟨head, eq, headSteps⟩ := tried_parentNext resumes
    rw [eq]
    rcases mem_everywhere_append.mp seen with inHead | inRest
    · exact mem_everywhere_append.mpr (Or.inl (headSteps b inHead))
    · exact mem_everywhere_append.mpr (Or.inr (ih b inRest))
  | enter _ enters _ ih =>
    intro b seen
    rw [everywhere] at seen
    rcases List.mem_cons.mp seen with isStep | inRest
    · exact tried_entered enters b (Or.inl (Item.step.inj isStep))
    · exact tried_entered enters b (Or.inr (ih b inRest))

end Blanc.Chain

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline
open Blanc.Lift.UniswapV4.PoolManager (mem_spine_trans)

/-! ## Spine facts -/

/-- A node is the first node of its own spine. -/
theorem spine_zero_node (n : Frame.Run.Node) : (Frame.Run.spine n.run)[0]? = some n := by
  rcases n with ⟨r, out, run⟩
  exact spine_zero run

/-- The node a spine node resumes at is the next node of the spine. -/
theorem spine_succ_of_parentNext {F n m : Frame.Run.Node} {i : Nat}
    (at_ : (Frame.Run.spine F.run)[i]? = some n) (next : n.parentNext = some m) :
    (Frame.Run.spine F.run)[i + 1]? = some m := by
  have dropped := spine_drop F.run i n at_
  rw [Blanc.Lift.spine_of_parentNext_some next] at dropped
  have one : (List.drop i (Frame.Run.spine F.run))[1]? = some m := by
    rw [← dropped, List.getElem?_cons_succ]
    exact spine_zero_node m
  rw [List.getElem?_drop] at one
  exact one

/-- `Inv` up to `i`, and at the next node, is `Inv` up to `i + 1`. -/
theorem _root_.Blanc.Chain.CallView.SpineUpTo.succ {Inv : World → Prop} {F m : Frame.Run.Node}
    {i : Nat}
    (upTo : SpineUpTo Inv F i) (at_ : (Frame.Run.spine F.run)[i + 1]? = some m)
    (inv : Inv m.start.state.world) : SpineUpTo Inv F (i + 1) := by
  intro j hj n hn
  rcases Nat.lt_or_eq_of_le hj with lt | rfl
  · exact upTo j (Nat.lt_succ_iff.mp lt) n hn
  · rw [at_, Option.some.injEq] at hn
    rw [← hn]
    exact inv

/-- `Inv` at a frame's first node is `Inv` up to index `0`. -/
theorem _root_.Blanc.Chain.CallView.SpineUpTo.zero {Inv : World → Prop} {F : Frame.Run.Node}
    (start : Inv F.start.state.world) :
    SpineUpTo Inv F 0 := by
  intro j hj n at_
  rw [Nat.le_zero.mp hj, spine_zero_node, Option.some.injEq] at at_
  rw [← at_]
  exact start

/-- What a node's first step did, flattened, is what the node contributes to its frame's view. -/
theorem everywhere_headItems_eq (n : Frame.Run.Node) : everywhere (headItems n) = nodeItems n := by
  rcases n with ⟨r, out, run⟩
  cases run <;> simp only [headItems, nodeItems, Frame.Run.Node.head, did, List.take_succ_cons,
    List.take_zero]

/-- What a node of a frame's spine contributes is in the frame's view. -/
theorem nodeItems_mem_did {F n : Frame.Run.Node} (member : n ∈ Frame.Run.spine F.run) :
    ∀ x ∈ nodeItems n, x ∈ everywhere (did F.run) := by
  intro x seen
  rw [everywhere_did_eq_spine F.run]
  exact List.mem_flatMap.mpr ⟨n, member, seen⟩

/-- The step and the entry of a callee a node enters. -/
theorem enteredNode?_spawn {n callee : Frame.Run.Node} (enters : enteredNode? n = some callee) :
    ∃ f p pc, step n.start = .ok (.spawn f p pc) ∧ enter f = .run callee.start := by
  rcases n with ⟨r, out, run⟩
  cases run with
  | callRan hs hen child hres tail =>
    obtain rfl : (⟨_, _, child⟩ : Frame.Run.Node) = callee := Option.some.inj enters
    exact ⟨_, _, _, hs, hen⟩
  | callRanEnd hs hen child hres =>
    obtain rfl : (⟨_, _, child⟩ : Frame.Run.Node) = callee := Option.some.inj enters
    exact ⟨_, _, _, hs, hen⟩
  | halt hs => cases enters
  | next hs tail => cases enters
  | callDone hs hen hres tail => cases enters
  | callDoneEnd hs hen hres => cases enters

/-! ## After a store with no call after it -/

/-- No call from a node on means no call from the node it resumes at on. -/
theorem NoCallAfter.of_parentNext {n m : Frame.Run.Node} (quiet : NoCallAfter n)
    (next : n.parentNext = some m) : NoCallAfter m := by
  intro x member
  apply quiet x
  rw [Blanc.Lift.spine_of_parentNext_some next]
  exact List.mem_cons_of_mem _ member

/-- A node with no call from it on makes no call itself. -/
theorem NoCallAfter.not_spawns {n : Frame.Run.Node} (quiet : NoCallAfter n) (s : Spawn) :
    nodeSpawn n ≠ some s :=
  quiet n (Blanc.Lift.spine_self_mem n) s

/-- A node with no call from it on enters no callee. -/
theorem NoCallAfter.not_entered {n callee : Frame.Run.Node} (quiet : NoCallAfter n)
    (enters : enteredNode? n = some callee) : False := by
  rcases n with ⟨r, out, run⟩
  cases run with
  | callRan hs hen child hres tail => exact quiet.not_spawns _ rfl
  | callRanEnd hs hen child hres => exact quiet.not_spawns _ rfl
  | halt hs => cases enters
  | next hs tail => cases enters
  | callDone hs hen hres tail => cases enters
  | callDoneEnd hs hen hres => cases enters

/-- A node with no call from it on contributes only its step. -/
theorem NoCallAfter.nodeItems_eq {n : Frame.Run.Node} (quiet : NoCallAfter n) :
    nodeItems n = [.step n.start] := by
  rcases n with ⟨r, out, run⟩
  cases run with
  | halt hs => simp only [nodeItems, Frame.Run.Node.head, did, List.take_succ_cons,
      List.take_zero, everywhere]
  | next hs tail => simp only [nodeItems, Frame.Run.Node.head, did,
      List.take_succ_cons, List.take_zero, everywhere]
  | callDone hs hen hres tail => exact absurd rfl (quiet.not_spawns _)
  | callDoneEnd hs hen hres => exact absurd rfl (quiet.not_spawns _)
  | callRan hs hen child hres tail => exact absurd rfl (quiet.not_spawns _)
  | callRanEnd hs hen child hres => exact absurd rfl (quiet.not_spawns _)

/-! ## The prefix rules and the prefix carry -/

/-- **The rules that carry `Inv` along a frame of unknown fate that `FrmP` admits**, up to where
it stops being kept. As `SpineCarry`, but:

* `next` concludes `Inv` after the step, **or** that the frame makes no call from the step on
  (`NoCallAfter`): the permit stores of a frame that does not finish;
* `enter` is about any node that enters a callee, including one whose caller fails taking the
  reply (`callRanEnd`), since a walk can enter it;
* a kept call that is not jumped enters a frame `Frm` (`descend`), which a `SpineCarry` for `Frm`
  crosses whole (it finished);
* the steps are observed without condition (`step`): after the frame stops being kept, they are
  all it does. -/
structure PrefixCarry (FrmP Frm : Frame.Run.Node → Prop) (Jumped : Call → Prop)
    (Inv : World → Prop) (Seen : Item → Prop) : Prop where
  step : ∀ r, Seen (.step r)
  next : ∀ {F : Frame.Run.Node} {i : Nat} (c : NextAt F i), FrmP F → SpineUpTo Inv F i →
    Inv c.state.world ∨ NoCallAfter ⟨c.r, c.out, .next c.stepped c.rest⟩
  callDone : ∀ {F : Frame.Run.Node} {i : Nat} (c : DoneAt F i), FrmP F → SpineUpTo Inv F i →
    Inv c.state.world ∧ Seen c.item
  enter : ∀ {F : Frame.Run.Node} {i : Nat} {n callee : Frame.Run.Node}, FrmP F →
    (Frame.Run.spine F.run)[i]? = some n → enteredNode? n = some callee → SpineUpTo Inv F i →
    Inv callee.start.state.world
  rollback : ∀ {F : Frame.Run.Node} {i : Nat} (c : RanAt F i), FrmP F → SpineUpTo Inv F i →
    succeeded c.made.result = false → Inv c.state.world
  jumped : ∀ {F : Frame.Run.Node} {made : Call} {inside : List Item} {after : World}, FrmP F →
    Item.call made inside after ∈ everywhere (did F.run) → Jumped made →
    succeeded made.result = true → Inv made.start → Inv after ∧ ∀ x ∈ everywhere inside, Seen x
  descend : ∀ {F : Frame.Run.Node} {i : Nat} (c : RanAt F i), FrmP F →
    succeeded c.made.result = true → ¬ Jumped c.made → Frm c.childNode
  returned : ∀ {F : Frame.Run.Node} {i : Nat} (c : RanAt F i), FrmP F → SpineUpTo Inv F i →
    succeeded c.made.result = true → ¬ Jumped c.made →
    (∀ e, c.raw = .ok e → Inv e.state.world) → Inv c.state.world
  callSeen : ∀ {F : Frame.Run.Node} {i : Nat} (c : RanAt F i), FrmP F → SpineUpTo Inv F i →
    Inv c.cr.state.world → Inv c.state.world → Seen c.item

/-- **Rules for finished frames are prefix rules**, for frames among those they govern, with a
node-level entry rule, observed steps, and the frames kept calls enter. -/
theorem _root_.Blanc.Chain.CallView.SpineCarry.toPrefix {Frm' FrmP Frm : Frame.Run.Node → Prop}
    {Jumped : Call → Prop}
    {Inv : World → Prop} {Seen : Item → Prop} (rules : SpineCarry Frm' Jumped Inv Seen)
    (sub : ∀ F, FrmP F → Frm' F) (steps : ∀ r, Seen (.step r))
    (enter : ∀ {F : Frame.Run.Node} {i : Nat} {n callee : Frame.Run.Node}, FrmP F →
      (Frame.Run.spine F.run)[i]? = some n → enteredNode? n = some callee → SpineUpTo Inv F i →
      Inv callee.start.state.world)
    (descend : ∀ {F : Frame.Run.Node} {i : Nat} (c : RanAt F i), FrmP F →
      succeeded c.made.result = true → ¬ Jumped c.made → Frm c.childNode) :
    PrefixCarry FrmP Frm Jumped Inv Seen where
  step := steps
  next c frm upTo := .inl (rules.next c (sub _ frm) upTo)
  callDone c frm upTo := rules.callDone c (sub _ frm) upTo
  enter := enter
  rollback c frm := rules.rollback c (sub _ frm)
  jumped frm := rules.jumped (sub _ frm)
  descend := descend
  returned c frm := rules.returned c (sub _ frm)
  callSeen c frm := rules.callSeen c (sub _ frm)

/-- What one spine node gives, once `Inv` holds up to it: `Inv` where the frame resumes, or no
call from the node on; and what the node contributes is observed. -/
def PrefixGives (Inv : World → Prop) (Seen : Item → Prop) (n : Frame.Run.Node) : Prop :=
  (∀ m, n.parentNext = some m → Inv m.start.state.world ∨ NoCallAfter n) ∧
    ∀ x ∈ nodeItems n, Seen x

/-- **One node of a frame of unknown fate**, with `Inv` up to it. -/
theorem PrefixCarry.gives {FrmP Frm : Frame.Run.Node → Prop} {Jumped : Call → Prop}
    {Inv : World → Prop} {Seen : Item → Prop} (rules : PrefixCarry FrmP Frm Jumped Inv Seen)
    (finished : SpineCarry Frm Jumped Inv Seen) {F : Frame.Run.Node} (frm : FrmP F) :
    ∀ i n, (Frame.Run.spine F.run)[i]? = some n → SpineUpTo Inv F i → PrefixGives Inv Seen n := by
  intro i n at_ upTo
  rcases n with ⟨r, out, run⟩
  cases run with
  | halt stepped | callDoneEnd stepped entered returned | callRanEnd stepped entered child returned =>
    refine ⟨fun m h => by simp only [Frame.Run.Node.parentNext, reduceCtorEq] at h, ?_⟩
    simp only [nodeItems, Frame.Run.Node.head, did, List.take_succ_cons, List.take_zero,
      everywhere, List.mem_singleton]
    rintro x rfl
    exact rules.step r
  | next stepped rest =>
    refine ⟨fun m h => ?_, ?_⟩
    · simp only [Frame.Run.Node.parentNext, Option.some.injEq] at h
      subst h
      exact rules.next ⟨r, _, _, out, stepped, rest, at_⟩ frm upTo
    · simp only [nodeItems, Frame.Run.Node.head, did, List.take_succ_cons,
        List.take_zero, everywhere, List.mem_singleton]
      rintro x rfl
      exact rules.step r
  | callDone stepped entered returned rest =>
    have done := rules.callDone ⟨r, _, _, _, _, _, out, stepped, entered, returned, rest, at_⟩ frm upTo
    refine ⟨fun m h => ?_, ?_⟩
    · simp only [Frame.Run.Node.parentNext, Option.some.injEq] at h
      subst h
      exact .inl done.1
    · simp only [nodeItems, Frame.Run.Node.head, did, List.take_succ_cons,
        List.take_zero, everywhere, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl)
      · exact rules.step r
      · exact done.2
  | callRan stepped entered child returned rest =>
    let c : RanAt F i := ⟨r, _, _, _, _, _, _, out, stepped, entered, child, returned, rest, at_⟩
    have entry : Inv c.cr.state.world := rules.enter frm at_ rfl upTo
    have crossed : Inv c.state.world ∧
        (succeeded c.made.result = true → ∀ x ∈ everywhere (did c.child), Seen x) := by
      by_cases kept : succeeded c.made.result = true
      · by_cases jump : Jumped c.made
        · have over := rules.jumped frm c.item_mem jump kept entry
          rw [ite_eq_left kept] at over
          exact ⟨over.1, fun _ => over.2⟩
        · obtain ⟨_, exits, seen⟩ :=
            finished.frame c.childNode (rules.descend c frm kept jump) entry
          refine ⟨rules.returned c frm upTo kept jump fun e raw => exits e raw ?_, fun _ => seen⟩
          have commits : Frame.settlementCommits c.f c.raw = true := by
            rw [← succeeded_bind_settle]
            exact kept
          exact Frame.finished_of_settlementCommits commits
      · exact ⟨rules.rollback c frm upTo (Bool.eq_false_iff.mpr kept), fun h => absurd h kept⟩
    refine ⟨fun m h => ?_, ?_⟩
    · simp only [Frame.Run.Node.parentNext, Option.some.injEq] at h
      subst h
      exact .inl crossed.1
    · have callSeen := rules.callSeen c frm upTo entry crossed.1
      simp only [nodeItems, Frame.Run.Node.head, did, List.take_succ_cons,
        List.take_zero, everywhere, List.append_nil, List.mem_cons]
      rintro x (rfl | rfl | inside)
      · exact rules.step r
      · exact callSeen
      · split at inside
        · rename_i kept
          exact crossed.2 kept x inside
        · simp only [everywhere, List.not_mem_nil] at inside

/-- **The prefix carry.** In a frame `FrmP` admits, of unknown fate, entered where `Inv` holds: at
every node of its spine, `Inv` holds at every node up to it, or the frame makes no call from that
node on; and every item of what it did (kept calls and what they did included) is `Seen`. -/
theorem PrefixCarry.frame {FrmP Frm : Frame.Run.Node → Prop} {Jumped : Call → Prop}
    {Inv : World → Prop} {Seen : Item → Prop} (rules : PrefixCarry FrmP Frm Jumped Inv Seen)
    (finished : SpineCarry Frm Jumped Inv Seen) :
    ∀ F : Frame.Run.Node, FrmP F → Inv F.start.state.world →
      (∀ i n, (Frame.Run.spine F.run)[i]? = some n → SpineUpTo Inv F i ∨ NoCallAfter n) ∧
        ∀ x ∈ everywhere (did F.run), Seen x := by
  intro F frm start
  have good : ∀ i n, (Frame.Run.spine F.run)[i]? = some n → SpineUpTo Inv F i ∨ NoCallAfter n := by
    intro i
    induction i with
    | zero => exact fun _ _ => .inl (SpineUpTo.zero start)
    | succ i ih =>
      intro n at_
      have before : i < (Frame.Run.spine F.run).length :=
        Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp at_).1
      let w := (Frame.Run.spine F.run)[i]
      have atPrior : (Frame.Run.spine F.run)[i]? = some w := List.getElem?_eq_getElem before
      have next := spine_next F.run i w n atPrior at_
      rcases ih w atPrior with upTo | quiet
      · rcases (rules.gives finished frm i w atPrior upTo).1 n next with inv | quiet
        · exact .inl (upTo.succ at_ inv)
        · exact .inr (quiet.of_parentNext next)
      · exact .inr (quiet.of_parentNext next)
  refine ⟨good, fun x seen => ?_⟩
  rw [everywhere_did_eq_spine F.run, List.mem_flatMap] at seen
  obtain ⟨n, member, seen⟩ := seen
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp member
  rcases good i n at_ with upTo | quiet
  · exact (rules.gives finished frm i n at_ upTo).2 x seen
  · rw [quiet.nodeItems_eq, List.mem_singleton] at seen
    rw [seen]
    exact rules.step _

/-- **The prefix carry along a walk.** From a node `F` of a frame `G` that `FrmP` admits, entered
where `Inv` holds, along a walk `Reached Guard` whose every entry into a callee leads to a frame
`FrmP` admits (`enterFrm`): the place `n` is a node of a frame `H` that `FrmP` admits, entered where
`Inv` holds, and `Inv` holds up to it there or `H` makes no call from `n` on; and every item that
stood before the place is `Seen`. Nothing is asked of how the frames in progress end. -/
theorem PrefixCarry.reached {FrmP Frm : Frame.Run.Node → Prop} {Jumped : Call → Prop}
    {Inv : World → Prop} {Seen : Item → Prop} (rules : PrefixCarry FrmP Frm Jumped Inv Seen)
    (finished : SpineCarry Frm Jumped Inv Seen) {Guard : Frame.Run.Node → Prop}
    (enterFrm : ∀ {G : Frame.Run.Node} {i : Nat} {n callee : Frame.Run.Node}, FrmP G →
      (Frame.Run.spine G.run)[i]? = some n → Guard n → enteredNode? n = some callee →
      SpineUpTo Inv G i → FrmP callee)
    {F n : Frame.Run.Node} {before : List Item} (reached : Reached Guard F before n) :
    ∀ (G : Frame.Run.Node) (i : Nat), FrmP G → Inv G.start.state.world →
      (Frame.Run.spine G.run)[i]? = some F →
      (∃ (H : Frame.Run.Node) (j : Nat), FrmP H ∧ Inv H.start.state.world ∧
        (Frame.Run.spine H.run)[j]? = some n ∧ (SpineUpTo Inv H j ∨ NoCallAfter n)) ∧
        ∀ x ∈ everywhere before, Seen x := by
  induction reached with
  | here n =>
    intro G i frm start at_
    refine ⟨⟨G, i, frm, start, at_, (rules.frame finished G frm start).1 i n at_⟩, ?_⟩
    intro x seen
    simp only [everywhere, List.not_mem_nil] at seen
  | @next n resumed m before _ resumes _ ih =>
    intro G i frm start at_
    obtain ⟨place, seen⟩ := ih G (i + 1) frm start (spine_succ_of_parentNext at_ resumes)
    refine ⟨place, fun x inBefore => ?_⟩
    rcases mem_everywhere_append.mp inBefore with inHead | inRest
    · rw [everywhere_headItems_eq] at inHead
      exact (rules.frame finished G frm start).2 x
        (nodeItems_mem_did (List.mem_of_getElem? at_) x inHead)
    · exact seen x inRest
  | @enter n callee m before guard enters _ ih =>
    intro G i frm start at_
    have upTo : SpineUpTo Inv G i :=
      ((rules.frame finished G frm start).1 i n at_).resolve_right fun quiet => quiet.not_entered enters
    obtain ⟨place, seen⟩ := ih callee 0 (enterFrm frm at_ guard enters upTo)
      (rules.enter frm at_ enters upTo) (spine_zero_node callee)
    refine ⟨place, fun x inBefore => ?_⟩
    rw [everywhere] at inBefore
    rcases List.mem_cons.mp inBefore with rfl | inRest
    · exact rules.step _
    · exact seen x inRest

/-- **At the place a walk reaches**, `Inv` holds, or its frame makes no call from there on. -/
theorem PrefixCarry.reached_inv {FrmP Frm : Frame.Run.Node → Prop} {Jumped : Call → Prop}
    {Inv : World → Prop} {Seen : Item → Prop} (rules : PrefixCarry FrmP Frm Jumped Inv Seen)
    (finished : SpineCarry Frm Jumped Inv Seen) {Guard : Frame.Run.Node → Prop}
    (enterFrm : ∀ {G : Frame.Run.Node} {i : Nat} {n callee : Frame.Run.Node}, FrmP G →
      (Frame.Run.spine G.run)[i]? = some n → Guard n → enteredNode? n = some callee →
      SpineUpTo Inv G i → FrmP callee)
    {F n G : Frame.Run.Node} {before : List Item} {i : Nat} (reached : Reached Guard F before n)
    (frm : FrmP G) (start : Inv G.start.state.world) (at_ : (Frame.Run.spine G.run)[i]? = some F) :
    (Inv (nodeWorldN n) ∨ NoCallAfter n) ∧ ∀ x ∈ everywhere before, Seen x := by
  obtain ⟨⟨H, j, -, -, atH, upTo | quiet⟩, seen⟩ :=
    rules.reached finished enterFrm reached G i frm start at_
  · exact ⟨.inl (upTo j (Nat.le_refl j) n atH), seen⟩
  · exact ⟨.inr quiet, seen⟩

/-- **A callee entered from a reached place starts where `Inv` holds**, and, if the guard admits
the place, in a frame `FrmP` admits: the place makes a call, so the frame has not stopped being
kept there. -/
theorem PrefixCarry.reached_enter {FrmP Frm : Frame.Run.Node → Prop} {Jumped : Call → Prop}
    {Inv : World → Prop} {Seen : Item → Prop} (rules : PrefixCarry FrmP Frm Jumped Inv Seen)
    (finished : SpineCarry Frm Jumped Inv Seen) {Guard : Frame.Run.Node → Prop}
    (enterFrm : ∀ {G : Frame.Run.Node} {i : Nat} {n callee : Frame.Run.Node}, FrmP G →
      (Frame.Run.spine G.run)[i]? = some n → Guard n → enteredNode? n = some callee →
      SpineUpTo Inv G i → FrmP callee)
    {F n G callee : Frame.Run.Node} {before : List Item} {i : Nat}
    (reached : Reached Guard F before n) (frm : FrmP G) (start : Inv G.start.state.world)
    (at_ : (Frame.Run.spine G.run)[i]? = some F) (enters : enteredNode? n = some callee) :
    Inv callee.start.state.world ∧ (Guard n → FrmP callee) ∧ ∀ x ∈ everywhere before, Seen x := by
  obtain ⟨⟨H, j, frmH, -, atH, upTo | quiet⟩, seen⟩ :=
    rules.reached finished enterFrm reached G i frm start at_
  · exact ⟨rules.enter frmH atH enters upTo, fun guard => enterFrm frmH atH guard enters upTo, seen⟩
  · exact absurd enters fun e => quiet.not_entered e

end Blanc.V4.Proof

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-! ## The Posm instance: a frame of the position manager of unknown fate -/

/-- The frame is `permit` for `t`. -/
def PermitFor (F : Frame.Run.Node) (t : U256) : Prop :=
  entrySelector F = selPermit ∧ calldataWord F.start.context.calldata 1 = t.toNat

/-- The frame is `permitForAll` for `owner` with the flag set. -/
def PermitForAllFor (F : Frame.Run.Node) (owner : Address) : Prop :=
  entrySelector F = selPermitForAll ∧ wordAddr (calldataWord F.start.context.calldata 0) = owner ∧
    calldataWord F.start.context.calldata 2 ≠ 0

/-- **What the Posm prefix rule assumes of frame `F`**: `PosmStepHyps` with the permit exclusion
asked only of a frame that finishes (`finishedNotPermit`; from `NoPermitAccepted` and
`notPermits_of_not_accepted` once its call succeeds). A frame that does not finish may be a permit;
the rules for it conclude `NoCallAfter` at the store instead (`FinishesOrQuietAfter`). -/
structure PosmPrefixHyps (hist : History) (read : World) (t : U256) (F : Frame.Run.Node) : Prop where
  rules : PosmFrameRulesAt F
  frame : PosmFrame F
  static : AllStaticProtectedKept F
  sized : FrameSized F
  apart : ∀ a, PosmSlotsApart hist read t a [] → PosmPreApart (ownHashes F ++ watchedPre read t a)
  exists_ : Lp.owner read t ≠ 0
  keyFiled : KeyFiled read t
  sender : Stranger hist read t (senderOf F)
  finishedNotPermit : Frame.rawFinished F.exit = true →
    ¬ PermitFor F t ∧ ¬ PermitForAllFor F (Lp.owner read t)
  callback : entrySelector F = selCallbackEntry → senderOf F = manager →
    Stranger hist read t (locker (nodeWorldN F))
  restores : CallsRestore Posm.addr Posm.lockSlot F
  posmCoded : (F.start.state.world.state.get Posm.addr).code.size ≠ 0
  managerCoded : (F.start.state.world.state.get manager).code.size ≠ 0

/-- **`enter` for any frame that leaves the two contracts with code where it starts**: the node
form of the entry rule, for frames other than the position manager's too. -/
theorem integrityInv_enter {hist : History} {read : World} {t : U256} {F : Frame.Run.Node}
    (posmCoded : (F.start.state.world.state.get Posm.addr).code.size ≠ 0)
    (managerCoded : (F.start.state.world.state.get manager).code.size ≠ 0)
    {i : Nat} {n callee : Frame.Run.Node}
    (at_ : (Frame.Run.spine F.run)[i]? = some n) (enters : enteredNode? n = some callee)
    (upTo : SpineUpTo (IntegrityInv hist read t) F i) :
    IntegrityInv hist read t callee.start.state.world := by
  have member : n ∈ Frame.Run.spine F.run := List.mem_of_getElem? at_
  have inv : IntegrityInv hist read t n.start.state.world := upTo i (Nat.le_refl i) n at_
  obtain ⟨f, p, pc, stepped, entered⟩ := enteredNode?_spawn enters
  exact inv.of_sameBooks
    ⟨(spawn_entry_words stepped entered (spine_coded posmCoded _ member)).1,
      (spawn_entry_words stepped entered (spine_coded managerCoded _ member)).1⟩

namespace PosmPrefixHyps

variable {hist : History} {read : World} {t : U256} {F : Frame.Run.Node}

/-- A frame that finishes meets the per-step hypotheses of U3. -/
theorem toStep (h : PosmPrefixHyps hist read t F) (fin : Frame.rawFinished F.exit = true) :
    PosmStepHyps hist read t F :=
  ⟨h.rules, h.frame, h.static, h.sized, h.apart, h.exists_, h.keyFiled, h.sender,
    (h.finishedNotPermit fin).1, (h.finishedNotPermit fin).2, h.callback, h.restores, h.posmCoded,
    h.managerCoded⟩

/-- The per-step hypotheses of U3 give the prefix ones. -/
theorem ofStep (h : PosmStepHyps hist read t F) : PosmPrefixHyps hist read t F :=
  ⟨h.rules, h.frame, h.static, h.sized, h.apart, h.exists_, h.keyFiled, h.sender,
    fun _ => ⟨h.notPermit, h.notPermitForAll⟩, h.callback, h.restores, h.posmCoded, h.managerCoded⟩

/-- The frame's stores to the watched words, for an account kept apart. -/
theorem stores (h : PosmPrefixHyps hist read t F) {a : Address}
    (apart : PosmSlotsApart hist read t a []) : PosmFrameStores F read t a :=
  (h.rules h.frame h.static h.sized).2 read t a (h.apart a apart)

/-- The locker's check fails where the invariant holds (as `PosmStepHyps.not_lockerPasses`). -/
theorem not_lockerPasses (h : PosmPrefixHyps hist read t F) {w : World}
    (inv : IntegrityInv hist read t w) : ¬ LockerPasses F t w := by
  rintro ⟨passes, isLocker⟩
  rcases isLocker (lockKept_of_callsRestore h.posmCoded h.restores) with ⟨-, eq⟩ | ⟨sel, mgr, eq⟩
  · rw [eq] at passes
    exact inv.not_passes h.exists_ h.sender passes
  · rw [eq] at passes
    exact inv.not_passes h.exists_ (h.callback sel mgr) passes

/-- Every node of the frame runs as the position manager. -/
theorem recipient (h : PosmPrefixHyps hist read t F) {n : Frame.Run.Node}
    (member : n ∈ Frame.Run.spine F.run) : n.start.context.recipient = Posm.addr := by
  rw [spine_context F.run n member]
  exact LawfulBEq.eq_of_beq h.frame.runsAs

/-- A plain step keeps a word of the position manager, or is a store to it of the word it
stores (as `PosmStepHyps.next_word`). -/
theorem next_word (h : PosmPrefixHyps hist read t F) {i : Nat} (c : NextAt F i) {k : Nat}
    (lt : k < 2 ^ 256) :
    sload Posm.addr c.state.world k = sload Posm.addr c.r.state.world k ∨
      (StoreTo F ⟨c.r, c.out, .next c.stepped c.rest⟩ k ∧
        sload Posm.addr c.state.world k = storedWord ⟨c.r, c.out, .next c.stepped c.rest⟩) := by
  let node : Frame.Run.Node := ⟨c.r, c.out, .next c.stepped c.rest⟩
  have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
  have coded := spine_coded h.posmCoded _ member
  by_cases hs : c.r.context.code.getOp c.r.pc = some (.next (.plain .sstore)) ∧
      c.r.state.stack.headD 0 = k.toU256
  · have isStore : Blanc.Lift.IsSStoreNode node := ⟨hs.1, _, _, rfl⟩
    obtain ⟨val, -, -⟩ := Blanc.Lift.UniswapV4.PoolManager.sstoreNode_post_world isStore rfl
      (h.recipient member) coded
    have key : Blanc.Lift.SStoreKey node = k.toU256 := hs.2
    have val' : (c.state.world.state.get Posm.addr).storage.get k.toU256 = Blanc.Lift.SStoreVal node := by
      rw [← key]
      exact val
    refine .inr ⟨⟨member, isStore, ?_⟩, ?_⟩
    · rw [key]
      exact U256.toNat_toU256_of_lt lt
    · unfold sload storedWord
      rw [val']
  · left
    unfold sload
    exact congrArg U256.toNat
      (Blanc.Lift.next_sload_eq (.inl coded) c.stepped fun op _ eq => hs ⟨op, eq⟩)

/-- A plain step of the frame keeps the manager's storage. -/
theorem next_manager (h : PosmPrefixHyps hist read t F) {i : Nat} (c : NextAt F i) (k : Nat) :
    sload manager c.state.world k = sload manager c.r.state.world k := by
  have member : (⟨c.r, c.out, .next c.stepped c.rest⟩ : Frame.Run.Node) ∈ Frame.Run.spine F.run :=
    List.mem_of_getElem? c.onSpine
  have posm : c.r.context.recipient = Posm.addr := h.recipient member
  unfold sload
  exact congrArg U256.toNat
    (Blanc.Lift.next_sload_eq (.inl (spine_coded h.managerCoded _ member)) c.stepped
      fun _ recip => absurd (posm.symm.trans recip) (by decide +kernel : Posm.addr ≠ manager))

/-- **`next`, prefix form: a plain step of a Posm frame keeps the invariant, or the frame makes no
call from the step on.** As U3's `next`, but a permit store (`approved` by `permit`, `operator` by
`permitForAll` with the flag set) is refuted only for a frame that finishes; in a frame that does
not, `FinishesOrQuietAfter` gives `NoCallAfter` at the store. -/
theorem next (h : PosmPrefixHyps hist read t F) {i : Nat} (c : NextAt F i)
    (upTo : SpineUpTo (IntegrityInv hist read t) F i) :
    IntegrityInv hist read t c.state.world ∨ NoCallAfter ⟨c.r, c.out, .next c.stepped c.rest⟩ := by
  let node : Frame.Run.Node := ⟨c.r, c.out, .next c.stepped c.rest⟩
  by_cases quiet : NoCallAfter node
  · exact .inr quiet
  refine .inl ?_
  have finishes : FinishesOrQuietAfter F node → Frame.rawFinished F.exit = true :=
    fun fq => fq.resolve_right quiet
  have at_ : (Frame.Run.spine F.run)[i]? = some node := c.onSpine
  have inv : IntegrityInv hist read t c.r.state.world := upTo i (Nat.le_refl i) node at_
  have stores := h.stores h.sender.2.1
  have kept : ∀ k, k < 2 ^ 256 → ¬ StoreTo F node k →
      sload Posm.addr c.state.world k = sload Posm.addr c.r.state.world k :=
    fun _ lt no => (h.next_word c lt).resolve_right fun ⟨st, _⟩ => no st
  have sender : ¬ CheckedBefore F node (SenderPasses F t) :=
    SpineUpTo.not_checkedBefore upTo at_ fun _ inv => inv.not_passes h.exists_ h.sender
  have locker : ¬ CheckedBefore F node (LockerPasses F t) :=
    SpineUpTo.not_checkedBefore upTo at_ fun _ inv => h.not_lockerPasses inv
  have lockerEarlier : ¬ CheckedEarlier F node (LockerPasses F t) :=
    SpineUpTo.not_checkedEarlier upTo at_ fun _ inv => h.not_lockerPasses inv
  have unminted : ¬ CheckedBefore F node (Unminted t) :=
    SpineUpTo.not_checkedBefore upTo at_ fun _ inv => inv.not_unminted h.exists_
  have unfiled : ¬ CheckedBefore F node (Unfiled read t) :=
    SpineUpTo.not_checkedBefore upTo at_ fun _ inv => inv.not_unfiled h.keyFiled
  refine inv.of_agree ⟨fun k => h.next_manager c k, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine kept _ (Nat.mod_lt _ (by decide)) fun st => ?_
    rcases stores.owner node st with ⟨-, chk⟩ | ⟨-, chk⟩ | chk
    · exact sender chk
    · exact locker chk
    · exact unminted chk
  · refine kept _ (Nat.mod_lt _ (by decide)) fun st => ?_
    rcases stores.approved node st with ⟨-, chk⟩ | ⟨-, chk⟩ | ⟨sel, word, -, fq⟩
    · exact sender chk
    · exact locker chk
    · exact (h.finishedNotPermit (finishes fq)).1 ⟨sel, word⟩
  · refine kept _ (Nat.mod_lt _ (by decide)) fun st => ?_
    rcases stores.subscriber node st with ⟨-, chk⟩ | chk
    · exact sender chk
    · exact lockerEarlier chk
  · refine kept _ (Nat.mod_lt _ (by decide)) fun st => ?_
    rcases stores.info node st with ⟨-, chk, -⟩ | ⟨-, chk⟩ | ⟨chk, -⟩
    · exact sender chk
    · exact locker chk
    · exact unminted chk
  · intro j lt
    exact kept _ (Nat.mod_lt _ (by decide)) fun st => unfiled (stores.filed node j lt st)
  · intro a apart
    rcases h.next_word c (k := operatorSlot (Lp.owner read t) a) (Nat.mod_lt _ (by decide)) with
      same | ⟨st, val⟩
    · exact .inl same
    · right
      rw [val]
      rcases (h.stores apart).operator node st with ⟨-, sent⟩ | ⟨sel, w0, -, flag | cleared, fq⟩
      · refine absurd ?_ (owner_not_stranger (hist := hist) h.exists_)
        rw [← sent]
        exact h.sender
      · exact absurd ⟨sel, w0, flag⟩ (h.finishedNotPermit (finishes fq)).2
      · exact cleared

/-- **`callDone`**: a call that finished at entry keeps the invariant, and starts where it holds. -/
theorem callDone (h : PosmPrefixHyps hist read t F) {i : Nat} (c : DoneAt F i)
    (upTo : SpineUpTo (IntegrityInv hist read t) F i) :
    IntegrityInv hist read t c.state.world ∧ IntegritySeen hist read t c.item := by
  let node : Frame.Run.Node := ⟨c.r, c.out, .callDone c.stepped c.entered c.returned c.rest⟩
  have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
  have inv : IntegrityInv hist read t c.r.state.world := upTo i (Nat.le_refl i) node c.onSpine
  obtain ⟨-, kept⟩ := c.kept
  have kp := kept Posm.addr (.inr (spine_coded h.posmCoded node member))
  have km := kept manager (.inr (spine_coded h.managerCoded node member))
  refine ⟨inv.of_sameBooks (.of_storage kp.storage km.storage), ?_⟩
  have same : SameBooks c.r.state.world c.f.enteredWorld :=
    ⟨callDone_entry_words (a := Posm.addr) (n := node) rfl,
      callDone_entry_words (a := manager) (n := node) rfl⟩
  exact IntegrityInv.seen (made := ⟨some c.r.context, c.f.message, false, c.f.enteredWorld, c.result⟩)
    (inv.of_sameBooks same) _ _

/-- **`enter`, node form**: a callee entered from a node of the frame, whether or not the frame
survives the reply, starts where the invariant holds. -/
theorem enter (h : PosmPrefixHyps hist read t F) {i : Nat} {n callee : Frame.Run.Node}
    (at_ : (Frame.Run.spine F.run)[i]? = some n) (enters : enteredNode? n = some callee)
    (upTo : SpineUpTo (IntegrityInv hist read t) F i) :
    IntegrityInv hist read t callee.start.state.world :=
  integrityInv_enter h.posmCoded h.managerCoded at_ enters upTo

end PosmPrefixHyps

end Blanc.V4.Proof

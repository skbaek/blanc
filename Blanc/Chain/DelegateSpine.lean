import Blanc.Chain.DelegateClosed
import Blanc.Chain.SpineBridgeFacts
import Blanc.Lift.SpineOps
import Blanc.Chain.DelegateOperand
import Blanc.Chain.CodeHistoryFrame
import Jaune.FrameRun.Sized

/-!
# The guard of a delegation-closed set, from spine facts

Contract-neutral (goal `blanc-uniswap-line-v1`, the USDC pre-Cancun history, part 2 (b)).
`DelegateClosed.history_member_codes` asks `MemberGuarded` of every root of a history: each visit
running as a member and executing a member's code is `DelegateSafe`. A lift certificate states
facts about the **spine** of a frame entered at its first instruction (`Frame.Run.spine`, the
frame's own nodes, children excluded). This file joins the two:

* `eventsFrom_visit_on_spine`, `root_visit_on_spine`: every visit of a root lies on the spine of a
  frame of that root entered at pc 0 (the root's own frame, or a child's first visit), in the same
  call context;
* `memberGuarded_of_frames`: `MemberGuarded` of a root from a fact about each frame of the root
  entered at pc 0 running as a member and executing a member's code. A fact that depends on the
  frame (a proxy reading its implementation slot) is stated at that frame's first visit, where an
  invariant of the slot can be read;
* `MemberSpineSafe`, `memberGuarded_of_spine`, `history_member_codes_of_spine`: the static
  corollary, for codes whose delegation targets are constant: every frame entered at pc 0 that runs
  a member's code in a member's storage context is `DelegateSafe` along its spine. It splits code by
  code (`MemberSpineSafe.of_codes`), and a code with neither `SELFDESTRUCT`, `DELEGATECALL` nor
  `CALLCODE` on its spine (`NoDelegateOrDestruct`, a lift certificate's opcode exclusion, the
  `SteadyCode.noDelegate` field) meets it outright (`delegateSafe_of_noDelegateOrDestruct`).
-/

namespace Blanc.Chain

open Jaune Blanc.Lift

variable {A : List Address} {codeOf : Address → ByteArray}

/-! ## 1. Every visit lies on the spine of a frame entered at pc 0 -/

private theorem head_visit_mem {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (path : List Nat) (kept fs : Bool) (enc : List CallContext)
    (counter : Nat) :
    Frame.Run.Event.visit ⟨⟨r, out, t⟩, path, kept, fs, enc⟩ ∈
      Frame.Run.eventsFrom t path kept fs enc counter := by
  cases t <;> rw [Frame.Run.eventsFrom] <;> exact List.mem_cons_self

/-- **A visit of a frame's events lies on the frame's own spine, or on the spine of a child frame
whose first visit is among the events and which was entered at pc 0.** -/
theorem eventsFrom_visit_on_spine {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (path : List Nat) (kept start : Bool) (enc : List CallContext)
    (counter : Nat) {v : Frame.Run.Visit}
    (hv : Frame.Run.Event.visit v ∈ Frame.Run.eventsFrom t path kept start enc counter) :
    v.node ∈ Frame.Run.spine t ∨
      ∃ u, Frame.Run.Event.visit u ∈ Frame.Run.eventsFrom t path kept start enc counter ∧
        u.frameStart = true ∧ u.node.start.pc = 0 ∧ v.node ∈ Frame.Run.spine u.node.run := by
  cases t with
  | halt hs =>
    rw [Frame.Run.eventsFrom] at hv
    cases List.mem_singleton.mp hv
    left
    rw [Frame.Run.spine]
    exact List.mem_singleton_self _
  | callDoneEnd hs he hres =>
    rw [Frame.Run.eventsFrom] at hv
    cases List.mem_singleton.mp hv
    left
    rw [Frame.Run.spine]
    exact List.mem_singleton_self _
  | next hs rest =>
    rw [Frame.Run.eventsFrom] at hv
    rw [Frame.Run.spine, Frame.Run.eventsFrom]
    rcases List.mem_cons.mp hv with here | hv
    · cases here
      exact .inl List.mem_cons_self
    · rcases eventsFrom_visit_on_spine rest path kept false enc counter hv with h | ⟨u, hu, h⟩
      · exact .inl (List.mem_cons_of_mem _ h)
      · exact .inr ⟨u, List.mem_cons_of_mem _ hu, h⟩
  | callDone hs he hres rest =>
    rw [Frame.Run.eventsFrom] at hv
    rw [Frame.Run.spine, Frame.Run.eventsFrom]
    rcases List.mem_cons.mp hv with here | hv
    · cases here
      exact .inl List.mem_cons_self
    · rcases eventsFrom_visit_on_spine rest path kept false enc (counter + 1) hv with h | ⟨u, hu, h⟩
      · exact .inl (List.mem_cons_of_mem _ h)
      · exact .inr ⟨u, List.mem_cons_of_mem _ hu, h⟩
  | @callRan _ f _ _ cr raw _ _ hs he child hres rest =>
    rw [Frame.Run.eventsFrom] at hv
    rw [Frame.Run.spine, Frame.Run.eventsFrom]
    rcases List.mem_cons.mp hv with here | hv
    · cases here
      exact .inl List.mem_cons_self
    · rcases List.mem_append.mp hv with hv | hv
      · right
        rcases eventsFrom_visit_on_spine child (path ++ [counter]) (kept && Frame.settlementCommits f raw)
            true (r.context :: enc) 0 hv with h | ⟨u, hu, h⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ (head_visit_mem child _ _ _ _ 0)),
            rfl, (Frame.enterWith_run he).1, h⟩
        · exact ⟨u, List.mem_cons_of_mem _ (List.mem_append_left _ hu), h⟩
      · rcases List.mem_cons.mp hv with here | hv
        · cases here
        · rcases eventsFrom_visit_on_spine rest path kept false enc (counter + 1) hv with h | ⟨u, hu, h⟩
          · exact .inl (List.mem_cons_of_mem _ h)
          · exact .inr ⟨u, List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hu)), h⟩
  | @callRanEnd _ f _ _ cr raw _ hs he child hres =>
    rw [Frame.Run.eventsFrom] at hv
    rw [Frame.Run.spine, Frame.Run.eventsFrom]
    rcases List.mem_cons.mp hv with here | hv
    · cases here
      exact .inl (List.mem_singleton_self _)
    · rcases List.mem_append.mp hv with hv | hv
      · right
        rcases eventsFrom_visit_on_spine child (path ++ [counter]) false true (r.context :: enc) 0 hv
          with h | ⟨u, hu, h⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ (head_visit_mem child _ _ _ _ 0)),
            rfl, (Frame.enterWith_run he).1, h⟩
        · exact ⟨u, List.mem_cons_of_mem _ (List.mem_append_left _ hu), h⟩
      · cases List.mem_singleton.mp hv
termination_by sizeOf t

/-- **Every visit of a root lies on the spine of a frame of the root entered at pc 0**, whose first
visit is a visit of the root, in the same call context. -/
theorem root_visit_on_spine {root : TopLevel.Execution} (hpc : root.running.pc = 0)
    {v : Frame.Run.Visit} (hv : v ∈ root.run.visits) :
    ∃ u ∈ root.run.visits, u.frameStart = true ∧ u.node.start.pc = 0 ∧
      v.node ∈ Frame.Run.spine u.node.run ∧ v.node.start.context = u.node.start.context := by
  obtain ⟨ev, hev, hvisit⟩ := List.mem_filterMap.mp hv
  cases ev with
  | exit => cases hvisit
  | visit w =>
    simp only [Frame.Run.Event.visit?, Option.some.injEq] at hvisit
    subst w
    have ctx {u : Frame.Run.Visit} (h : v.node ∈ Frame.Run.spine u.node.run) :
        v.node.start.context = u.node.start.context :=
      spine_context u.node.run v.node h
    rcases eventsFrom_visit_on_spine root.run [] true true [] 0 hev with h | ⟨u, hu, hs, hp, h⟩
    · refine ⟨_, List.mem_filterMap.mpr ⟨_, head_visit_mem root.run [] true true [] 0, rfl⟩, rfl, hpc,
        h, spine_context root.run v.node h⟩
    · exact ⟨u, List.mem_filterMap.mpr ⟨_, hu, rfl⟩, hs, hp, h, ctx h⟩

/-! ## 2. The guard from facts about frames -/

/-- **`MemberGuarded` of a root from its frames**: if every frame of the root entered at pc 0 that
runs in a member's storage context and executes a member's code is `DelegateSafe` along its spine
(stated at the frame's first visit), the root is guarded. -/
theorem memberGuarded_of_frames {root : TopLevel.Execution} (hpc : root.running.pc = 0)
    (hF : ∀ u ∈ root.run.visits, u.frameStart = true → u.node.start.pc = 0 →
      u.node.start.context.recipient ∈ A → RunsMemberCode A codeOf u.node.start.context →
      ∀ w ∈ Frame.Run.spine u.node.run, DelegateSafe A w) :
    MemberGuarded A codeOf root.run.visits := by
  intro v hv hrec hcode
  obtain ⟨u, hu, hs, hp, hsp, hctx⟩ := root_visit_on_spine hpc hv
  rw [hctx] at hrec hcode
  exact hF u hu hs hp hrec hcode v.node hsp

/-- **The static spine fact for a delegation-closed set**: every frame entered at pc 0 that runs a
member's code in a member's storage context is `DelegateSafe` at each node of its spine. -/
def MemberSpineSafe (A : List Address) (codeOf : Address → ByteArray) : Prop :=
  ∀ F : Frame.Run.Node, F.start.pc = 0 → F.start.context.recipient ∈ A →
    RunsMemberCode A codeOf F.start.context → ∀ w ∈ Frame.Run.spine F.run, DelegateSafe A w

/-- The static fact, code by code: for each member `c`, every frame entered at pc 0 executing
`codeOf c` in a member's storage context is `DelegateSafe` along its spine. -/
theorem MemberSpineSafe.of_codes
    (h : ∀ c ∈ A, ∀ F : Frame.Run.Node, F.start.pc = 0 → F.start.context.recipient ∈ A →
      F.start.context.code = codeOf c → ∀ w ∈ Frame.Run.spine F.run, DelegateSafe A w) :
    MemberSpineSafe A codeOf := by
  intro F hpc hrec ⟨c, hc, hcode⟩
  exact h c hc F hpc hrec hcode

/-- A node at none of `SELFDESTRUCT`, `DELEGATECALL`, `CALLCODE` is `DelegateSafe` for any set. -/
theorem delegateSafe_of_noDelegateOrDestruct {w : Frame.Run.Node} (h : NoDelegateOrDestruct w) :
    DelegateSafe A w :=
  ⟨h.1, fun _ _ _ _ hop => hop.elim (fun e => absurd e h.2.1) (fun e => absurd e h.2.2)⟩

theorem memberGuarded_of_spine (hs : MemberSpineSafe A codeOf) {root : TopLevel.Execution}
    (hpc : root.running.pc = 0) : MemberGuarded A codeOf root.run.visits :=
  memberGuarded_of_frames hpc (fun u _ _ hp hrec hcode => hs u.node hp hrec hcode)

/-- A root's frame is entered at its first instruction. -/
theorem root_pc_zero (root : TopLevel.Execution) : root.running.pc = 0 :=
  (Frame.enterWith_run root.entered).1

/-- **A delegation-closed set keeps its code through a history, from the static spine fact.**
`DelegateClosed.history_member_codes` with its guard discharged by `MemberSpineSafe`. -/
theorem history_member_codes_of_spine (hist : History) (hcov : hist.ForksSatisfy HistoryFork)
    (hm : MemberCodes A codeOf) (hs : MemberSpineSafe A codeOf)
    (hc : CodesHeld A codeOf hist.start.state) :
    (∀ r ∈ hist.runs, CodesHeld A codeOf r.parent.state ∧ CodesHeld A codeOf r.post.state ∧
      ∀ rec ∈ r.body.operationResults, ∀ b ∈ A, b ∉ operationDeletions rec) ∧
      CodesHeld A codeOf hist.now.state :=
  history_member_codes hist hcov hm hc fun root _ => memberGuarded_of_spine hs (root_pc_zero root)

/-! ## 3. The guard from operand facts -/

/-- **What a lift certificate says of one node, operand-level**: it is not at `SELFDESTRUCT` nor
`CALLCODE`, and at a `DELEGATECALL` the target operand (the second stack word) is a member's
address. No state premise: the target is read off the stack alone. -/
def OperandSafe (A : List Address) (x : Frame.Run.Node) : Prop :=
  x.start.getOp ≠ some (.halt .selfdestruct) ∧
    x.start.getOp ≠ some (.next (.message .callcode)) ∧
    (x.start.getOp = some (.next (.message .delegatecall)) →
      ∃ t ∈ A, ∃ gas rest, x.start.state.machine.stack = gas :: t.toU256 :: rest)

/-- **An operand fact is a `DelegateSafe` fact where the members hold their codes**: the target
operand of a `DELEGATECALL` is the child's code address, since a member's code is no designator. -/
theorem delegateSafe_of_operand (hm : MemberCodes A codeOf) {x : Frame.Run.Node}
    (hn : x.start.context.block.rules.stateGas = none)
    (hc : CodesHeld A codeOf x.start.state.world.state) (h : OperandSafe A x) : DelegateSafe A x := by
  refine ⟨h.1, fun child p pc hs hop => ?_⟩
  rcases hop with hd | hcc
  · obtain ⟨t, ht, gas, rest, hst⟩ := h.2.2 hd
    obtain ⟨op, hop', ho⟩ := spawn_opcode hs
    rw [hd] at hop'
    cases hop'
    exact ⟨t, ht, delegatecall_spawn_codeAddress hn hst (hc t ht) (hm.not_designator t ht) ho⟩
  · exact absurd hcc h.2.1

/-- **`MemberGuarded` of a root from operand facts about its frames**: if the members hold their
codes where the root is entered (`CodesAtRoot`), the root is entered fresh, and every frame of the
root entered fresh that runs a member's code in a member's storage context is `OperandSafe` along
its spine, the root is guarded. -/
theorem memberGuarded_of_operands (hm : MemberCodes A codeOf) {root : TopLevel.Execution}
    (hroot : CodesAtRoot A codeOf root) (hent : root.running.Entered)
    (hops : ∀ u ∈ root.run.visits, u.frameStart = true → u.node.start.Entered →
      u.node.start.context.recipient ∈ A → RunsMemberCode A codeOf u.node.start.context →
      ∀ x ∈ Frame.Run.spine u.node.run, OperandSafe A x) :
    MemberGuarded A codeOf root.run.visits := by
  intro v hv hrec hcode
  obtain ⟨u, hu, hs, _, hsp, hctx⟩ := root_visit_on_spine hent.pc hv
  have hop := hops u hu hs (Frame.Run.visits_entered root.run hent hu hs) (hctx ▸ hrec)
    (hctx ▸ hcode) v.node hsp
  obtain ⟨ev, hev, hvisit⟩ := List.mem_filterMap.mp hv
  cases ev with
  | exit => cases hvisit
  | visit w =>
    simp only [Frame.Run.Event.visit?, Option.some.injEq] at hvisit
    subst w
    have hcodes : CodesHeld A codeOf v.node.start.state.world.state := fun c hcA =>
      (frame_events_keep_code root.run (hm.size_ne c hcA) (hroot c hcA).entry [] true true [] 0).2
        (.visit v) hev 0 false []
    have hn : v.node.start.context.block.rules.stateGas = none := by
      rw [Frame.Run.visits_block root.run hv]
      exact (hroot _ hrec).noStateGas
    exact delegateSafe_of_operand hm hn hcodes hop

/-- **The static operand fact for a delegation-closed set**: every frame entered fresh that runs a
member's code in a member's storage context is `OperandSafe` along its spine. The shape of a lift
certificate's operand-level opcode facts (for USDC, `UsdcDelegatesOnly` and `LibraryPersists`
on the interface branch), which hold in any storage context. -/
def MemberOperandSafe (A : List Address) (codeOf : Address → ByteArray) : Prop :=
  ∀ F : Frame.Run.Node, F.start.Entered → F.start.context.recipient ∈ A →
    RunsMemberCode A codeOf F.start.context → ∀ x ∈ Frame.Run.spine F.run, OperandSafe A x

/-- **A delegation-closed set keeps its code through a history, from operand facts at its
roots' frames.** `DelegateClosed.history_member_codes_rooted` with its guard discharged by
`memberGuarded_of_operands`; roots of a history are entered fresh (Jaune's
`History.executions_run_entered`). -/
theorem history_member_codes_of_operands (hist : History) (hcov : hist.ForksSatisfy HistoryFork)
    (hm : MemberCodes A codeOf) (hc : CodesHeld A codeOf hist.start.state)
    (hops : ∀ root ∈ hist.executions, ∀ u ∈ root.run.visits, u.frameStart = true →
      u.node.start.Entered → u.node.start.context.recipient ∈ A →
      RunsMemberCode A codeOf u.node.start.context → ∀ x ∈ Frame.Run.spine u.node.run, OperandSafe A x) :
    (∀ r ∈ hist.runs, CodesHeld A codeOf r.parent.state ∧ CodesHeld A codeOf r.post.state ∧
      ∀ rec ∈ r.body.operationResults, ∀ b ∈ A, b ∉ operationDeletions rec) ∧
      CodesHeld A codeOf hist.now.state :=
  history_member_codes_rooted hist hcov hm hc fun root hr hroot =>
    memberGuarded_of_operands hm hroot (hist.executions_run_entered root hr).2 (hops root hr)

/-- The static form: `MemberOperandSafe` discharges every root's operand premise. -/
theorem history_member_codes_of_operandSafe (hist : History) (hcov : hist.ForksSatisfy HistoryFork)
    (hm : MemberCodes A codeOf) (hc : CodesHeld A codeOf hist.start.state)
    (hs : MemberOperandSafe A codeOf) :
    (∀ r ∈ hist.runs, CodesHeld A codeOf r.parent.state ∧ CodesHeld A codeOf r.post.state ∧
      ∀ rec ∈ r.body.operationResults, ∀ b ∈ A, b ∉ operationDeletions rec) ∧
      CodesHeld A codeOf hist.now.state :=
  history_member_codes_of_operands hist hcov hm hc fun _ _ u _ _ he hrec hcode => hs u.node he hrec hcode

end Blanc.Chain

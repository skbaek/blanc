import Blanc.Chain.ForkHistory
import Blanc.Chain.CodeHistoryRoute

/-!
# A delegation-closed set of accounts keeps its code, through a history

Contract-neutral (goal `blanc-uniswap-line-v1`, the USDC pre-Cancun history). A finite list `A` of
accounts, each holding nonempty non-designator code `codeOf b` where a history starts, keeps
exactly that code through the history, and none of them is ever scheduled for deletion, under any
fork without state gas (every mainnet record from Byzantium, `History.mainnet_forksSatisfy`), if
every frame running in the storage context of a member and executing a member's code

* is never at `SELFDESTRUCT`, and
* at a `DELEGATECALL` or `CALLCODE` that spawns a child, sends it to a code address in `A`
  (`DelegateSafe`).

The premise (`MemberGuarded`) is read at the visits of the history and asks nothing of a visit that runs
other code. The theorem shows that no other code ever runs in a member's storage context: a frame
running as a member is a call to it (its own code), a delegation from a frame running as a member
(the code at a member's address, by `DelegateSafe`), or a creation, which cannot land on an account
holding code. So `MemberGuarded` is checked code by code: for code whose delegation targets are constant,
from its lift certificate's spine facts; for code that reads its target from storage (a proxy's
implementation slot), from that certificate together with an invariant of the slot at the visit.

For USDC: `A` is the proxy, the implementations it is ever pointed at, and V2.2's linked
signature library; the proxy delegates to its implementation slot, V2.2 to the library, and none
of them has `SELFDESTRUCT`. Pre-Cancun deletion happens at transaction end for scheduled accounts
only (`selfDestructStep`), and the occupied-address rule (EIP-684) blocks recreation.
-/

namespace Blanc.Chain

open Jaune

variable {A : List Address} {codeOf : Address → ByteArray}

/-- Every member of `A` holds its code in the state. -/
def CodesHeld (A : List Address) (codeOf : Address → ByteArray) (s : State) : Prop :=
  ∀ b ∈ A, s.getCode b = codeOf b

/-- A frame context executes the code of some member of `A`. -/
def RunsMemberCode (A : List Address) (codeOf : Address → ByteArray) (ctx : CallContext) : Prop :=
  ∃ c ∈ A, ctx.code = codeOf c

/-- **What a visit running as a member may do**: it is not at `SELFDESTRUCT`, and a
`DELEGATECALL` or `CALLCODE` it spawns is sent to a code address in `A`. -/
def DelegateSafe (A : List Address) (w : Frame.Run.Node) : Prop :=
  w.start.getOp ≠ some (.halt .selfdestruct) ∧
    ∀ child p pc, step w.start = .ok (.spawn child p pc) →
      (w.start.getOp = some (.next (.message .delegatecall)) ∨
        w.start.getOp = some (.next (.message .callcode))) →
      ∃ t ∈ A, child.message.codeAddress = some t

/-- **The members' codes**: nonempty and no delegation designator. -/
structure MemberCodes (A : List Address) (codeOf : Address → ByteArray) : Prop where
  size_ne : ∀ b ∈ A, (codeOf b).size ≠ 0
  not_designator : ∀ b ∈ A, ¬ isValidDelegation (codeOf b)

/-- **The premise, at a list of visits**: every visit running as a member and executing a member's
code is `DelegateSafe`. -/
def MemberGuarded (A : List Address) (codeOf : Address → ByteArray) (vs : List Frame.Run.Visit) : Prop :=
  ∀ v ∈ vs, v.node.start.context.recipient ∈ A → RunsMemberCode A codeOf v.node.start.context →
    DelegateSafe A v.node

/-- **The members hold their codes where a root is entered** (`RootCodeAt` for each member). The
history theorems below ask the guard of a root only under this condition, so a guard read off an
operand (the target of a `DELEGATECALL`, `DelegateSpine.memberGuarded_of_operands`) may use the
members' codes. -/
def CodesAtRoot (A : List Address) (codeOf : Address → ByteArray) (root : TopLevel.Execution) :
    Prop :=
  ∀ c ∈ A, RootCodeAt root c (codeOf c)

/-! ## 1. Inside a frame run -/

private theorem held_size (hm : MemberCodes A codeOf) {s : State} (h : CodesHeld A codeOf s)
    {b : Address} (hb : b ∈ A) : (s.get b).code.size ≠ 0 := by
  change (s.getCode b).size ≠ 0
  rw [h b hb]
  exact hm.size_ne b hb

/-- A child spawned into a member's storage context runs a member's code. -/
theorem spawn_runs_member_code (hm : MemberCodes A codeOf) {r : Frame.Running} {f : Frame}
    {p : Pending} {pc : Nat} (hs : step r = .ok (.spawn f p pc))
    (hn : r.context.block.rules.stateGas = none) (hstore : CodesHeld A codeOf r.state.world.state)
    (hdel : r.context.recipient ∈ A →
      (r.getOp = some (.next (.message .delegatecall)) ∨
        r.getOp = some (.next (.message .callcode))) →
      ∃ t ∈ A, f.message.codeAddress = some t)
    (ha : f.message.context.recipient ∈ A) : RunsMemberCode A codeOf f.message.context := by
  by_cases hop : r.getOp = some (.next (.message .delegatecall)) ∨
      r.getOp = some (.next (.message .callcode))
  · obtain ⟨hrec, hcode⟩ := delegate_spawn_route hs hn hop
    obtain ⟨t, ht, hct⟩ := hdel (hrec ▸ ha) hop
    exact ⟨t, ht, (hcode t hct).trans (hstore t ht)⟩
  · refine ⟨_, ha, spawn_code_at_recipient hs hn rfl (hm.size_ne _ ha) (hstore _ ha)
      (hm.not_designator _ ha) (fun _ h => hop (.inr h)) (fun _ h => hop (.inl h))⟩

/-- **Every visit of a frame run that runs as a member executes a member's code**, given that the
frame does, that the members hold their codes where it starts, and that its guarded visits are
`DelegateSafe`. Rolled-back visits included. -/
theorem frame_visit_member_code (hm : MemberCodes A codeOf) {r : Frame.Running}
    {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out))
    (hn : r.context.block.rules.stateGas = none) (hstore : CodesHeld A codeOf r.state.world.state)
    (hctx : r.context.recipient ∈ A → RunsMemberCode A codeOf r.context)
    (path : List Nat) (kept start : Bool) (enc : List CallContext) (counter : Nat)
    (hg : MemberGuarded A codeOf
      ((Frame.Run.eventsFrom t path kept start enc counter).filterMap Frame.Run.Event.visit?))
    {v : Frame.Run.Visit}
    (hv : Frame.Run.Event.visit v ∈ Frame.Run.eventsFrom t path kept start enc counter)
    (hvr : v.node.start.context.recipient ∈ A) :
    RunsMemberCode A codeOf v.node.start.context := by
  have gd : ∀ w, Frame.Run.Event.visit w ∈ Frame.Run.eventsFrom t path kept start enc counter →
      w.node.start.context.recipient ∈ A → RunsMemberCode A codeOf w.node.start.context →
      DelegateSafe A w.node :=
    fun w hw => hg w (List.mem_filterMap.mpr ⟨_, hw, rfl⟩)
  have hsz : ∀ {b : Address}, b ∈ A → (r.state.world.state.get b).code.size ≠ 0 :=
    fun hb => held_size hm hstore hb
  cases t with
  | halt | callDoneEnd =>
    simp only [Frame.Run.eventsFrom, List.mem_singleton, Frame.Run.Event.visit.injEq] at hv
    subst v
    exact hctx hvr
  | next hs rest =>
    rw [Frame.Run.eventsFrom] at hv
    rcases List.mem_cons.mp hv with here | hv
    · cases here
      exact hctx hvr
    · have hnext : CodesHeld A codeOf _ := fun b hb => (step_code (hsz hb) hs : _ = _).trans (hstore b hb)
      exact frame_visit_member_code hm rest hn hnext hctx path kept false enc counter
        (fun w hw => hg w (by
          obtain ⟨e, he, hx⟩ := List.mem_filterMap.mp hw
          refine List.mem_filterMap.mpr ⟨e, ?_, hx⟩
          rw [Frame.Run.eventsFrom]
          exact List.mem_cons_of_mem _ he)) hv hvr
  | callDone hs he hres rest =>
    rw [Frame.Run.eventsFrom] at hv
    rcases List.mem_cons.mp hv with here | hv
    · cases here
      exact hctx hvr
    · have hnext : CodesHeld A codeOf _ := fun b hb =>
        spawn_resume_done_code (hm.size_ne b hb) (hstore b hb) hs he hres
      exact frame_visit_member_code hm rest hn hnext hctx path kept false enc (counter + 1)
        (fun w hw => hg w (by
          obtain ⟨e, he, hx⟩ := List.mem_filterMap.mp hw
          refine List.mem_filterMap.mpr ⟨e, ?_, hx⟩
          rw [Frame.Run.eventsFrom]
          exact List.mem_cons_of_mem _ he)) hv hvr
  | @callRan _ f _ _ cr raw _ _ hs he child hres rest =>
    have hhead := gd _ (by rw [Frame.Run.eventsFrom]; exact List.mem_cons_self)
    rw [Frame.Run.eventsFrom] at hv
    rcases List.mem_cons.mp hv with here | hv
    · cases here
      exact hctx hvr
    · have hchild : CodesHeld A codeOf cr.state.world.state := fun b hb =>
        ((enter_code hs (hsz hb)).1 _ he).trans (hstore b hb)
      have hn' : cr.context.block.rules.stateGas = none := by
        rw [(step_spawn_enter_context hs he).1]
        exact hn
      have hctx' : cr.context.recipient ∈ A → RunsMemberCode A codeOf cr.context := by
        rw [Frame.enter_run_context he]
        exact spawn_runs_member_code hm hs hn hstore
          (fun hr hop => (hhead hr (hctx hr)).2 _ _ _ hs hop)
      rcases List.mem_append.mp hv with hv | hv
      · exact frame_visit_member_code hm child hn' hchild hctx' (path ++ [counter])
          (kept && Frame.settlementCommits f raw) true (r.context :: enc) 0
          (fun w hw => hg w (by
            obtain ⟨e, he, hx⟩ := List.mem_filterMap.mp hw
            refine List.mem_filterMap.mpr ⟨e, ?_, hx⟩
            rw [Frame.Run.eventsFrom]
            exact List.mem_cons_of_mem _ (List.mem_append_left _ he))) hv hvr
      · rcases List.mem_cons.mp hv with here | hv
        · cases here
        · have hnext : CodesHeld A codeOf _ := fun b hb =>
            spawn_resume_ran_code (hm.size_ne b hb) (hstore b hb) hs
              (frame_events_keep_code child (hm.size_ne b hb) (hchild b hb) [] true true [] 0).1 hres
          exact frame_visit_member_code hm rest hn hnext hctx path kept false enc (counter + 1)
            (fun w hw => hg w (by
              obtain ⟨e, he, hx⟩ := List.mem_filterMap.mp hw
              refine List.mem_filterMap.mpr ⟨e, ?_, hx⟩
              rw [Frame.Run.eventsFrom]
              exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ he))))
            hv hvr
  | @callRanEnd _ f _ _ cr raw _ hs he child hres =>
    have hhead := gd _ (by rw [Frame.Run.eventsFrom]; exact List.mem_cons_self)
    rw [Frame.Run.eventsFrom] at hv
    rcases List.mem_cons.mp hv with here | hv
    · cases here
      exact hctx hvr
    · rcases List.mem_append.mp hv with hv | hv
      · have hchild : CodesHeld A codeOf cr.state.world.state := fun b hb =>
          ((enter_code hs (hsz hb)).1 _ he).trans (hstore b hb)
        have hn' : cr.context.block.rules.stateGas = none := by
          rw [(step_spawn_enter_context hs he).1]
          exact hn
        have hctx' : cr.context.recipient ∈ A → RunsMemberCode A codeOf cr.context := by
          rw [Frame.enter_run_context he]
          exact spawn_runs_member_code hm hs hn hstore
            (fun hr hop => (hhead hr (hctx hr)).2 _ _ _ hs hop)
        exact frame_visit_member_code hm child hn' hchild hctx' (path ++ [counter]) false true
          (r.context :: enc) 0
          (fun w hw => hg w (by
            obtain ⟨e, he, hx⟩ := List.mem_filterMap.mp hw
            refine List.mem_filterMap.mpr ⟨e, ?_, hx⟩
            rw [Frame.Run.eventsFrom]
            exact List.mem_cons_of_mem _ (List.mem_append_left _ he))) hv hvr
      · cases List.mem_singleton.mp hv
termination_by sizeOf t

/-! ## 2. A root, a body operation -/

/-- In a root entered with the members holding their codes, every visit running as a member is not
at `SELFDESTRUCT`, given the guard. -/
theorem root_noSelfdestruct (hm : MemberCodes A codeOf) {root : TopLevel.Execution}
    (hroot : ∀ b ∈ A, RootCodeAt root b (codeOf b))
    (hg : MemberGuarded A codeOf root.run.visits) {b : Address} (hb : b ∈ A) :
    ∀ v ∈ root.run.visits, v.node.start.context.recipient = b →
      v.node.start.getOp ≠ some (.halt .selfdestruct) := by
  intro v hv hvb
  have hvr : v.node.start.context.recipient ∈ A := hvb ▸ hb
  obtain ⟨ev, hev, hvisit⟩ := List.mem_filterMap.mp hv
  cases ev with
  | exit => cases hvisit
  | visit w =>
    simp only [Frame.Run.Event.visit?, Option.some.injEq] at hvisit
    subst w
    have hrb := hroot b hb
    have hruns := frame_visit_member_code hm root.run hrb.noStateGas
      (fun c hc => (hroot c hc).entry)
      (fun hr => ⟨_, hr, (hroot _ hr).executes rfl⟩) [] true true [] 0 hg hev hvr
    exact (hg v hv hvr hruns).1

/-- **A body operation keeps every member's code** and schedules none of them for deletion. -/
theorem stepRun_member_codes (hm : MemberCodes A codeOf) {block : BlockContext}
    {q next : Jaune.Body.InterimResult} {op : BodyOperation} {rec : Body.OperationResult}
    (hn : block.rules.stateGas = none) (hc : CodesHeld A codeOf q.state)
    (h : Body.stepRecorded block q op = .ok (rec, next))
    (hg : ∀ root, rec.execution? = some root → CodesAtRoot A codeOf root →
      MemberGuarded A codeOf root.run.visits) :
    CodesHeld A codeOf next.state ∧ ∀ b ∈ A, b ∉ operationDeletions rec := by
  have hroot : ∀ root, rec.execution? = some root → CodesAtRoot A codeOf root :=
    fun root hr c hc' => stepRun_root_code (hm.size_ne c hc') (hm.not_designator c hc') hn (hc c hc') h hr
  have each : ∀ b ∈ A, next.state.getCode b = codeOf b ∧ b ∉ operationDeletions rec :=
    fun b hb => stepRun_code_noDeletion (hm.size_ne b hb) (hm.not_designator b hb) hn (hc b hb) h
      (fun root hr => root_noSelfdestruct hm (hroot root hr) (hg root hr (hroot root hr)) hb)
  exact ⟨fun b hb => (each b hb).1, fun b hb => (each b hb).2⟩

/-! ## 3. A body, a block, a history -/

theorem body_member_codes (hm : MemberCodes A codeOf) {block : BlockContext}
    {q : Jaune.Body.InterimResult} {ops : List BodyOperation} {res : Body.RecordedResult}
    (hn : block.rules.stateGas = none) (hc : CodesHeld A codeOf q.state)
    (h : Body.runRecorded block q ops = .ok res)
    (hg : ∀ root ∈ res.records.filterMap Body.OperationResult.execution?,
      CodesAtRoot A codeOf root → MemberGuarded A codeOf root.run.visits) :
    CodesHeld A codeOf res.final.state ∧ ∀ rec ∈ res.records, ∀ b ∈ A, b ∉ operationDeletions rec := by
  induction ops generalizing q res with
  | nil =>
    cases h
    exact ⟨hc, fun _ hm => (nomatch hm)⟩
  | cons op ops ih =>
    unfold Body.runRecorded at h
    obtain ⟨⟨rec, next⟩, hstep, h⟩ := Except.bind_eq_ok h
    obtain ⟨⟨tail, endPrefix⟩, hbody, h⟩ := Except.bind_eq_ok h
    cases h
    have hhead := stepRun_member_codes hm hn hc hstep (fun root hr =>
      hg root (List.mem_filterMap.mpr ⟨rec, List.mem_cons_self, hr⟩))
    obtain ⟨hfinal, htail⟩ := ih (res := ⟨tail, endPrefix⟩) hhead.1 hbody (fun root hr =>
      hg root (List.mem_filterMap.mpr (by
        obtain ⟨x, hx, hxr⟩ := List.mem_filterMap.mp hr
        exact ⟨x, List.mem_cons_of_mem _ hx, hxr⟩)))
    refine ⟨hfinal, fun r hr => ?_⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hhead.2
    · exact htail r hr

theorem blockRun_member_codes (hm : MemberCodes A codeOf) {cfg : ChainConfig} (r : Block.Run cfg)
    (hf : HistoryFork r.fork) (hc : CodesHeld A codeOf r.parent.state)
    (hg : ∀ root ∈ r.body.executions, CodesAtRoot A codeOf root →
      MemberGuarded A codeOf root.run.visits) :
    CodesHeld A codeOf r.post.state ∧
      ∀ rec ∈ r.body.operationResults, ∀ b ∈ A, b ∉ operationDeletions rec := by
  have hb := r.run_eq
  unfold Block.runBodyRecorded at hb
  obtain ⟨_, _, hb⟩ := Except.bind_eq_ok hb
  obtain ⟨⟨records, final⟩, hbody, hb⟩ := Except.bind_eq_ok hb
  have hr := (Except.ok.inj hb).symm
  have hn : (initBlockContext r.fork r.parent r.block.header).rules.stateGas = none := hf
  have hstate := r.post_state
  have hg' : ∀ root ∈ r.body.executions, CodesAtRoot A codeOf root →
      MemberGuarded A codeOf root.run.visits := hg
  rw [hr] at hstate hg'
  rw [← hstate, hr]
  exact body_member_codes (res := ⟨records, final⟩) hm hn hc hbody hg'

theorem isHistory_member_codes (hm : MemberCodes A codeOf) {cfg : ChainConfig}
    {start now : BlockChain} {runs : List (Block.Run cfg)} (h : IsHistory cfg start runs now)
    (covered : ∀ r ∈ runs, HistoryFork r.fork)
    (hg : ∀ r ∈ runs, ∀ root ∈ r.body.executions, CodesAtRoot A codeOf root →
      MemberGuarded A codeOf root.run.visits)
    (hc : CodesHeld A codeOf start.state) :
    (∀ r ∈ runs, CodesHeld A codeOf r.parent.state ∧ CodesHeld A codeOf r.post.state ∧
      ∀ rec ∈ r.body.operationResults, ∀ b ∈ A, b ∉ operationDeletions rec) ∧
      CodesHeld A codeOf now.state := by
  induction h with
  | refl => exact ⟨fun _ hm => (nomatch hm), hc⟩
  | @step runs last hpre ih =>
    obtain ⟨hks, hnow⟩ := ih (fun r hm => covered r (List.mem_append_left _ hm))
      (fun r hm => hg r (List.mem_append_left _ hm))
    have hlast := List.mem_append_right runs (List.mem_singleton_self last)
    obtain ⟨hpost, hdel⟩ := blockRun_member_codes hm last (covered last hlast) hnow (hg last hlast)
    refine ⟨fun r hr => ?_, hpost⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact hks r hr
    · rw [List.mem_singleton.mp hr]
      exact ⟨hnow, hpost, hdel⟩

/-- **A delegation-closed set of accounts keeps its code through a history.** Under the forks
without state gas (every mainnet record from Byzantium through BPO2,
`History.mainnet_forksSatisfy`): let each account `b` of the finite list `A` hold nonempty,
non-designator code `codeOf b` where the history starts, and let every visit of the history that
runs in a member's storage context executing a member's code be `DelegateSafe` (no
`SELFDESTRUCT`; a `DELEGATECALL` or `CALLCODE` it spawns goes to a code address in `A`). Then
every member holds exactly its code at the start and end of every block and where the history
ends, and no operation of the history schedules a member for deletion: none is ever deleted. -/
theorem history_member_codes (hist : History) (hcov : hist.ForksSatisfy HistoryFork)
    (hm : MemberCodes A codeOf) (hc : CodesHeld A codeOf hist.start.state)
    (hg : ∀ root ∈ hist.executions, MemberGuarded A codeOf root.run.visits) :
    (∀ r ∈ hist.runs, CodesHeld A codeOf r.parent.state ∧ CodesHeld A codeOf r.post.state ∧
      ∀ rec ∈ r.body.operationResults, ∀ b ∈ A, b ∉ operationDeletions rec) ∧
      CodesHeld A codeOf hist.now.state :=
  isHistory_member_codes hm hist.isHistory hcov
    (fun r hr root hroot _ => hg root (List.mem_flatMap.mpr ⟨r, hr, hroot⟩)) hc

/-- **`history_member_codes` with the guard asked only of roots entered with the members' codes**
(`CodesAtRoot`), the form a guard read off operands needs (`DelegateSpine`). -/
theorem history_member_codes_rooted (hist : History) (hcov : hist.ForksSatisfy HistoryFork)
    (hm : MemberCodes A codeOf) (hc : CodesHeld A codeOf hist.start.state)
    (hg : ∀ root ∈ hist.executions, CodesAtRoot A codeOf root →
      MemberGuarded A codeOf root.run.visits) :
    (∀ r ∈ hist.runs, CodesHeld A codeOf r.parent.state ∧ CodesHeld A codeOf r.post.state ∧
      ∀ rec ∈ r.body.operationResults, ∀ b ∈ A, b ∉ operationDeletions rec) ∧
      CodesHeld A codeOf hist.now.state :=
  isHistory_member_codes hm hist.isHistory hcov
    (fun r hr root hroot => hg root (List.mem_flatMap.mpr ⟨r, hr, hroot⟩)) hc


end Blanc.Chain

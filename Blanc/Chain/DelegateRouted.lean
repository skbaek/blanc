import Blanc.Chain.ForkHistory
import Blanc.Chain.CodeHistoryRoute

/-!
# Who runs in a member's storage context, for members that may self-destruct

Contract-neutral (goal `blanc-uniswap-line-v1`, the USDC proxy's upgraders). Within one frame run,
every visit running in the storage context of a member of `A` executes a member's code, provided
the members hold their codes where the run starts and every visit running as a member and executing
a member's code sends any `DELEGATECALL` or `CALLCODE` it spawns to a code address in `A`
(`DelegateRouted`). The traversal also supplies `frame_visit_member_code` in DelegateClosed.
Within one frame, `SELFDESTRUCT` only schedules deletion for the transaction's end. Thus the
result also covers an upgrader that hands back USDC administration and schedules its own deletion.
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

/-- **The members' codes**: nonempty and no delegation designator. -/
structure MemberCodes (A : List Address) (codeOf : Address → ByteArray) : Prop where
  size_ne : ∀ b ∈ A, (codeOf b).size ≠ 0
  not_designator : ∀ b ∈ A, ¬ isValidDelegation (codeOf b)

/-- **What a visit running as a member may do, delegation only**: a `DELEGATECALL` or `CALLCODE`
it spawns is sent to a code address in `A`. -/
def DelegateRouted (A : List Address) (w : Frame.Run.Node) : Prop :=
  ∀ child p pc, step w.start = .ok (.spawn child p pc) →
    (w.start.getOp = some (.next (.message .delegatecall)) ∨
      w.start.getOp = some (.next (.message .callcode))) →
    ∃ t ∈ A, child.message.codeAddress = some t

/-- **The premise, at a list of visits**: every visit running as a member and executing a member's
code is `DelegateRouted`. -/
def MemberRouted (A : List Address) (codeOf : Address → ByteArray) (vs : List Frame.Run.Visit) : Prop :=
  ∀ v ∈ vs, v.node.start.context.recipient ∈ A → RunsMemberCode A codeOf v.node.start.context →
    DelegateRouted A v.node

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
`DelegateRouted`. Rolled-back visits included. `DelegateClosed.frame_visit_member_code` without
its no-`SELFDESTRUCT` part, which this argument never reads. -/
theorem frame_visit_member_code_routed (hm : MemberCodes A codeOf) {r : Frame.Running}
    {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out))
    (hn : r.context.block.rules.stateGas = none) (hstore : CodesHeld A codeOf r.state.world.state)
    (hctx : r.context.recipient ∈ A → RunsMemberCode A codeOf r.context)
    (path : List Nat) (kept start : Bool) (enc : List CallContext) (counter : Nat)
    (hg : MemberRouted A codeOf
      ((Frame.Run.eventsFrom t path kept start enc counter).filterMap Frame.Run.Event.visit?))
    {v : Frame.Run.Visit}
    (hv : Frame.Run.Event.visit v ∈ Frame.Run.eventsFrom t path kept start enc counter)
    (hvr : v.node.start.context.recipient ∈ A) :
    RunsMemberCode A codeOf v.node.start.context := by
  have gd : ∀ w, Frame.Run.Event.visit w ∈ Frame.Run.eventsFrom t path kept start enc counter →
      w.node.start.context.recipient ∈ A → RunsMemberCode A codeOf w.node.start.context →
      DelegateRouted A w.node :=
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
      exact frame_visit_member_code_routed hm rest hn hnext hctx path kept false enc counter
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
      exact frame_visit_member_code_routed hm rest hn hnext hctx path kept false enc (counter + 1)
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
          (fun hr hop => hhead hr (hctx hr) _ _ _ hs hop)
      rcases List.mem_append.mp hv with hv | hv
      · exact frame_visit_member_code_routed hm child hn' hchild hctx' (path ++ [counter])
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
          exact frame_visit_member_code_routed hm rest hn hnext hctx path kept false enc (counter + 1)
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
            (fun hr hop => hhead hr (hctx hr) _ _ _ hs hop)
        exact frame_visit_member_code_routed hm child hn' hchild hctx' (path ++ [counter]) false true
          (r.context :: enc) 0
          (fun w hw => hg w (by
            obtain ⟨e, he, hx⟩ := List.mem_filterMap.mp hw
            refine List.mem_filterMap.mpr ⟨e, ?_, hx⟩
            rw [Frame.Run.eventsFrom]
            exact List.mem_cons_of_mem _ (List.mem_append_left _ he))) hv hvr
      · cases List.mem_singleton.mp hv
termination_by sizeOf t

end Blanc.Chain

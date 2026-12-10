import Blanc.Chain.HistoryFrames

/-!
# A call that never runs code as an account keeps that account's storage and transient storage

Storage and transient storage are per account: `SSTORE` and `TSTORE` write the words of the frame's
own account (`ctx.recipient`), and nothing else in a frame writes another account's. `FrameFacts`
proves this one step at a time (`step_keeps`, `enter_keeps`, `settle_world`), as `AccountKept`.
This module carries it along a whole frame run, nested calls included:

* `NoCodeRunsAs a items`: among the calls `items` lists at any depth, none that ran code and
  succeeded has callee `a`. For `items = did t` this says no frame kept in the run `t` executes as
  `a`. A call that failed is not asked anything: what it wrote is rolled back.
* `run_endKept`: a run of a frame whose account is not `a`, in which no kept frame executes as
  `a`, keeps `a` (protected) from its start to a cut, and to a finished exit.
* `call_keeps`: so a call child that ran code and settled in success keeps `a` from its
  checkpoint to the world it returns; `callDone_keeps` is the same for a child that finished at
  entry, which needs no premise on frames.

`AccountKept` is the account's storage, transient storage, code and nonce. The account's balance
is not kept: anyone may send it value. The account must be protected (nonzero nonce or nonempty
code, `State.Protected`): an empty account can be erased by a balance write.
-/

namespace Blanc.Chain

open Jaune CallView

/-- **No kept call runs code as `a`**: among the calls `items` lists, nested ones included, none
whose callee's code ran and which succeeded has callee `a`. -/
def NoCodeRunsAs (a : Address) (items : List Item) : Prop :=
  ∀ made inside after, Item.call made inside after ∈ everywhere items →
    made.ranCode = true → succeeded made.result = true → made.message.context.recipient ≠ a

/-- The premise passes to any list whose calls are all listed in the first. -/
theorem NoCodeRunsAs.mono {a : Address} {xs ys : List Item}
    (listed : ∀ item ∈ everywhere xs, item ∈ everywhere ys) (quiet : NoCodeRunsAs a ys) :
    NoCodeRunsAs a xs :=
  fun made inside after mem => quiet made inside after (listed _ mem)

/-- **Each call a frame's code did is a call it tried**, nested calls included: the same call and
world after it, with what its callee tried inside (`did` lists a failed call's inside as empty,
`tried` lists what the callee's code tried). -/
theorem call_did_tried {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e) :
    ∀ made inside after, Item.call made inside after ∈ everywhere (did t) →
      ∃ inside', Item.call made inside' after ∈ everywhere (tried t) := by
  induction t with
  | stop r =>
    intro made inside after seen
    simp only [did, everywhere, List.not_mem_nil] at seen
  | halt hs =>
    intro made inside after seen
    simp only [did, everywhere, List.mem_cons, List.not_mem_nil, reduceCtorEq, or_false] at seen
  | @next r pc state e hs rest ih =>
    intro made inside after seen
    rw [did] at seen
    simp only [everywhere, List.mem_cons, reduceCtorEq, false_or] at seen
    obtain ⟨inside', h⟩ := ih made inside after seen
    refine ⟨inside', ?_⟩
    rw [tried]
    simp only [everywhere, List.mem_cons, reduceCtorEq, false_or]
    exact h
  | @callDone r f pending pc result state e hs hen hres rest ih =>
    intro made inside after seen
    rw [did] at seen
    simp only [everywhere, List.mem_cons, List.mem_append, List.not_mem_nil, reduceCtorEq,
      false_or] at seen
    rw [tried]
    simp only [everywhere, List.mem_cons, List.mem_append, List.not_mem_nil, reduceCtorEq,
      false_or]
    rcases seen with same | inRest
    · exact ⟨[], .inl (by rw [Item.call.injEq] at same ⊢; exact ⟨same.1, rfl, same.2.2⟩)⟩
    · obtain ⟨inside', h⟩ := ih made inside after inRest
      exact ⟨inside', .inr h⟩
  | @callRan r f pending pc cr raw state e hs hen child hres rest ihChild ihRest =>
    intro made inside after seen
    rw [did] at seen
    simp only [everywhere, List.mem_cons, List.mem_append, reduceCtorEq, false_or] at seen
    rw [tried]
    simp only [everywhere, List.mem_cons, List.mem_append, reduceCtorEq, false_or]
    rcases seen with same | inChild | inRest
    · exact ⟨tried child, .inl (by rw [Item.call.injEq] at same ⊢; exact ⟨same.1, rfl, same.2.2⟩)⟩
    · by_cases kept : succeeded (raw >>= settle f) = true
      · rw [ite_eq_left kept] at inChild
        obtain ⟨inside', h⟩ := ihChild made inside after inChild
        exact ⟨inside', .inr (.inl h)⟩
      · rw [ite_eq_right kept] at inChild
        simp only [everywhere, List.not_mem_nil] at inChild
    · obtain ⟨inside', h⟩ := ihRest made inside after inRest
      exact ⟨inside', .inr (.inr h)⟩
  | callDoneEnd hs hen hres =>
    intro made inside after seen
    simp only [did, everywhere, List.mem_cons, List.not_mem_nil, reduceCtorEq, or_false] at seen
  | callRanEnd hs hen child hres =>
    intro made inside after seen
    simp only [did, everywhere, List.mem_cons, List.not_mem_nil, reduceCtorEq, or_false] at seen

/-- **No call tried runs code as `a`, so no call kept does**: the premise on what a run tried
passes to what it did. -/
theorem NoCodeRunsAs.did_of_tried {a : Address} {r : Frame.Running} {e : Frame.Run.End}
    {t : Frame.Run r e} (quiet : NoCodeRunsAs a (tried t)) : NoCodeRunsAs a (did t) := by
  intro made inside after mem
  obtain ⟨inside', mem'⟩ := call_did_tried t made inside after mem
  exact quiet made inside' after mem'

/-- The premise on a frame's run passes to what remains of it at each node of its spine. -/
theorem NoCodeRunsAs.of_spine {a : Address} {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) {n : Frame.Run.Node} (member : n ∈ Frame.Run.spine t)
    (quiet : NoCodeRunsAs a (did t)) : NoCodeRunsAs a (did n.run) :=
  quiet.mono (everywhere_of_spine t member)

/-- **What the end of a run keeps of `a`**, against a world: at a cut, the state there; at an exit,
the state of a frame that finished. -/
def EndKept (a : Address) (w : World) : Frame.Run.End → Prop
  | .at s => AccountKept a w s.state.world
  | .exit out => ∀ x, out = .ok x → Frame.rawFinished out = true → AccountKept a w x.state.world

theorem EndKept.of_kept {a : Address} {w w' : World} {e : Frame.Run.End}
    (h : AccountKept a w w') (k : EndKept a w' e) : EndKept a w e :=
  match e, k with
  | .at _, k => h.trans k
  | .exit _, k => fun x hx hf => h.trans (k x hx hf)

/-- A caller that fails taking its child's reply has not finished. -/
theorem resumeCaller_error_rawFinished {rules : ForkRules} {child : Frame} {p : Pending}
    {res : Except Fault Frame.Result} {out : Except Fault Frame.Exit}
    (h : resumeCaller rules child p res = .error out) : Frame.rawFinished out = false := by
  unfold resumeCaller at h
  split at h
  · cases h
    rfl
  · split at h
    · cases h
      rfl
    · cases h
      rfl
    · cases h

/-- Only a finished frame settles in success. -/
theorem settle_success_rawFinished {f : Frame} {e : Frame.Exit} {out : Bytes} {gas : Nat}
    {meters : StateGasMeter} {w : World} {sub : Substate} {trail : Trail}
    (h : settle f e = .ok (.success out gas meters w sub trail)) :
    Frame.rawFinished (.ok e) = true := by
  cases e with
  | reverted o st => simp only [settle] at h; cases h
  | halted r st => simp only [settle] at h; cases h
  | finished o st => rfl

/-- **A run in which no kept frame executes as `a` keeps `a`.** A run of a frame whose account is
not `a`, from a world where `a` is protected: if no call it lists at any depth that ran code and
succeeded has callee `a`, then `a`'s storage, transient storage, code and nonce are, at the run's
cut or at its finished exit, as at its start. -/
theorem run_endKept {a : Address} {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e) :
    r.context.recipient ≠ a → r.state.world.state.Protected a → NoCodeRunsAs a (did t) →
      EndKept a r.state.world e := by
  induction t with
  | stop r =>
    intro _ _ _
    exact AccountKept.refl a _
  | @halt r o hs =>
    intro hr hp _ x hx _
    subst hx
    exact step_keeps a r (.exit x) hr hp hs
  | @next r pc st e hs rest ih =>
    intro hr hp quiet
    have k : AccountKept a r.state.world st.world := step_keeps a r (.next pc st) hr hp hs
    refine EndKept.of_kept k
      (ih hr (k.prot hp) fun made inside after mem => quiet made inside after ?_)
    rw [did, everywhere]
    exact List.mem_cons_of_mem _ mem
  | @callDone r child pending pc result st e hs he hres rest ih =>
    intro hr hp quiet
    have k0 : AccountKept a r.state.world child.checkpoint.world :=
      step_keeps a r (.spawn child pending pc) hr hp hs
    have hk := spawn_kind_or hs hr (k0.prot hp)
    obtain ⟨res, rfl, hw⟩ := resumeCaller_ok_world hres
    have kmid : AccountKept a r.state.world st.world := by
      rw [hw]
      cases res with
      | success o g m w sub tr =>
        exact k0.trans ((enter_keeps a child (k0.prot hp) hk).2 o g m w sub tr he)
      | revert => exact k0
      | halt => exact k0
    refine EndKept.of_kept kmid
      (ih hr (kmid.prot hp) fun made inside after mem => quiet made inside after ?_)
    simp only [did, everywhere, List.nil_append]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)
  | @callRan r child pending pc cr raw st e hs he run hres rest ihc ih =>
    intro hr hp quiet
    have k0 : AccountKept a r.state.world child.checkpoint.world :=
      step_keeps a r (.spawn child pending pc) hr hp hs
    have hp0 := k0.prot hp
    have hk := spawn_kind_or hs hr hp0
    obtain ⟨res, hres', hw⟩ := resumeCaller_ok_world hres
    have kmid : AccountKept a r.state.world st.world := by
      rw [hw]
      cases res with
      | revert => exact k0
      | halt => exact k0
      | success o g m w sub tr =>
        obtain ⟨x, hraw, hsettle⟩ := Except.bind_eq_ok hres'
        have kept : succeeded (raw >>= settle child) = true := by
          rw [hres']
          rfl
        have listed : Item.call ⟨some r.context, child.message, true, cr.state.world,
            raw >>= settle child⟩ (did run) st.world ∈
            everywhere (did (Frame.Run.callRan hs he run hres rest)) := by
          simp only [did, everywhere, ite_eq_left kept]
          exact List.mem_cons_of_mem _ List.mem_cons_self
        have hne : child.message.context.recipient ≠ a := quiet _ _ _ listed rfl kept
        have kent : AccountKept a child.checkpoint.world cr.state.world :=
          (enter_keeps a child hp0 hk).1 cr he
        have hcr : cr.context.recipient ≠ a := by
          rw [Frame.enter_run_context he]
          exact hne
        have kexit : ∀ x, raw = .ok x → Frame.rawFinished raw = true →
            AccountKept a cr.state.world x.state.world :=
          ihc hcr (kent.prot hp0) fun made inside after mem =>
            quiet made inside after (everywhere_of_keptChild hs he run hres rest kept _ mem)
        have finished : Frame.rawFinished raw = true := by
          rw [hraw]
          exact settle_success_rawFinished hsettle
        exact k0.trans (kent.trans ((kexit x hraw finished).trans
          ((settle_world hsettle).2 a (.inr hne))))
    refine EndKept.of_kept kmid
      (ih hr (kmid.prot hp) fun made inside after mem => quiet made inside after ?_)
    simp only [did, everywhere]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ mem))
  | @callDoneEnd r child pending pc result o hs he hres =>
    intro _ _ _ x _ finished
    rw [resumeCaller_error_rawFinished hres] at finished
    cases finished
  | @callRanEnd r child pending pc cr raw o hs he run hres ihc =>
    intro _ _ _ x _ finished
    rw [resumeCaller_error_rawFinished hres] at finished
    cases finished

/-- **A call whose run never executes as `a` keeps `a`.** A child frame whose callee is not `a`,
spawned on a world where `a` is protected, that ran code and settled in success: if no call its
run lists at any depth that ran code and succeeded has callee `a`, the world it returns has `a`'s
storage, transient storage, code and nonce as the child's checkpoint has them. -/
theorem call_keeps {a : Address} {child : Frame} {running : Frame.Running} {raw : Frame.Exit}
    {out : Bytes} {gas : Nat} {meters : StateGasMeter} {w : World} {sub : Substate} {trail : Trail}
    (prot : child.checkpoint.world.state.Protected a)
    (callee : child.message.context.recipient ≠ a)
    (entered : enter child = .run running) (t : Frame.Run running (.exit (.ok raw)))
    (quiet : NoCodeRunsAs a (did t))
    (settled : settle child raw = .ok (.success out gas meters w sub trail)) :
    AccountKept a child.checkpoint.world w := by
  have kent : AccountKept a child.checkpoint.world running.state.world :=
    (enter_keeps a child prot (.inr callee)).1 running entered
  have hcr : running.context.recipient ≠ a := by
    rw [Frame.enter_run_context entered]
    exact callee
  have kexit : ∀ x, Except.ok raw = .ok x → Frame.rawFinished (.ok raw) = true →
      AccountKept a running.state.world x.state.world :=
    run_endKept t hcr (kent.prot prot) quiet
  exact kent.trans ((kexit raw rfl (settle_success_rawFinished settled)).trans
    ((settle_world settled).2 a (.inr callee)))

/-- **A call that succeeds at entry keeps `a`**. If the callee differs from the protected
account `a`, a successful precompile leaves that account as it was at the child's checkpoint. -/
theorem callDone_keeps {a : Address} {child : Frame} {out : Bytes} {gas : Nat}
    {meters : StateGasMeter} {w : World} {sub : Substate} {trail : Trail}
    (prot : child.checkpoint.world.state.Protected a)
    (callee : child.message.context.recipient ≠ a)
    (entered : enter child = .done (.ok (.success out gas meters w sub trail))) :
    AccountKept a child.checkpoint.world w :=
  (enter_keeps a child prot (.inr callee)).2 out gas meters w sub trail entered

end Blanc.Chain

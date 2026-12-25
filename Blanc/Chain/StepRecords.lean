import Blanc.Chain.FrameFacts

/-!
# What one step does to a frame's records

A frame's state records the accounts scheduled for deletion, the accounts created, and the logs.
On forks without state gas only two instructions change them: a `LOG` appends an entry, and a
`SELFDESTRUCT` may schedule the account that runs it. Both refuse to run in a static frame.
`step_records` states this for every state a step can produce: the next one, the one a halt leaves,
and the checkpoint of a spawned child.
-/

namespace Blanc.Chain

open Jaune

/-- `after` has the pending deletions, the created accounts and the logs of `before`. -/
def SameRecords (before after : Frame.State) : Prop :=
  (after.selfDestructs, after.createdAccounts, after.substate.logs) =
    (before.selfDestructs, before.createdAccounts, before.substate.logs)

theorem SameRecords.selfDestructs {s t : Frame.State} (h : SameRecords s t) :
    t.selfDestructs = s.selfDestructs :=
  congrArg Prod.fst h

theorem SameRecords.createdAccounts {s t : Frame.State} (h : SameRecords s t) :
    t.createdAccounts = s.createdAccounts :=
  congrArg (·.2.1) h

theorem SameRecords.logs {s t : Frame.State} (h : SameRecords s t) :
    t.substate.logs = s.substate.logs :=
  congrArg (·.2.2) h

/-- The state a step produces has the records of `s`: the next state, the state a halt leaves, or
the checkpoint of a spawned child. -/
def StepSameRecords (s : Frame.State) : Step → Prop
  | .next _ t => SameRecords s t
  | .exit e => SameRecords s e.state
  | .spawn f _ _ => SameRecords s f.checkpoint

/-! ## The operations a message, a jump or a halt is made of -/

private theorem rec_liftMachine {ε : Type} {before s : Frame.State}
    (h : SameRecords before s) (f : Machine → Except (ε × Machine) Machine) :
    Walk (SameRecords before) (SameRecords before) (s.liftMachine f) := by
  unfold Frame.State.liftMachine
  split <;> exact h

private theorem rec_liftValue {ε α : Type} {before s : Frame.State}
    (h : SameRecords before s) (f : Machine → Except (ε × Machine) (α × Machine)) :
    Walk (SameRecords before) (fun p => SameRecords before p.2) (s.liftMachineValue f) := by
  unfold Frame.State.liftMachineValue
  split <;> exact h

private theorem rec_accessDelegation (rules : ForkRules) (s : Frame.State) (a : Address) :
    SameRecords s (rules.accessDelegation s a).2.2.2.2 := by
  unfold ForkRules.accessDelegation GasSchedule.accessDelegation
  split
  · dsimp only
    split <;> rfl
  · rfl

private theorem rec_recordRead (rules : ForkRules) (s : Frame.State) (a : Address) :
    SameRecords s (s.recordAccountRead rules a) := by
  unfold Frame.State.recordAccountRead
  split <;> rfl

private theorem rec_nonce (s : Frame.State) (a : Address) :
    SameRecords s (s.incrementNonce a) := by
  rfl

private theorem rec_subBalance {s : Frame.State} {a : Address} {v : U256} {t : Frame.State}
    (h : s.subtractBalance a v = some t) : SameRecords s t := by
  unfold Frame.State.subtractBalance at h
  cases he : s.world.subtractBalance a v <;> rw [he] at h <;> cases h
  rfl

private theorem rec_credit (rules : ForkRules) (s : Frame.State) (a : Address) (v : U256) :
    SameRecords s (s.creditBeneficiary rules a v) := by
  unfold Frame.State.creditBeneficiary
  split <;> rfl

private theorem rec_requireDynamic {before s : Frame.State} (h : SameRecords before s)
    (ctx : CallContext) :
    Walk (SameRecords before) (fun _ => ctx.isStatic = false) (s.assertDynamic ctx) := by
  unfold Frame.State.assertDynamic Except.assert
  split
  · rename_i dynamic
    cases static : ctx.isStatic
    · rfl
    · rw [static] at dynamic; exact absurd dynamic (by decide)
  · exact h

private theorem rec_family (f : Family) (r : Frame.Running) (hf : ∀ row, f ≠ .log row) :
    Walk (SameRecords r.state) (SameRecords r.state) (f.step r) := by
  cases f with
  | word | shuffle | memory => exact rec_liftMachine rfl _
  | log row => exact absurd rfl (hf row)
  | read row =>
    change Walk _ _ (r.state.liftRead _ _)
    unfold Frame.State.liftRead
    have kept := Frame.State.applyReadTouch_keeps r.context.block.rules
    split <;> exact Prod.ext (kept _ _).2.2.2.2.1
      (Prod.ext (kept _ _).2.2.2.2.2.2 (kept _ _).2.2.1)
  | store kind =>
    cases kind <;>
      (change Walk _ _ (r.state.liftStore _ _ _)
       unfold Frame.State.liftStore
       split <;> exact Prod.ext (Frame.State.applyStoreTouch_selfDestructs _ _ _ _)
         (Prod.ext (Frame.State.applyStoreTouch_createdAccounts _ _ _ _)
           (Frame.State.applyStoreTouch_logs _ _ _ _)))

private def OutcomeSame (s : Frame.State) : MessageOp.Outcome → Prop
  | .done x => Walk (SameRecords s) (SameRecords s) x
  | .spawn f _ => SameRecords s f.checkpoint

private theorem rec_outcome_ofExcept {s : Frame.State}
    {x : Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (h : Walk (SameRecords s) (OutcomeSame s) x) :
    OutcomeSame s (MessageOp.Outcome.ofExcept x) := by
  cases x <;> exact h

/-- Discharge a field equality by reducing the explicitly listed field setters. -/
local macro "rec_leaf" : tactic => `(tactic| first
  | assumption
  | rfl
  | (solve | exact (rec_accessDelegation ..).trans (by assumption))
  | (solve | exact (rec_recordRead ..).trans (by assumption))
  | (solve | exact (rec_nonce ..).trans (by assumption))
  | exact True.intro)

private theorem rec_pop {base s : Frame.State} (h : SameRecords base s) :
    Walk (SameRecords base) (fun p => SameRecords base p.2) s.pop :=
  rec_liftValue h _
private theorem rec_popToNat {base s : Frame.State} (h : SameRecords base s) :
    Walk (SameRecords base) (fun p => SameRecords base p.2) s.popToNat :=
  rec_liftValue h _
private theorem rec_popToAddress {base s : Frame.State} (h : SameRecords base s) :
    Walk (SameRecords base) (fun p => SameRecords base p.2) s.popToAddress :=
  rec_liftValue h _
private theorem rec_push {base s : Frame.State} (value : U256) (h : SameRecords base s) :
    Walk (SameRecords base) (SameRecords base) (s.push value) :=
  rec_liftMachine h _
private theorem rec_chargeGas {base s : Frame.State} (cost : Nat) (h : SameRecords base s) :
    Walk (SameRecords base) (SameRecords base) (s.chargeGas cost) :=
  rec_liftMachine h _

open Lean Elab Tactic Meta in
local elab "rec_bind" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  unless target.isAppOf ``Walk do throwError "expected a walk"
  let x := target.appArg!.headBeta
  unless x.isAppOf ``Bind.bind do throwError "expected a bind"
  let some head := (x.getArg! 4).headBeta.getAppFn.constName?
    | throwError "expected a frame operation"
  let some (rule, arity, pair) :=
    if head == ``Frame.State.pop then some (``rec_pop, 0, true)
    else if head == ``Frame.State.popToNat then some (``rec_popToNat, 0, true)
    else if head == ``Frame.State.popToAddress then some (``rec_popToAddress, 0, true)
    else if head == ``Frame.State.push then some (``rec_push, 1, false)
    else if head == ``Frame.State.chargeGas then some (``rec_chargeGas, 1, false)
    else if head == ``Frame.State.assertDynamic then some (``rec_requireDynamic, 1, false)
    else if head == ``Except.assert then some (``Walk.assert, 0, false)
    else none
    | throwError "expected a frame operation"
  let rule := mkIdent rule
  let fact ← if arity == 0 then `($rule (by rec_leaf))
    else if head == ``Frame.State.assertDynamic then `($rule (by rec_leaf) _)
    else `($rule _ (by rec_leaf))
  if pair then
    evalTactic (← `(tactic| (refine Walk.bind $fact ?_; intro ⟨_, _⟩ _; try dsimp only at *)))
  else
    evalTactic (← `(tactic| (refine Walk.bind $fact ?_; intro _ _; try dsimp only at *)))

local macro "rec_walk" : tactic => `(tactic| repeat' first
  | rec_leaf
  | rec_bind
  | simp only [pure, Except.pure, Walk.ok_iff, Walk.error_iff, bind_ok']
  | dsimp only [OutcomeSame]
  | split)

private theorem rec_legacyCall (ctx : CallContext) (s : Frame.State) (gas : Nat) (value : U256)
    (caller target codeAddress : Address) (transfer static : Bool) (i n j k : Nat) (code : ByteArray)
    (disable : Bool) :
    OutcomeSame s
      (prepareCall.step ctx s gas value caller target codeAddress transfer static i n j k code disable) := by
  unfold prepareCall.step
  split
  · apply rec_outcome_ofExcept
    rec_walk
  · rfl

private theorem rec_legacyCreate (ctx : CallContext) (s : Frame.State) (value : U256)
    (target : Address) (i n : Nat) :
    OutcomeSame s (prepareCreate.step ctx s value target i n) := by
  unfold prepareCreate.step
  apply rec_outcome_ofExcept
  rec_walk

private theorem rec_outcome_transport {s t : Frame.State} {o : MessageOp.Outcome}
    (h : SameRecords s t) (ho : OutcomeSame t o) : OutcomeSame s o := by
  rcases o with x | ⟨f, p⟩
  · cases x with
    | error x => exact ho.trans h
    | ok x => exact ho.trans h
  · exact ho.trans h

local macro "rec_message" name:ident " for " op:term : command =>
  `(private theorem $name (ctx : CallContext) (s : Frame.State)
      (hn : ctx.block.rules.stateGas = none) : OutcomeSame s (MessageOp.step ctx s $op) := by
    simp only [MessageOp.step, hn]
    repeat' first
      | rec_bind
      | simp only [pure, Except.pure, Walk.ok_iff, Walk.error_iff, bind_ok']
      | (with_reducible apply rec_outcome_ofExcept)
      | (solve | rec_leaf)
      | dsimp only
      | split
    all_goals first
      | exact rec_outcome_transport (by rec_leaf) (rec_legacyCall ..)
      | exact rec_outcome_transport (by rec_leaf) (rec_legacyCreate ..))

rec_message rec_call for .call
rec_message rec_callcode for .callcode
rec_message rec_delegatecall for .delegatecall
rec_message rec_staticcall for .staticcall
rec_message rec_create for .create
rec_message rec_create2 for .create2

private theorem rec_messageStep (ctx : CallContext) (s : Frame.State) (op : MessageOp)
    (hn : ctx.block.rules.stateGas = none) : OutcomeSame s (MessageOp.step ctx s op) := by
  cases op with
  | create => exact rec_create ctx s hn
  | create2 => exact rec_create2 ctx s hn
  | call => exact rec_call ctx s hn
  | callcode => exact rec_callcode ctx s hn
  | delegatecall => exact rec_delegatecall ctx s hn
  | staticcall => exact rec_staticcall ctx s hn


private theorem rec_ofHalt {s : Frame.State} {pc : Nat} {x}
    (h : Walk (SameRecords s) (SameRecords s) x) : StepSameRecords s (Step.ofHalt pc x) := by
  cases x with
  | error p => rcases p with ⟨_, _⟩; exact h
  | ok t => exact h

private theorem rec_next (r : Frame.Running) (op : NextOp)
    (hn : r.context.block.rules.stateGas = none)
    (noLog : ∀ p row, op = .plain p → PlainOp.family p ≠ .log row) :
    StepSameRecords r.state (NextOp.step r op) := by
  cases op with
  | plain p => exact rec_ofHalt (rec_family (PlainOp.family p) r fun row => noLog p row rfl)
  | push | dupn | swapn | exchange => exact rec_ofHalt (rec_family _ r fun _ h => by cases h)
  | message op =>
    have h := rec_messageStep r.context r.state op hn
    change StepSameRecords r.state
      ((MessageOp.step r.context r.state op).toStep (r.pc + (.message op : NextOp).size))
    generalize he : MessageOp.step r.context r.state op = x
    rw [he] at h
    cases x with
    | done _ => exact rec_ofHalt h
    | spawn _ _ => exact h

private theorem rec_jump (r : Frame.Running) (op : JumpOp) :
    StepSameRecords r.state (Step.ofJump (JumpOp.step r op)) := by
  have h : Walk (SameRecords r.state) (fun p => SameRecords r.state p.2)
      (JumpOp.stepCore r.pc r.context r.state op) := by
    cases op <;> unfold JumpOp.stepCore <;> rec_walk
  unfold JumpOp.step
  generalize he : JumpOp.stepCore r.pc r.context r.state op = x
  rw [he] at h
  cases x with
  | error p => rcases p with ⟨_, _⟩; exact h
  | ok p => rcases p with ⟨_, _⟩; exact h

/-! ## Halts -/

/-- The state in which `SELFDESTRUCT` ends when it schedules the account that runs it: `w` is the
state after the balance has moved. -/
def scheduled (ctx : CallContext) (w : Frame.State) : Frame.State :=
  ((w.setBalance ctx.recipient 0).addSelfDestruct ctx.recipient).creditSelfdestructRefund
    ctx.block.rules (ctx.recipient ∈ w.selfDestructs)

theorem scheduled_createdAccounts (ctx : CallContext) (w : Frame.State) :
    (scheduled ctx w).createdAccounts = w.createdAccounts := by
  unfold scheduled Frame.State.creditSelfdestructRefund
  split <;> rfl

/-- Only the account that runs `SELFDESTRUCT` joins the pending deletions. -/
theorem mem_scheduled {ctx : CallContext} {w : Frame.State} {a : Address}
    (h : a ∈ (scheduled ctx w).selfDestructs) : a = ctx.recipient ∨ a ∈ w.selfDestructs := by
  have h' : a ∈ w.selfDestructs.insert ctx.recipient := by
    unfold scheduled Frame.State.creditSelfdestructRefund at h
    split at h <;> exact h
  exact (Std.HashSet.mem_insert.mp h').imp_left fun eq => (LawfulBEq.eq_of_beq eq).symm

/-- What `SELFDESTRUCT` does: it keeps the records, or it schedules its own account, outside a
static frame. -/
private def HaltRecords (ctx : CallContext) (s : Frame.State) : Except Fault Frame.Exit → Prop
  | .error _ => True
  | .ok e => SameRecords s e.state ∨ ctx.isStatic = false ∧ ∃ w, SameRecords s w ∧
      (ctx.recipient ∈ w.createdAccounts ∨
        ctx.block.rules.settlement.selfdestructOnlyCreated = false) ∧
      e = .finished [] (scheduled ctx w)

private theorem rec_catchHalt {ctx : CallContext} {s : Frame.State} {x}
    (h : Walk (SameRecords s) (HaltRecords ctx s) x) :
    HaltRecords ctx s (Frame.Exit.catchHalt x) := by
  cases x with
  | error p => rcases p with ⟨_, _⟩; exact .inl h
  | ok r => exact h

private theorem rec_selfDestruct {ctx : CallContext} {s : Frame.State}
    (hn : ctx.block.rules.stateGas = none) :
    HaltRecords ctx s (HaltOp.step ctx s .selfdestruct) := by
  simp only [HaltOp.step, hn]
  apply rec_catchHalt
  refine Walk.bind (rec_liftValue (by rfl) _) ?_
  rintro ⟨donee, t⟩ ht
  have hr : SameRecords s ((t.recordAccountRead ctx.block.rules donee).recordAccountRead
      ctx.block.rules ctx.recipient) :=
    (rec_recordRead ..).trans ((rec_recordRead ..).trans ht)
  cases ctx.block.rules.access <;> dsimp only
  all_goals repeat' split
  all_goals
    refine Walk.bind (rec_liftMachine (by exact hr) _) ?_
    intro u hu
    refine Walk.bind (rec_requireDynamic hu _) ?_
    intro _ dynamic
    split
    · exact True.intro
    · rename_i v hv
      have hw := fun value =>
        (rec_credit ctx.block.rules v donee value).trans ((rec_subBalance hv).trans hu)
      split
      · rename_i created
        exact .inr ⟨dynamic, _, hw _, created, rfl⟩
      · exact .inl (hw _)

private theorem rec_halt (ctx : CallContext) (s : Frame.State) (op : HaltOp)
    (hop : op ≠ .selfdestruct) :
    ∀ e, HaltOp.step ctx s op = .ok e → SameRecords s e.state := by
  have ends : ∀ x, Walk (SameRecords s)
      (fun r : Except Fault Frame.Exit => ∀ e, r = .ok e → SameRecords s e.state) x →
      ∀ e, Frame.Exit.catchHalt x = .ok e → SameRecords s e.state := by
    intro x h e he
    cases x with
    | error p => rcases p with ⟨_, _⟩; cases he; exact h
    | ok r => exact h e he
  cases op with
  | stop => intro e h; cases h; rfl
  | selfdestruct => exact absurd rfl hop
  | return_ | revert =>
    apply ends
    refine Walk.bind (rec_liftValue (by rfl) _) ?_
    rintro ⟨offset, t⟩ ht
    refine Walk.bind (rec_liftValue ht _) ?_
    rintro ⟨size, u⟩ hu
    refine Walk.bind (rec_liftMachine hu _) ?_
    intro v hv e he
    cases he
    exact hv

/-! ## One step -/

/-- **What a step does to the records**, on forks without state gas. It keeps the pending deletions,
the created accounts and the logs, with two exceptions, neither in a static frame: a `LOG` keeps the
first two, and a `SELFDESTRUCT` may schedule the account that runs it. -/
theorem step_records {r : Frame.Running} {out : Step}
    (hn : r.context.block.rules.stateGas = none) (h : step r = .ok out) :
    StepSameRecords r.state out ∨ r.context.isStatic = false ∧
      ((∃ p row, r.getOp = some (.next (.plain p)) ∧ PlainOp.family p = .log row) ∧
          (∃ pc t, out = .next pc t ∧ t.selfDestructs = r.state.selfDestructs ∧
            t.createdAccounts = r.state.createdAccounts) ∨
        r.getOp = some (.halt .selfdestruct) ∧ ∃ w, SameRecords r.state w ∧
          (r.context.recipient ∈ w.createdAccounts ∨
            r.context.block.rules.settlement.selfdestructOnlyCreated = false) ∧
          out = .exit (.finished [] (scheduled r.context w))) := by
  unfold step at h
  split at h
  · cases h
    exact .inl rfl
  · rename_i op hop
    cases h
    by_cases log : ∃ p row, op = .plain p ∧ PlainOp.family p = .log row
    · obtain ⟨p, row, rfl, family⟩ := log
      have eq : NextOp.step r (.plain p) =
          Step.ofHalt (r.pc + (.plain p : NextOp).size)
            (r.state.liftLog (row.step r.context r.state.machine)) := by
        change Step.ofHalt _ ((PlainOp.family p).step r) = _
        rw [family]
        rfl
      rw [eq, Frame.State.liftLog_eq]
      split
      · exact .inl rfl
      · rename_i run
        exact .inr ⟨(LogRow.step_ok run).1, .inl ⟨⟨p, row, hop, family⟩, _, _, rfl, rfl, rfl⟩⟩
    · exact .inl (rec_next r op hn fun p row eq family => log ⟨p, row, eq, family⟩)
  · cases h
    exact .inl (rec_jump r _)
  · rename_i op hop
    cases run : HaltOp.step r.context r.state op with
    | error fault => rw [run] at h; cases h
    | ok e =>
      rw [run] at h
      cases h
      by_cases sd : op = .selfdestruct
      · subst sd
        have kept := rec_selfDestruct (ctx := r.context) (s := r.state) hn
        rw [run] at kept
        rcases kept with kept | ⟨dynamic, w, same, cond, rfl⟩
        · exact .inl kept
        · exact .inr ⟨dynamic, .inr ⟨hop, w, same, cond, rfl⟩⟩
      · exact .inl (rec_halt _ _ _ sd _ run)

/-! ## A spawned child -/

/-- A child runs in its caller's block. -/
theorem step_spawn_block {r : Frame.Running} {f : Frame} {p : Pending} {pc : Nat}
    (h : step r = .ok (.spawn f p pc)) : f.message.context.block = r.context.block := by
  obtain ⟨_, hm⟩ := step_spawn_message h
  exact (MessageOp.step_spawn_context hm).1

/-- A spawning step hands its child's checkpoint the caller's records. -/
theorem step_spawn_records {r : Frame.Running} {f : Frame} {p : Pending} {pc : Nat}
    (hn : r.context.block.rules.stateGas = none) (h : step r = .ok (.spawn f p pc)) :
    SameRecords r.state f.checkpoint := by
  rcases step_records hn h with same | ⟨-, ⟨-, _, _, eq, -⟩ | ⟨-, _, -, -, eq⟩⟩
  · exact same
  · cases eq
  · cases eq

end Blanc.Chain

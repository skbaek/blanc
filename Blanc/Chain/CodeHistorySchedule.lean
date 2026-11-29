import Blanc.Chain.CodeHistoryDeletion

/-! An instruction schedules deletion only when the storage recipient executes
`SELFDESTRUCT`. A child spawn itself never schedules anything. -/

namespace Blanc.Chain

open Jaune

private def SameDeletions (before after : Frame.State) : Prop :=
  after.selfDestructs = before.selfDestructs

private theorem deletes_liftMachine {ε : Type} {before s : Frame.State}
    (h : SameDeletions before s) (f : Machine → Except (ε × Machine) Machine) :
    Walk (SameDeletions before) (SameDeletions before) (s.liftMachine f) := by
  unfold Frame.State.liftMachine
  split <;> exact h

private theorem deletes_liftValue {ε α : Type} {before s : Frame.State}
    (h : SameDeletions before s) (f : Machine → Except (ε × Machine) (α × Machine)) :
    Walk (SameDeletions before) (fun p => SameDeletions before p.2) (s.liftMachineValue f) := by
  unfold Frame.State.liftMachineValue
  split <;> exact h

private theorem deletes_accessDelegation (rules : ForkRules) (s : Frame.State) (a : Address) :
    SameDeletions s (rules.accessDelegation s a).2.2.2.2 := by
  unfold ForkRules.accessDelegation GasSchedule.accessDelegation
  split
  · dsimp only
    split <;> rfl
  · rfl

private theorem deletes_recordRead (rules : ForkRules) (s : Frame.State) (a : Address) :
    SameDeletions s (s.recordAccountRead rules a) := by
  unfold Frame.State.recordAccountRead
  split <;> rfl

private theorem deletes_nonce (s : Frame.State) (a : Address) :
    SameDeletions s (s.incrementNonce a) := by
  rfl

private theorem deletes_subBalance {s : Frame.State} {a : Address} {v : U256} {t : Frame.State}
    (h : s.subtractBalance a v = some t) : SameDeletions s t := by
  unfold Frame.State.subtractBalance at h
  cases he : s.world.subtractBalance a v <;> rw [he] at h <;> cases h
  rfl

private theorem deletes_credit (rules : ForkRules) (s : Frame.State) (a : Address) (v : U256) :
    SameDeletions s (s.creditBeneficiary rules a v) := by
  unfold Frame.State.creditBeneficiary
  split <;> rfl

private theorem deletes_requireDynamic {before s : Frame.State} (h : SameDeletions before s)
    (ctx : CallContext) : Walk (SameDeletions before) (fun _ => True) (s.assertDynamic ctx) := by
  unfold Frame.State.assertDynamic
  exact Walk.assert h

private theorem deletes_family (f : Family) (r : Frame.Running) :
    Walk (SameDeletions r.state) (SameDeletions r.state) (f.step r) := by
  cases f with
  | word | shuffle | memory => exact deletes_liftMachine rfl _
  | log row =>
    change Walk _ _ (r.state.liftLog (row.step r.context r.state.machine))
    rw [Frame.State.liftLog_eq]
    split <;> rfl
  | read row =>
    have h := (Frame.State.liftRead_keeps r.context.block.rules
      (row.step r.context.block.rules r.context r.state.readView) r.state).2.2.2.1
    change Walk _ _ (r.state.liftRead r.context.block.rules
      (row.step r.context.block.rules r.context r.state.readView))
    generalize he : r.state.liftRead r.context.block.rules (row.step r.context.block.rules r.context r.state.readView) = x
    rw [he] at h
    cases x <;> exact h
  | store kind =>
    cases kind <;>
      (change Walk _ _ (r.state.liftStore _ _ _)
       unfold Frame.State.liftStore
       split <;> exact Frame.State.applyStoreTouch_selfDestructs _ _ _ _)

private def OutcomeSameDeletions (s : Frame.State) : MessageOp.Outcome → Prop
  | .done x => Walk (SameDeletions s) (SameDeletions s) x
  | .spawn f _ => SameDeletions s f.checkpoint

private theorem outcome_ofExcept {s : Frame.State}
    {x : Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (h : Walk (SameDeletions s) (OutcomeSameDeletions s) x) :
    OutcomeSameDeletions s (MessageOp.Outcome.ofExcept x) := by
  cases x <;> exact h

/-- Discharge a field equality by reducing the explicitly listed field setters. -/
local macro "delete_leaf" : tactic => `(tactic| first
  | assumption
  | rfl
  | (solve | exact (deletes_accessDelegation ..).trans (by assumption))
  | (solve | exact (deletes_recordRead ..).trans (by assumption))
  | (solve | exact (deletes_nonce ..).trans (by assumption))
  | exact True.intro)

private theorem deletes_pop {base s : Frame.State} (h : SameDeletions base s) :
    Walk (SameDeletions base) (fun p => SameDeletions base p.2) s.pop :=
  deletes_liftValue h _
private theorem deletes_popToNat {base s : Frame.State} (h : SameDeletions base s) :
    Walk (SameDeletions base) (fun p => SameDeletions base p.2) s.popToNat :=
  deletes_liftValue h _
private theorem deletes_popToAddress {base s : Frame.State} (h : SameDeletions base s) :
    Walk (SameDeletions base) (fun p => SameDeletions base p.2) s.popToAddress :=
  deletes_liftValue h _
private theorem deletes_push {base s : Frame.State} (value : U256) (h : SameDeletions base s) :
    Walk (SameDeletions base) (SameDeletions base) (s.push value) :=
  deletes_liftMachine h _
private theorem deletes_chargeGas {base s : Frame.State} (cost : Nat) (h : SameDeletions base s) :
    Walk (SameDeletions base) (SameDeletions base) (s.chargeGas cost) :=
  deletes_liftMachine h _

open Lean Elab Tactic Meta in
elab "delete_bind" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  unless target.isAppOf ``Walk do throwError "expected a deletion walk"
  let x := target.appArg!.headBeta
  unless x.isAppOf ``Bind.bind do throwError "expected a bind"
  let some head := (x.getArg! 4).headBeta.getAppFn.constName?
    | throwError "expected a frame operation"
  let some (rule, arity, pair) :=
    if head == ``Frame.State.pop then some (``deletes_pop, 0, true)
    else if head == ``Frame.State.popToNat then some (``deletes_popToNat, 0, true)
    else if head == ``Frame.State.popToAddress then some (``deletes_popToAddress, 0, true)
    else if head == ``Frame.State.push then some (``deletes_push, 1, false)
    else if head == ``Frame.State.chargeGas then some (``deletes_chargeGas, 1, false)
    else if head == ``Frame.State.assertDynamic then some (``deletes_requireDynamic, 1, false)
    else if head == ``Except.assert then some (``Walk.assert, 0, false)
    else none
    | throwError "expected a frame operation"
  let rule := mkIdent rule
  let fact ← if arity == 0 then `($rule (by delete_leaf))
    else if head == ``Frame.State.assertDynamic then `($rule (by delete_leaf) _)
    else `($rule _ (by delete_leaf))
  if pair then
    evalTactic (← `(tactic| (refine Walk.bind $fact ?_; intro ⟨_, _⟩ _; try dsimp only at *)))
  else
    evalTactic (← `(tactic| (refine Walk.bind $fact ?_; intro _ _; try dsimp only at *)))

local macro "delete_walk" : tactic => `(tactic| repeat' first
  | delete_leaf
  | delete_bind
  | simp only [pure, Except.pure, Walk.ok_iff, Walk.error_iff, bind_ok']
  | dsimp only [OutcomeSameDeletions]
  | split)

private theorem deletes_legacyCall (ctx : CallContext) (s : Frame.State) (gas : Nat) (value : U256)
    (caller target codeAddress : Address) (transfer static : Bool) (i n j k : Nat) (code : ByteArray)
    (disable : Bool) :
    OutcomeSameDeletions s
      (prepareCall.step ctx s gas value caller target codeAddress transfer static i n j k code disable) := by
  unfold prepareCall.step
  split
  · apply outcome_ofExcept
    delete_walk
  · rfl

private theorem deletes_legacyCreate (ctx : CallContext) (s : Frame.State) (value : U256)
    (target : Address) (i n : Nat) :
    OutcomeSameDeletions s (prepareCreate.step ctx s value target i n) := by
  unfold prepareCreate.step
  apply outcome_ofExcept
  delete_walk

private theorem outcome_transport {s t : Frame.State} {o : MessageOp.Outcome}
    (h : SameDeletions s t) (ho : OutcomeSameDeletions t o) : OutcomeSameDeletions s o := by
  rcases o with x | ⟨f, p⟩
  · cases x with
    | error x => exact ho.trans h
    | ok x => exact ho.trans h
  · exact ho.trans h

local macro "delete_message" name:ident " for " op:term : command =>
  `(private theorem $name (ctx : CallContext) (s : Frame.State)
      (hn : ctx.block.rules.stateGas = none) : OutcomeSameDeletions s (MessageOp.step ctx s $op) := by
    simp only [MessageOp.step, hn]
    repeat' first
      | delete_bind
      | simp only [pure, Except.pure, Walk.ok_iff, Walk.error_iff, bind_ok']
      | (with_reducible apply outcome_ofExcept)
      | (solve | delete_leaf)
      | dsimp only
      | split
    all_goals first
      | exact outcome_transport (by delete_leaf) (deletes_legacyCall ..)
      | exact outcome_transport (by delete_leaf) (deletes_legacyCreate ..))

delete_message deletes_call for .call
delete_message deletes_callcode for .callcode
delete_message deletes_delegatecall for .delegatecall
delete_message deletes_staticcall for .staticcall
delete_message deletes_create for .create
delete_message deletes_create2 for .create2

private theorem deletes_message (ctx : CallContext) (s : Frame.State) (op : MessageOp)
    (hn : ctx.block.rules.stateGas = none) : OutcomeSameDeletions s (MessageOp.step ctx s op) := by
  cases op with
  | create => exact deletes_create ctx s hn
  | create2 => exact deletes_create2 ctx s hn
  | call => exact deletes_call ctx s hn
  | callcode => exact deletes_callcode ctx s hn
  | delegatecall => exact deletes_delegatecall ctx s hn
  | staticcall => exact deletes_staticcall ctx s hn

private def StepSameDeletions (s : Frame.State) : Step → Prop
  | .next _ t => SameDeletions s t
  | .exit e => SameDeletions s e.state
  | .spawn f _ _ => SameDeletions s f.checkpoint

private theorem ofHalt_sameDeletions {s : Frame.State} {pc : Nat} {x}
    (h : Walk (SameDeletions s) (SameDeletions s) x) : StepSameDeletions s (Step.ofHalt pc x) := by
  cases x with
  | error p => rcases p with ⟨_, _⟩; exact h
  | ok t => exact h

private theorem deletes_next (r : Frame.Running) (op : NextOp)
    (hn : r.context.block.rules.stateGas = none) : StepSameDeletions r.state (NextOp.step r op) := by
  cases op with
  | plain p => exact ofHalt_sameDeletions (deletes_family (PlainOp.family p) r)
  | push | dupn | swapn | exchange => exact ofHalt_sameDeletions (deletes_family _ r)
  | message op =>
    have h := deletes_message r.context r.state op hn
    change StepSameDeletions r.state
      ((MessageOp.step r.context r.state op).toStep (r.pc + (.message op : NextOp).size))
    generalize he : MessageOp.step r.context r.state op = x
    rw [he] at h
    cases x with
    | done _ => exact ofHalt_sameDeletions h
    | spawn _ _ => exact h

private theorem deletes_jump (r : Frame.Running) (op : JumpOp) :
    StepSameDeletions r.state (Step.ofJump (JumpOp.step r op)) := by
  have h : Walk (SameDeletions r.state) (fun p => SameDeletions r.state p.2)
      (JumpOp.stepCore r.pc r.context r.state op) := by
    cases op <;> unfold JumpOp.stepCore <;> delete_walk
  unfold JumpOp.step
  generalize he : JumpOp.stepCore r.pc r.context r.state op = x
  rw [he] at h
  cases x with
  | error p => rcases p with ⟨_, _⟩; exact h
  | ok p => rcases p with ⟨_, _⟩; exact h

private def ExitNoDeletion (a : Address) : Except Fault Frame.Exit → Prop
  | .error _ => True
  | .ok e => a ∉ e.state.selfDestructs

private theorem deletes_catchHalt {a : Address} {s : Frame.State} {x}
    (hs : a ∉ s.selfDestructs)
    (h : Walk (SameDeletions s) (ExitNoDeletion a) x) :
    ExitNoDeletion a (Frame.Exit.catchHalt x) := by
  cases x with
  | error p =>
    rcases p with ⟨_, _⟩
    exact fun ha => hs (h ▸ ha)
  | ok r => exact h

private theorem deletes_selfDestruct {a : Address} {ctx : CallContext} {s : Frame.State}
    (hn : ctx.block.rules.stateGas = none) (hne : ctx.recipient ≠ a) (hs : a ∉ s.selfDestructs) :
    ExitNoDeletion a (HaltOp.step ctx s .selfdestruct) := by
  simp only [HaltOp.step, hn]
  apply deletes_catchHalt hs
  refine Walk.bind (deletes_liftValue (by rfl) _) ?_
  rintro ⟨donee, t⟩ ht
  have hr : SameDeletions s ((t.recordAccountRead ctx.block.rules donee).recordAccountRead
      ctx.block.rules ctx.recipient) :=
    (deletes_recordRead ..).trans ((deletes_recordRead ..).trans ht)
  cases ctx.block.rules.access <;> dsimp only
  all_goals repeat' split
  all_goals
    refine Walk.bind (deletes_liftMachine (by exact hr) _) ?_
    intro u hu
    refine Walk.bind (deletes_requireDynamic hu _) ?_
    intro _ _
    split
    · exact True.intro
    · rename_i v hv
      have he := (deletes_subBalance hv).trans hu
      have credit (value : U256) := (deletes_credit ctx.block.rules v donee value).trans he
      split
      · unfold Frame.State.creditSelfdestructRefund
        split <;>
          (intro ha
           rcases Std.HashSet.mem_insert.mp ha with ha | ha
           · exact hne (LawfulBEq.eq_of_beq ha)
           · exact hs (credit _ ▸ ha))
      · exact fun ha => hs (credit _ ▸ ha)

private theorem deletes_halt {a : Address} {r : Frame.Running} {op : HaltOp}
    (hn : r.context.block.rules.stateGas = none) (hs : a ∉ r.state.selfDestructs)
    (hop : r.context.recipient = a → op ≠ .selfdestruct) :
    ExitNoDeletion a (HaltOp.step r.context r.state op) := by
  cases op with
  | stop => exact hs
  | selfdestruct => exact deletes_selfDestruct hn (fun ha => hop ha rfl) hs
  | return_ | revert =>
    apply deletes_catchHalt hs
    refine Walk.bind (deletes_liftValue (by rfl) _) ?_
    rintro ⟨offset, t⟩ ht
    refine Walk.bind (deletes_liftValue ht _) ?_
    rintro ⟨size, u⟩ hu
    refine Walk.bind (deletes_liftMachine hu _) ?_
    intro v hv
    cases v.machine.readMemory offset size
    exact fun ha => hs (hv ▸ ha)

/-- Absence from the pending set at the result of a native step. -/
def StepNoDeletion (a : Address) : Step → Prop
  | .next _ s => a ∉ s.selfDestructs
  | .exit e => a ∉ e.state.selfDestructs
  | .spawn f _ _ => a ∉ f.checkpoint.selfDestructs

/-- Every state-bearing outcome keeps an address off the deletion list unless that very
storage recipient executes `SELFDESTRUCT`. -/
theorem step_noDeletion {a : Address} {r : Frame.Running} {out : Step}
    (hn : r.context.block.rules.stateGas = none) (hs : a ∉ r.state.selfDestructs)
    (hop : r.context.recipient = a → r.getOp ≠ some (.halt .selfdestruct))
    (h : step r = .ok out) : StepNoDeletion a out := by
  have keep (o : Step) : StepSameDeletions r.state o → StepNoDeletion a o := by
    cases o <;> exact fun (he : SameDeletions _ _) ha => hs (he ▸ ha)
  unfold step at h
  split at h
  · cases h
    exact hs
  · cases h
    exact keep _ (deletes_next r _ hn)
  · cases h
    exact keep _ (deletes_jump r _)
  · rename_i op hop'
    have he := deletes_halt hn hs (r := r) (op := op)
      (fun ha ho => hop ha (hop'.trans (congrArg (some ∘ Op.halt) ho)))
    cases hh : HaltOp.step r.context r.state op with
    | error fault => rw [hh] at h; cases h
    | ok exit => rw [hh] at h he; cases h; exact he

end Blanc.Chain

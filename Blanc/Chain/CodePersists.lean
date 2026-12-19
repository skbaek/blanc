import Blanc.Chain.CodeHistoryBody
import Blanc.Chain.HistoryInProgress

/-!
# Nonempty, non-designator code persists, under the forks after Cancun

Contract-neutral (goal `blanc-uniswap-line-v1`). An account whose code is nonempty and is not an
EIP-7702 delegation designator keeps exactly that code, under the forks without state gas whose
`SELFDESTRUCT` schedules only an account created in the same transaction (EIP-6780; Cancun through
BPO2):

* inside a frame run (`frame_events_keep_code`, already in `CodeHistoryFrame`): every step keeps
  nonempty code; a creation never enters at an account holding code (the collision fails); a
  child's result keeps it, kept or rolled back;
* through a transaction (`topLevel_settlement_code_cancun`, `transaction_code_cancun`): the
  account is never in the transaction's created set (`step_cp`, `frame_raw_cancun`), so no
  `SELFDESTRUCT` schedules it, whoever runs as it (including through `DELEGATECALL`); EIP-7702
  authorisations set code only on an empty account or a designator
  (`prepare_code_noStateGas`);
* through a block's operations, the blocks of a history and a block in progress
  (`body_code_cancun`, `history_code_cancun`, `code_at_next_call`).

Unlike `SteadyCode` (`CodeHistoryVisits`), nothing is asked of what the code does: it may
`DELEGATECALL`, `CALLCODE` or `SELFDESTRUCT`.
-/

namespace Blanc.Chain

open Jaune

/-! ## 1. A step keeps the pending deletions and the created accounts -/

private def CPSame (before after : Frame.State) : Prop :=
  (after.selfDestructs, after.createdAccounts) = (before.selfDestructs, before.createdAccounts)

private theorem cp_liftMachine {ε : Type} {before s : Frame.State}
    (h : CPSame before s) (f : Machine → Except (ε × Machine) Machine) :
    Walk (CPSame before) (CPSame before) (s.liftMachine f) := by
  unfold Frame.State.liftMachine
  split <;> exact h

private theorem cp_liftValue {ε α : Type} {before s : Frame.State}
    (h : CPSame before s) (f : Machine → Except (ε × Machine) (α × Machine)) :
    Walk (CPSame before) (fun p => CPSame before p.2) (s.liftMachineValue f) := by
  unfold Frame.State.liftMachineValue
  split <;> exact h

private theorem cp_accessDelegation (rules : ForkRules) (s : Frame.State) (a : Address) :
    CPSame s (rules.accessDelegation s a).2.2.2.2 := by
  unfold ForkRules.accessDelegation GasSchedule.accessDelegation
  split
  · dsimp only
    split <;> rfl
  · rfl

private theorem cp_recordRead (rules : ForkRules) (s : Frame.State) (a : Address) :
    CPSame s (s.recordAccountRead rules a) := by
  unfold Frame.State.recordAccountRead
  split <;> rfl

private theorem cp_nonce (s : Frame.State) (a : Address) :
    CPSame s (s.incrementNonce a) := by
  rfl

private theorem cp_subBalance {s : Frame.State} {a : Address} {v : U256} {t : Frame.State}
    (h : s.subtractBalance a v = some t) : CPSame s t := by
  unfold Frame.State.subtractBalance at h
  cases he : s.world.subtractBalance a v <;> rw [he] at h <;> cases h
  rfl

private theorem cp_credit (rules : ForkRules) (s : Frame.State) (a : Address) (v : U256) :
    CPSame s (s.creditBeneficiary rules a v) := by
  unfold Frame.State.creditBeneficiary
  split <;> rfl

private theorem cp_requireDynamic {before s : Frame.State} (h : CPSame before s)
    (ctx : CallContext) : Walk (CPSame before) (fun _ => True) (s.assertDynamic ctx) := by
  unfold Frame.State.assertDynamic
  exact Walk.assert h

private theorem cp_family (f : Family) (r : Frame.Running) :
    Walk (CPSame r.state) (CPSame r.state) (f.step r) := by
  cases f with
  | word | shuffle | memory => exact cp_liftMachine rfl _
  | log row =>
    change Walk _ _ (r.state.liftLog (row.step r.context r.state.machine))
    rw [Frame.State.liftLog_eq]
    split <;> rfl
  | read row =>
    have hk := Frame.State.liftRead_keeps r.context.block.rules
      (row.step r.context.block.rules r.context r.state.readView) r.state
    have h := And.intro hk.2.2.2.1 hk.2.2.2.2.2
    change Walk _ _ (r.state.liftRead r.context.block.rules
      (row.step r.context.block.rules r.context r.state.readView))
    generalize he : r.state.liftRead r.context.block.rules (row.step r.context.block.rules r.context r.state.readView) = x
    rw [he] at h
    cases x <;> exact Prod.ext h.1 h.2
  | store kind =>
    cases kind <;>
      (change Walk _ _ (r.state.liftStore _ _ _)
       unfold Frame.State.liftStore
       split <;> exact Prod.ext (Frame.State.applyStoreTouch_selfDestructs _ _ _ _)
         (Frame.State.applyStoreTouch_createdAccounts _ _ _ _))

private def OutcomeCPSame (s : Frame.State) : MessageOp.Outcome → Prop
  | .done x => Walk (CPSame s) (CPSame s) x
  | .spawn f _ => CPSame s f.checkpoint

private theorem cp_outcome_ofExcept {s : Frame.State}
    {x : Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (h : Walk (CPSame s) (OutcomeCPSame s) x) :
    OutcomeCPSame s (MessageOp.Outcome.ofExcept x) := by
  cases x <;> exact h

/-- Discharge a field equality by reducing the explicitly listed field setters. -/
local macro "cp_leaf" : tactic => `(tactic| first
  | assumption
  | rfl
  | (solve | exact (cp_accessDelegation ..).trans (by assumption))
  | (solve | exact (cp_recordRead ..).trans (by assumption))
  | (solve | exact (cp_nonce ..).trans (by assumption))
  | exact True.intro)

private theorem cp_pop {base s : Frame.State} (h : CPSame base s) :
    Walk (CPSame base) (fun p => CPSame base p.2) s.pop :=
  cp_liftValue h _
private theorem cp_popToNat {base s : Frame.State} (h : CPSame base s) :
    Walk (CPSame base) (fun p => CPSame base p.2) s.popToNat :=
  cp_liftValue h _
private theorem cp_popToAddress {base s : Frame.State} (h : CPSame base s) :
    Walk (CPSame base) (fun p => CPSame base p.2) s.popToAddress :=
  cp_liftValue h _
private theorem cp_push {base s : Frame.State} (value : U256) (h : CPSame base s) :
    Walk (CPSame base) (CPSame base) (s.push value) :=
  cp_liftMachine h _
private theorem cp_chargeGas {base s : Frame.State} (cost : Nat) (h : CPSame base s) :
    Walk (CPSame base) (CPSame base) (s.chargeGas cost) :=
  cp_liftMachine h _

open Lean Elab Tactic Meta in
local elab "cp_bind" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  unless target.isAppOf ``Walk do throwError "expected a deletion walk"
  let x := target.appArg!.headBeta
  unless x.isAppOf ``Bind.bind do throwError "expected a bind"
  let some head := (x.getArg! 4).headBeta.getAppFn.constName?
    | throwError "expected a frame operation"
  let some (rule, arity, pair) :=
    if head == ``Frame.State.pop then some (``cp_pop, 0, true)
    else if head == ``Frame.State.popToNat then some (``cp_popToNat, 0, true)
    else if head == ``Frame.State.popToAddress then some (``cp_popToAddress, 0, true)
    else if head == ``Frame.State.push then some (``cp_push, 1, false)
    else if head == ``Frame.State.chargeGas then some (``cp_chargeGas, 1, false)
    else if head == ``Frame.State.assertDynamic then some (``cp_requireDynamic, 1, false)
    else if head == ``Except.assert then some (``Walk.assert, 0, false)
    else none
    | throwError "expected a frame operation"
  let rule := mkIdent rule
  let fact ← if arity == 0 then `($rule (by cp_leaf))
    else if head == ``Frame.State.assertDynamic then `($rule (by cp_leaf) _)
    else `($rule _ (by cp_leaf))
  if pair then
    evalTactic (← `(tactic| (refine Walk.bind $fact ?_; intro ⟨_, _⟩ _; try dsimp only at *)))
  else
    evalTactic (← `(tactic| (refine Walk.bind $fact ?_; intro _ _; try dsimp only at *)))

local macro "cp_walk" : tactic => `(tactic| repeat' first
  | cp_leaf
  | cp_bind
  | simp only [pure, Except.pure, Walk.ok_iff, Walk.error_iff, bind_ok']
  | dsimp only [OutcomeCPSame]
  | split)

private theorem cp_legacyCall (ctx : CallContext) (s : Frame.State) (gas : Nat) (value : U256)
    (caller target codeAddress : Address) (transfer static : Bool) (i n j k : Nat) (code : ByteArray)
    (disable : Bool) :
    OutcomeCPSame s
      (prepareCall.step ctx s gas value caller target codeAddress transfer static i n j k code disable) := by
  unfold prepareCall.step
  split
  · apply cp_outcome_ofExcept
    cp_walk
  · rfl

private theorem cp_legacyCreate (ctx : CallContext) (s : Frame.State) (value : U256)
    (target : Address) (i n : Nat) :
    OutcomeCPSame s (prepareCreate.step ctx s value target i n) := by
  unfold prepareCreate.step
  apply cp_outcome_ofExcept
  cp_walk

private theorem cp_outcome_transport {s t : Frame.State} {o : MessageOp.Outcome}
    (h : CPSame s t) (ho : OutcomeCPSame t o) : OutcomeCPSame s o := by
  rcases o with x | ⟨f, p⟩
  · cases x with
    | error x => exact ho.trans h
    | ok x => exact ho.trans h
  · exact ho.trans h

local macro "cp_message" name:ident " for " op:term : command =>
  `(private theorem $name (ctx : CallContext) (s : Frame.State)
      (hn : ctx.block.rules.stateGas = none) : OutcomeCPSame s (MessageOp.step ctx s $op) := by
    simp only [MessageOp.step, hn]
    repeat' first
      | cp_bind
      | simp only [pure, Except.pure, Walk.ok_iff, Walk.error_iff, bind_ok']
      | (with_reducible apply cp_outcome_ofExcept)
      | (solve | cp_leaf)
      | dsimp only
      | split
    all_goals first
      | exact cp_outcome_transport (by cp_leaf) (cp_legacyCall ..)
      | exact cp_outcome_transport (by cp_leaf) (cp_legacyCreate ..))

cp_message cp_call for .call
cp_message cp_callcode for .callcode
cp_message cp_delegatecall for .delegatecall
cp_message cp_staticcall for .staticcall
cp_message cp_create for .create
cp_message cp_create2 for .create2

private theorem cp_messageStep (ctx : CallContext) (s : Frame.State) (op : MessageOp)
    (hn : ctx.block.rules.stateGas = none) : OutcomeCPSame s (MessageOp.step ctx s op) := by
  cases op with
  | create => exact cp_create ctx s hn
  | create2 => exact cp_create2 ctx s hn
  | call => exact cp_call ctx s hn
  | callcode => exact cp_callcode ctx s hn
  | delegatecall => exact cp_delegatecall ctx s hn
  | staticcall => exact cp_staticcall ctx s hn

private def StepCPSame (s : Frame.State) : Step → Prop
  | .next _ t => CPSame s t
  | .exit e => CPSame s e.state
  | .spawn f _ _ => CPSame s f.checkpoint

private theorem cp_ofHalt {s : Frame.State} {pc : Nat} {x}
    (h : Walk (CPSame s) (CPSame s) x) : StepCPSame s (Step.ofHalt pc x) := by
  cases x with
  | error p => rcases p with ⟨_, _⟩; exact h
  | ok t => exact h

private theorem cp_next (r : Frame.Running) (op : NextOp)
    (hn : r.context.block.rules.stateGas = none) : StepCPSame r.state (NextOp.step r op) := by
  cases op with
  | plain p => exact cp_ofHalt (cp_family (PlainOp.family p) r)
  | push | dupn | swapn | exchange => exact cp_ofHalt (cp_family _ r)
  | message op =>
    have h := cp_messageStep r.context r.state op hn
    change StepCPSame r.state
      ((MessageOp.step r.context r.state op).toStep (r.pc + (.message op : NextOp).size))
    generalize he : MessageOp.step r.context r.state op = x
    rw [he] at h
    cases x with
    | done _ => exact cp_ofHalt h
    | spawn _ _ => exact h

private theorem cp_jump (r : Frame.Running) (op : JumpOp) :
    StepCPSame r.state (Step.ofJump (JumpOp.step r op)) := by
  have h : Walk (CPSame r.state) (fun p => CPSame r.state p.2)
      (JumpOp.stepCore r.pc r.context r.state op) := by
    cases op <;> unfold JumpOp.stepCore <;> cp_walk
  unfold JumpOp.step
  generalize he : JumpOp.stepCore r.pc r.context r.state op = x
  rw [he] at h
  cases x with
  | error p => rcases p with ⟨_, _⟩; exact h
  | ok p => rcases p with ⟨_, _⟩; exact h


private theorem cpsd {s t : Frame.State} (h : CPSame s t) : t.selfDestructs = s.selfDestructs :=
  congrArg Prod.fst h

private theorem cpca {s t : Frame.State} (h : CPSame s t) : t.createdAccounts = s.createdAccounts :=
  congrArg Prod.snd h

/-- What a halt keeps: the created accounts, and `a` off the pending deletions. -/
private def CPExit (a : Address) (s : Frame.State) : Except Fault Frame.Exit → Prop
  | .error _ => True
  | .ok e => e.state.createdAccounts = s.createdAccounts ∧ a ∉ e.state.selfDestructs

private theorem cp_catchHalt {a : Address} {s : Frame.State} {x}
    (hs : a ∉ s.selfDestructs)
    (h : Walk (CPSame s) (CPExit a s) x) :
    CPExit a s (Frame.Exit.catchHalt x) := by
  cases x with
  | error p =>
    rcases p with ⟨_, t⟩
    have h' : CPSame s t := h
    exact ⟨cpca h', fun ha => hs (cpsd h' ▸ ha)⟩
  | ok r => exact h

/-- The end of `SELFDESTRUCT`, from any state `w` the beneficiary's credit leaves. -/
private theorem cp_selfDestruct_finish {a : Address} {ctx : CallContext} {s w : Frame.State}
    (honly : ctx.block.rules.settlement.selfdestructOnlyCreated = true)
    (hs : a ∉ s.selfDestructs) (hc : ctx.recipient = a → a ∉ s.createdAccounts)
    (hw : CPSame s w) :
    Walk (ε := ExceptionalHalt) (CPSame s) (CPExit a s)
      (if ctx.recipient ∈ w.createdAccounts ∨
          ctx.block.rules.settlement.selfdestructOnlyCreated = false then
        pure (.ok (.finished [] (((w.setBalance ctx.recipient 0).addSelfDestruct
          ctx.recipient).creditSelfdestructRefund ctx.block.rules
            (ctx.recipient ∈ w.selfDestructs))))
      else pure (.ok (.finished [] w))) := by
  have hca := cpca hw
  have hsd := cpsd hw
  split
  · rename_i hif
    refine ⟨?_, ?_⟩
    · unfold Frame.State.creditSelfdestructRefund
      split <;> exact hca
    · unfold Frame.State.creditSelfdestructRefund
      split <;>
        (intro ha
         rcases Std.HashSet.mem_insert.mp ha with ha | ha
         · have hra : ctx.recipient = a := LawfulBEq.eq_of_beq ha
           rcases hif with hif | hif
           · exact hc hra (hra ▸ (hca ▸ hif))
           · rw [honly] at hif; cases hif
         · exact hs (hsd ▸ ha))
  · exact ⟨hca, fun ha => hs (hsd ▸ ha)⟩

private theorem cp_selfDestruct {a : Address} {ctx : CallContext} {s : Frame.State}
    (hn : ctx.block.rules.stateGas = none)
    (honly : ctx.block.rules.settlement.selfdestructOnlyCreated = true)
    (hs : a ∉ s.selfDestructs) (hc : ctx.recipient = a → a ∉ s.createdAccounts) :
    CPExit a s (HaltOp.step ctx s .selfdestruct) := by
  simp only [HaltOp.step, hn]
  apply cp_catchHalt hs
  refine Walk.bind (cp_liftValue (by rfl) _) ?_
  rintro ⟨donee, t⟩ ht
  have hr : CPSame s ((t.recordAccountRead ctx.block.rules donee).recordAccountRead
      ctx.block.rules ctx.recipient) :=
    (cp_recordRead ..).trans ((cp_recordRead ..).trans ht)
  cases ctx.block.rules.access <;> dsimp only
  all_goals repeat' split
  all_goals
    refine Walk.bind (cp_liftMachine (by exact hr) _) ?_
    intro u hu
    refine Walk.bind (cp_requireDynamic hu _) ?_
    intro _ _
    split
    · exact True.intro
    · rename_i v hv
      exact cp_selfDestruct_finish honly hs hc
        ((cp_credit ctx.block.rules v donee _).trans ((cp_subBalance hv).trans hu))

private theorem cp_halt {a : Address} {r : Frame.Running} {op : HaltOp}
    (hn : r.context.block.rules.stateGas = none)
    (honly : r.context.block.rules.settlement.selfdestructOnlyCreated = true)
    (hs : a ∉ r.state.selfDestructs) (hc : r.context.recipient = a → a ∉ r.state.createdAccounts) :
    CPExit a r.state (HaltOp.step r.context r.state op) := by
  cases op with
  | stop => exact ⟨rfl, hs⟩
  | selfdestruct => exact cp_selfDestruct hn honly hs hc
  | return_ | revert =>
    apply cp_catchHalt hs
    refine Walk.bind (cp_liftValue (by rfl) _) ?_
    rintro ⟨offset, t⟩ ht
    refine Walk.bind (cp_liftValue ht _) ?_
    rintro ⟨size, u⟩ hu
    refine Walk.bind (cp_liftMachine hu _) ?_
    intro v hv
    cases v.machine.readMemory offset size
    exact ⟨cpca hv, fun ha => hs (cpsd hv ▸ ha)⟩

/-- What a step keeps under the forks after Cancun: the created accounts, and `a` off the pending
deletions (a spawn's checkpoint, the next state, an exit's state). -/
def StepCP (a : Address) (s : Frame.State) : Step → Prop
  | .next _ t => t.createdAccounts = s.createdAccounts ∧ a ∉ t.selfDestructs
  | .exit e => e.state.createdAccounts = s.createdAccounts ∧ a ∉ e.state.selfDestructs
  | .spawn f _ _ => f.checkpoint.createdAccounts = s.createdAccounts ∧ a ∉ f.checkpoint.selfDestructs

/-- **A step adds no created account, and schedules `a` for deletion only if `a` was created in
the transaction.** Under the forks without state gas whose `SELFDESTRUCT` schedules only a created
account (EIP-6780), whatever code runs as `a`. -/
theorem step_cp {a : Address} {r : Frame.Running} {out : Step}
    (hn : r.context.block.rules.stateGas = none)
    (honly : r.context.block.rules.settlement.selfdestructOnlyCreated = true)
    (hs : a ∉ r.state.selfDestructs) (hc : r.context.recipient = a → a ∉ r.state.createdAccounts)
    (h : step r = .ok out) : StepCP a r.state out := by
  have keep (o : Step) : StepCPSame r.state o → StepCP a r.state o := by
    cases o <;> exact fun (he : CPSame _ _) =>
      ⟨cpca he, fun ha => hs (cpsd he ▸ ha)⟩
  unfold step at h
  split at h
  · cases h
    exact ⟨rfl, hs⟩
  · cases h
    exact keep _ (cp_next r _ hn)
  · cases h
    exact keep _ (cp_jump r _)
  · rename_i op hop'
    have he := cp_halt hn honly hs hc (r := r) (op := op)
    cases hh : HaltOp.step r.context r.state op with
    | error fault => rw [hh] at h; cases h
    | ok exit => rw [hh] at h he; cases h; exact he

/-! ## 2. A frame run neither creates nor schedules an account that holds code -/

private theorem cp_lift_trail {ε : Type} {base s : Frame.State} (h : s.trail = base.trail)
    (f : Machine → Except (ε × Machine) Machine) :
    Walk (fun t => t.trail = base.trail) (fun t => t.trail = base.trail) (s.liftMachine f) := by
  unfold Frame.State.liftMachine
  split <;> exact h

private theorem cp_chargeDeposit_trail (rules : ForkRules) (code : Bytes) (s : Frame.State) :
    Walk (fun t => t.trail = s.trail) (fun t => t.trail = s.trail) (chargeDeposit rules code s) := by
  have thenSize : ∀ n,
      Walk (fun t => t.trail = s.trail) (fun t => t.trail = s.trail)
        (do
          let u ← s.chargeGas n
          if rules.code.maxCodeSize < code.length then .error (.outOfGas .none, u) else .ok u) :=
    fun n => Walk.bind (cp_lift_trail rfl _) (fun u hu => by split <;> exact hu)
  unfold chargeDeposit
  cases rules.stateGas with
  | none =>
    dsimp only
    repeat' (first | exact thenSize _ | rfl | split)
  | some st =>
    dsimp only
    repeat' (first | rfl | exact Walk.bind (cp_lift_trail rfl _) (fun u hu => cp_lift_trail hu _) | split)

/-- A settled result carries its exit's created accounts. -/
theorem settle_createdAccounts {f : Frame} {e : Frame.Exit} {res : Frame.Result}
    (h : settle f e = .ok res) : res.trail.createdAccounts = e.state.createdAccounts := by
  have touch : ∀ (rules : ForkRules) b (x : Address) (s : Frame.State),
      (s.recordTouch rules b x).trail = s.trail := by
    intro rules b x s
    unfold Frame.State.recordTouch
    split <;> rfl
  cases e with
  | reverted o st => simp only [settle] at h; cases h; rfl
  | halted r st => simp only [settle] at h; cases h; rfl
  | finished bytes st =>
    simp only [settle] at h
    split at h
    · cases h
      exact congrArg Trail.createdAccounts (touch ..)
    · have hw := cp_chargeDeposit_trail f.message.context.block.rules bytes
        (st.recordTouch f.message.context.block.rules true f.message.context.recipient)
      unfold depositCode at h
      generalize chargeDeposit f.message.context.block.rules bytes
        (st.recordTouch f.message.context.block.rules true f.message.context.recipient) = x at h hw
      cases x with
      | ok u =>
        cases h
        exact congrArg Trail.createdAccounts (hw.trans (touch ..))
      | error p =>
        rcases p with ⟨reason, u⟩
        cases h
        show u.trail.createdAccounts = st.trail.createdAccounts
        exact congrArg Trail.createdAccounts ((show u.trail = _ from hw).trans (touch ..))

/-- A precompile's exit keeps its entry state's trail. -/
theorem precompile_trail {r : Frame.Running} {tar : Address} {e : Frame.Exit}
    (h : runPrecompile r tar = .ok e) : e.state.trail = r.state.trail := by
  unfold runPrecompile Frame.Exit.ofPrecompileResult at h
  split at h
  · cases h
    rfl
  · split at h <;> cases h <;> rfl

/-- An interpreter entry starts with the frame's entered created accounts. -/
theorem enterWith_createdAccounts {f : Frame} {start : Frame.State} {r : Frame.Running}
    (he : enterWith f start = .run r) : r.state.createdAccounts = f.enteredCreatedAccounts := by
  unfold enterWith at he
  rcases ht : f.message.transfer f.enteredWorld with fault | world <;> simp only [ht] at he
  · cases he
  · rcases hc : f.message.codeAddress with _ | address <;> simp only [hc] at he
    · cases he
      rfl
    · split at he
      · cases he
      · cases he
        rfl

/-- A frame that finished at entry carries its entered created accounts. -/
theorem enterWith_done_createdAccounts {f : Frame} {start : Frame.State} {res : Frame.Result}
    (he : enterWith f start = .done (.ok res)) :
    res.trail.createdAccounts = f.enteredCreatedAccounts := by
  unfold enterWith at he
  rcases ht : f.message.transfer f.enteredWorld with fault | world <;> simp only [ht] at he
  · cases he
  · rcases hc : f.message.codeAddress with _ | address <;> simp only [hc] at he
    · cases he
    · split at he
      · injection he with hr
        obtain ⟨e, hpe, hsettle⟩ := Except.bind_eq_ok hr
        rw [settle_createdAccounts hsettle]
        exact congrArg Trail.createdAccounts (precompile_trail hpe)
      · cases he

/-- An account that holds code at a spawning step's start is not among the created accounts its
child enters with, if it was not among the checkpoint's. -/
theorem entered_not_created {r : Frame.Running} {child : Frame} {p : Pending} {pc : Nat}
    {a : Address} (hs : step r = .ok (.spawn child p pc))
    (hc : (r.state.world.state.get a).code.size ≠ 0)
    (hck : a ∉ child.checkpoint.createdAccounts) : a ∉ child.enteredCreatedAccounts := by
  unfold Frame.enteredCreatedAccounts
  rcases create_recipient_ne hs hc with hk | hne
  · rw [hk]; exact hck
  · split
    · exact hck
    · intro ha
      rcases Std.HashSet.mem_insert.mp ha with ha | ha
      · exact hne (LawfulBEq.eq_of_beq ha)
      · exact hck ha

/-- A resumed caller takes its child's created accounts. -/
theorem resumeCaller_createdAccounts {rules : ForkRules} {f : Frame} {p : Pending}
    {res : Except Fault Frame.Result} {s : Frame.State}
    (h : resumeCaller rules f p res = .ok s) :
    ∃ result, res = .ok result ∧ s.createdAccounts = result.trail.createdAccounts := by
  unfold resumeCaller at h
  split at h
  · cases h
  · rename_i result
    split at h
    · cases h
    · cases h
    · rename_i st hr
      cases h
      have ht := congrArg Trail.createdAccounts (resume_trail hr)
      exact ⟨result, rfl, ht⟩

/-- A caller halted at resumption takes its child's created accounts, and its pending deletions
are the caller's and, on success, the child's. -/
theorem resumeCaller_exit_cp {rules : ForkRules} {f : Frame} {p : Pending}
    {res : Except Fault Frame.Result} {e : Frame.Exit}
    (h : resumeCaller rules f p res = .error (.ok e)) :
    ∃ result, res = .ok result ∧ e.state.createdAccounts = result.trail.createdAccounts ∧
      e.state.selfDestructs = resumedSelfDestructs f.checkpoint result := by
  unfold resumeCaller at h
  split at h
  · cases h
  · rename_i result
    split at h
    · cases h
    · rename_i reason st hr
      cases h
      have ht := congrArg Trail.createdAccounts (resume_trail hr)
      exact ⟨result, rfl, ht, resume_selfDestructs hr⟩
    · cases h

private theorem cp_resumed {a : Address} {saved : Frame.State} {result : Frame.Result}
    (hc : a ∉ saved.selfDestructs)
    (hres : ∀ out gas meter w sub trail, result = .success out gas meter w sub trail →
      a ∉ sub.selfDestructs) : a ∉ resumedSelfDestructs saved result := by
  cases result with
  | success out gas meter w sub trail =>
    intro ha
    exact (Std.HashSet.mem_union_iff.mp ha).elim hc (hres _ _ _ _ _ _ rfl)
  | revert | halt => exact hc

private theorem cp_spawn_block {r : Frame.Running} {f : Frame} {p : Pending} {pc : Nat}
    (h : step r = .ok (.spawn f p pc)) : f.message.context.block = r.context.block := by
  obtain ⟨_, hm⟩ := step_spawn_message h
  exact (MessageOp.step_spawn_context hm).1

private theorem cp_size {s : State} {a : Address} {C : ByteArray} (h : s.getCode a = C)
    (hc : C.size ≠ 0) : (s.get a).code.size ≠ 0 := by
  change (s.getCode a).size ≠ 0
  rw [h]
  exact hc

/-- What a raw exit keeps: `a` off the pending deletions and off the created accounts. -/
def ExitCP (a : Address) : Except Fault Frame.Exit → Prop
  | .error _ => True
  | .ok e => a ∉ e.state.selfDestructs ∧ a ∉ e.state.createdAccounts

/-- **A frame run never creates or schedules an account holding code**, under the forks after
Cancun, through nested calls and reverted children, whatever code runs as that account. -/
theorem frame_raw_cancun {a : Address} {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out))
    (hn : r.context.block.rules.stateGas = none)
    (honly : r.context.block.rules.settlement.selfdestructOnlyCreated = true)
    (hcode : (r.state.world.state.get a).code.size ≠ 0)
    (hs : a ∉ r.state.selfDestructs) (hc : a ∉ r.state.createdAccounts) :
    ExitCP a out := by
  cases t with
  | halt hstep =>
    cases out with
    | error => trivial
    | ok e =>
      obtain ⟨hca, hsd⟩ := step_cp (out := .exit e) hn honly hs (fun _ => hc) (by rw [hstep]; rfl)
      exact ⟨hsd, hca ▸ hc⟩
  | next hstep rest =>
    obtain ⟨hca, hsd⟩ := step_cp hn honly hs (fun _ => hc) hstep
    have hcd : _ = _ := step_code hcode hstep
    exact frame_raw_cancun rest hn honly (by rw [hcd]; exact hcode) hsd (hca ▸ hc)
  | @callDone _ child _ _ _ _ _ hstep he hres rest =>
    obtain ⟨hca, hsd⟩ := step_cp hn honly hs (fun _ => hc) hstep
    have hbn : child.message.context.block.rules.stateGas = none := by
      rw [cp_spawn_block hstep]; exact hn
    have hsd' := resumeCaller_noDelete hres hsd (fun _ _ _ _ _ _ hh => by
      rw [hh] at he
      rw [enterWith_done_success_deletions hbn he]
      exact start_noDeletion hsd)
    obtain ⟨result, rfl, hca'⟩ := resumeCaller_createdAccounts hres
    have hnot : a ∉ result.trail.createdAccounts := by
      rw [enterWith_done_createdAccounts he]
      exact entered_not_created hstep hcode (hca ▸ hc)
    have hcd := spawn_resume_done_code hcode rfl hstep he hres
    exact frame_raw_cancun rest hn honly (cp_size hcd hcode) hsd'
      (hca' ▸ hnot)
  | @callRan _ child _ _ cr raw _ _ hstep he run hres rest =>
    obtain ⟨hca, hsd⟩ := step_cp hn honly hs (fun _ => hc) hstep
    have hctx := (step_spawn_enter_context hstep he).1
    have hcrcode : (cr.state.world.state.get a).code = (r.state.world.state.get a).code :=
      (enter_code hstep hcode).1 _ he
    have hcrsd : a ∉ cr.state.selfDestructs := by
      change a ∉ cr.state.substate.selfDestructs
      rw [enterWith_selfDestructs he]
      exact start_noDeletion hsd
    have hcrca : a ∉ cr.state.createdAccounts := by
      rw [enterWith_createdAccounts he]
      exact entered_not_created hstep hcode (hca ▸ hc)
    have hraw := frame_raw_cancun run (by rw [hctx]; exact hn) (by rw [hctx]; exact honly)
      (by rw [hcrcode]; exact hcode) hcrsd hcrca
    have hbn : child.message.context.block.rules.stateGas = none := by
      rw [cp_spawn_block hstep]; exact hn
    have hsd' := resumeCaller_noDelete hres hsd (fun _ _ _ _ _ _ hh => by
      obtain ⟨e, he', hsettle⟩ := Except.bind_eq_ok hh
      rw [settle_success_deletions hbn hsettle]
      subst he'
      exact hraw.1)
    obtain ⟨result, hr, hca'⟩ := resumeCaller_createdAccounts hres
    have hnot : a ∉ result.trail.createdAccounts := by
      obtain ⟨e, he', hsettle⟩ := Except.bind_eq_ok hr
      rw [settle_createdAccounts hsettle]
      subst he'
      exact hraw.2
    have hrawcode := (frame_events_keep_code run hcode (hcrcode.trans rfl) [] true true [] 0).1
    have hcd := spawn_resume_ran_code hcode rfl hstep
      (fun e he' => (hrawcode e he').trans rfl) hres
    exact frame_raw_cancun rest hn honly (cp_size hcd hcode) hsd'
      (hca' ▸ hnot)
  | @callDoneEnd _ child _ _ _ _ hstep he hres =>
    obtain ⟨hca, hsd⟩ := step_cp hn honly hs (fun _ => hc) hstep
    have hbn : child.message.context.block.rules.stateGas = none := by
      rw [cp_spawn_block hstep]; exact hn
    cases out with
    | error => trivial
    | ok e =>
      obtain ⟨result, rfl, hca', hsd'⟩ := resumeCaller_exit_cp hres
      refine ⟨?_, ?_⟩
      · rw [hsd']
        exact cp_resumed hsd (fun _ _ _ _ _ _ hh => by
          rw [hh] at he
          rw [enterWith_done_success_deletions hbn he]
          exact start_noDeletion hsd)
      · rw [hca', enterWith_done_createdAccounts he]
        exact entered_not_created hstep hcode (hca ▸ hc)
  | @callRanEnd _ child _ _ cr raw _ hstep he run hres =>
    obtain ⟨hca, hsd⟩ := step_cp hn honly hs (fun _ => hc) hstep
    have hctx := (step_spawn_enter_context hstep he).1
    have hcrcode : (cr.state.world.state.get a).code = (r.state.world.state.get a).code :=
      (enter_code hstep hcode).1 _ he
    have hcrsd : a ∉ cr.state.selfDestructs := by
      change a ∉ cr.state.substate.selfDestructs
      rw [enterWith_selfDestructs he]
      exact start_noDeletion hsd
    have hcrca : a ∉ cr.state.createdAccounts := by
      rw [enterWith_createdAccounts he]
      exact entered_not_created hstep hcode (hca ▸ hc)
    have hraw := frame_raw_cancun run (by rw [hctx]; exact hn) (by rw [hctx]; exact honly)
      (by rw [hcrcode]; exact hcode) hcrsd hcrca
    have hbn : child.message.context.block.rules.stateGas = none := by
      rw [cp_spawn_block hstep]; exact hn
    cases out with
    | error => trivial
    | ok e =>
      obtain ⟨result, hr, hca', hsd'⟩ := resumeCaller_exit_cp hres
      obtain ⟨e', he', hsettle⟩ := Except.bind_eq_ok hr
      subst he'
      refine ⟨?_, ?_⟩
      · rw [hsd']
        exact cp_resumed hsd (fun _ _ _ _ _ _ hh => by
          rw [hh] at hsettle
          rw [settle_success_deletions hbn hsettle]
          exact hraw.1)
      · rw [hca', settle_createdAccounts hsettle]
        exact hraw.2
termination_by sizeOf t

/-! ## 2b. Code at every spine node of a frame -/

/-- **Inside a frame run nonempty code persists**: at every spine node's start and at the frame's
raw exit, through nested calls and reverted children, under every fork. A called child starts with
it too (`enter_code`), so this applies to the child's own spine. -/
theorem spine_keep_code {a : Address} {code : ByteArray} {r : Frame.Running}
    {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out)) (hsize : code.size ≠ 0)
    (hc : r.state.world.state.getCode a = code) :
    (∀ n ∈ Frame.Run.spine t, n.start.state.world.state.getCode a = code) ∧
      ∀ e, out = .ok e → e.state.world.state.getCode a = code := by
  have hout := (frame_events_keep_code t hsize hc [] true true [] 0).1
  have hcs : (r.state.world.state.get a).code.size ≠ 0 := cp_size hc hsize
  refine ⟨?_, hout⟩
  cases t with
  | halt =>
    intro n hn
    rw [Frame.Run.spine] at hn
    rcases List.mem_singleton.mp hn with rfl
    exact hc
  | callDoneEnd =>
    intro n hn
    rw [Frame.Run.spine] at hn
    rcases List.mem_singleton.mp hn with rfl
    exact hc
  | callRanEnd =>
    intro n hn
    rw [Frame.Run.spine] at hn
    rcases List.mem_singleton.mp hn with rfl
    exact hc
  | next hs rest =>
    intro n hn
    rw [Frame.Run.spine] at hn
    rcases List.mem_cons.mp hn with rfl | hn
    · exact hc
    · have hnext : _ = code := (step_code hcs hs : _ = _).trans hc
      exact (spine_keep_code rest hsize hnext).1 n hn
  | callDone hs he hres rest =>
    intro n hn
    rw [Frame.Run.spine] at hn
    rcases List.mem_cons.mp hn with rfl | hn
    · exact hc
    · exact (spine_keep_code rest hsize (spawn_resume_done_code hsize hc hs he hres)).1 n hn
  | callRan hs he child hres rest =>
    intro n hn
    rw [Frame.Run.spine] at hn
    rcases List.mem_cons.mp hn with rfl | hn
    · exact hc
    · have hchild := ((enter_code hs hcs).1 _ he).trans hc
      have hraw := (frame_events_keep_code child hsize hchild [] true true [] 0).1
      exact (spine_keep_code rest hsize (spawn_resume_ran_code hsize hc hs hraw hres)).1 n hn
termination_by sizeOf t

/-! ## 3. A top-level message, a transaction, a system call -/

private theorem cp_authorizationStep_created {auth : Authorization} {input authorized : TopLevel.Input}
    {refund nextRefund : U256} (h : TopLevel.authorizationStep auth input refund = .ok (authorized, nextRefund)) :
    authorized.checkpoint.createdAccounts = input.checkpoint.createdAccounts := by
  unfold TopLevel.authorizationStep at h
  dsimp only at h
  split_ifs at h
  · cases h; rfl
  · cases h; rfl
  · split at h
    · cases h; rfl
    · cases h
    · split_ifs at h <;> cases h <;> rfl

private theorem cp_authorizationLoop_created {auths : List Authorization} {input authorized : TopLevel.Input}
    {refund nextRefund : U256} (h : TopLevel.authorizationLoop auths input refund = .ok (authorized, nextRefund)) :
    authorized.checkpoint.createdAccounts = input.checkpoint.createdAccounts := by
  induction auths generalizing input refund with
  | nil => cases h; rfl
  | cons auth auths ih =>
    unfold TopLevel.authorizationLoop at h
    obtain ⟨⟨mid, midRefund⟩, hs, h⟩ := Except.bind_eq_ok h
    exact (ih h).trans (cp_authorizationStep_created hs)

private theorem cp_applyAuthorizations_created {input authorized : TopLevel.Input} {refund : Nat}
    (h : TopLevel.applyAuthorizations input = .ok (authorized, refund)) :
    authorized.checkpoint.createdAccounts = input.checkpoint.createdAccounts := by
  unfold TopLevel.applyAuthorizations at h
  split at h
  · cases h; rfl
  · obtain ⟨⟨mid, midRefund⟩, hl, h⟩ := Except.bind_eq_ok h
    dsimp only at h
    split at h
    · cases h
    · cases h
      show mid.checkpoint.createdAccounts = input.checkpoint.createdAccounts
      exact cp_authorizationLoop_created hl

/-- Legacy top-level preparation carries the created accounts through the authorization loop. -/
theorem prepare_created_noStateGas {input : TopLevel.Input} {m : Message} {cp : Frame.State} {refund : Nat}
    (hn : input.message.context.block.rules.stateGas = none)
    (h : TopLevel.prepare input = .ok (.frame m cp refund)) :
    cp.createdAccounts = input.checkpoint.createdAccounts := by
  simp only [TopLevel.prepare, hn, TopLevel.prepareWithoutStateGas] at h
  split at h
  · split at h <;> cases h
    rfl
  · obtain ⟨⟨authorized, _⟩, ha, h⟩ := Except.bind_eq_ok h
    cases h
    unfold TopLevel.resolveCodeDelegation
    dsimp only
    split <;> change authorized.checkpoint.createdAccounts = input.checkpoint.createdAccounts <;>
      exact cp_applyAuthorizations_created ha

/-- **At the settlement of an accepted message, code persists and the account is not scheduled**,
under the forks after Cancun, given nonempty non-designator code and an account neither scheduled
nor created when the message starts. Nothing is asked of what runs as the account. -/
theorem topLevel_settlement_code_cancun {input : TopLevel.Input} {run : TopLevel.Result}
    {a : Address} {code : ByteArray}
    (hsize : code.size ≠ 0) (hnd : ¬ isValidDelegation code)
    (hn : input.message.context.block.rules.stateGas = none)
    (honly : input.message.context.block.rules.settlement.selfdestructOnlyCreated = true)
    (hin : InputCodeOK input)
    (hc : input.checkpoint.world.state.getCode a = code) (hd : a ∉ input.checkpoint.selfDestructs)
    (hca : a ∉ input.checkpoint.createdAccounts)
    (h : TopLevel.run input = .ok run) :
    (run.settlement input).state.getCode a = code ∧ a ∉ (run.settlement input).accountsToDelete := by
  have accepted := h
  unfold TopLevel.run at h
  obtain ⟨prepared, hp, h⟩ := Except.bind_eq_ok h
  cases prepared with
  | refused refusal =>
    cases h
    cases refusal <;> exact ⟨hc, Std.HashSet.not_mem_emptyWithCapacity⟩
  | frame m cp refund =>
    let f : Frame := ⟨m, cp⟩
    obtain ⟨hck, -, hdeposit, hb⟩ := prepare_code_noStateGas hsize hnd hn hin hc hp
    have hnc : m.context.block.rules.stateGas = none := by rw [hb]; exact hn
    have hcd : a ∉ cp.selfDestructs := fun ha => hd ((prepare_deletions_noStateGas hn hp) ▸ ha)
    have hcca : a ∉ cp.createdAccounts := fun ha => hca ((prepare_created_noStateGas hn hp) ▸ ha)
    change f.runTop.map (.frame f refund) = .ok run at h
    obtain ⟨top, htop, rfl⟩ := map_ok_source h
    cases hr : f.topLevelExecution? with
    | none =>
      have henter : enterWith f cp = .done (.ok top) := runTop_done_of_no_execution htop hr
      cases top with
      | halt | revert => simp only [TopLevel.Result.settlement, hn]; exact ⟨hck, Std.HashSet.not_mem_emptyWithCapacity⟩
      | success =>
        simp only [TopLevel.Result.settlement, hn]
        exact ⟨enterWith_done_code hsize hck hdeposit henter,
          fun ha => hcd (enterWith_done_success_deletions hnc henter ▸ ha)⟩
    | some root =>
      obtain ⟨running, hentry, rfl⟩ := Frame.topLevelExecution?_eq_some hr
      let root := TopLevel.Execution.ofEntry f running hentry
      have hroot : (TopLevel.Result.frame f refund top).execution? = some root := hr
      have hcode := topLevel_root_code_noStateGas hsize hnd hn hin hc accepted hroot
      have hsettle : root.settled = .ok top := Frame.runTop_settled htop hr
      have hrctx : running.context = m.context := (Frame.enterWith_run hentry).2.1
      have hraw := frame_raw_cancun root.run hcode.noStateGas
        (by
          change running.context.block.rules.settlement.selfdestructOnlyCreated = true
          rw [hrctx, hb]
          exact honly)
        (cp_size hcode.entry hsize)
        (by
          change a ∉ running.state.substate.selfDestructs
          rw [enterWith_selfDestructs hentry]
          exact hcd)
        (by
          change a ∉ running.state.createdAccounts
          rw [enterWith_createdAccounts hentry]
          unfold Frame.enteredCreatedAccounts
          rcases hdeposit with hk | hne
          · change a ∉ (match m.kind with
              | .call => cp.trail.createdAccounts
              | .create => cp.trail.createdAccounts.insert m.context.recipient)
            rw [hk]
            exact hcca
          · split
            · exact hcca
            · intro ha
              rcases Std.HashSet.mem_insert.mp ha with ha | ha
              · exact hne (LawfulBEq.eq_of_beq ha)
              · exact hcca ha)
      have hworld : (settledWorld root).state.getCode a = code := by
        apply root_points_keep_code root 0 hsize hcode.checkpoint hcode.entry hcode.depositOther
          { world := settledWorld root, block := 0, restored := !Frame.settlementCommits root.frame root.outcome,
            deleting := settledDeleting root }
        exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
      unfold settledWorld at hworld
      rw [hsettle] at hworld
      cases top with
      | halt | revert =>
        simp only [TopLevel.Result.settlement, hn]
        exact ⟨hworld, Std.HashSet.not_mem_emptyWithCapacity⟩
      | success out gas meter world sub trail =>
        simp only [TopLevel.Result.settlement, hn]
        change root.outcome >>= settle root.frame = _ at hsettle
        obtain ⟨e, he, hs⟩ := Except.bind_eq_ok hsettle
        have hre : ExitCP a root.outcome := hraw
        rw [he] at hre
        exact ⟨hworld, fun ha => hre.1 (settle_success_deletions hnc hs ▸ ha)⟩

theorem transaction_code_cancun {block : BlockContext} {q : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {run : Transaction.Result} {next : BlockOutput}
    {a : Address} {code : ByteArray} (hsize : code.size ≠ 0) (hnd : ¬ isValidDelegation code)
    (hn : block.rules.stateGas = none)
    (honly : block.rules.settlement.selfdestructOnlyCreated = true) (hc : q.getCode a = code)
    (h : Transaction.run block q bout tx index = .ok (run, next))
    :
    run.state.getCode a = code ∧ a ∉ (run.messageResult.settlement run.entry).accountsToDelete := by
  rw [← txSettledState_of_run h]
  unfold Transaction.run at h
  obtain ⟨admitted, _, h⟩ := Except.bind_eq_ok h
  obtain ⟨prepared, hp, h⟩ := Except.bind_eq_ok h
  obtain ⟨message, hm, h⟩ := Except.bind_eq_ok h
  obtain ⟨hin, hb, hcode⟩ := transaction_prepare_code hsize hc hp
  have hinit : a ∉ prepared.input.checkpoint.selfDestructs := by
    unfold Transaction.prepare at hp
    obtain ⟨_, _, hp⟩ := Except.bind_eq_ok hp
    cases hp
    exact Std.HashSet.not_mem_emptyWithCapacity
  have hinitc : a ∉ prepared.input.checkpoint.createdAccounts := by
    unfold Transaction.prepare at hp
    obtain ⟨_, _, hp⟩ := Except.bind_eq_ok hp
    cases hp
    exact Std.HashSet.not_mem_emptyWithCapacity
  unfold Transaction.settle at h
  obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
  cases h
  obtain ⟨hc', hd'⟩ := topLevel_settlement_code_cancun hsize hnd (by rw [hb]; exact hn)
    (by rw [hb]; exact honly) hin hcode hinit hinitc (Except.mapError_eq_ok_iff.mp hm)
  exact ⟨txSettledState_keep_code hsize hc' hd', hd'⟩

theorem systemRun_code_cancun {block : BlockContext} {q : State} {target a : Address}
    {data : Bytes} {sr : SystemCall.Result} {code : ByteArray}
    (hsize : code.size ≠ 0) (hnd : ¬ isValidDelegation code)
    (hn : block.rules.stateGas = none)
    (honly : block.rules.settlement.selfdestructOnlyCreated = true) (hc : q.getCode a = code)
    (h : SystemCall.run block q target (q.getCode target) data = .ok sr)
    :
    sr.settlement.state.getCode a = code ∧ a ∉ sr.settlement.accountsToDelete := by
  unfold SystemCall.run at h
  obtain ⟨run, hrun, h⟩ := Except.bind_eq_ok h
  obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
  cases h
  exact topLevel_settlement_code_cancun hsize hnd hn honly (systemInput_codeOK _ _ _ _)
    (by unfold TopLevel.systemInput; dsimp only; split <;> exact hc)
    (by unfold TopLevel.systemInput; dsimp only; split <;> exact Std.HashSet.not_mem_emptyWithCapacity)
    (by unfold TopLevel.systemInput; dsimp only; split <;> exact Std.HashSet.not_mem_emptyWithCapacity)
    hrun

/-- **An accepted body operation keeps nonempty non-designator code** at its next prefix, and
leaves the account off the deletion set it reports, under the forks after Cancun, whatever runs as
the account. -/
theorem stepRun_code_cancun {block : BlockContext} {q next : Jaune.Body.InterimResult}
    {op : BodyOperation} {rec : Body.OperationResult} {a : Address} {code : ByteArray}
    (hsize : code.size ≠ 0) (hnd : ¬ isValidDelegation code)
    (hn : block.rules.stateGas = none)
    (honly : block.rules.settlement.selfdestructOnlyCreated = true) (hc : q.state.getCode a = code)
    (h : Body.stepRecorded block q op = .ok (rec, next))
    :
    next.state.getCode a = code ∧ a ∉ operationDeletions rec := by
  cases op with
  | transaction tx idx =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨⟨run, bout⟩, hrun, h⟩ := Except.bind_eq_ok h
    cases h
    exact transaction_code_cancun hsize hnd hn honly hc hrun
  | systemCall address data idx =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨bytes, _, h⟩ := Except.bind_eq_ok h
    obtain ⟨sr, hsr, h⟩ := Except.bind_eq_ok h
    cases h
    exact systemRun_code_cancun hsize hnd hn honly hc (Except.mapError_eq_ok_iff.mp hsr)
  | requestCall type address idx =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨sr, hsr, h⟩ := Except.bind_eq_ok h
    cases h
    unfold SystemCall.runChecked at hsr
    dsimp only at hsr
    split at hsr
    · cases hsr
    · obtain ⟨actual, hactual, hsr⟩ := Except.bind_eq_ok hsr
      split at hsr
      · cases hsr
      · cases hsr
        exact systemRun_code_cancun hsize hnd hn honly hc (Except.mapError_eq_ok_iff.mp hactual)
  | withdrawals ws idx =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    cases h
    refine ⟨?_, Std.HashSet.not_mem_emptyWithCapacity⟩
    change (ws.foldl withdrawalStep q.state).getCode a = code
    rw [← scanl_getLast]
    exact code_last hc (code_scan hc (fun _ wd h => code_addBalance hsize h wd.address _))
  | rewards cb reward credits =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    cases h
    refine ⟨?_, Std.HashSet.not_mem_emptyWithCapacity⟩
    unfold creditAll
    rw [← scanl_getLast]
    have hcredit := code_addBalance hsize hc cb reward.toU256
    exact code_last hcredit (code_scan hcredit (fun _ credit h => code_addBalance hsize h credit.1 _))
  | depositRequests =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h
    exact ⟨hc, Std.HashSet.not_mem_emptyWithCapacity⟩
  | buildAccessList =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    cases h
    exact ⟨hc, Std.HashSet.not_mem_emptyWithCapacity⟩
  | checkAccessListLimit =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h
    exact ⟨hc, Std.HashSet.not_mem_emptyWithCapacity⟩


/-! ## 4. A block's operations, a history, a block in progress -/

/-- **The forks code persists under**: no state gas, and a `SELFDESTRUCT` that schedules only an
account created in the same transaction (EIP-6780). Cancun through BPO2. -/
def CodePersistsFork (f : Fork) : Prop :=
  f.ruleSet.stateGas = none ∧ f.ruleSet.settlement.selfdestructOnlyCreated = true

/-- Cancun, Prague, Osaka, BPO1 and BPO2 are forks code persists under. -/
theorem codePersistsFork_of_mem {f : Fork} (hf : f ∈ [Fork.cancun, .prague, .osaka, .bpo1, .bpo2]) :
    CodePersistsFork f := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- A recorded run of body operations keeps nonempty non-designator code. -/
theorem body_code_cancun {block : BlockContext} {q : Jaune.Body.InterimResult}
    {ops : List BodyOperation} {res : Body.RecordedResult} {a : Address} {code : ByteArray}
    (hsize : code.size ≠ 0) (hnd : ¬ isValidDelegation code)
    (hn : block.rules.stateGas = none)
    (honly : block.rules.settlement.selfdestructOnlyCreated = true)
    (hc : q.state.getCode a = code) (h : Body.runRecorded block q ops = .ok res) :
    res.final.state.getCode a = code := by
  induction ops generalizing q res with
  | nil =>
    cases h
    exact hc
  | cons op ops ih =>
    unfold Body.runRecorded at h
    obtain ⟨⟨rec, next⟩, hstep, h⟩ := Except.bind_eq_ok h
    obtain ⟨⟨tail, endPrefix⟩, hbody, h⟩ := Except.bind_eq_ok h
    cases h
    exact ih (res := ⟨tail, endPrefix⟩) (stepRun_code_cancun hsize hnd hn honly hc hstep).1 hbody

/-- A block keeps nonempty non-designator code from its parent's state to its own. -/
theorem blockRun_code_cancun {cfg : ChainConfig} (r : Block.Run cfg) {a : Address}
    {code : ByteArray} (hsize : code.size ≠ 0) (hnd : ¬ isValidDelegation code)
    (hf : CodePersistsFork r.fork) (hc : r.parent.state.getCode a = code) :
    r.post.state.getCode a = code := by
  have hb := r.run_eq
  unfold Block.runBodyRecorded at hb
  obtain ⟨_, _, hb⟩ := Except.bind_eq_ok hb
  obtain ⟨⟨records, final⟩, hbody, hb⟩ := Except.bind_eq_ok hb
  have hr := (Except.ok.inj hb).symm
  have hn : (initBlockContext r.fork r.parent r.block.header).rules.stateGas = none := hf.1
  have honly : (initBlockContext r.fork r.parent r.block.header).rules.settlement.selfdestructOnlyCreated
      = true := hf.2
  have hstate := r.post_state
  rw [hr] at hstate
  rw [← hstate]
  exact body_code_cancun (res := ⟨records, final⟩) hsize hnd hn honly hc hbody

/-- **Code read at the end of block `j` of a history is there at the end of every later block.** -/
theorem isHistory_code_cancun {cfg : ChainConfig} {start now : BlockChain}
    {runs : List (Block.Run cfg)} (h : IsHistory cfg start runs now)
    (covered : ∀ r ∈ runs, CodePersistsFork r.fork) {a : Address} {code : ByteArray}
    (hsize : code.size ≠ 0) (hnd : ¬ isValidDelegation code)
    (j : Nat) (hj : j < runs.length) (hc : runs[j].post.state.getCode a = code) :
    (∀ k (hk : k < runs.length), j ≤ k → runs[k].post.state.getCode a = code) ∧
      now.state.getCode a = code := by
  induction h with
  | refl => exact absurd hj (Nat.not_lt_zero _)
  | @step runs last hpre ih =>
    have hcov : ∀ r ∈ runs, CodePersistsFork r.fork :=
      fun r hm => covered r (List.mem_append_left _ hm)
    have hlast := covered last (List.mem_append_right _ (List.mem_singleton_self _))
    have hlen : (runs ++ [last]).length = runs.length + 1 := by
      simp only [List.length_append, List.length_singleton]
    by_cases hjl : j < runs.length
    · have hc' : runs[j].post.state.getCode a = code := by
        rw [List.getElem_append_left hjl] at hc
        exact hc
      obtain ⟨hks, hnow⟩ := ih hcov hjl hc'
      have hpost := blockRun_code_cancun last hsize hnd hlast hnow
      refine ⟨fun k hk hjk => ?_, hpost⟩
      by_cases hkl : k < runs.length
      · rw [List.getElem_append_left hkl]
        exact hks k hkl hjk
      · have hk' : k = runs.length := by omega
        subst hk'
        rw [List.getElem_append_right (Nat.le_refl _)]
        simpa only [Nat.sub_self, List.getElem_cons_zero] using hpost
    · have hj' : j = runs.length := by omega
      subst hj'
      have hpost : last.post.state.getCode a = code := by
        rw [List.getElem_append_right (Nat.le_refl _)] at hc
        simpa only [Nat.sub_self, List.getElem_cons_zero] using hc
      refine ⟨fun k hk hjk => ?_, hpost⟩
      have hk' : k = runs.length := by omega
      subst hk'
      rw [List.getElem_append_right (Nat.le_refl _)]
      simpa only [Nat.sub_self, List.getElem_cons_zero] using hpost

/-- **Code read at the end of block `j` of a history is there where the history ends.** -/
theorem history_code_cancun (hist : History) (hcov : hist.ForksSatisfy CodePersistsFork)
    {a : Address} {code : ByteArray} (hsize : code.size ≠ 0) (hnd : ¬ isValidDelegation code)
    (j : Nat) (hj : j < hist.runs.length) (hc : hist.runs[j].post.state.getCode a = code) :
    hist.now.state.getCode a = code :=
  (isHistory_code_cancun hist.isHistory hcov hsize hnd j hj hc).2

/-- **Code persists into a block in progress**: from the end of block `j` of a history to where
a block's next transaction starts, after its system calls (`ops₁`) and its earlier transactions
(`ops₂`), run from the state the history ends in. -/
theorem blockInProgress_code_cancun (hist : History) (hcov : hist.ForksSatisfy CodePersistsFork)
    {a : Address} {code : ByteArray} (hsize : code.size ≠ 0) (hnd : ¬ isValidDelegation code)
    (j : Nat) (hj : j < hist.runs.length) (hc : hist.runs[j].post.state.getCode a = code)
    {block : BlockContext} (hblock : CodePersistsFork block.fork)
    {ops₁ ops₂ : List BodyOperation} {pre txs : Body.RecordedResult}
    (preRan : Body.runRecorded block (.init hist.now.state) ops₁ = .ok pre)
    (txsRan : Body.runRecorded block pre.final ops₂ = .ok txs) :
    txs.final.state.getCode a = code := by
  have hnow := history_code_cancun hist hcov hsize hnd j hj hc
  have hpre := body_code_cancun hsize hnd hblock.1 hblock.2 hnow preRan
  exact body_code_cancun hsize hnd hblock.1 hblock.2 hpre txsRan

/-- A prepared transaction's top-level call starts with the code its block's state holds. -/
theorem prepared_call_code {block : BlockContext} {σ : State} {adm : Transaction.Admitted}
    {tx : Jaune.Transaction} {prep : Transaction.Prepared} {f : Frame} {refund : Nat}
    {execution : TopLevel.Execution} {a : Address} {code : ByteArray}
    (hsize : code.size ≠ 0) (hnd : ¬ isValidDelegation code)
    (hn : block.rules.stateGas = none) (hc : σ.getCode a = code)
    (hprep : Transaction.prepare block σ adm tx = .ok prep)
    (htop : TopLevel.prepare prep.input = .ok (.frame f.message f.checkpoint refund))
    (hex : f.topLevelExecution? = some execution) :
    execution.running.state.world.state.getCode a = code := by
  obtain ⟨hin, hb, hcode⟩ := transaction_prepare_code hsize hc hprep
  obtain ⟨hck, -, hdep, -⟩ :=
    prepare_code_noStateGas hsize hnd (by rw [hb]; exact hn) hin hcode htop
  obtain ⟨running, hentry, rfl⟩ := Frame.topLevelExecution?_eq_some hex
  exact enterWith_keeps_code hsize hck hdep hentry

/-- **Code read at the end of block `j` is there where the call of a block's next transaction
starts.** The history's blocks and the block in progress are under forks code persists under; the
block's system calls and earlier transactions ran from where the history ends; the transaction is
prepared there and its top-level call entered. The account's code is nonempty and is not a
delegation designator. Nothing is asked of what the code does. -/
theorem code_at_next_call (hist : History) (hcov : hist.ForksSatisfy CodePersistsFork)
    {a : Address} {code : ByteArray} (hsize : code.size ≠ 0) (hnd : ¬ isValidDelegation code)
    (j : Nat) (hj : j < hist.runs.length) (hc : hist.runs[j].post.state.getCode a = code)
    {block : BlockContext} (hblock : CodePersistsFork block.fork)
    {ops₁ ops₂ : List BodyOperation} {pre txs : Body.RecordedResult}
    (preRan : Body.runRecorded block (.init hist.now.state) ops₁ = .ok pre)
    (txsRan : Body.runRecorded block pre.final ops₂ = .ok txs)
    {adm : Transaction.Admitted} {tx : Jaune.Transaction} {prep : Transaction.Prepared}
    {f : Frame} {refund : Nat} {execution : TopLevel.Execution}
    (hprep : Transaction.prepare block txs.final.state adm tx = .ok prep)
    (htop : TopLevel.prepare prep.input = .ok (.frame f.message f.checkpoint refund))
    (hex : f.topLevelExecution? = some execution) :
    execution.running.state.world.state.getCode a = code :=
  prepared_call_code hsize hnd hblock.1
    (blockInProgress_code_cancun hist hcov hsize hnd j hj hc hblock preRan txsRan) hprep htop hex

end Blanc.Chain

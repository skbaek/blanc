import Blanc.Chain.CodeKeeps
import Blanc.Chain.StaticCallFacts
import Blanc.Chain.RunFacts
import Blanc.Chain.SpineBridgeFacts
import Jaune.FrameRun.Entered

/-!
# A static subtree keeps every account's storage, in a history

General facts about Jaune's runs (goal `blanc-uniswap-line-v1`, episode mac-uni-owed-b-20261128),
stated for any frame, not for a contract. They give J2's strong form for histories: a static call
that succeeds keeps the storage of **every** account, protected or not.

Why the premise matters. Jaune's balance writers erase an account that becomes empty (EIP-161),
storage included. Inside a static subtree no instruction writes the world (`closed_of_static`); the
only world write left is a child's value transfer at entry (`Message.transfer`). That transfer is
nontrivial only for a `CALLCODE` with value, which moves value from the frame's recipient to
itself (`static_value_self`): a static `CALL` must carry no value, a `STATICCALL` carries none and
a `DELEGATECALL` transfers nothing. A self-transfer at a *protected* account (nonzero nonce or
code) keeps its storage; at an unprotected one whose whole balance moves, it erases it (part A's
finding 2). So the strong form holds whenever every static frame that runs an instruction has a
protected recipient (`StaticOK`), and that holds in every history:

* **(a) the history invariant** (`history_static_ok`): every visit of a history whose frame is
  static has a protected recipient or empty code. A history's roots are not static
  (`roots_dynamic`: transactions and system calls build non-static messages, and preparation keeps
  the flag), and the property passes from a frame to each child it spawns
  (`visits_static_ok`): a `CALL` or `STATICCALL` child runs its recipient's code (or, under
  EIP-7702, the code its recipient's delegation designator names), so nonempty code means a
  protected recipient (`spawn_code`); a `CALLCODE` or `DELEGATECALL` child runs at its caller's
  recipient, with its caller's static flag; and a static frame keeps every protected account
  (J2's proved form, `static_run_keeps`).
* **(b) the static-subtree walk** (`static_value_self`): a static child whose entry moves value is
  spawned by a static frame and moves it from that frame's recipient to itself.
* **the strong form** (`static_run_storage`, `static_child_storage`, `history_static_storage`):
  from (a), (b) and J2's proved form.
-/

namespace Blanc.Chain

open Jaune

/-! ## Statements -/

/-- Every account keeps its storage, every protected account its code and nonce, and the transient
storage is the same (balances may differ). -/
def StorageKept (w w' : World) : Prop :=
  ProtectedKept w w' ∧ ∀ a, (w'.state.get a).storage = (w.state.get a).storage

/-- A frame start that, when static, has a protected recipient or empty code (`StaticStart`). -/
def StaticOK (r : Frame.Running) : Prop :=
  r.context.isStatic = true → StaticStart r

/-- **A spawning step runs code**: a step that spawns decoded a message instruction, so the frame's
code is nonempty. -/
def SpawnRunsCodeStatement : Prop :=
  ∀ (r : Frame.Running) (child : Frame) (p : Pending) (pc : Nat),
    step r = .ok (.spawn child p pc) → r.context.code.size ≠ 0

/-- **(b) The only value move into a static child is a self-transfer.** A static child whose
message moves value (`transfersValue` and a nonzero value) was spawned by a static frame, and its
caller and recipient are both that frame's recipient (a `CALLCODE`). -/
def StaticValueSelfStatement : Prop :=
  ∀ (r : Frame.Running) (child : Frame) (p : Pending) (pc : Nat),
    step r = .ok (.spawn child p pc) → child.message.context.isStatic = true →
      child.message.transfersValue = true → child.message.context.value ≠ 0 →
        r.context.isStatic = true ∧ child.message.context.caller = r.context.recipient ∧
          child.message.context.recipient = r.context.recipient

/-- **A call child with code runs at a protected recipient or at its caller's.** A call child
whose code is nonempty has a recipient protected in its checkpoint world (a `CALL` or
`STATICCALL`: the code is the recipient's own, or its delegation designator's target, and a
designator is nonempty), or runs at its caller's recipient with its caller's static flag (a
`CALLCODE` or `DELEGATECALL`). -/
def SpawnCodeStatement : Prop :=
  ∀ (r : Frame.Running) (child : Frame) (p : Pending) (pc : Nat),
    step r = .ok (.spawn child p pc) → child.message.kind = .call →
      child.message.context.code.size ≠ 0 →
        child.checkpoint.world.state.Protected child.message.context.recipient ∨
          (child.message.context.recipient = r.context.recipient ∧
            child.message.context.isStatic = r.context.isStatic)

/-- **J2, the strong form, for a frame run.** A static frame run from a start whose recipient is
protected or whose code is empty (`StaticStart`) ends, in any exit, with every account's storage as
it was entered (and every protected account's code and nonce, and the transient storage). -/
def StaticRunStorageStatement : Prop :=
  ∀ (r : Frame.Running) (out : Except Fault Frame.Exit), Frame.Run r (.exit out) → StaticStart r →
    ∀ e, out = .ok e → StorageKept r.state.world e.state.world

/-- **J2, the strong form, at a call site.** A static child spawned by a frame satisfying
`StaticOK`, that finished at entry or ran code and settled, and that succeeds with world `w'`,
keeps from its entered world every account's storage. -/
def StaticChildStorageStatement : Prop :=
  ∀ (r : Frame.Running) (child : Frame) (p : Pending) (pc : Nat),
    step r = .ok (.spawn child p pc) → StaticOK r → child.message.context.isStatic = true →
    ∀ (res : Except Fault Frame.Result),
      (enter child = .done res ∨
        ∃ (cr : Frame.Running) (raw : Except Fault Frame.Exit), Nonempty (Frame.Run cr (.exit raw)) ∧
          enter child = .run cr ∧ res = raw >>= settle child) →
      ∀ out gas sg w' sub trail, res = .ok (.success out gas sg w' sub trail) →
        StorageKept child.enteredWorld w'

/-- **(a) in a run.** In a run whose start satisfies `StaticOK`, every visit's frame start does. -/
def VisitsStaticOKStatement : Prop :=
  ∀ (r : Frame.Running) (out : Except Fault Frame.Exit) (t : Frame.Run r (.exit out)),
    StaticOK r → ∀ v ∈ Frame.Run.visits t, StaticOK v.node.start

/-- **(a) at top level.** No root of a kept block is static. -/
def RootsDynamicStatement : Prop :=
  ∀ {cfg : ChainConfig} (r : Block.Run cfg) (root : TopLevel.Execution),
    root ∈ r.body.executions → root.running.context.isStatic = false

/-- **(a) in a history.** Every visit of a history satisfies `StaticOK`: when its frame is static,
its recipient is protected or its code is empty. -/
def HistoryStaticOKStatement : Prop :=
  ∀ (hist : History) (j : hist.Place) (v : Frame.Run.Visit),
    (hist.pt j).visit = some v → StaticOK v.node.start

/-- **J2, the strong form, in a history.** A static child spawned at a visit of a history that
succeeds with world `w'` keeps from its entered world every account's storage. -/
def HistoryStaticStorageStatement : Prop :=
  ∀ (hist : History) (j : hist.Place) (v : Frame.Run.Visit) (sp : Spawn),
    (hist.pt j).visit = some v → spawnOf v = some sp → sp.child.message.context.isStatic = true →
      ∀ out gas sg w' sub trail, sp.result = .ok (.success out gas sg w' sub trail) →
        StorageKept sp.child.enteredWorld w'

/-! ## Proofs: a spawning step runs code -/

theorem spawn_runs_code : SpawnRunsCodeStatement := by
  intro r child p pc hs h0
  have hop : r.getOp = some (.halt .stop) := by
    unfold Frame.Running.getOp ByteArray.getOp
    split
    · omega
    · rfl
  unfold step at hs
  rw [hop] at hs
  dsimp only at hs
  cases he : HaltOp.step r.context r.state .stop with
  | error e => rw [he] at hs; cases hs
  | ok e => rw [he] at hs; cases hs

/-! ## Proofs: the code of a call child -/

/-- The walk relation of the spawn-code walk: the state is `W`. -/
def StateIs (W : State) (st : State) (_ : TransientStorage) : Prop := st = W

/-- What a message operation's spawn satisfies, for the code walk. -/
def CodePost (W : State) (ctx : CallContext) : MessageOp.Outcome → Prop
  | .done _ => True
  | .spawn f _ => f.message.kind = .call → f.checkpoint.world.state = W ∧
      (f.message.context.code.size ≠ 0 →
        W.Protected f.message.context.recipient ∨
          (f.message.context.recipient = ctx.recipient ∧ f.message.context.isStatic = ctx.isStatic)) ∧
      (ctx.recipient ≠ f.message.context.recipient →
        getDelegatedCodeAddress (W.getCode f.message.context.recipient) = none →
        f.message.codeAddress = some f.message.context.recipient)

theorem codePost_ofExcept {W : State} {ctx : CallContext}
    {H : Frame.State → Prop} {x : Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (hx : Walk H (CodePost W ctx) x) : CodePost W ctx (MessageOp.Outcome.ofExcept x) := by
  cases x with
  | error p => trivial
  | ok o => exact hx

theorem delegated_size {code : ByteArray} {d : Address} (h : getDelegatedCodeAddress code = some d) :
    code.size ≠ 0 := by
  unfold getDelegatedCodeAddress at h
  split at h
  · rename_i hv
    rw [hv.1]
    decide
  · cases h

theorem accessDelegation_code {rules : ForkRules} {s : Frame.State} {a : Address} {W : State}
    (hs : WK (StateIs W) s) (h : (ForkRules.accessDelegation rules s a).2.2.1.size ≠ 0) : W.Protected a := by
  unfold WK StateIs at hs
  subst hs
  right
  unfold ForkRules.accessDelegation GasSchedule.accessDelegation at h
  split at h
  · dsimp only at h
    split at h
    · exact delegated_size (by assumption)
    · exact h
  · exact h

theorem completeDelegation_code {rules : ForkRules} {s s' : Frame.State} {a : Address} {W : State}
    (hs : WK (StateIs W) s) (hs' : WK (StateIs W) s')
    (h : (completeDelegationAccess s' (ForkRules.delegationCost rules s a).1
      (ForkRules.delegationCost rules s a).2.1).1.size ≠ 0) : W.Protected a := by
  unfold WK StateIs at hs hs'
  subst hs
  right
  unfold completeDelegationAccess at h
  unfold ForkRules.delegationCost GasSchedule.delegationCost at h
  split at h
  · dsimp only at h
    split at h
    · exact delegated_size (by assumption)
    · rw [← hs']
      split at h <;> exact h
  · rw [← hs']
    split at h <;> exact h

private theorem access_address {rules : ForkRules} {s : Frame.State} {a : Address} {W : State}
    (hs : WK (StateIs W) s) (hd : getDelegatedCodeAddress (W.getCode a) = none) :
    (rules.accessDelegation s a).2.1 = a := by
  change s.world.state = W at hs
  subst W
  change getDelegatedCodeAddress (s.code a) = none at hd
  unfold ForkRules.accessDelegation
  split
  · simp only [GasSchedule.accessDelegation, hd]
  · rfl

private theorem cost_address {rules : ForkRules} {s : Frame.State} {a : Address} {W : State}
    (hs : WK (StateIs W) s) (hd : getDelegatedCodeAddress (W.getCode a) = none) :
    (rules.delegationCost s a).2.1 = a := by
  change s.world.state = W at hs
  subst W
  change getDelegatedCodeAddress (s.code a) = none at hd
  unfold ForkRules.delegationCost
  split
  · simp only [GasSchedule.delegationCost, hd]
  · rfl

theorem prepareCall_code (ctx : CallContext) {W : State} {s : Frame.State} (gas : Nat) (value : U256)
    (caller target codeAddress : Address) (transfersValue isStaticcall : Bool)
    (inputIndex inputSize outputIndex outputSize : Nat) {code : ByteArray} (disablePrecompiles : Bool)
    (hs : WK (StateIs W) s)
    (hc : code.size ≠ 0 → W.Protected target ∨
      (target = ctx.recipient ∧ (isStaticcall || ctx.isStatic) = ctx.isStatic))
    (direct : ctx.recipient ≠ target → getDelegatedCodeAddress (W.getCode target) = none →
      codeAddress = target) :
    CodePost W ctx (prepareCall.step ctx s gas value caller target codeAddress transfersValue
      isStaticcall inputIndex inputSize outputIndex outputSize code disablePrecompiles) := by
  unfold prepareCall.step
  split
  · exact codePost_ofExcept (walkAny' fun _ => trivial)
  · exact fun _ => ⟨hs, hc, fun ne hd => congrArg some (direct ne hd)⟩

theorem prepareCallAmsterdam_code (ctx : CallContext) (state : StateGasRules) {W : State}
    {s : Frame.State} (gas reservoir : Nat) (value : U256) (caller target codeAddress : Address)
    (transfersValue isStaticcall : Bool) (inputIndex inputSize outputIndex outputSize : Nat)
    {code : ByteArray} (disablePrecompiles newAccountCharged insufficientBalance : Bool)
    (hs : WK (StateIs W) s)
    (hc : code.size ≠ 0 → W.Protected target ∨
      (target = ctx.recipient ∧ (isStaticcall || ctx.isStatic) = ctx.isStatic))
    (direct : ctx.recipient ≠ target → getDelegatedCodeAddress (W.getCode target) = none →
      codeAddress = target) :
    CodePost W ctx (prepareCallAmsterdam.step ctx state s gas reservoir value caller target
      codeAddress transfersValue isStaticcall inputIndex inputSize outputIndex outputSize code
      disablePrecompiles newAccountCharged insufficientBalance) := by
  unfold prepareCallAmsterdam.step
  split
  · exact codePost_ofExcept (walkAny' fun _ => trivial)
  · exact fun _ => ⟨hs, hc, fun ne hd => congrArg some (direct ne hd)⟩

theorem codePost_of_kind {W : State} {ctx : CallContext} {o : MessageOp.Outcome}
    (h : KindPost .create o) : CodePost W ctx o := by
  cases o with
  | done => trivial
  | spawn f p =>
    intro hk
    have h' : f.message.kind = .create := h
    rw [h'] at hk
    cases hk

theorem bind_ok'' {ε α β : Type} (a : α) (f : α → Except ε β) :
    ((Except.ok a : Except ε α) >>= f) = f a := rfl

local macro "sc_leaf" : tactic => `(tactic| first
  | assumption
  | (solve | simp only [WK, accessDelegation_world, completeDelegation_world,
      Frame.State.addAccessedAddress, Frame.State.recordAccountRead, Frame.State.withTrail,
      Frame.State.withSubstate] at * <;> assumption)
  | exact True.intro)

open Lean Elab Tactic Meta in
/-- Carry `WK R` across the primitive at the head of a bind (a copy of `FrameFacts`'s local
`wk_primitive`, with this module's leaf). -/
elab "sc_primitive" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  unless target.isAppOf ``Walk do throwError "expected a state walk"
  let x := target.appArg!.headBeta
  let bound := x.isAppOf ``Bind.bind
  let op := if bound then (x.getArg! 4).headBeta else x
  let some head := op.getAppFn.constName? | throwError "expected a primitive"
  if head == ``Frame.State.liftMachine && !bound then
    evalTactic (← `(tactic| exact wk_liftMachine (by sc_leaf) _))
    return
  let some (rule, arity, pair) :=
      (if head == ``Frame.State.push then some (``wk_push, 1, false)
      else if head == ``Frame.State.pop then some (``wk_pop, 0, true)
      else if head == ``Frame.State.chargeGas then some (``wk_chargeGas, 1, false)
      else if head == ``Frame.State.chargeStateGas then some (``wk_chargeStateGas, 1, false)
      else if head == ``Frame.State.popToNat then some (``wk_popToNat, 0, true)
      else if head == ``Frame.State.popToAddress then some (``wk_popToAddress, 0, true)
      else if head == ``Frame.State.popList then some (``wk_popList, 1, true)
      else if head == ``Frame.State.pushItem then some (``wk_pushItem, 2, false)
      else if head == ``Frame.State.assertDynamic then some (``wk_assertDynamic, 1, false)
      else if head == ``Except.assert then some (``Walk.assert, 0, false)
      else none : Option (Name × Nat × Bool))
    | throwError "expected a machine or state operation"
  let rule := mkIdent rule
  let fact ← match arity with
    | 0 => `($rule (by sc_leaf))
    | 1 => `($rule _ (by sc_leaf))
    | _ => `($rule _ _ (by sc_leaf))
  let combinator := mkIdent (if bound then ``Walk.bind else ``Walk.mono)
  if pair then
    evalTactic (← `(tactic| (refine $combinator $fact ?_; intro ⟨_, _⟩ _; try dsimp only at *)))
  else
    evalTactic (← `(tactic| (refine $combinator $fact ?_; intro _ _; try dsimp only at *)))

local macro "sc_code" : tactic => `(tactic| first
  | exact fun _ => Or.inr ⟨rfl, rfl⟩
  | exact fun hc => Or.inl (accessDelegation_code (by sc_leaf) hc)
  | exact fun hc => Or.inl (completeDelegation_code (by sc_leaf) (by sc_leaf) hc))

local macro "sc_address" : tactic => `(tactic| first
  | exact fun ne => (ne rfl).elim
  | exact fun _ hd => access_address (by sc_leaf) hd
  | exact fun _ hd => cost_address (by sc_leaf) hd)

local macro "code_message " name:ident " for " op:term : command =>
  `(theorem $name (ctx : CallContext) {W : State} (s : Frame.State)
      (h : WK (StateIs W) s) : CodePost W ctx (MessageOp.step ctx s $op) := by
    simp only [MessageOp.step]
    repeat' first
      | sc_primitive
      | simp only [pure, Except.pure, Walk.ok_iff, Walk.error_iff]
      | (with_reducible apply codePost_ofExcept)
      | (solve | sc_leaf)
      | simp only [bind_ok'']
      | dsimp only
      | split
    all_goals first
      | (apply prepareCall_code; (· sc_leaf); (· sc_code); (· sc_address))
      | (apply prepareCallAmsterdam_code; (· sc_leaf); (· sc_code); (· sc_address)))

code_message message_call_code for .call
code_message message_callcode_code for .callcode
code_message message_delegatecall_code for .delegatecall
code_message message_staticcall_code for .staticcall

theorem MessageOp.step_code (ctx : CallContext) {W : State} (s : Frame.State) (h : WK (StateIs W) s)
    (op : Jaune.MessageOp) : CodePost W ctx (MessageOp.step ctx s op) := by
  cases op with
  | call => exact message_call_code ctx s h
  | callcode => exact message_callcode_code ctx s h
  | delegatecall => exact message_delegatecall_code ctx s h
  | staticcall => exact message_staticcall_code ctx s h
  | create => exact codePost_of_kind (message_create_kind ctx s)
  | create2 => exact codePost_of_kind (message_create2_kind ctx s)

/-- A spawned child away from the caller's account uses its recipient's code address
when that account holds nonempty code without a delegation designator. A creation cannot
target that account. CALLCODE and DELEGATECALL keep the caller's recipient. -/
theorem MessageOp.step_spawn_codeAddress_eq_recipient {ctx : CallContext} {s : Frame.State}
    {op : Jaune.MessageOp} {f : Frame} {p : Pending}
    (spawn : MessageOp.step ctx s op = .spawn f p)
    (away : ctx.recipient ≠ f.message.context.recipient)
    (coded : (s.code f.message.context.recipient).size ≠ 0)
    (direct : getDelegatedCodeAddress (s.code f.message.context.recipient) = none) :
    f.message.codeAddress = some f.message.context.recipient := by
  cases kind : f.message.kind with
  | call =>
    have h := MessageOp.step_code ctx (W := s.world.state) s rfl op
    rw [spawn] at h
    exact (h kind).2.2 away direct
  | create =>
    have fresh := MessageOp.step_fresh ctx s op
    have keeps := MessageOp.step_wk ctx (codeRel_closed f.message.context.recipient
      (s.code f.message.context.recipient) ctx) s ⟨rfl, coded⟩ op
    rw [spawn] at fresh keeps
    have empty := (fresh kind).1
    rw [keeps.1] at empty
    exact (coded empty).elim

/-- **A call child with code runs at a protected recipient or at its caller's.** -/
theorem spawn_code : SpawnCodeStatement := by
  intro r child p pc hs hk hc
  obtain ⟨x, hx⟩ := step_spawn_message hs
  have h := MessageOp.step_code r.context (W := r.state.world.state) r.state rfl x
  rw [hx] at h
  obtain ⟨hw, hcode, -⟩ := h hk
  rw [hw]
  exact hcode hc


/-! ## Proofs: (b) a static child's value move is a self-transfer -/

/-- What a message operation's spawn satisfies, for the value walk. -/
def ValuePost (ctx : CallContext) : MessageOp.Outcome → Prop
  | .done _ => True
  | .spawn f _ => f.message.context.isStatic = true → f.message.transfersValue = true →
      f.message.context.value ≠ 0 →
        ctx.isStatic = true ∧ f.message.context.caller = ctx.recipient ∧
          f.message.context.recipient = ctx.recipient

theorem valuePost_ofExcept {ctx : CallContext} {x : Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (hx : Walk (fun _ => True) (ValuePost ctx) x) : ValuePost ctx (MessageOp.Outcome.ofExcept x) := by
  cases x with
  | error p => trivial
  | ok o => exact hx

/-- An assertion's continuation may use the assertion. -/
theorem walk_assert_bind {β : Type} {P : β → Prop} {p : Prop} [Decidable p] {e : ExceptionalHalt × Frame.State}
    {k : Unit → Except (ExceptionalHalt × Frame.State) β} (h : p → Walk (fun _ => True) P (k ())) :
    Walk (fun _ => True) P (Except.assert p e >>= k) := by
  unfold Except.assert
  split
  · exact h (by assumption)
  · trivial

theorem prepareCall_value (ctx : CallContext) (s : Frame.State) (gas : Nat) (value : U256)
    (caller target codeAddress : Address) (transfersValue isStaticcall : Bool)
    (inputIndex inputSize outputIndex outputSize : Nat) (code : ByteArray) (disablePrecompiles : Bool)
    (hc : (isStaticcall || ctx.isStatic) = true → transfersValue = true → value ≠ 0 →
      ctx.isStatic = true ∧ caller = ctx.recipient ∧ target = ctx.recipient) :
    ValuePost ctx (prepareCall.step ctx s gas value caller target codeAddress transfersValue
      isStaticcall inputIndex inputSize outputIndex outputSize code disablePrecompiles) := by
  unfold prepareCall.step
  split
  · exact valuePost_ofExcept (walkAny' fun _ => trivial)
  · exact hc

theorem prepareCallAmsterdam_value (ctx : CallContext) (state : StateGasRules)
    (s : Frame.State) (gas reservoir : Nat) (value : U256) (caller target codeAddress : Address)
    (transfersValue isStaticcall : Bool) (inputIndex inputSize outputIndex outputSize : Nat)
    (code : ByteArray) (disablePrecompiles newAccountCharged insufficientBalance : Bool)
    (hc : (isStaticcall || ctx.isStatic) = true → transfersValue = true → value ≠ 0 →
      ctx.isStatic = true ∧ caller = ctx.recipient ∧ target = ctx.recipient) :
    ValuePost ctx (prepareCallAmsterdam.step ctx state s gas reservoir value caller target
      codeAddress transfersValue isStaticcall inputIndex inputSize outputIndex outputSize code
      disablePrecompiles newAccountCharged insufficientBalance) := by
  unfold prepareCallAmsterdam.step
  split
  · exact valuePost_ofExcept (walkAny' fun _ => trivial)
  · exact hc

theorem valuePost_of_kind {ctx : CallContext} {o : MessageOp.Outcome}
    (h : CreateNotStaticPost o) (hk : KindPost .create o) : ValuePost ctx o := by
  cases o with
  | done => trivial
  | spawn f p =>
    intro hs
    have hk' : f.message.kind = .create := hk
    rw [h hk'] at hs
    cases hs

theorem call_value_absurd {b : Bool} {v : U256} (ha : (!b) = true ∨ v = 0) (hs : (false || b) = true)
    (hv : v ≠ 0) : False := by
  rcases ha with ha | ha
  · have hb : b = true := hs
    rw [hb] at ha
    cases ha
  · exact hv ha

local macro "sv_leaf" : tactic => `(tactic| first
  | exact fun hs _ _ => ⟨hs, rfl, rfl⟩
  | exact fun _ ht => absurd ht Bool.false_ne_true
  | exact fun _ _ hv => absurd rfl hv
  | (intro hs _ hv; exfalso; apply call_value_absurd _ hs hv; assumption))

local macro "value_message " name:ident " for " op:term : command =>
  `(theorem $name (ctx : CallContext) (s : Frame.State) : ValuePost ctx (MessageOp.step ctx s $op) := by
    simp only [MessageOp.step]
    repeat' (first
      | (apply prepareCall_value; sv_leaf)
      | (apply prepareCallAmsterdam_value; sv_leaf)
      | (with_reducible apply valuePost_ofExcept)
      | (refine walk_assert_bind ?_; intro _)
      | (with_reducible apply walkAny'; intro a; try (guard_hyp a : _ × _; rcases a with ⟨_, _⟩); try dsimp only)
      | (exact (trivial : True))
      | trivial
      | split))

value_message message_call_value for .call
value_message message_callcode_value for .callcode
value_message message_delegatecall_value for .delegatecall
value_message message_staticcall_value for .staticcall

theorem MessageOp.step_value (ctx : CallContext) (s : Frame.State) (op : Jaune.MessageOp) :
    ValuePost ctx (MessageOp.step ctx s op) := by
  cases op with
  | call => exact message_call_value ctx s
  | callcode => exact message_callcode_value ctx s
  | delegatecall => exact message_delegatecall_value ctx s
  | staticcall => exact message_staticcall_value ctx s
  | create => exact valuePost_of_kind (MessageOp.step_createNotStatic ctx s _) (message_create_kind ctx s)
  | create2 => exact valuePost_of_kind (MessageOp.step_createNotStatic ctx s _) (message_create2_kind ctx s)

/-- **(b)** -/
theorem static_value_self : StaticValueSelfStatement := by
  intro r child p pc hs hst htv hv
  obtain ⟨x, hx⟩ := step_spawn_message hs
  have h := MessageOp.step_value r.context r.state x
  rw [hx] at h
  exact h hst htv hv

/-! ## Proofs: J2's strong form -/

namespace StorageKept

theorem refl (w : World) : StorageKept w w := ⟨ProtectedKept.refl w, fun _ => rfl⟩

theorem trans {w₁ w₂ w₃ : World} (h₁ : StorageKept w₁ w₂) (h₂ : StorageKept w₂ w₃) :
    StorageKept w₁ w₃ :=
  ⟨h₁.1.trans h₂.1, fun a => (h₂.2 a).trans (h₁.2 a)⟩

end StorageKept

/-- A balance write keeps the storage of every account other than the written one, and of the
written one when it is protected. -/
theorem State.setBalance_storage {st : State} {a b : Address} (h : b ≠ a ∨ st.Protected a) (v : U256) :
    ((st.setBalance b v).get a).storage = (st.get a).storage := by
  rcases h with h | h
  · rw [State.setBalance_get_ne h]
  · exact (State.setBalance_get_protected h b v).1

/-- **A value transfer that moves value only from a protected account to itself keeps every
account's storage.** -/
theorem transfer_storageKept {m : Message} {w w' : World} (h : m.transfer w = .ok w')
    (hself : m.transfersValue = true → m.context.value ≠ 0 →
      m.context.caller = m.context.recipient ∧ w.state.Protected m.context.recipient) :
    StorageKept w w' := by
  refine ⟨transfer_protectedKept h, fun a => ?_⟩
  unfold Message.transfer at h
  split at h
  · rename_i hc
    obtain ⟨heq, hp⟩ := hself (by simpa only [decide_eq_true_eq] using hc.1) hc.2
    split at h
    · cases h
    · rename_i w1 h1
      cases h
      have k1 := World.subtractBalance_kept hp h1
      have hp1 := k1.prot hp
      have hs1 : (w1.state.get a).storage = (w.state.get a).storage := by
        unfold World.subtractBalance at h1
        cases hs : w.state.subtractBalance m.context.caller m.context.value with
        | none => rw [hs] at h1; cases h1
        | some st =>
          simp only [hs] at h1
          cases h1
          show (st.get a).storage = _
          rw [(State.of_subtractBalance hs).2]
          by_cases hb : m.context.caller = a
          · rw [heq] at hb
            subst hb
            exact State.setBalance_storage (.inr (heq ▸ hp)) _
          · exact State.setBalance_storage (.inl hb) _
      show ((w1.state.setBalance m.context.recipient _).get a).storage = _
      rw [← hs1]
      by_cases hb : m.context.recipient = a
      · subst hb
        exact State.setBalance_storage (.inr hp1) _
      · exact State.setBalance_storage (.inl hb) _
  · cases h; rfl

/-- J2's strong walk relation. -/
def StorageRel (w₀ : World) (st : State) (τ : TransientStorage) : Prop :=
  StorageKept w₀ ⟨st, τ, .emptyWithCapacity⟩

theorem static_step_sk {r : Frame.Running} {out : Step} (hst : r.context.isStatic = true)
    (hs : step r = .ok out) :
    match out with
    | .next _ s => StorageKept r.state.world s.world
    | .exit e => StorageKept r.state.world e.state.world
    | .spawn child _ _ => StorageKept r.state.world child.checkpoint.world := by
  have h := step_wk (R := StorageRel r.state.world) (closed_of_static hst) (StorageKept.refl _) hs
  cases out <;> exact h

/-- A static frame satisfying `StaticOK` that spawns has a protected recipient. -/
theorem spawn_recipient_protected {r : Frame.Running} {child : Frame} {p : Pending} {pc : Nat}
    (hs : step r = .ok (.spawn child p pc)) (hr : StaticOK r) (hst : r.context.isStatic = true) :
    child.checkpoint.world.state.Protected r.context.recipient := by
  rcases (hr hst).2 with h0 | hp
  · exact absurd h0 (spawn_runs_code r child p pc hs)
  · exact (static_step_pk (out := .spawn child p pc) hst hs).prot hp

/-- **The entry of a static child keeps every account's storage.** -/
theorem static_entry_sk {r : Frame.Running} {child : Frame} {p : Pending} {pc : Nat}
    (hs : step r = .ok (.spawn child p pc)) (hr : StaticOK r)
    (hst : child.message.context.isStatic = true) {w : World}
    (h : child.message.transfer child.checkpoint.world = .ok w) : StorageKept child.checkpoint.world w := by
  refine transfer_storageKept h fun htv hv => ?_
  obtain ⟨hrs, hc, hrc⟩ := static_value_self r child p pc hs hst htv hv
  refine ⟨hc.trans hrc.symm, ?_⟩
  rw [hrc]
  exact spawn_recipient_protected hs hr hrs

/-- **A static child that runs code starts as `StaticStart` asks.** -/
theorem static_child_start {r : Frame.Running} {child : Frame} {p : Pending} {pc : Nat}
    (hs : step r = .ok (.spawn child p pc)) (hr : StaticOK r)
    (hst : child.message.context.isStatic = true) {cr : Frame.Running} (he : enter child = .run cr) :
    StaticStart cr := by
  have hk := static_spawn_call hs hst
  have hctx := Frame.enter_run_context he
  have hentry := transfer_protectedKept ((enter_call_world hk).1 cr he)
  refine ⟨by rw [hctx]; exact hst, ?_⟩
  rw [hctx]
  by_cases h0 : child.message.context.code.size = 0
  · exact .inl h0
  · right
    rcases spawn_code r child p pc hs hk h0 with hp | ⟨hrec, hsteq⟩
    · exact hentry.prot hp
    · rw [hrec]
      exact hentry.prot (spawn_recipient_protected hs hr (hsteq ▸ hst))

/-- After a static frame's spawn, the resumed caller's world keeps the site's storage, given that a
successful child kept its checkpoint's. -/
theorem static_resume_sk {r : Frame.Running} {child : Frame} {p : Pending} {pc : Nat}
    (hst : r.context.isStatic = true) (hs : step r = .ok (.spawn child p pc)) {res : Frame.Result}
    (hres : ∀ o g m w sub tr, res = .success o g m w sub tr → StorageKept child.checkpoint.world w) :
    StorageKept r.state.world (afterWorld child.checkpoint res) := by
  have hcp : StorageKept r.state.world child.checkpoint.world := static_step_sk (out := .spawn child p pc) hst hs
  cases res with
  | success o g m w sub tr => exact hcp.trans (hres o g m w sub tr rfl)
  | revert => exact hcp
  | halt => exact hcp

/-- **J2, the strong form, for a frame run.** -/
theorem static_run_storage : StaticRunStorageStatement := by
  suffices aux : ∀ {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e) (out : Except Fault Frame.Exit),
      e = .exit out → StaticStart r → ∀ x, out = .ok x → StorageKept r.state.world x.state.world by
    intro r out t hst x hx
    exact aux t out rfl hst x hx
  intro r e t
  induction t with
  | stop => intro out h; cases h
  | @halt r o hs =>
    intro out h hss x hx
    cases h
    subst hx
    exact static_step_sk (out := .exit x) hss.1 hs
  | @next r pc st e hs rest ih =>
    intro out h hss x hx
    have h1 := static_step_sk (out := .next pc st) hss.1 hs
    refine h1.trans (ih out h ⟨hss.1, ?_⟩ x hx)
    rcases hss.2 with h0 | hp
    · exact .inl h0
    · exact .inr (h1.1.prot hp)
  | @callDone r child pending pc result st e hs he hres rest ih =>
    intro out h hss x hx
    have hcs := (step_spawn_static hs hss.1).2
    have hk := static_spawn_call hs hcs
    obtain ⟨res, rfl, hw⟩ := resumeCaller_ok_world hres
    have hmid : StorageKept r.state.world st.world := by
      rw [hw]
      refine static_resume_sk hss.1 hs fun o g m w sub tr hr => ?_
      subst hr
      exact static_entry_sk hs (fun _ => hss) hcs ((enter_call_world hk).2 o g m w sub tr he)
    refine hmid.trans (ih out h ⟨hss.1, ?_⟩ x hx)
    rcases hss.2 with h0 | hp
    · exact .inl h0
    · exact .inr (hmid.1.prot hp)
  | @callRan r child pending pc cr raw st e hs he run hres rest ihc ih =>
    intro out h hss x hx
    have hcs := (step_spawn_static hs hss.1).2
    have hk := static_spawn_call hs hcs
    have hentry := static_entry_sk hs (fun _ => hss) hcs ((enter_call_world hk).1 _ he)
    have hcstart := static_child_start hs (fun _ => hss) hcs he
    obtain ⟨res, hres', hw⟩ := resumeCaller_ok_world hres
    have hmid : StorageKept r.state.world st.world := by
      rw [hw]
      refine static_resume_sk hss.1 hs fun o g m w sub tr hr => ?_
      subst hr
      obtain ⟨e', hraw, hsettle⟩ := Except.bind_eq_ok hres'
      rw [(settle_world hsettle).1 hk]
      exact hentry.trans (ihc _ rfl hcstart e' hraw)
    refine hmid.trans (ih out h ⟨hss.1, ?_⟩ x hx)
    rcases hss.2 with h0 | hp
    · exact .inl h0
    · exact .inr (hmid.1.prot hp)
  | @callDoneEnd r child pending pc result o hs he hres =>
    intro out h hss x hx
    cases h
    subst hx
    have hcs := (step_spawn_static hs hss.1).2
    have hk := static_spawn_call hs hcs
    obtain ⟨res, rfl, hw⟩ := resumeCaller_error_world hres
    rw [hw]
    refine static_resume_sk hss.1 hs fun o g m w sub tr hr => ?_
    subst hr
    exact static_entry_sk hs (fun _ => hss) hcs ((enter_call_world hk).2 o g m w sub tr he)
  | @callRanEnd r child pending pc cr raw o hs he run hres ihc =>
    intro out h hss x hx
    cases h
    subst hx
    have hcs := (step_spawn_static hs hss.1).2
    have hk := static_spawn_call hs hcs
    have hentry := static_entry_sk hs (fun _ => hss) hcs ((enter_call_world hk).1 _ he)
    have hcstart := static_child_start hs (fun _ => hss) hcs he
    obtain ⟨res, hres', hw⟩ := resumeCaller_error_world hres
    rw [hw]
    refine static_resume_sk hss.1 hs fun o g m w sub tr hr => ?_
    subst hr
    obtain ⟨e', hraw, hsettle⟩ := Except.bind_eq_ok hres'
    rw [(settle_world hsettle).1 hk]
    exact hentry.trans (ihc _ rfl hcstart e' hraw)

/-- **J2, the strong form, at a call site.** -/
theorem static_child_storage : StaticChildStorageStatement := by
  intro r child p pc hs hr hst res hrun out gas sg w' sub trail hres
  have hk := static_spawn_call hs hst
  have hent : child.enteredWorld = child.checkpoint.world := by
    unfold Frame.enteredWorld; rw [hk]
  rw [hent]
  rcases hrun with hd | ⟨cr, raw, ⟨t⟩, he, hr'⟩
  · subst hres
    exact static_entry_sk hs hr hst ((enter_call_world hk).2 out gas sg w' sub trail hd)
  · have hentry := static_entry_sk hs hr hst ((enter_call_world hk).1 cr he)
    rw [hres] at hr'
    obtain ⟨e, hraw, hsettle⟩ := Except.bind_eq_ok hr'.symm
    rw [(settle_world hsettle).1 hk]
    exact hentry.trans (static_run_storage cr raw t (static_child_start hs hr hst he) e hraw)

/-! ## Proofs: (a) the history invariant -/

/-- A static frame's caller resumes, after any child, on a world that keeps the site's storage. -/
theorem static_resumed_sk {r : Frame.Running} {child : Frame} {p : Pending} {pc : Nat}
    (hs : step r = .ok (.spawn child p pc)) (hst : r.context.isStatic = true) (hstart : StaticStart r)
    {res : Except Fault Frame.Result}
    (hrun : enter child = .done res ∨
      ∃ (cr : Frame.Running) (raw : Except Fault Frame.Exit), Nonempty (Frame.Run cr (.exit raw)) ∧
        enter child = .run cr ∧ res = raw >>= settle child)
    {st : Frame.State} (hres : resumeCaller r.context.block.rules child p res = .ok st) :
    StorageKept r.state.world st.world := by
  have hcs := (step_spawn_static hs hst).2
  have hk := static_spawn_call hs hcs
  have hent : child.enteredWorld = child.checkpoint.world := by
    unfold Frame.enteredWorld; rw [hk]
  obtain ⟨x, hx, hw⟩ := resumeCaller_ok_world hres
  rw [hw]
  refine static_resume_sk hst hs fun o g m w sub tr hr => ?_
  subst hr
  rw [← hent]
  exact static_child_storage r child p pc hs (fun _ => hstart) hcs res hrun o g m w sub tr hx

/-- `StaticOK` passes to the next frame state when a static frame keeps the protected accounts. -/
theorem staticOK_next {r : Frame.Running} {pc : Nat} {st : Frame.State} (h : StaticOK r)
    (hk : r.context.isStatic = true → ProtectedKept r.state.world st.world) :
    StaticOK ⟨pc, r.context, st⟩ := fun hst =>
  ⟨hst, (h hst).2.elim .inl fun hp => .inr ((hk hst).prot hp)⟩

theorem eventsFrom_static_ok {r : Frame.Running} {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out))
    (path : List Nat) (kept fs : Bool) (enc : List CallContext) (counter : Nat) (h : StaticOK r) :
    ∀ v, Frame.Run.Event.visit v ∈ Frame.Run.eventsFrom t path kept fs enc counter → StaticOK v.node.start := by
  intro v hv
  cases t with
  | halt =>
    simp only [Frame.Run.eventsFrom, List.mem_singleton, Frame.Run.Event.visit.injEq] at hv
    subst hv; exact h
  | callDoneEnd =>
    simp only [Frame.Run.eventsFrom, List.mem_singleton, Frame.Run.Event.visit.injEq] at hv
    subst hv; exact h
  | next hs rest =>
    rw [Frame.Run.eventsFrom] at hv
    rcases List.mem_cons.mp hv with hv | hv
    · cases hv; exact h
    · refine eventsFrom_static_ok rest _ _ _ _ _ ?_ v hv
      exact staticOK_next h fun hst => (static_step_sk (out := .next _ _) hst hs).1
  | callDone hs he hr rest =>
    rw [Frame.Run.eventsFrom] at hv
    rcases List.mem_cons.mp hv with hv | hv
    · cases hv; exact h
    · refine eventsFrom_static_ok rest _ _ _ _ _ ?_ v hv
      exact staticOK_next h fun hst => (static_resumed_sk hs hst (h hst) (.inl he) hr).1
  | callRan hs he child hr rest =>
    rw [Frame.Run.eventsFrom] at hv
    rcases List.mem_cons.mp hv with hv | hv
    · cases hv; exact h
    · rcases List.mem_append.mp hv with hv | hv
      · refine eventsFrom_static_ok child _ _ _ _ _ ?_ v hv
        intro hcst
        rw [Frame.enter_run_context he] at hcst
        exact static_child_start hs h hcst he
      · rcases List.mem_cons.mp hv with hv | hv
        · cases hv
        · refine eventsFrom_static_ok rest _ _ _ _ _ ?_ v hv
          exact staticOK_next h fun hst =>
            (static_resumed_sk hs hst (h hst) (.inr ⟨_, _, ⟨child⟩, he, rfl⟩) hr).1
  | callRanEnd hs he child hr =>
    rw [Frame.Run.eventsFrom] at hv
    rcases List.mem_cons.mp hv with hv | hv
    · cases hv; exact h
    · rcases List.mem_append.mp hv with hv | hv
      · refine eventsFrom_static_ok child _ _ _ _ _ ?_ v hv
        intro hcst
        rw [Frame.enter_run_context he] at hcst
        exact static_child_start hs h hcst he
      · simp only [List.mem_singleton, reduceCtorEq] at hv
termination_by sizeOf t

/-- **(a) in a run.** -/
theorem visits_static_ok : VisitsStaticOKStatement := by
  intro r out t h v hv
  obtain ⟨e, he, hx⟩ := List.mem_filterMap.mp hv
  cases e with
  | exit _ => cases hx
  | visit w =>
    cases hx
    exact eventsFrom_static_ok t _ _ _ _ _ h _ he

/-! ### Top-level messages are not static -/

theorem applyAuthorizations_static {input input' : TopLevel.Input} {refund : Nat}
    (h : TopLevel.applyAuthorizations input = .ok (input', refund)) :
    input'.message.context.isStatic = input.message.context.isStatic := by
  unfold TopLevel.applyAuthorizations at h
  split at h
  · cases h; rfl
  · obtain ⟨⟨mid, rmid⟩, hloop, hrest⟩ := Except.bind_eq_ok h
    dsimp only at hrest
    split at hrest
    · cases hrest
    · cases hrest
      show mid.message.context.isStatic = _
      rw [authorizationLoop_message hloop]

theorem resolveCodeDelegation_static (input : TopLevel.Input) :
    (TopLevel.resolveCodeDelegation input).message.context.isStatic = input.message.context.isStatic := by
  unfold TopLevel.resolveCodeDelegation
  dsimp only
  split <;> rfl

theorem dispatchAmsterdam_static {rules : StateGasRules} {m message : Message} {s s' : Frame.State}
    (hp : TopLevel.dispatchAmsterdam rules m s = .ok (message, s')) :
    message.context.isStatic = m.context.isStatic := by
  unfold TopLevel.dispatchAmsterdam at hp
  dsimp only at hp
  split at hp
  · split at hp
    · cases hp
    · split at hp <;> obtain ⟨s2, _, hp⟩ := Except.bind_eq_ok hp <;> cases hp <;> rfl
  · replace hp : ∃ s2, TopLevel.resolveAmsterdamCall m s2 = .ok (message, s') := by
      split at hp <;> obtain ⟨s2, _, hp⟩ := Except.bind_eq_ok hp <;> exact ⟨_, hp⟩
    obtain ⟨s2, hp⟩ := hp
    unfold TopLevel.resolveAmsterdamCall at hp
    obtain ⟨s3, _, hp⟩ := Except.bind_eq_ok hp
    cases hp
    rfl

/-- Preparation keeps the message's static flag. -/
theorem prepare_static {input : TopLevel.Input} {message : Message} {checkpoint : Frame.State}
    {refund : Nat} (h : TopLevel.prepare input = .ok (.frame message checkpoint refund)) :
    message.context.isStatic = input.message.context.isStatic := by
  unfold TopLevel.prepare at h
  split at h
  · unfold TopLevel.prepareWithoutStateGas at h
    split at h
    · split at h
      · cases h
      · cases h; rfl
    · obtain ⟨⟨i, r⟩, h1, h⟩ := Except.bind_eq_ok h
      cases h
      rw [resolveCodeDelegation_static, applyAuthorizations_static h1]
  · split at h
    · rename_i rules m s hp
      cases h
      unfold TopLevel.prepareAmsterdamFrame at hp
      dsimp only at hp
      split at hp <;> obtain ⟨s1, _, hp⟩ := Except.bind_eq_ok hp <;>
        exact dispatchAmsterdam_static hp
    · cases h
    · cases h

/-- A top-level run's root runs under its input message's static flag. -/
theorem run_root_static {input : TopLevel.Input} {run : TopLevel.Result} {root : TopLevel.Execution}
    (accepted : TopLevel.run input = .ok run) (entry : run.execution? = some root) :
    root.running.context.isStatic = input.message.context.isStatic := by
  unfold TopLevel.run at accepted
  obtain ⟨prepared, hp, accepted⟩ := Except.bind_eq_ok accepted
  cases prepared with
  | refused reason => cases accepted; cases entry
  | frame message checkpoint refund =>
    have hstat := prepare_static hp
    simp only [TopLevel.Prepared.toPreparation, TopLevel.Preparation.run] at accepted
    cases htop : Frame.runTop ⟨message, checkpoint⟩ with
    | error e => rw [htop] at accepted; cases accepted
    | ok top =>
      rw [htop] at accepted
      cases accepted
      simp only [TopLevel.Result.execution?] at entry
      obtain ⟨running, entered, rfl⟩ := Frame.topLevelExecution?_eq_some entry
      obtain ⟨_, hctx, _⟩ := Frame.enterWith_run entered
      show running.context.isStatic = _
      rw [hctx]
      exact hstat

theorem stepRun_root_dynamic {block : BlockContext} {q : Jaune.Body.InterimResult} {op : BodyOperation}
    {rec : Body.OperationResult} {next : Jaune.Body.InterimResult} {root : TopLevel.Execution}
    (h : Body.stepRecorded block q op = .ok (rec, next)) (hr : rec.execution? = some root) :
    root.running.context.isStatic = false := by
  cases op with
  | transaction tx index =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨⟨trun, bo⟩, htr, h⟩ := Except.bind_eq_ok h
    cases h
    rw [run_root_static (Transaction.run_messageExecutions htr).1 hr]
    unfold Transaction.run at htr
    obtain ⟨admitted, _, htr⟩ := Except.bind_eq_ok htr
    obtain ⟨prepared, hp, htr⟩ := Except.bind_eq_ok htr
    obtain ⟨message, _, settled⟩ := Except.bind_eq_ok htr
    have hentry : trun.entry = prepared.input := by
      unfold Transaction.settle at settled
      obtain ⟨_, _, settled⟩ := Except.bind_eq_ok settled
      cases settled
      rfl
    rw [hentry]
    unfold Transaction.prepare at hp
    obtain ⟨st, _, hp⟩ := Except.bind_eq_ok hp
    cases target : tx.type.to? <;> simp only [target, pure, Except.pure] at hp <;> cases hp <;> rfl
  | systemCall address data index =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    obtain ⟨sr, hsr, h⟩ := Except.bind_eq_ok h
    cases h
    have hsr' := Except.mapError_eq_ok_iff.mp hsr
    unfold SystemCall.run at hsr'
    obtain ⟨run, hrun, hsr'⟩ := Except.bind_eq_ok hsr'
    obtain ⟨_, _, hsr'⟩ := Except.bind_eq_ok hsr'
    cases hsr'
    rw [run_root_static hrun hr]
    rfl
  | requestCall type address index =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨sr, hsr, h⟩ := Except.bind_eq_ok h
    cases h
    unfold SystemCall.runChecked at hsr
    dsimp only at hsr
    split at hsr
    · cases hsr
    · obtain ⟨sr2, hsr2, hfin⟩ := Except.bind_eq_ok hsr
      have hsr3 := Except.mapError_eq_ok_iff.mp hsr2
      unfold SystemCall.run at hsr3
      obtain ⟨run, hrun, hsr3⟩ := Except.bind_eq_ok hsr3
      obtain ⟨_, _, hsr3⟩ := Except.bind_eq_ok hsr3
      cases hsr3
      split at hfin
      · cases hfin
      · cases hfin
        rw [run_root_static hrun hr]
        rfl
  | withdrawals ws index => simp only [Body.stepRecorded, Body.stepWith] at h; cases h; cases hr
  | depositRequests =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h; cases hr
  | rewards c m cr => simp only [Body.stepRecorded, Body.stepWith] at h; cases h; cases hr
  | buildAccessList => simp only [Body.stepRecorded, Body.stepWith] at h; cases h; cases hr
  | checkAccessListLimit =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h; cases hr

/-- **(a) at top level.** -/
theorem roots_dynamic : RootsDynamicStatement := by
  intro _ kb root hmem
  have hex := kb.run_eq
  unfold Block.runBodyRecorded at hex
  obtain ⟨decoded, -, hex⟩ := Except.bind_eq_ok hex
  obtain ⟨⟨ops, final⟩, hbody, hex⟩ := Except.bind_eq_ok hex
  unfold Block.BodyRecord.executions at hmem
  rw [← Except.ok.inj hex] at hmem
  obtain ⟨rec, hrec, hroot⟩ := List.mem_filterMap.mp hmem
  obtain ⟨q, op, next, hstep⟩ := body_run_records hbody _ hrec
  exact stepRun_root_dynamic hstep hroot

/-! ### Every visit of a history lies in a non-static root's run -/

/-- Every visit of `L` is a visit of a non-static root's events. -/
def VisitsDynamic (L : List Point) : Prop :=
  ∀ pt ∈ L, ∀ v, pt.visit = some v →
    ∃ root : TopLevel.Execution, root.running.context.isStatic = false ∧ Frame.Run.Event.visit v ∈ Frame.Run.events root.run

theorem vd_append {A B : List Point} (hA : VisitsDynamic A) (hB : VisitsDynamic B) : VisitsDynamic (A ++ B) :=
  fun pt hpt => (List.mem_append.mp hpt).elim (hA pt) (hB pt)

theorem vd_of_none {L : List Point} (h : ∀ pt ∈ L, pt.visit = none) : VisitsDynamic L := by
  intro pt hpt v hv
  rw [h pt hpt] at hv
  cases hv

theorem vd_cons_none {pt : Point} {L : List Point} (hp : pt.visit = none) (h : VisitsDynamic L) :
    VisitsDynamic (pt :: L) := by
  rw [← List.singleton_append]
  exact vd_append (vd_of_none fun x hx => by rcases List.mem_singleton.mp hx with rfl; exact hp) h

theorem vd_rootPoints (b : Nat) {root : TopLevel.Execution} (hroot : root.running.context.isStatic = false) :
    VisitsDynamic (rootPoints b root) := by
  intro pt hpt v hv
  unfold rootPoints at hpt
  dsimp only at hpt
  rcases List.mem_append.mp hpt with hpt | hpt
  · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hpt
    obtain ⟨o', e, he, rfl⟩ := eventPoints_getElem _ _ _ _ _ _ hk
    obtain ⟨rfl, -⟩ := eventPoint_visit _ _ _ _ v hv
    exact ⟨root, hroot, List.mem_of_getElem? he⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt
    rcases hpt with rfl | rfl <;> cases hv

theorem vd_topPoints (b : Nat) {run : TopLevel.Result}
    (h : ∀ root, run.execution? = some root → root.running.context.isStatic = false) :
    VisitsDynamic (topPoints b run) := by
  cases run with
  | refused => exact vd_of_none fun pt hpt => nomatch hpt
  | frame f refund _ =>
    unfold topPoints
    dsimp only
    refine vd_cons_none rfl ?_
    cases hr : f.topLevelExecution? with
    | some r =>
      refine vd_rootPoints b (h _ ?_)
      simp only [TopLevel.Result.execution?, hr]
    | none => exact vd_of_none fun pt hpt => by rcases List.mem_singleton.mp hpt with rfl; rfl

theorem vd_txPoints (b : Nat) {run : Transaction.Result}
    (h : ∀ root, run.messageResult.execution? = some root → root.running.context.isStatic = false) :
    VisitsDynamic (txPoints b run) := by
  unfold txPoints
  dsimp only
  refine vd_cons_none rfl (vd_cons_none rfl ?_)
  refine vd_append (vd_append (vd_append (vd_topPoints b h) ?_) ?_) ?_
  · exact vd_of_none fun pt hpt => by
      rcases List.mem_cons.mp hpt with rfl | hpt
      · rfl
      rcases List.mem_singleton.mp hpt with rfl
      rfl
  · exact vd_of_none fun pt hpt => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hpt; rfl
  · exact vd_of_none fun pt hpt => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hpt; rfl

theorem vd_opsPoints (b : Nat) :
    ∀ (rs : List Body.OperationResult) (σ : State),
      (∀ op ∈ rs, ∀ root, op.execution? = some root → root.running.context.isStatic = false) →
        VisitsDynamic (opsPoints b σ rs)
  | [], _, _ => by rw [opsPoints]; exact vd_of_none fun pt hpt => nomatch hpt
  | r :: rs, σ, h => by
    rw [opsPoints]
    refine vd_append ?_ (vd_opsPoints b rs _ fun op hop => h op (List.mem_cons_of_mem _ hop))
    have hr := h r (List.mem_cons_self ..)
    cases r with
    | systemCall _ _ sr =>
      unfold opPoints sysPoints
      exact vd_cons_none rfl (vd_topPoints b hr)
    | requestCall _ _ _ sr =>
      unfold opPoints sysPoints
      exact vd_cons_none rfl (vd_topPoints b hr)
    | transaction run => exact vd_txPoints b hr
    | withdrawals _ ws =>
      unfold opPoints
      exact vd_of_none fun pt hpt => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hpt; rfl
    | rewards =>
      unfold opPoints
      exact vd_of_none fun pt hpt => by rcases List.mem_singleton.mp hpt with rfl; rfl
    | depositRequests => exact vd_of_none fun pt hpt => nomatch hpt
    | buildAccessList => exact vd_of_none fun pt hpt => nomatch hpt
    | checkAccessListLimit => exact vd_of_none fun pt hpt => nomatch hpt

theorem vd_history (hist : History) : VisitsDynamic hist.points := by
  unfold History.points
  rw [← List.singleton_append]
  refine vd_append (vd_of_none fun pt hpt => by rcases List.mem_singleton.mp hpt with rfl; rfl) ?_
  intro pt hpt
  obtain ⟨⟨kb, i⟩, -, hpt⟩ := List.mem_flatMap.mp hpt
  refine vd_append (vd_opsPoints _ _ _ fun op hop root hr => roots_dynamic kb root
    (List.mem_filterMap.mpr ⟨op, hop, hr⟩))
    (vd_of_none fun pt hpt => by rcases List.mem_singleton.mp hpt with rfl; rfl) pt hpt

/-- **(a) in a history.** -/
theorem history_static_ok : HistoryStaticOKStatement := by
  intro hist j v hv
  obtain ⟨root, hroot, hmem⟩ := vd_history hist (hist.pt j) (List.get_mem _ _) v hv
  exact visits_static_ok root.running root.outcome root.run (fun h => by rw [hroot] at h; cases h) v
    (List.mem_filterMap.mpr ⟨_, hmem, rfl⟩)

/-- **J2, the strong form, in a history.** -/
theorem history_static_storage : HistoryStaticStorageStatement := by
  intro hist j v sp hv hsp hst out gas sg w' sub trail hres
  obtain ⟨⟨_, _, hs⟩, hrun⟩ := spawnOf_valid hsp
  exact static_child_storage _ _ _ _ hs (history_static_ok hist j v hv) hst sp.result hrun
    out gas sg w' sub trail hres

end Blanc.Chain

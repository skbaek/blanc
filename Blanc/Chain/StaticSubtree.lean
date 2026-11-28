import Blanc.Chain.StaticCallFacts
import Blanc.Chain.RunFacts
import Blanc.Chain.SpineBridgeFacts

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
  ∀ (kb : KeptBlock) (root : Root), root ∈ kb.run.roots → root.running.context.isStatic = false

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
  cases he : HaltOp.run r.context r.state .stop with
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
          (f.message.context.recipient = ctx.recipient ∧ f.message.context.isStatic = ctx.isStatic))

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

theorem prepareCall_code (ctx : CallContext) {W : State} {s : Frame.State} (gas : Nat) (value : U256)
    (caller target codeAddress : Address) (transfersValue isStaticcall : Bool)
    (inputIndex inputSize outputIndex outputSize : Nat) {code : ByteArray} (disablePrecompiles : Bool)
    (hs : WK (StateIs W) s)
    (hc : code.size ≠ 0 → W.Protected target ∨
      (target = ctx.recipient ∧ (isStaticcall || ctx.isStatic) = ctx.isStatic)) :
    CodePost W ctx (prepareCall.step ctx s gas value caller target codeAddress transfersValue
      isStaticcall inputIndex inputSize outputIndex outputSize code disablePrecompiles) := by
  unfold prepareCall.step
  split
  · exact codePost_ofExcept (walkAny' fun _ => trivial)
  · exact fun _ => ⟨hs, hc⟩

theorem prepareCallAmsterdam_code (ctx : CallContext) (state : StateGasRules) {W : State}
    {s : Frame.State} (gas reservoir : Nat) (value : U256) (caller target codeAddress : Address)
    (transfersValue isStaticcall : Bool) (inputIndex inputSize outputIndex outputSize : Nat)
    {code : ByteArray} (disablePrecompiles newAccountCharged insufficientBalance : Bool)
    (hs : WK (StateIs W) s)
    (hc : code.size ≠ 0 → W.Protected target ∨
      (target = ctx.recipient ∧ (isStaticcall || ctx.isStatic) = ctx.isStatic)) :
    CodePost W ctx (prepareCallAmsterdam.step ctx state s gas reservoir value caller target
      codeAddress transfersValue isStaticcall inputIndex inputSize outputIndex outputSize code
      disablePrecompiles newAccountCharged insufficientBalance) := by
  unfold prepareCallAmsterdam.step
  split
  · exact codePost_ofExcept (walkAny' fun _ => trivial)
  · exact fun _ => ⟨hs, hc⟩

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
      | (apply prepareCall_code; (· sc_leaf); (· sc_code))
      | (apply prepareCallAmsterdam_code; (· sc_leaf); (· sc_code)))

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

/-- **A call child with code runs at a protected recipient or at its caller's.** -/
theorem spawn_code : SpawnCodeStatement := by
  intro r child p pc hs hk hc
  obtain ⟨x, hx⟩ := step_spawn_message hs
  have h := MessageOp.step_code r.context (W := r.state.world.state) r.state rfl x
  rw [hx] at h
  obtain ⟨hw, hcode⟩ := h hk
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

end Blanc.Chain

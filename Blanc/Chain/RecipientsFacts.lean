import Blanc.Chain.Recipients

/-!
# A running frame's recipient is protected, in a history (proofs)

Proofs of `Blanc/Chain/Recipients.lean`'s statements (goal `blanc-uniswap-line-v1`, unit G1).

The one ingredient the walks of `FrameFacts` cannot supply is the **creation guard**: a nonce
increment at the frame's recipient happens only after `CREATE`'s preflight refused a creator whose
nonce is `UInt64.max`, so it never wraps. `FrameFacts`'s walk relations are closed under every
nonce increment (`Closed.nonce`, `NonceClosed.nonce`), which no relation that implies protection
can be; the walks here take the increment only under the guard (`NonceClosedG`, `ClosedG`).
-/

namespace Blanc.Chain

open Jaune

/-! ## The guard: an increment below `UInt64.max` leaves a nonzero nonce -/

theorem UInt64.add_one_ne_zero {n : UInt64} (h : n ≠ UInt64.max) : n + 1 ≠ 0 := by
  intro he
  apply h
  have hl : n.toNat < 2 ^ 64 := n.toBitVec.isLt
  have hx := congrArg UInt64.toNat he
  rw [UInt64.toNat_add, UInt64.toNat_one, UInt64.toNat_zero] at hx
  apply UInt64.toNat_inj.mp
  show n.toNat = (0xFFFFFFFFFFFFFFFF : UInt64).toNat
  rw [show (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 from rfl]
  omega

/-- An erasing write whose result has a nonzero nonce stores the result. -/
theorem State.get_writeAccount_erase_nonce (w : State) (a : Address) (f : Account → Account)
    (h : (f (w.get a)).nonce ≠ 0) : (w.writeAccount .erase a f).get a = f (w.get a) := by
  have hne : decide (f (w.get a)).isEmpty = false := decide_eq_false fun he => h he.2.1
  unfold State.writeAccount
  dsimp only
  rw [hne]
  show State.get (Std.TreeMap.insert w a (f (w.get a))) a = _
  rw [State.get, Std.TreeMap.getD_insert, ite_eq_left (compare_eq_iff_eq.mpr rfl)]

/-- **A guarded increment** keeps the account's storage, code and balance and leaves it a nonzero
nonce. -/
theorem State.incrementNonce_get_self {st : State} {a : Address} (h : (st.get a).nonce ≠ UInt64.max) :
    (st.incrementNonce a).get a = { st.get a with nonce := (st.get a).nonce + 1 } :=
  State.get_writeAccount_erase_nonce st a _ (UInt64.add_one_ne_zero h)

/-! ## H7 with the guard: a spawning step's walk -/

/-- `R` is closed under the creator's nonce increment **when it is below `UInt64.max`** (the only
increment a spawning step makes). -/
structure NonceClosedG (R : State → TransientStorage → Prop) (ctx : CallContext) : Prop where
  nonce : ctx.isStatic = false → ∀ st τ, R st τ → (st.get ctx.recipient).nonce ≠ UInt64.max →
    R (st.incrementNonce ctx.recipient) τ

section NonceWalkG

variable {R : State → TransientStorage → Prop}

theorem wkg_incrementNonce {ctx : CallContext} (hR : NonceClosedG R ctx) (hns : ctx.isStatic = false)
    {s : Frame.State} (h : WK R s) (hg : (s.world.state.get ctx.recipient).nonce ≠ UInt64.max) :
    WK R (s.incrementNonce ctx.recipient) :=
  hR.nonce hns _ _ h hg

/-- The walk relation carrying the guard. -/
def Guarded (R : State → TransientStorage → Prop) (a : Address) (st : State) (τ : TransientStorage) : Prop :=
  R st τ ∧ (st.get a).nonce ≠ UInt64.max

theorem prepareCreate.step_wkg (ctx : CallContext) (hR : NonceClosedG R ctx) (s : Frame.State)
    (endowment : U256) (address : Address) (offset size : Nat) (h : WK R s) :
    OutcomeWK R (prepareCreate.step ctx s endowment address offset size) := by
  unfold prepareCreate.step
  apply OutcomeWK.ofExcept
  refine Walk.bind (Walk.assert (H := WK R) h) ?_
  intro _ _
  refine Walk.bind (wk_assertDynamic ctx h) ?_
  intro _ hns
  dsimp only
  split
  · exact pushZero_wk h
  · rename_i hc
    have hg : (((s.withGasLeft (s.gasLeft - except64th s.gasLeft)).withReturnData []).world.state.get
        ctx.recipient).nonce ≠ UInt64.max := fun he => hc (Or.inr (Or.inl he))
    split
    · exact pushZero_wk (wkg_incrementNonce hR hns h hg)
    · exact wkg_incrementNonce hR hns h hg

theorem prepareCreateAmsterdam.step_wkg (ctx : CallContext) (hR : NonceClosedG R ctx)
    (hns : ctx.isStatic = false) (rules : StateGasRules) (s : Frame.State) (endowment : U256)
    (address : Address) (offset size : Nat) (h : WK R s) :
    OutcomeWK R (prepareCreateAmsterdam.step ctx rules s endowment address offset size) := by
  unfold prepareCreateAmsterdam.step
  apply OutcomeWK.ofExcept
  dsimp only
  split
  · exact pushZero_wk h
  · rename_i hc
    have hg : (s.world.state.get ctx.recipient).nonce ≠ UInt64.max := fun he => hc (Or.inr (Or.inl he))
    split
    · refine Walk.bind (Walk.mono' (wk_chargeStateGas (R := Guarded R ctx.recipient) _ (by exact ⟨h, hg⟩))
        (fun _ hx => hx.1) fun _ hx => hx) ?_
      intro t ht
      split
      · exact pushZero_wk (wkg_incrementNonce hR hns ht.1 ht.2)
      · exact wkg_incrementNonce hR hns ht.1 ht.2
    · simp only [bind, Except.bind]
      split
      · exact pushZero_wk (wkg_incrementNonce hR hns h hg)
      · exact wkg_incrementNonce hR hns h hg

end NonceWalkG

local macro "wkg_leaf" : tactic => `(tactic| first
  | assumption
  | (solve | simp only [WK, accessDelegation_world, completeDelegation_world,
      Frame.State.addAccessedAddress, Frame.State.recordAccountRead, Frame.State.withTrail,
      Frame.State.withSubstate] at * <;> assumption)
  | exact True.intro)

open Lean Elab Tactic Meta in
/-- Carry `WK R` across the primitive at the head of a bind (a copy of `FrameFacts`'s
`wk_primitive`, with this module's leaf). -/
elab "wkg_primitive" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  unless target.isAppOf ``Walk do throwError "expected a state walk"
  let x := target.appArg!.headBeta
  let bound := x.isAppOf ``Bind.bind
  let op := if bound then (x.getArg! 4).headBeta else x
  let some head := op.getAppFn.constName? | throwError "expected a primitive"
  if head == ``Frame.State.liftMachine && !bound then
    evalTactic (← `(tactic| exact wk_liftMachine (by wkg_leaf) _))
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
      else if head == ``Frame.State.applyUnary then some (``wk_applyUnary, 2, false)
      else if head == ``Frame.State.applyBinary then some (``wk_applyBinary, 2, false)
      else if head == ``Frame.State.applyTernary then some (``wk_applyTernary, 2, false)
      else if head == ``Frame.State.assertDynamic then some (``wk_assertDynamic, 1, false)
      else if head == ``Except.assert then some (``Walk.assert, 0, false)
      else none : Option (Name × Nat × Bool))
    | throwError "expected a machine or state operation"
  let rule := mkIdent rule
  let fact ← match arity with
    | 0 => `($rule (by wkg_leaf))
    | 1 => `($rule _ (by wkg_leaf))
    | _ => `($rule _ _ (by wkg_leaf))
  let combinator := mkIdent (if bound then ``Walk.bind else ``Walk.mono)
  if pair then
    evalTactic (← `(tactic| (refine $combinator $fact ?_; intro ⟨_, _⟩ _; try dsimp only at *)))
  else
    evalTactic (← `(tactic| (refine $combinator $fact ?_; intro _ _; try dsimp only at *)))

local macro "wkg_message " name:ident " for " op:term : command =>
  `(theorem $name {R : State → TransientStorage → Prop} (ctx : CallContext) (hR : NonceClosedG R ctx)
      (s : Frame.State) (h : WK R s) : OutcomeWK R (MessageOp.step ctx s $op) := by
    simp only [MessageOp.step]
    repeat' first
      | wkg_primitive
      | simp only [pure, Except.pure, Walk.ok_iff, Walk.error_iff]
      | (with_reducible apply OutcomeWK.ofExcept)
      | (solve | wkg_leaf)
      | simp only [bind_ok']
      | dsimp only
      | split
    all_goals first
      | (apply prepareCall.step_wk <;> wkg_leaf)
      | (apply prepareCallAmsterdam.step_wk <;> wkg_leaf)
      | (apply prepareCreate.step_wkg <;> wkg_leaf)
      | (apply prepareCreateAmsterdam.step_wkg <;> wkg_leaf))

wkg_message message_call_wkg for .call
wkg_message message_callcode_wkg for .callcode
wkg_message message_delegatecall_wkg for .delegatecall
wkg_message message_staticcall_wkg for .staticcall
wkg_message message_create_wkg for .create
wkg_message message_create2_wkg for .create2

theorem MessageOp.step_wkg {R : State → TransientStorage → Prop} (ctx : CallContext)
    (hR : NonceClosedG R ctx) (s : Frame.State) (h : WK R s) (op : Jaune.MessageOp) :
    OutcomeWK R (MessageOp.step ctx s op) := by
  cases op with
  | call => exact message_call_wkg _ hR _ h
  | callcode => exact message_callcode_wkg _ hR _ h
  | delegatecall => exact message_delegatecall_wkg _ hR _ h
  | staticcall => exact message_staticcall_wkg _ hR _ h
  | create => exact message_create_wkg _ hR _ h
  | create2 => exact message_create2_wkg _ hR _ h

/-- A spawning step's checkpoint satisfies every relation closed under the creator's guarded nonce
increment. -/
theorem spawn_wkg {R : State → TransientStorage → Prop} {r : Frame.Running} {child : Frame} {p : Pending}
    {pc : Nat} (hR : NonceClosedG R r.context) (h : WK R r.state) (hs : step r = .ok (.spawn child p pc)) :
    WK R child.checkpoint := by
  obtain ⟨x, hx⟩ := step_spawn_message hs
  have := MessageOp.step_wkg r.context hR r.state h x
  rw [hx] at this
  exact this

/-- H7's relation for every account: the transient storage and every account other than `a` as in
`s₀`, `τ₀`, and `a`'s storage, code and balance. -/
def RestoreRelG (a : Address) (s₀ : State) (τ₀ : TransientStorage) (st : State) (τ : TransientStorage) : Prop :=
  τ = τ₀ ∧ (∀ b, b ≠ a → st.get b = s₀.get b) ∧
    (st.get a).storage = (s₀.get a).storage ∧ (st.get a).code = (s₀.get a).code ∧
      (st.get a).balance = (s₀.get a).balance

theorem restoreRelG_closed (a : Address) (s₀ : State) (τ₀ : TransientStorage) {ctx : CallContext}
    (ha : ctx.recipient = a) : NonceClosedG (RestoreRelG a s₀ τ₀) ctx where
  nonce _ st τ h hg := by
    subst ha
    refine ⟨h.1, fun b hb => (State.get_writeAccount_ne _ _ (Ne.symm hb) _).trans (h.2.1 b hb), ?_⟩
    rw [State.incrementNonce_get_self hg]
    exact h.2.2

/-- **H7 for every account.** -/
theorem undo_world_all : UndoWorldAllStatement := by
  intro n f cr raw pc s hh hc
  have hsw : s.world = f.checkpoint.world :=
    ((return_keeps n.start.context.recipient n f cr raw pc s hh).2) hc
  obtain ⟨st, ex, run⟩ := n
  cases run with
  | halt _ => cases hh
  | next _ _ => cases hh
  | callDone _ _ _ _ => cases hh
  | callDoneEnd _ _ _ => cases hh
  | callRanEnd _ _ _ _ => cases hh
  | callRan hs _ _ _ _ =>
    simp only [Frame.Run.Node.head, Frame.Run.Head.callRan.injEq] at hh
    obtain ⟨rfl, -, -, rfl, -⟩ := hh
    have hR := spawn_wkg (R := RestoreRelG st.context.recipient st.state.world.state
      st.state.world.transientStorage) (restoreRelG_closed _ _ _ rfl)
      ⟨rfl, fun _ _ => rfl, rfl, rfl, rfl⟩ hs
    obtain ⟨h1, h2, h3, -, h5⟩ := hR
    dsimp only
    rw [hsw]
    refine ⟨h1, fun x => ?_⟩
    by_cases hx : x = st.context.recipient
    · subst hx; exact ⟨h3, h5⟩
    · rw [h2 x hx]; exact ⟨rfl, rfl⟩

end Blanc.Chain

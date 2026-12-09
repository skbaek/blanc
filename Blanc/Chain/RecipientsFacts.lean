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

/-- Spawning preserves the transient store and every account's storage, code and balance
at the checkpoint, including the creator's account after its nonce increment. -/
theorem spawn_checkpoint_accounts {r : Frame.Running} {f : Frame} {pend : Pending} {pc : Nat}
    (hs : step r = .ok (.spawn f pend pc)) :
    f.checkpoint.world.transientStorage = r.state.world.transientStorage ∧
      ∀ x, (f.checkpoint.world.state.get x).storage = (r.state.world.state.get x).storage ∧
        (f.checkpoint.world.state.get x).code = (r.state.world.state.get x).code ∧
        (f.checkpoint.world.state.get x).balance = (r.state.world.state.get x).balance := by
  obtain ⟨ht, others, storage, code, balance⟩ := spawn_wkg
    (R := RestoreRelG r.context.recipient r.state.world.state r.state.world.transientStorage)
    (restoreRelG_closed _ _ _ rfl) ⟨rfl, fun _ _ => rfl, rfl, rfl, rfl⟩ hs
  refine ⟨ht, fun x => ?_⟩
  by_cases hx : x = r.context.recipient
  · subst x
    exact ⟨storage, code, balance⟩
  · rw [others x hx]
    exact ⟨rfl, rfl, rfl⟩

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
    obtain ⟨ht, accounts⟩ := spawn_checkpoint_accounts hs
    dsimp only
    rw [hsw]
    exact ⟨ht, fun x => ⟨(accounts x).1, (accounts x).2.2⟩⟩

/-! ## The guarded step walk -/

/-- `R` is closed under every world write of a non-static frame at `ctx.recipient`, its nonce
increment only below `UInt64.max` (`FrameFacts`'s `Closed`, with the guard). -/
structure ClosedG (R : State → TransientStorage → Prop) (ctx : CallContext) : Prop where
  storage : ctx.isStatic = false → ∀ st τ k v, R st τ → R (st.setStorageValue ctx.recipient k v) τ
  transient : ctx.isStatic = false → ∀ st τ k v, R st τ → R st (τ.setStorageValue ctx.recipient k v)
  nonce : ctx.isStatic = false → ∀ st τ, R st τ → (st.get ctx.recipient).nonce ≠ UInt64.max →
    R (st.incrementNonce ctx.recipient) τ
  balance : ctx.isStatic = false → ∀ st τ b v, R st τ → R (st.setBalance b v) τ
  present : ctx.isStatic = false → ∀ st τ b v, R st τ → R (st.setPresent b ((st.get b).withBalance v)) τ

theorem ClosedG.toNonce {R : State → TransientStorage → Prop} {ctx : CallContext} (h : ClosedG R ctx) :
    NonceClosedG R ctx := ⟨h.nonce⟩

local macro "wkg_walk" : tactic => `(tactic| repeat' first
  | wkg_primitive
  | simp only [Walk.ok_iff, Walk.error_iff]
  | wkg_leaf
  | dsimp only
  | split)

section StepG

variable {R : State → TransientStorage → Prop}

theorem wkG_setBalance {ctx : CallContext} (hR : ClosedG R ctx) (hns : ctx.isStatic = false)
    {s : Frame.State} (h : WK R s) (b : Address) (v : U256) : WK R (s.setBalance b v) :=
  hR.balance hns _ _ b v h

theorem wkG_addBalance {ctx : CallContext} (hR : ClosedG R ctx) (hns : ctx.isStatic = false)
    {s : Frame.State} (h : WK R s) (b : Address) (v : U256) : WK R (s.addBalance b v) :=
  hR.balance hns _ _ b _ h

theorem wkG_subtractBalance {ctx : CallContext} (hR : ClosedG R ctx) (hns : ctx.isStatic = false)
    {s : Frame.State} {w : World} (h : WK R s) {b : Address} {v : U256}
    (ht : s.world.subtractBalance b v = some w) : WK R (s.withWorld w) := by
  unfold World.subtractBalance at ht
  cases hs : s.world.state.subtractBalance b v with
  | none => rw [hs] at ht; cases ht
  | some st =>
    simp only [hs] at ht
    cases ht
    show R st _
    rw [(State.of_subtractBalance hs).2]
    exact hR.balance hns _ _ b _ h

theorem wkG_creditBeneficiary {ctx : CallContext} (hR : ClosedG R ctx) (hns : ctx.isStatic = false)
    {s : Frame.State} (h : WK R s) (rules : ForkRules) (b : Address) (v : U256) :
    WK R (s.creditBeneficiary rules b v) := by
  unfold Frame.State.creditBeneficiary
  split
  · exact hR.balance hns _ _ b _ h
  · exact hR.present hns _ _ b _ h

theorem wkG_applyStoreTouch {ctx : CallContext} (hR : ClosedG R ctx) (rules : ForkRules)
    (touch : StoreTouch) {s : Frame.State} (h : WK R s)
    (hw : touch.write ≠ none → ctx.isStatic = false) :
    WK R (s.applyStoreTouch rules ctx.recipient touch) := by
  rcases touch with ⟨readStorage, warmKey, newRefund, readAccount, write⟩
  revert hw
  have hp : WK R
      (let s := match readStorage with | none => s | some k => s.recordStorageRead rules ctx.recipient k
       let s := match warmKey with | none => s | some k => s.addAccessedStorageKey ctx.recipient k
       let s := match newRefund with | none => s | some r => s.withRefund r
       if readAccount then s.recordAccountRead rules ctx.recipient else s) := by
    rcases readStorage with _ | k <;> rcases warmKey with _ | k' <;> rcases newRefund with _ | r <;>
      cases readAccount <;> exact h
  intro hw
  unfold Frame.State.applyStoreTouch
  dsimp only at hp ⊢
  rcases write with _ | ⟨k, v⟩ | ⟨k, v⟩
  · exact hp
  · exact hR.storage (hw (fun hc => nomatch hc)) _ _ _ _ hp
  · exact hR.transient (hw (fun hc => nomatch hc)) _ _ _ _ hp



theorem Family.run_wkG (f : Family) {x : Frame.Running} (hR : ClosedG R x.context)
    (h : WK R x.state) : Walk (WK R) (WK R) (f.step x) := by
  cases f with
  | word row => exact wk_liftMachine h _
  | shuffle row => exact wk_liftMachine h _
  | memory row => exact wk_liftMachine h _
  | log row =>
    have hk := Frame.State.liftLog_keeps x.state (row.step x.context x.state.machine)
    show Walk _ _ (x.state.liftLog (row.step x.context x.state.machine))
    revert hk
    generalize x.state.liftLog (row.step x.context x.state.machine) = r
    intro hk
    cases r with
    | error p =>
      obtain ⟨e, s'⟩ := p
      show R s'.world.state s'.world.transientStorage
      rw [show s'.world = x.state.world from hk.1]; exact h
    | ok s' =>
      show R s'.world.state s'.world.transientStorage
      rw [show s'.world = x.state.world from hk.1]; exact h
  | read row =>
    have hk := Frame.State.liftRead_keeps x.context.block.rules
      (row.step x.context.block.rules x.context x.state.readView) x.state
    show Walk _ _ (x.state.liftRead x.context.block.rules
      (row.step x.context.block.rules x.context x.state.readView))
    revert hk
    generalize x.state.liftRead x.context.block.rules
      (row.step x.context.block.rules x.context x.state.readView) = r
    intro hk
    cases r with
    | error p =>
      obtain ⟨e, s'⟩ := p
      show R s'.world.state s'.world.transientStorage
      rw [show s'.world = x.state.world from hk.1]; exact h
    | ok s' =>
      show R s'.world.state s'.world.transientStorage
      rw [show s'.world = x.state.world from hk.1]; exact h
  | store kind =>
    cases kind with
    | persistent =>
      show Walk _ _ (x.state.liftStore _ _ _)
      unfold Frame.State.liftStore
      split
      · rename_i e m touch hs
        exact wkG_applyStoreTouch hR _ _ h (fun hn => absurd (SstoreRow.step_error hs).2.2.2.2.2.1 hn)
      · rename_i m touch hs
        exact wkG_applyStoreTouch hR _ _ h (fun _ => (SstoreRow.step_ok hs).choose_spec.choose_spec.choose_spec.1)
    | transient =>
      show Walk _ _ (x.state.liftStore _ _ _)
      unfold Frame.State.liftStore
      split
      · rename_i e m touch hs
        exact wkG_applyStoreTouch hR _ _ h (fun hn => by
          rw [(TstoreRow.step_error hs).2.2.2.2.2] at hn; exact absurd rfl hn)
      · rename_i m touch hs
        exact wkG_applyStoreTouch hR _ _ h (fun _ => (TstoreRow.step_ok hs).choose_spec.choose_spec.choose_spec.2.1)

theorem selfdestruct_wkG (ctx : CallContext) (hR : ClosedG R ctx) {s : Frame.State} (h : WK R s) :
    ExitWK R (HaltOp.step ctx s .selfdestruct) := by
  cases hs : ctx.block.rules.stateGas with
  | none =>
    simp only [HaltOp.step, hs]
    apply catchHalt_wk
    refine Walk.bind (wk_liftMachineValue h _) ?_
    rintro ⟨donee, t⟩ ht
    cases ctx.block.rules.access <;> simp only
    all_goals repeat' split
    all_goals
      refine Walk.bind (wk_liftMachine (by exact ht) _) ?_
      intro u hu
      refine Walk.bind (wk_assertDynamic ctx hu) ?_
      intro _ hns
      unfold Frame.State.subtractBalance
      cases hb : u.world.subtractBalance ctx.recipient _ with
      | none => trivial
      | some w =>
        simp only [Option.map]
        have hw : WK R (u.withWorld w) := wkG_subtractBalance hR hns hu hb
        split
        · exact selfdestructRefund_wk
            (wkG_setBalance hR hns (wkG_creditBeneficiary hR hns hw _ _ _) _ _) _ _ _
        · exact wkG_creditBeneficiary hR hns hw _ _ _
  | some state =>
    simp only [HaltOp.step, hs]
    apply catchHalt_wk
    refine Walk.bind (wk_assertDynamic ctx h) ?_
    intro _ hns
    refine Walk.bind (wk_liftMachineValue h _) ?_
    rintro ⟨donee, t⟩ ht
    refine Walk.bind (Walk.assert (H := WK R) ht) ?_
    intro _ _
    split <;> refine Walk.bind (wk_liftMachine (by exact ht) _) ?_ <;>
      intro u hu <;> refine Walk.bind (wk_liftMachine hu _) ?_ <;> intro v hv
    all_goals
      unfold Frame.State.subtractBalance
      cases hb : v.world.subtractBalance ctx.recipient _ with
      | none => trivial
      | some w =>
        simp only [Option.map]
        have hw : WK R (v.withWorld w) := wkG_subtractBalance hR hns hv hb
        unfold Frame.State.emitTransferLog
        repeat' split
        all_goals exact wkG_addBalance hR hns hw _ _

theorem HaltOp.run_wkG (ctx : CallContext) (hR : ClosedG R ctx) {s : Frame.State} (hs : WK R s)
    (op : Jaune.HaltOp) {e : Frame.Exit} (h : HaltOp.step ctx s op = .ok e) : WK R e.state := by
  suffices hp : ExitWK R (HaltOp.step ctx s op) by rw [h] at hp; exact hp
  cases op with
  | stop => exact hs
  | selfdestruct => exact selfdestruct_wkG _ hR hs
  | revert | return_ => apply catchHalt_wk; wkg_walk


theorem NextOp.step_wkG {r : Frame.Running} (hR : ClosedG R r.context) (h : WK R r.state)
    (op : Jaune.NextOp) : StepWK R (NextOp.step r op) := by
  cases op with
  | plain p => exact Step.ofHalt_wk (Family.run_wkG (PlainOp.family p) (x := ⟨r.pc, r.context, r.state⟩) hR h)
  | message m => exact MessageOp.Outcome.toStep_wk (MessageOp.step_wkg _ hR.toNonce _ h m)
  | push xs _ => exact Step.ofHalt_wk (Family.run_wkG _ hR h)
  | dupn imm | swapn imm | exchange imm => exact Step.ofHalt_wk (Family.run_wkG _ hR h)

/-- **The step walk.** Every outcome of a step satisfies `R`, for `R` closed under the frame's
writes. -/
theorem step_wkG {r : Frame.Running} (hR : ClosedG R r.context) (h : WK R r.state) {out : Step}
    (hs : step r = .ok out) : StepWK R out := by
  unfold step at hs
  split at hs
  · cases hs; exact h
  · cases hs; exact NextOp.step_wkG hR h _
  · rename_i j _
    have hj := JumpOp.runCore_wk r.pc r.context h j
    unfold JumpOp.step at hs
    split at hs
    · rename_i p he; rw [he] at hj; cases hs; cases p; exact hj
    · rename_i pc s he; rw [he] at hj; cases hs; exact hj
  · rename_i op _
    cases he : HaltOp.step r.context r.state op with
    | error f => rw [he] at hs; cases hs
    | ok exit => rw [he] at hs; cases hs; exact HaltOp.run_wkG _ hR h op he

end StepG


/-! ## Protection grows across a step -/

/-- The walk relation: protection grows from `w₀`. -/
def ProtRel (w₀ : World) (st : State) (_τ : TransientStorage) : Prop :=
  ∀ a, ((w₀.state.get a).nonce ≠ 0 → (st.get a).nonce ≠ 0) ∧ (w₀.state.Protected a → st.Protected a)

theorem protRel_iff {w₀ : World} {s : Frame.State} : WK (ProtRel w₀) s ↔ Protects w₀ s.world := Iff.rfl

/-- Protection grows from one account to another. -/
def AcctGrows (x y : Account) : Prop :=
  (x.nonce ≠ 0 → y.nonce ≠ 0) ∧ (x.nonce ≠ 0 ∨ x.code.size ≠ 0 → y.nonce ≠ 0 ∨ y.code.size ≠ 0)

theorem AcctGrows.of_eq {x y : Account} (hn : y.nonce = x.nonce) (hc : y.code = x.code) : AcctGrows x y :=
  ⟨fun h => hn ▸ h, fun h => by rw [hn, hc]; exact h⟩

theorem protRel_step {w₀ : World} {st st' : State} {τ τ' : TransientStorage} (h : ProtRel w₀ st τ)
    (hg : ∀ a, AcctGrows (st.get a) (st'.get a)) : ProtRel w₀ st' τ' :=
  fun a => ⟨fun hn => (hg a).1 ((h a).1 hn), fun hp => (hg a).2 ((h a).2 hp)⟩

theorem protRel_closed (w₀ : World) (ctx : CallContext) : ClosedG (ProtRel w₀) ctx where
  storage _ st τ k v h := protRel_step h fun a => by
    by_cases ha : ctx.recipient = a
    · subst ha; rw [State.setStorageValue_get_self]; exact AcctGrows.of_eq rfl rfl
    · rw [State.setStorageValue_get_ne _ ha]; exact AcctGrows.of_eq rfl rfl
  transient _ st τ k v h := h
  nonce _ st τ h hg := protRel_step h fun a => by
    by_cases ha : ctx.recipient = a
    · subst ha
      rw [State.incrementNonce_get_self hg]
      have h1 := UInt64.add_one_ne_zero hg
      exact ⟨fun _ => h1, fun _ => .inl h1⟩
    · rw [show (st.incrementNonce ctx.recipient).get a = st.get a from State.get_writeAccount_ne _ _ ha _]
      exact AcctGrows.of_eq rfl rfl
  balance _ st τ b v h := protRel_step h fun a => by
    by_cases hp : st.Protected a
    · obtain ⟨-, hc, hn⟩ := State.setBalance_get_protected hp b v
      exact AcctGrows.of_eq hn hc
    · exact ⟨fun hn => absurd (.inl hn) hp, fun h' => absurd h' hp⟩
  present _ st τ b v h := protRel_step h fun a => by
    by_cases hb : b = a
    · subst hb; rw [State.get_setPresent_self]; exact AcctGrows.of_eq rfl rfl
    · rw [State.get_setPresent_ne _ hb]; exact AcctGrows.of_eq rfl rfl

/-! ## A creation child's checkpoint: the new address's nonce is below `UInt64.max` -/

/-- What a message operation's spawn satisfies, for the creation nonce walk. -/
def CreateNoncePost : MessageOp.Outcome → Prop
  | .done _ => True
  | .spawn f _ => f.message.kind = .create →
      (f.checkpoint.world.state.get f.message.context.recipient).nonce ≠ UInt64.max

theorem createNonce_ofExcept {x : Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (hx : Walk (fun _ => True) CreateNoncePost x) : CreateNoncePost (MessageOp.Outcome.ofExcept x) := by
  cases x with
  | error p => trivial
  | ok o => exact hx

theorem zero_ne_max : (0 : UInt64) ≠ UInt64.max := by decide

theorem prepareCall_nonce (ctx : CallContext) (s : Frame.State) (gas : Nat) (value : U256)
    (caller target codeAddress : Address) (transfersValue isStaticcall : Bool)
    (inputIndex inputSize outputIndex outputSize : Nat) (code : ByteArray) (disablePrecompiles : Bool) :
    CreateNoncePost (prepareCall.step ctx s gas value caller target codeAddress transfersValue
      isStaticcall inputIndex inputSize outputIndex outputSize code disablePrecompiles) := by
  unfold prepareCall.step
  split
  · apply createNonce_ofExcept
    exact walkAny' fun _ => trivial
  · intro hk; cases hk

theorem prepareCallAmsterdam_nonce (ctx : CallContext) (state : StateGasRules)
    (s : Frame.State) (gas reservoir : Nat) (value : U256) (caller target codeAddress : Address)
    (transfersValue isStaticcall : Bool) (inputIndex inputSize outputIndex outputSize : Nat)
    (code : ByteArray) (disablePrecompiles newAccountCharged insufficientBalance : Bool) :
    CreateNoncePost (prepareCallAmsterdam.step ctx state
      s gas reservoir value caller target codeAddress transfersValue isStaticcall inputIndex
      inputSize outputIndex outputSize code disablePrecompiles newAccountCharged insufficientBalance) := by
  unfold prepareCallAmsterdam.step
  split
  · apply createNonce_ofExcept
    exact walkAny' fun _ => trivial
  · intro hk; cases hk

theorem prepareCreate_nonce (ctx : CallContext) (s : Frame.State) (endowment : U256)
    (address : Address) (offset size : Nat) :
    CreateNoncePost (prepareCreate.step ctx s endowment address offset size) := by
  unfold prepareCreate.step
  apply createNonce_ofExcept
  refine walkAny' fun _ => ?_
  refine walkAny' fun _ => ?_
  dsimp only
  split
  · exact walkAny' fun _ => trivial
  · split
    · exact walkAny' fun _ => trivial
    · rename_i hc
      intro _
      rw [not_or, not_not, not_not] at hc
      exact fun he => zero_ne_max ((Eq.symm hc.1).trans he)

theorem prepareCreateAmsterdam_nonce (ctx : CallContext) (rules : StateGasRules)
    (s : Frame.State) (endowment : U256) (address : Address) (offset size : Nat) :
    CreateNoncePost (prepareCreateAmsterdam.step ctx rules s endowment address offset size) := by
  have tail : ∀ t u : Frame.State, u.world = t.world →
      ¬ ((t.account address).nonce ≠ 0 ∨ (t.account address).code.size ≠ 0) →
      ((u.incrementNonce ctx.recipient).world.state.get address).nonce ≠ UInt64.max := by
    intro t u hu hc
    show ((Jaune.State.incrementNonce u.world.state ctx.recipient).get address).nonce ≠ UInt64.max
    rw [hu]
    rw [not_or, not_not, not_not] at hc
    have h0 : (t.world.state.get address).nonce = 0 := hc.1
    by_cases he : address = ctx.recipient
    · rw [he] at h0 ⊢
      rw [State.incrementNonce_get_self (by rw [h0]; exact zero_ne_max)]
      show (t.world.state.get ctx.recipient).nonce + 1 ≠ UInt64.max
      rw [h0]
      decide
    · rw [show (Jaune.State.incrementNonce t.world.state ctx.recipient).get address =
        t.world.state.get address from State.get_writeAccount_ne _ _ (Ne.symm he) _, h0]
      exact zero_ne_max
  unfold prepareCreateAmsterdam.step
  apply createNonce_ofExcept
  dsimp only
  split
  · exact walkAny' fun _ => trivial
  · have jp : ∀ u : Frame.State, Walk (fun _ => True) CreateNoncePost
        (match u.withholdCreateGas with
        | (createGas, s_2) =>
          if (s_2.account address).nonce ≠ 0 ∨ (s_2.account address).code.size ≠ 0 then do
            let s ← Frame.State.push 0 (s_2.incrementNonce ctx.recipient)
            pure (MessageOp.Outcome.done (Except.ok s))
          else
            match s_2.drainStateGasReservoir with
            | (reservoir, s_3) =>
              pure (MessageOp.Outcome.spawn
                { message := { createMessage ctx createGas endowment address
                    (s.memory.data.sliceD offset size 0) with stateGasGrant := reservoir },
                  checkpoint := s_3.incrementNonce ctx.recipient }
                ⟨.create address, decide (((Frame.State.recordAccountRead ctx.block.rules address
                  ((Frame.State.recordAccountRead ctx.block.rules ctx.recipient
                    (s.withReturnData [])).addAccessedAddress address)).account address).isEmpty)⟩)) := by
      intro u
      split
      split
      · exact walkAny' fun _ => trivial
      · rename_i hc
        split
        rename_i hd
        intro _
        exact tail _ _ (congrArg (fun p : Nat × Frame.State => p.2.world) hd).symm hc
    split
    · exact walkAny' fun u => jp u
    · exact walkAny' fun u => jp u

local macro "nonce_walk" : tactic => `(tactic| repeat' (first
  | (with_reducible apply walkAny'; intro a; try (guard_hyp a : _ × _; rcases a with ⟨_, _⟩); try dsimp only)
  | (exact prepareCall_nonce ..)
  | (exact prepareCallAmsterdam_nonce ..)
  | (exact prepareCreate_nonce ..)
  | (exact prepareCreateAmsterdam_nonce ..)
  | (with_reducible apply createNonce_ofExcept)
  | (exact (trivial : True))
  | trivial
  | split))

theorem MessageOp.step_createNonce (ctx : CallContext) (s : Frame.State) (op : Jaune.MessageOp) :
    CreateNoncePost (MessageOp.step ctx s op) := by
  cases op <;> simp only [MessageOp.step]
  all_goals nonce_walk

theorem create_nonce {r : Frame.Running} {child : Frame} {p : Pending} {pc : Nat}
    (hs : step r = .ok (.spawn child p pc)) (hk : child.message.kind = .create) :
    (child.checkpoint.world.state.get child.message.context.recipient).nonce ≠ UInt64.max := by
  obtain ⟨x, hx⟩ := step_spawn_message hs
  have h := MessageOp.step_createNonce r.context r.state x
  rw [hx] at h
  exact h hk

/-- **A step grows protection.** -/
theorem step_protects : StepProtectsStatement := by
  intro r out hs
  have h := step_wkG (R := ProtRel r.state.world) (protRel_closed _ _) (fun _ => ⟨id, id⟩) hs
  cases out with
  | next pc s => exact h
  | exit e => exact h
  | spawn child p pc => exact ⟨h, create_nonce hs⟩


/-! ## Protection grows across entry, settlement and a run -/

namespace Protects

theorem refl (w : World) : Protects w w := fun _ => ⟨id, id⟩

theorem trans {w₁ w₂ w₃ : World} (h₁ : Protects w₁ w₂) (h₂ : Protects w₂ w₃) : Protects w₁ w₃ :=
  fun a => ⟨fun h => (h₂ a).1 ((h₁ a).1 h), fun h => (h₂ a).2 ((h₁ a).2 h)⟩

theorem of_get {w w' : World} (h : ∀ a, AcctGrows (w.state.get a) (w'.state.get a)) : Protects w w' :=
  fun a => ⟨(h a).1, (h a).2⟩

theorem of_protectedKept {w w' : World} (h : ProtectedKept w w') : Protects w w' :=
  fun a => ⟨fun hn => by rw [((h.2 a (.inl hn)).2.2)]; exact hn,
    fun hp => by
      have hk := h.2 a hp
      unfold State.Protected
      rw [hk.2.1, hk.2.2]
      exact hp⟩

end Protects

theorem State.setStorage_get_self (w : State) (a : Address) (s : Storage) :
    (w.setStorage a s).get a = {w.get a with storage := s} := by
  rw [State.setStorage, State.writeAccount_keepIfPresent_eq]
  split
  · exact State.get_setPresent_self _ _ _
  · exact State.get_set_self _ _ _

/-- **A creation's set-up** at an address whose nonce is below `UInt64.max` grows protection and
leaves the address a nonzero nonce. -/
theorem createSetUp_protects {w : World} {b : Address} (h : (w.state.get b).nonce ≠ UInt64.max) :
    Protects w (w.createSetUp b) ∧ ((w.createSetUp b).state.get b).nonce ≠ 0 := by
  have hs : ((w.state.setStorage b .empty).get b).nonce ≠ UInt64.max := by
    rw [State.setStorage_get_self]; exact h
  have hself : ((w.createSetUp b).state.get b) =
      { (w.state.setStorage b .empty).get b with nonce := ((w.state.setStorage b .empty).get b).nonce + 1 } :=
    State.incrementNonce_get_self hs
  have hnz : ((w.createSetUp b).state.get b).nonce ≠ 0 := by
    rw [hself]; exact UInt64.add_one_ne_zero hs
  refine ⟨Protects.of_get fun a => ?_, hnz⟩
  by_cases ha : b = a
  · subst ha
    exact ⟨fun _ => hnz, fun _ => .inl hnz⟩
  · have hg : (w.createSetUp b).state.get a = w.state.get a :=
      (State.get_writeAccount_ne _ _ ha _).trans (State.get_writeAccount_ne _ _ ha _)
    rw [hg]
    exact AcctGrows.of_eq rfl rfl

/-- **Settlement grows protection.** -/
theorem settle_protects : SettleProtectsStatement := by
  intro f e out gas meters w sub trail h hnz
  cases e with
  | reverted o st => simp only [settle] at h; cases h
  | halted r st => simp only [settle] at h; cases h
  | finished o st =>
    simp only [settle] at h
    split at h
    · cases h
      exact Protects.refl _
    · rename_i hk
      unfold depositCode at h
      cases hd : chargeDeposit f.message.context.block.rules o
          (Frame.State.recordTouch f.message.context.block.rules true f.message.context.recipient st) with
      | error p => rw [hd] at h; rcases p with ⟨_, _⟩; cases h
      | ok t =>
        rw [hd] at h
        cases h
        have ht := chargeDeposit_world hd
        have hn : (t.world.state.get f.message.context.recipient).nonce ≠ 0 := by
          rw [ht]; exact hnz hk
        refine Protects.of_get fun a => ?_
        show AcctGrows (st.world.state.get a) ((t.world.state.setCode f.message.context.recipient _).get a)
        have hst : st.world = t.world := by rw [ht]; rfl
        rw [hst]
        by_cases ha : f.message.context.recipient = a
        · subst ha
          rw [State.setCode, State.get_writeAccount_erase_nonce _ _ (fun ac => {ac with code := ⟨⟨out⟩⟩}) hn]
          exact ⟨fun _ => hn, fun _ => .inl hn⟩
        · rw [State.setCode, State.get_writeAccount_ne _ _ ha _]
          exact AcctGrows.of_eq rfl rfl

/-- **Entry grows protection.** -/
theorem enter_protects : EnterProtectsStatement := by
  intro f hmax
  have hent : Protects f.checkpoint.world f.enteredWorld ∧
      (f.message.kind = .create → (f.enteredWorld.state.get f.message.context.recipient).nonce ≠ 0) := by
    unfold Frame.enteredWorld
    split
    · rename_i hc
      exact ⟨Protects.refl _, fun hk => by rw [hc] at hk; cases hk⟩
    · rename_i hc
      exact ⟨(createSetUp_protects (hmax hc)).1, fun _ => (createSetUp_protects (hmax hc)).2⟩
  unfold enter enterWith
  dsimp only
  split
  · exact ⟨fun _ h => (nomatch h), fun _ _ _ _ _ _ h => (nomatch h)⟩
  · rename_i world hw
    have hpt := Protects.of_protectedKept (transfer_protectedKept hw)
    have hkw := hent.1.trans hpt
    have hnz : f.message.kind = .create → (world.state.get f.message.context.recipient).nonce ≠ 0 :=
      fun hk => ((hpt f.message.context.recipient).1 (hent.2 hk))
    refine ⟨?_, ?_⟩
    · intro cr hcr
      split at hcr
      · split at hcr
        · cases hcr
        · cases hcr; exact ⟨hkw, hnz⟩
      · cases hcr; exact ⟨hkw, hnz⟩
    · intro out gas meters w sub trail hd
      split at hd
      · split at hd
        · rename_i b _ _
          cases he : runPrecompile (Frame.entered f f.startState world) b with
          | error fault => rw [he] at hd; cases hd
          | ok e =>
            rw [he] at hd
            have hew := runPrecompile_world b he
            simp only [Frame.Entry.done.injEq] at hd
            have hs := settle_protects f e out gas meters w sub trail hd (fun hk => by
              rw [hew]; exact hnz hk)
            rw [hew] at hs
            exact hkw.trans hs
        · cases hd
      · cases hd

/-- After a child's result, the caller resumes on a world that grows protection from the site. -/
theorem afterWorld_protects {w₀ : World} {cp : Frame.State} (h0 : Protects w₀ cp.world) {res : Frame.Result}
    (hres : ∀ o g m w sub tr, res = .success o g m w sub tr → Protects cp.world w) :
    Protects w₀ (afterWorld cp res) := by
  cases res with
  | success o g m w sub tr => exact h0.trans (hres o g m w sub tr rfl)
  | revert => exact h0
  | halt => exact h0

/-- A child that ran code and succeeded did so on a world that grows protection from its
checkpoint. -/
theorem ran_success_protects {child : Frame} {cr : Frame.Running} {raw : Except Fault Frame.Exit}
    (hmax : child.message.kind = .create →
      (child.checkpoint.world.state.get child.message.context.recipient).nonce ≠ UInt64.max)
    (he : enter child = .run cr) (hrun : ∀ e, raw = .ok e → Protects cr.state.world e.state.world) :
    ∀ o g m w sub tr, raw >>= settle child = .ok (.success o g m w sub tr) →
      Protects child.checkpoint.world w := by
  intro o g m w sub tr hres
  obtain ⟨e', hraw, hsettle⟩ := Except.bind_eq_ok hres
  obtain ⟨hcp, hnz⟩ := (enter_protects child hmax).1 cr he
  have hce := hrun e' hraw
  exact hcp.trans (hce.trans (settle_protects child e' o g m w sub tr hsettle fun hk =>
    (hce _).1 (hnz hk)))

/-- **A frame run grows protection.** -/
theorem run_protects : RunProtectsStatement := by
  suffices aux : ∀ {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e) (out : Except Fault Frame.Exit),
      e = .exit out → ∀ x, out = .ok x → Protects r.state.world x.state.world by
    intro r out t x hx
    exact aux t out rfl x hx
  intro r e t
  induction t with
  | stop => intro out h; cases h
  | @halt r o hs =>
    intro out h x hx
    cases h
    subst hx
    exact step_protects r (.exit x) hs
  | @next r pc st e hs rest ih =>
    intro out h x hx
    exact (step_protects r (.next pc st) hs).trans (ih out h x hx)
  | @callDone r child pending pc result st e hs he hres rest ih =>
    intro out h x hx
    obtain ⟨hcp, hmax⟩ := step_protects r (.spawn child pending pc) hs
    obtain ⟨res, rfl, hw⟩ := resumeCaller_ok_world hres
    have hmid : Protects r.state.world st.world := by
      rw [hw]
      exact afterWorld_protects hcp fun o g m w sub tr hr => by
        subst hr; exact (enter_protects child hmax).2 o g m w sub tr he
    exact hmid.trans (ih out h x hx)
  | @callRan r child pending pc cr raw st e hs he run hres rest ihc ih =>
    intro out h x hx
    obtain ⟨hcp, hmax⟩ := step_protects r (.spawn child pending pc) hs
    obtain ⟨res, hres', hw⟩ := resumeCaller_ok_world hres
    have hmid : Protects r.state.world st.world := by
      rw [hw]
      exact afterWorld_protects hcp fun o g m w sub tr hr => by
        subst hr
        exact ran_success_protects hmax he (fun e' he' => ihc _ rfl e' he') o g m w sub tr hres'
    exact hmid.trans (ih out h x hx)
  | @callDoneEnd r child pending pc result o hs he hres =>
    intro out h x hx
    cases h
    subst hx
    obtain ⟨hcp, hmax⟩ := step_protects r (.spawn child pending pc) hs
    obtain ⟨res, rfl, hw⟩ := resumeCaller_error_world hres
    rw [hw]
    exact afterWorld_protects hcp fun o g m w sub tr hr => by
      subst hr; exact (enter_protects child hmax).2 o g m w sub tr he
  | @callRanEnd r child pending pc cr raw o hs he run hres ihc =>
    intro out h x hx
    cases h
    subst hx
    obtain ⟨hcp, hmax⟩ := step_protects r (.spawn child pending pc) hs
    obtain ⟨res, hres', hw⟩ := resumeCaller_error_world hres
    rw [hw]
    exact afterWorld_protects hcp fun o g m w sub tr hr => by
      subst hr
      exact ran_success_protects hmax he (fun e' he' => ihc _ rfl e' he') o g m w sub tr hres'


/-! ## The recipient invariant in a run -/

/-- The caller resumes, after any child, on a world that grows protection from the site. -/
theorem resumed_protects {r : Frame.Running} {child : Frame} {p : Pending} {pc : Nat}
    (hs : step r = .ok (.spawn child p pc)) {res : Except Fault Frame.Result}
    (hrun : enter child = .done res ∨
      ∃ (cr : Frame.Running) (raw : Except Fault Frame.Exit), Nonempty (Frame.Run cr (.exit raw)) ∧
        enter child = .run cr ∧ res = raw >>= settle child)
    {st : Frame.State} (hres : resumeCaller r.context.block.rules child p res = .ok st) :
    Protects r.state.world st.world := by
  obtain ⟨hcp, hmax⟩ := step_protects r (.spawn child p pc) hs
  obtain ⟨x, hx, hw⟩ := resumeCaller_ok_world hres
  rw [hw]
  refine afterWorld_protects hcp fun o g m w sub tr hr => ?_
  subst hr
  rcases hrun with hd | ⟨cr, raw, ⟨t⟩, he, hraw⟩
  · subst hx; exact (enter_protects child hmax).2 o g m w sub tr hd
  · rw [hx] at hraw
    exact ran_success_protects hmax he (fun e he' => run_protects cr raw t e he') o g m w sub tr hraw.symm

/-- `RecipientOK` passes to the next frame state when protection grows. -/
theorem recipientOK_next {r : Frame.Running} {pc : Nat} {st : Frame.State} (h : RecipientOK r)
    (hk : Protects r.state.world st.world) : RecipientOK ⟨pc, r.context, st⟩ :=
  h.elim .inl fun hp => .inr ((hk _).2 hp)

/-- A spawning frame satisfying `RecipientOK` has a protected recipient at its site. -/
theorem spawner_protected {r : Frame.Running} {child : Frame} {p : Pending} {pc : Nat}
    (hs : step r = .ok (.spawn child p pc)) (h : RecipientOK r) :
    r.state.world.state.Protected r.context.recipient :=
  h.elim (fun h0 => absurd h0 (spawn_runs_code r child p pc hs)) id

/-- **A child that runs code starts as `RecipientOK` asks.** -/
theorem child_recipientOK {r : Frame.Running} {child : Frame} {p : Pending} {pc : Nat}
    (hs : step r = .ok (.spawn child p pc)) (h : RecipientOK r) {cr : Frame.Running}
    (he : enter child = .run cr) : RecipientOK cr := by
  obtain ⟨hcp, hmax⟩ := step_protects r (.spawn child p pc) hs
  obtain ⟨hent, hnz⟩ := (enter_protects child hmax).1 cr he
  have hctx := Frame.enter_run_context he
  unfold RecipientOK
  rw [hctx]
  by_cases h0 : child.message.context.code.size = 0
  · exact .inl h0
  · right
    cases hk : child.message.kind with
    | create => exact .inl (hnz hk)
    | call =>
      rcases spawn_code r child p pc hs hk h0 with hp | ⟨hrec, -⟩
      · exact (hent _).2 hp
      · rw [hrec]
        exact (hent _).2 ((hcp _).2 (spawner_protected hs h))

theorem eventsFrom_recipientOK {r : Frame.Running} {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out))
    (path : List Nat) (kept fs : Bool) (enc : List CallContext) (counter : Nat) (h : RecipientOK r) :
    ∀ v, Frame.Run.Event.visit v ∈ Frame.Run.eventsFrom t path kept fs enc counter → RecipientOK v.node.start := by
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
    · exact eventsFrom_recipientOK rest _ _ _ _ _ (recipientOK_next h (step_protects _ (.next _ _) hs)) v hv
  | callDone hs he hr rest =>
    rw [Frame.Run.eventsFrom] at hv
    rcases List.mem_cons.mp hv with hv | hv
    · cases hv; exact h
    · exact eventsFrom_recipientOK rest _ _ _ _ _ (recipientOK_next h (resumed_protects hs (.inl he) hr)) v hv
  | callRan hs he child hr rest =>
    rw [Frame.Run.eventsFrom] at hv
    rcases List.mem_cons.mp hv with hv | hv
    · cases hv; exact h
    · rcases List.mem_append.mp hv with hv | hv
      · exact eventsFrom_recipientOK child _ _ _ _ _ (child_recipientOK hs h he) v hv
      · rcases List.mem_cons.mp hv with hv | hv
        · cases hv
        · exact eventsFrom_recipientOK rest _ _ _ _ _
            (recipientOK_next h (resumed_protects hs (.inr ⟨_, _, ⟨child⟩, he, rfl⟩) hr)) v hv
  | callRanEnd hs he child hr =>
    rw [Frame.Run.eventsFrom] at hv
    rcases List.mem_cons.mp hv with hv | hv
    · cases hv; exact h
    · rcases List.mem_append.mp hv with hv | hv
      · exact eventsFrom_recipientOK child _ _ _ _ _ (child_recipientOK hs h he) v hv
      · simp only [List.mem_singleton, reduceCtorEq] at hv
termination_by sizeOf t

/-- **In a run.** -/
theorem visits_recipientOK : VisitsRecipientStatement := by
  intro r out t h v hv
  obtain ⟨e, he, hx⟩ := List.mem_filterMap.mp hv
  cases e with
  | exit _ => cases hx
  | visit w =>
    cases hx
    exact eventsFrom_recipientOK t _ _ _ _ _ h _ he


/-! ## The recipient invariant at top level -/

/-- A top-level input whose call runs its recipient's own code (a transaction's and a system
call's input, before preparation). -/
def InputCodeOK (input : TopLevel.Input) : Prop :=
  input.message.kind = .call → input.message.codeAddress = some input.message.context.recipient ∧
    input.message.context.code = input.checkpoint.world.state.getCode input.message.context.recipient

/-- What a prepared top-level message's root needs: a call's code is empty or its recipient
protected, a creation's new address has a nonce below `UInt64.max`. -/
def TopStartOK (m : Message) (cp : Frame.State) : Prop :=
  (m.kind = .call → m.context.code.size = 0 ∨ cp.world.state.Protected m.context.recipient) ∧
    (m.kind = .create → (cp.world.state.get m.context.recipient).nonce ≠ UInt64.max)

theorem applyAuthorizations_code {input input' : TopLevel.Input} {refund : Nat}
    (h : TopLevel.applyAuthorizations input = .ok (input', refund))
    (hca : input.message.codeAddress = some input.message.context.recipient)
    (hc : input.message.context.code = input.checkpoint.world.state.getCode input.message.context.recipient) :
    input'.message.context.recipient = input.message.context.recipient ∧
      input'.message.context.code = input'.checkpoint.world.state.getCode input'.message.context.recipient := by
  unfold TopLevel.applyAuthorizations at h
  split at h
  · cases h; exact ⟨rfl, hc⟩
  · obtain ⟨⟨mid, rmid⟩, hloop, hrest⟩ := Except.bind_eq_ok h
    have hm := authorizationLoop_message hloop
    dsimp only at hrest
    split at hrest
    · cases hrest
    · rename_i address had
      cases hrest
      rw [hm, hca] at had
      cases had
      refine ⟨?_, ?_⟩
      · show mid.message.context.recipient = _
        rw [hm]
      · show _ = mid.checkpoint.world.state.getCode mid.message.context.recipient
        rw [hm]

theorem prepareWithoutStateGas_ok {input : TopLevel.Input} {m : Message} {cp : Frame.State} {refund : Nat}
    (h : TopLevel.prepareWithoutStateGas input = .ok (.frame m cp refund)) (hin : InputCodeOK input) :
    TopStartOK m cp := by
  unfold TopLevel.prepareWithoutStateGas at h
  split at h
  · rename_i hcr
    split at h
    · cases h
    · rename_i hc
      cases h
      refine ⟨fun hk => (by rw [hcr] at hk; cases hk), fun _ => ?_⟩
      intro hmax
      apply hc
      have hg : input.checkpoint.world.state.getNonce input.message.context.recipient > 0 := by
        show (0 : UInt64) < (input.checkpoint.world.state.get input.message.context.recipient).nonce
        rw [hmax]
        decide
      unfold accountHasCodeOrNonce
      simp only [hg, decide_true, Bool.true_or]
  · rename_i hcall
    obtain ⟨hca, hcode⟩ := hin hcall
    obtain ⟨⟨i2, r2⟩, happ, hrest⟩ := Except.bind_eq_ok h
    cases hrest
    obtain ⟨-, hc2⟩ := applyAuthorizations_code happ hca hcode
    have hk2 := applyAuthorizations_kind happ
    unfold TopLevel.resolveCodeDelegation
    dsimp only
    split
    · refine ⟨fun _ => ?_, fun hk => by rw [hk2, hcall] at hk; cases hk⟩
      by_cases h0 : i2.message.context.code.size = 0
      · exact .inl h0
      · right; right; rw [hc2] at h0; exact h0
    · rename_i d hd
      refine ⟨fun _ => ?_, fun hk => ?_⟩
      swap
      · have hk' : i2.message.kind = .create := hk
        rw [hk2, hcall] at hk'
        cases hk'
      right; right
      show (i2.checkpoint.world.state.get i2.message.context.recipient).code.size ≠ 0
      have hs : i2.message.context.code.size ≠ 0 := by
        unfold ForkRules.delegatedCodeAddress at hd
        split at hd
        · exact delegated_size hd
        · cases hd
      rw [hc2] at hs
      exact hs

theorem preparationCharge_chargeGas_world {s s' : Frame.State} {c : Nat}
    (h : TopLevel.preparationCharge (s.chargeGas c) = .ok s') : s'.world = s.world := by
  unfold TopLevel.preparationCharge Frame.State.chargeGas Frame.State.liftMachine at h
  split at h
  · cases h
  · cases h; rfl

theorem completeDelegation_withTrail_world (t : Frame.State) (b : Bool) (a : Address) (tr : Trail) :
    ((completeDelegationAccess t b a).2.withTrail tr).world = t.world := by
  cases b <;> rfl

theorem dispatchAmsterdam_ok {rules : StateGasRules} {msg msg' : Message} {s s' : Frame.State}
    (h : TopLevel.dispatchAmsterdam rules msg s = .ok (msg', s')) : TopStartOK msg' s' := by
  refine ⟨fun hk => ?_, fun hk => ?_⟩
  · unfold TopLevel.dispatchAmsterdam at h
    dsimp only at h
    split at h
    · rename_i hcr
      have hm : msg' = msg := by
        split at h
        · cases h
        · split at h
          · obtain ⟨_, _, h⟩ := Except.bind_eq_ok h; cases h; rfl
          · obtain ⟨_, _, h⟩ := Except.bind_eq_ok h; cases h; rfl
      rw [hm, hcr] at hk; cases hk
    · have key : ∀ (x : Except (TopLevel.PreparationFailure × Frame.State) Frame.State),
          (x >>= fun s => TopLevel.resolveAmsterdamCall msg s) = .ok (msg', s') →
          msg'.context.code.size = 0 ∨ s'.world.state.Protected msg'.context.recipient := by
        intro x hb
        obtain ⟨s1, -, hres⟩ := Except.bind_eq_ok hb
        unfold TopLevel.resolveAmsterdamCall at hres
        obtain ⟨s2, hs2, hres2⟩ := Except.bind_eq_ok hres
        cases hres2
        have hw2 := preparationCharge_chargeGas_world hs2
        by_cases h0 : (completeDelegationAccess s2
            (ForkRules.delegationCost msg.context.block.rules s1 msg.context.recipient).1
            (ForkRules.delegationCost msg.context.block.rules s1 msg.context.recipient).2.1).1.size = 0
        · exact .inl h0
        · right
          have hp := completeDelegation_code (W := s1.world.state) (s := s1) (s' := s2) rfl
            (by unfold WK StateIs; rw [hw2]) h0
          show (Frame.State.recordAccountRead _ _ (completeDelegationAccess s2 _ _).2).world.state.Protected _
          rw [completeDelegation_withTrail_world, hw2]
          exact hp
      split at h
      · exact key _ h
      · exact key _ h
  · unfold TopLevel.dispatchAmsterdam at h
    have hf := dispatch_create_fresh (by unfold TopLevel.dispatchAmsterdam; exact h) hk
    intro hmax
    unfold accountHasCodeOrNonce at hf
    have hg : s'.world.state.getNonce msg'.context.recipient > 0 := by
      show (0 : UInt64) < (s'.world.state.get msg'.context.recipient).nonce
      rw [hmax]; decide
    simp only [hg, decide_true, Bool.true_or, reduceCtorEq] at hf

/-- **A prepared top-level message starts as its root needs.** -/
theorem prepare_ok {input : TopLevel.Input} {m : Message} {cp : Frame.State} {refund : Nat}
    (h : TopLevel.prepare input = .ok (.frame m cp refund)) (hin : InputCodeOK input) :
    TopStartOK m cp := by
  unfold TopLevel.prepare at h
  split at h
  · exact prepareWithoutStateGas_ok h hin
  · split at h
    · rename_i msg st hframe
      cases h
      unfold TopLevel.prepareAmsterdamFrame at hframe
      dsimp only at hframe
      split at hframe
      all_goals
        obtain ⟨s0, -, hdisp⟩ := Except.bind_eq_ok hframe
        exact dispatchAmsterdam_ok hdisp
    · cases h
    · cases h

/-- **A root entered from a prepared message starts as `RecipientOK` asks.** -/
theorem enterWith_recipientOK {m : Message} {cp start : Frame.State} {r : Frame.Running}
    (hok : TopStartOK m cp) (he : enterWith ⟨m, cp⟩ start = .run r) : RecipientOK r := by
  obtain ⟨-, hctx, -⟩ := Frame.enterWith_run he
  have hw : ∃ world, m.transfer (Frame.enteredWorld ⟨m, cp⟩) = .ok world ∧ r.state.world = world := by
    unfold enterWith at he
    rcases ht : m.transfer (Frame.enteredWorld ⟨m, cp⟩) with fault | world <;> simp only [ht] at he
    · cases he
    · refine ⟨world, rfl, ?_⟩
      rcases hc : m.codeAddress with _ | address <;> simp only [hc] at he
      · cases he; rfl
      · split at he
        · cases he
        · cases he; rfl
  obtain ⟨world, ht, hrw⟩ := hw
  have hpt := Protects.of_protectedKept (transfer_protectedKept ht)
  unfold RecipientOK
  rw [hctx, hrw]
  cases hk : m.kind with
  | call =>
    have hent : Frame.enteredWorld ⟨m, cp⟩ = cp.world := by
      unfold Frame.enteredWorld; dsimp only; rw [hk]
    rcases hok.1 hk with h0 | hp
    · exact .inl h0
    · rw [hent] at hpt; exact .inr ((hpt _).2 hp)
  | create =>
    have hent : Frame.enteredWorld ⟨m, cp⟩ = cp.world.createSetUp m.context.recipient := by
      unfold Frame.enteredWorld; dsimp only; rw [hk]
    rw [hent] at hpt
    exact .inr (.inl ((hpt _).1 (createSetUp_protects (hok.2 hk)).2))

/-- A top-level run's root starts as `RecipientOK` asks. -/
theorem run_root_recipientOK {input : TopLevel.Input} {run : TopLevel.Result} {root : TopLevel.Execution}
    (accepted : TopLevel.run input = .ok run) (entry : run.execution? = some root) (hin : InputCodeOK input) :
    RecipientOK root.running := by
  unfold TopLevel.run at accepted
  obtain ⟨prepared, hp, accepted⟩ := Except.bind_eq_ok accepted
  cases prepared with
  | refused reason => cases accepted; cases entry
  | frame message checkpoint refund =>
    have hok := prepare_ok hp hin
    simp only [TopLevel.Prepared.toPreparation, TopLevel.Preparation.run] at accepted
    cases htop : Frame.runTop ⟨message, checkpoint⟩ with
    | error e => rw [htop] at accepted; cases accepted
    | ok top =>
      rw [htop] at accepted
      cases accepted
      have hroot := Frame.runTop_root htop
      cases hr : top.root with
      | none => simp only [TopLevel.Result.execution?, hr, Option.map_none, reduceCtorEq] at entry
      | some running =>
        simp only [TopLevel.Result.execution?, hr, Option.map_some, Option.some.injEq] at entry
        subst entry
        rw [hr] at hroot
        cases he : enterWith ⟨message, checkpoint⟩ (Frame.mk message checkpoint).checkpoint with
        | done => rw [he] at hroot; cases hroot
        | run r =>
          rw [he] at hroot
          cases hroot
          exact enterWith_recipientOK hok he

theorem systemInput_codeOK (block : BlockContext) (state : State) (recipient : Address) (data : Bytes) :
    InputCodeOK (TopLevel.systemInput block state recipient (state.getCode recipient) data) := by
  intro _
  unfold TopLevel.systemInput
  dsimp only
  split <;> exact ⟨rfl, rfl⟩

theorem stepRun_root_recipientOK {block : BlockContext} {q : Jaune.Body.InterimResult} {op : BodyOperation}
    {rec : Body.OperationResult} {next : Jaune.Body.InterimResult} {root : TopLevel.Execution}
    (h : Body.stepRecorded block q op = .ok (rec, next)) (hr : rec.execution? = some root) :
    RecipientOK root.running := by
  cases op with
  | transaction tx index =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨⟨trun, bo⟩, htr, h⟩ := Except.bind_eq_ok h
    cases h
    refine run_root_recipientOK (Transaction.run_messageExecutions htr).1 hr ?_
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
    cases target : tx.type.to? <;> simp only [target, pure, Except.pure] at hp <;> cases hp
    · intro hk; cases hk
    · intro _; exact ⟨rfl, rfl⟩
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
    exact run_root_recipientOK hrun hr (systemInput_codeOK _ _ _ _)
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
        exact run_root_recipientOK hrun hr (systemInput_codeOK _ _ _ _)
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

/-- **At top level.** -/
theorem roots_recipientOK : RootsRecipientStatement := by
  intro _ kb root hmem
  have hex := kb.run_eq
  unfold Block.runBodyRecorded at hex
  obtain ⟨decoded, -, hex⟩ := Except.bind_eq_ok hex
  obtain ⟨⟨ops, final⟩, hbody, hex⟩ := Except.bind_eq_ok hex
  unfold Block.BodyRecord.executions at hmem
  rw [← Except.ok.inj hex] at hmem
  obtain ⟨rec, hrec, hroot⟩ := List.mem_filterMap.mp hmem
  obtain ⟨q, op, next, hstep⟩ := body_run_records hbody _ hrec
  exact stepRun_root_recipientOK hstep hroot


/-! ## The recipient invariant in a history -/

/-- Every visit of `L` is a visit of a root satisfying `RecipientOK`'s events. -/
def VisitsOK (L : List Point) : Prop :=
  ∀ pt ∈ L, ∀ v, pt.visit = some v →
    ∃ root : TopLevel.Execution, RecipientOK root.running ∧ Frame.Run.Event.visit v ∈ Frame.Run.events root.run

theorem vo_append {A B : List Point} (hA : VisitsOK A) (hB : VisitsOK B) : VisitsOK (A ++ B) :=
  fun pt hpt => (List.mem_append.mp hpt).elim (hA pt) (hB pt)

theorem vo_of_none {L : List Point} (h : ∀ pt ∈ L, pt.visit = none) : VisitsOK L := by
  intro pt hpt v hv
  rw [h pt hpt] at hv
  cases hv

theorem vo_cons_none {pt : Point} {L : List Point} (hp : pt.visit = none) (h : VisitsOK L) :
    VisitsOK (pt :: L) := by
  rw [← List.singleton_append]
  exact vo_append (vo_of_none fun x hx => by rcases List.mem_singleton.mp hx with rfl; exact hp) h

theorem vo_rootPoints (b : Nat) {root : TopLevel.Execution} (hroot : RecipientOK root.running) :
    VisitsOK (rootPoints b root) := by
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

theorem vo_topPoints (b : Nat) {run : TopLevel.Result}
    (h : ∀ root, run.execution? = some root → RecipientOK root.running) :
    VisitsOK (topPoints b run) := by
  cases run with
  | refused => exact vo_of_none fun pt hpt => nomatch hpt
  | frame f refund top =>
    unfold topPoints
    dsimp only
    refine vo_cons_none rfl ?_
    cases hr : top.root with
    | some r =>
      refine vo_rootPoints b (h _ ?_)
      simp only [TopLevel.Result.execution?, hr, Option.map_some]
    | none => exact vo_of_none fun pt hpt => by rcases List.mem_singleton.mp hpt with rfl; rfl

theorem vo_txPoints (b : Nat) {run : Transaction.Result}
    (h : ∀ root, run.messageResult.execution? = some root → RecipientOK root.running) :
    VisitsOK (txPoints b run) := by
  unfold txPoints
  dsimp only
  refine vo_cons_none rfl (vo_cons_none rfl ?_)
  refine vo_append (vo_append (vo_append (vo_topPoints b h) ?_) ?_) ?_
  · exact vo_of_none fun pt hpt => by
      rcases List.mem_cons.mp hpt with rfl | hpt
      · rfl
      rcases List.mem_singleton.mp hpt with rfl
      rfl
  · exact vo_of_none fun pt hpt => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hpt; rfl
  · exact vo_of_none fun pt hpt => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hpt; rfl

theorem vo_opsPoints (b : Nat) :
    ∀ (rs : List Body.OperationResult) (σ : State),
      (∀ op ∈ rs, ∀ root, op.execution? = some root → RecipientOK root.running) →
        VisitsOK (opsPoints b σ rs)
  | [], _, _ => by rw [opsPoints]; exact vo_of_none fun pt hpt => nomatch hpt
  | r :: rs, σ, h => by
    rw [opsPoints]
    refine vo_append ?_ (vo_opsPoints b rs _ fun op hop => h op (List.mem_cons_of_mem _ hop))
    have hr := h r (List.mem_cons_self ..)
    cases r with
    | systemCall _ _ sr =>
      unfold opPoints sysPoints
      exact vo_cons_none rfl (vo_topPoints b hr)
    | requestCall _ _ _ sr =>
      unfold opPoints sysPoints
      exact vo_cons_none rfl (vo_topPoints b hr)
    | transaction run => exact vo_txPoints b hr
    | withdrawals _ ws =>
      unfold opPoints
      exact vo_of_none fun pt hpt => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hpt; rfl
    | rewards =>
      unfold opPoints
      exact vo_of_none fun pt hpt => by rcases List.mem_singleton.mp hpt with rfl; rfl
    | depositRequests => exact vo_of_none fun pt hpt => nomatch hpt
    | buildAccessList => exact vo_of_none fun pt hpt => nomatch hpt
    | checkAccessListLimit => exact vo_of_none fun pt hpt => nomatch hpt

theorem vo_history (hist : History) : VisitsOK hist.points := by
  unfold History.points
  rw [← List.singleton_append]
  refine vo_append (vo_of_none fun pt hpt => by rcases List.mem_singleton.mp hpt with rfl; rfl) ?_
  intro pt hpt
  obtain ⟨⟨kb, i⟩, -, hpt⟩ := List.mem_flatMap.mp hpt
  refine vo_append (vo_opsPoints _ _ _ fun op hop root hr => roots_recipientOK kb root
    (List.mem_filterMap.mpr ⟨op, hop, hr⟩))
    (vo_of_none fun pt hpt => by rcases List.mem_singleton.mp hpt with rfl; rfl) pt hpt

/-- **In a history.** -/
theorem history_recipients : HistoryRecipientsStatement := by
  intro hist j v hv
  obtain ⟨root, hroot, hmem⟩ := vo_history hist (hist.pt j) (List.get_mem _ _) v hv
  exact visits_recipientOK root.running root.outcome root.run hroot v
    (List.mem_filterMap.mpr ⟨_, hmem, rfl⟩)

/-- **A spawning frame's recipient is protected, in a history.** -/
theorem history_spawner_protected : HistorySpawnerProtectedStatement := by
  intro hist j v sp hv hsp
  obtain ⟨pend, pc, hs⟩ := spawnOf_step hsp
  have hw := visit_world hist j.val (hist.pt j) v (List.getElem?_eq_some_iff.mpr ⟨j.isLt, rfl⟩) hv
  unfold History.world
  rw [hw]
  exact spawner_protected hs (history_recipients hist j v hv)

end Blanc.Chain

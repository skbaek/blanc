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
    (h : WK R x.state) : Walk (WK R) (WK R) (f.run x) := by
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
    ExitWK R (HaltOp.run ctx s .selfdestruct) := by
  cases hs : ctx.block.rules.stateGas with
  | none =>
    simp only [HaltOp.run, hs]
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
    simp only [HaltOp.run, hs]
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
    (op : Jaune.HaltOp) {e : Frame.Exit} (h : HaltOp.run ctx s op = .ok e) : WK R e.state := by
  suffices hp : ExitWK R (HaltOp.run ctx s op) by rw [h] at hp; exact hp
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
    unfold JumpOp.run at hs
    split at hs
    · rename_i p he; rw [he] at hj; cases hs; cases p; exact hj
    · rename_i pc s he; rw [he] at hj; cases hs; exact hj
  · rename_i op _
    cases he : HaltOp.run r.context r.state op with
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

end Blanc.Chain

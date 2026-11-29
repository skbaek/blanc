import Blanc.Chain.FrameFacts

/-!
# Where an account's ether balance moves (J12)

Goal `blanc-uniswap-line-v1`, unit hist-b: the design's J12 ("the manager's ether balance changes
only by value moved at a frame entry, a value call's entry, a withdrawal or a settlement credit"),
with the complete list part A found, for any account `a`, at the levels of Jaune's runs:

* **a frame step** (`StepBalanceStatement`): no step moves a balance except `SELFDESTRUCT`, which
  moves only the donor's (the frame's storage account) and the beneficiary's. A beneficiary credit
  from another frame is how a contract is credited with no frame of its own open;
* **a frame entry** (`EnterBalanceStatement`): the message's value moves from the caller to the
  recipient (`Message.transfer`), and nothing else moves; a `CALLCODE` (or any call whose caller is
  its recipient) moves value from an account to itself, a net zero;
* the **history's other transitions** move balances only as `Blanc.Chain.txPoints` and
  `opPoints` write them, by definition: the fee debit of the sender at preparation (inside
  `TopLevel.prepare`, before the history's second point of a transaction), the refund credit to the
  sender and the priority fee to the block's coinbase (`txPoints`' `s1`, `s2`: the coinbase may be
  any address, a contract's included), the self-destruct erasures and the touched-account sweep,
  and each withdrawal's credit (`withdrawalStep`).

Each statement is stated against `ether.md`'s lemmas T, W and B (`Blanc/Chain/Ether.lean`), which
bound the total ether and so exclude a wrap in every credit listed here.
-/

namespace Blanc.Chain

open Jaune

/-- An account's balance in a world. -/
abbrev balOf (w : World) (a : Address) : U256 := (w.state.get a).balance

/-- **J12, a frame step.** A step other than `SELFDESTRUCT` leaves every account's balance as it
was: in the next state, an exit's state, and a spawned child's checkpoint (a call's value moves at
the child's entry, not at the step). -/
def StepBalanceStatement : Prop :=
  ∀ (a : Address) (r : Frame.Running) (out : Step), step r = .ok out →
    r.getOp ≠ some (.halt .selfdestruct) →
    match out with
    | .next _ s => balOf s.world a = balOf r.state.world a
    | .spawn child _ _ => balOf child.checkpoint.world a = balOf r.state.world a
    | .exit e => balOf e.state.world a = balOf r.state.world a

/-- **J12, `SELFDESTRUCT`.** A `SELFDESTRUCT` step moves only the balances of the frame's
storage account and of the beneficiary (the word on top of the stack). Proved by unit hist-c
(`selfdestruct_balance`). -/
def SelfdestructBalanceStatement : Prop :=
  ∀ (a : Address) (r : Frame.Running) (e : Frame.Exit), step r = .ok (.exit e) →
    r.getOp = some (.halt .selfdestruct) → a ≠ r.context.recipient →
    (∀ x rest, r.state.machine.stack = x :: rest → a ≠ x.toAddress) →
    balOf e.state.world a = balOf r.state.world a

/-- **J12, a frame entry.** Entering a frame (one that runs code, or a call that finishes at entry
with success: a precompile) moves the message's value from its caller to its recipient when it carries value,
and moves no other balance; when the caller is the recipient nothing moves. -/
def EnterBalanceStatement : Prop :=
  ∀ (a : Address) (f : Frame) (w : World),
    ((∃ cr, enter f = .run cr ∧ cr.state.world = w) ∨
      (f.message.kind = .call ∧
        ∃ out gas meters sub trail, enter f = .done (.ok (.success out gas meters w sub trail)))) →
    let m := f.message
    let v := if m.transfersValue then m.context.value else 0
    (a ≠ m.context.caller → a ≠ m.context.recipient → balOf w a = balOf f.enteredWorld a) ∧
    (m.context.caller = m.context.recipient → balOf w a = balOf f.enteredWorld a) ∧
    (m.context.caller ≠ m.context.recipient → a = m.context.recipient →
      balOf w a = balOf f.enteredWorld a + v) ∧
    (m.context.caller ≠ m.context.recipient → a = m.context.caller →
      balOf w a = balOf f.enteredWorld a - v)

/-- **J12, the entered world.** A frame's entered world (its checkpoint, set up at the new address
for a creation) has every balance of the checkpoint. -/
def EnteredWorldBalanceStatement : Prop :=
  ∀ (a : Address) (f : Frame), balOf f.enteredWorld a = balOf f.checkpoint.world a

/-! ## Proofs -/

/-- **J12, a frame step.** -/
theorem step_balance : StepBalanceStatement := by
  intro a r out hs hop
  have h := step_wkNB (R := BalRel r.state.world.state) (balRel_closed _ _) (fun _ => rfl) hop hs
  cases out with
  | next pc s => exact h a
  | spawn child p pc => exact h a
  | exit e => exact h a

theorem setBalance_balance (st : State) (a b : Address) (v : U256) :
    ((st.setBalance a v).get b).balance = if a = b then v else (st.get b).balance := by
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left rfl]
    unfold State.setBalance
    rw [show st.writeAccount .erase a (fun ac => ac.withBalance v) =
      (if decide (((st.get a).withBalance v).isEmpty) = true then st.erase a
        else st.insert a ((st.get a).withBalance v)) from rfl]
    exact State.ite_balance_self st _ a _ (fun he => (of_decide_eq_true he).2.2)
  · rw [ite_eq_right hab]
    exact congrArg Account.balance (State.get_writeAccount_ne _ _ hab _)

/-- **J12, the entered world.** -/
theorem enteredWorld_balance : EnteredWorldBalanceStatement := by
  intro a f
  unfold Frame.enteredWorld
  split
  · rfl
  · unfold World.createSetUp World.clearStorageWritesIfEmpty balOf State.setStorage State.incrementNonce
    dsimp only
    by_cases ha : f.message.context.recipient = a
    · subst ha
      rw [State.get_writeAccount_balance _ _ _ _ rfl, State.get_writeAccount_balance _ _ _ _ rfl]
    · rw [State.get_writeAccount_ne _ _ ha, State.get_writeAccount_ne _ _ ha]

/-- What a value transfer does to each balance. -/
theorem transfer_balance {m : Message} {w w' : World} (h : m.transfer w = .ok w') (a : Address) :
    let v := if m.transfersValue then m.context.value else 0
    (a ≠ m.context.caller → a ≠ m.context.recipient → balOf w' a = balOf w a) ∧
    (m.context.caller = m.context.recipient → balOf w' a = balOf w a) ∧
    (m.context.caller ≠ m.context.recipient → a = m.context.recipient → balOf w' a = balOf w a + v) ∧
    (m.context.caller ≠ m.context.recipient → a = m.context.caller → balOf w' a = balOf w a - v) := by
  unfold Message.transfer at h
  by_cases hm : m.transfersValue = true ∧ m.context.value ≠ 0
  · rw [ite_eq_left hm] at h
    split at h
    · cases h
    · rename_i w1 h1
      cases h
      unfold World.subtractBalance at h1
      cases hs : w.state.subtractBalance m.context.caller m.context.value with
      | none => rw [hs] at h1; cases h1
      | some st =>
        rw [hs] at h1
        cases h1
        unfold State.subtractBalance at hs
        split at hs
        · cases hs
        · cases hs
          have hv : (if m.transfersValue then m.context.value else 0) = m.context.value := by
            rw [ite_eq_left hm.1]
          dsimp only
          rw [hv]
          unfold balOf World.addBalance World.clearStorageWritesIfEmpty State.addBalance State.balance
          dsimp only
          rw [setBalance_balance, setBalance_balance, setBalance_balance]
          refine ⟨fun h1 h2 => ?_, fun he => ?_, fun hne hr => ?_, fun hne hc => ?_⟩
          · rw [ite_eq_right (Ne.symm h2), ite_eq_right (Ne.symm h1)]
          · rw [← he]
            by_cases hca : m.context.caller = a
            · subst hca
              rw [ite_eq_left rfl, ite_eq_left rfl]
              exact U256.sub_add_cancel
            · rw [ite_eq_right hca, ite_eq_right hca]
          · subst hr
            rw [ite_eq_left rfl, ite_eq_right hne]
          · subst hc
            rw [ite_eq_right (Ne.symm hne), ite_eq_left rfl]
  · rw [ite_eq_right hm] at h
    cases h
    have hv : balOf w a + (if m.transfersValue then m.context.value else 0) = balOf w a ∧
        balOf w a - (if m.transfersValue then m.context.value else 0) = balOf w a := by
      by_cases ht : m.transfersValue = true
      · have h0 : m.context.value = 0 := Classical.byContradiction fun hn => hm ⟨ht, hn⟩
        rw [ite_eq_left ht, h0]
        exact ⟨U256.add_zero _, U256.sub_zero _⟩
      · rw [ite_eq_right ht]
        exact ⟨U256.add_zero _, U256.sub_zero _⟩
    exact ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ => hv.1.symm, fun _ _ => hv.2.symm⟩

/-- The world a frame is entered on, from the transfer. -/
theorem enter_world {f : Frame} {w : World}
    (hw : (∃ cr, enter f = .run cr ∧ cr.state.world = w) ∨
      (f.message.kind = .call ∧
        ∃ out gas meters sub trail, enter f = .done (.ok (.success out gas meters w sub trail)))) :
    f.message.transfer f.enteredWorld = .ok w := by
  rcases hw with ⟨cr, hcr, rfl⟩ | ⟨hk, out, gas, meters, sub, trail, hd⟩
  · unfold enter enterWith at hcr
    dsimp only at hcr
    split at hcr
    · cases hcr
    · rename_i world ht
      rw [ht]
      split at hcr
      · split at hcr
        · cases hcr
        · cases hcr; rfl
      · cases hcr; rfl
  · unfold enter enterWith at hd
    dsimp only at hd
    split at hd
    · cases hd
    · rename_i world ht
      rw [ht]
      split at hd
      · split at hd
        · obtain ⟨e, he, hs⟩ := Except.bind_eq_ok (Frame.Entry.done.inj hd)
          rw [(settle_world hs).1 hk, runPrecompile_world _ he]
          rfl
        · cases hd
      · cases hd

/-- **J12, a frame entry.** -/
theorem enter_balance : EnterBalanceStatement := by
  intro a f w hw
  exact transfer_balance (enter_world hw) a

/-! ## `SELFDESTRUCT` -/

section Selfdestruct

/-- J12's `SELFDESTRUCT` walk relation: account `a`'s balance is `v`. -/
def BalAt (a : Address) (v : U256) (st : State) (_τ : TransientStorage) : Prop := (st.get a).balance = v

variable {a : Address} {v₀ : U256}

theorem balAt_setBalance {st : State} {τ : TransientStorage} {b : Address} (hb : b ≠ a) (x : U256)
    (h : BalAt a v₀ st τ) : BalAt a v₀ (st.setBalance b x) τ :=
  (congrArg Account.balance (State.get_writeAccount_ne _ _ hb _)).trans h

theorem balAt_setPresent {st : State} {τ : TransientStorage} {b : Address} (hb : b ≠ a) (ac : Account)
    (h : BalAt a v₀ st τ) : BalAt a v₀ (st.setPresent b ac) τ :=
  (congrArg Account.balance (State.get_writeAccount_ne _ _ hb _)).trans h

theorem wkb_setBalance {s : Frame.State} {b : Address} (hb : b ≠ a) (h : WK (BalAt a v₀) s) (x : U256) :
    WK (BalAt a v₀) (s.setBalance b x) :=
  balAt_setBalance hb x h

/-- Popping the beneficiary: the popped word is the stack's top. -/
theorem wk_popTop {R : State → TransientStorage → Prop} {s : Frame.State} (h : WK R s) :
    Walk (WK R) (fun p => WK R p.2 ∧ ∃ x rest, s.machine.stack = x :: rest ∧ p.1 = x.toAddress)
      s.popToAddress := by
  unfold Frame.State.popToAddress Frame.State.liftMachineValue Machine.popToAddress Machine.pop
  rcases hs : s.machine.stack with _ | ⟨x, rest⟩
  · exact h
  · exact ⟨h, x, rest, rfl, rfl⟩

theorem wkb_subtractBalance {s : Frame.State} {w : World} {b : Address} {v : U256} (hb : b ≠ a)
    (h : WK (BalAt a v₀) s) (ht : s.world.subtractBalance b v = some w) : WK (BalAt a v₀) (s.withWorld w) := by
  unfold World.subtractBalance at ht
  cases hs : s.world.state.subtractBalance b v with
  | none => rw [hs] at ht; cases ht
  | some st =>
    simp only [hs] at ht
    cases ht
    show BalAt a v₀ st _
    rw [(State.of_subtractBalance hs).2]
    exact balAt_setBalance hb _ h

theorem wkb_creditBeneficiary {s : Frame.State} {b : Address} (hb : b ≠ a) (h : WK (BalAt a v₀) s)
    (rules : ForkRules) (v : U256) : WK (BalAt a v₀) (s.creditBeneficiary rules b v) := by
  unfold Frame.State.creditBeneficiary
  split
  · exact balAt_setBalance hb _ h
  · exact balAt_setPresent hb _ h

/-- A `SELFDESTRUCT` keeps the balance of every account other than its donor and beneficiary. -/
theorem selfdestruct_balAt (ctx : CallContext) {s : Frame.State} (h : WK (BalAt a v₀) s)
    (hd : a ≠ ctx.recipient) (htop : ∀ x rest, s.machine.stack = x :: rest → a ≠ x.toAddress) :
    ExitWK (BalAt a v₀) (HaltOp.step ctx s .selfdestruct) := by
  have hne : ∀ (donee : Address), (∃ x rest, s.machine.stack = x :: rest ∧ donee = x.toAddress) →
      donee ≠ a := by
    rintro donee ⟨x, rest, hs, rfl⟩ heq
    exact htop x rest hs heq.symm
  cases hs : ctx.block.rules.stateGas with
  | none =>
    simp only [HaltOp.step, hs]
    apply catchHalt_wk
    refine Walk.bind (wk_popTop h) ?_
    rintro ⟨donee, t⟩ ⟨ht, hdon⟩
    have hdn := hne donee hdon
    cases ctx.block.rules.access <;> simp only
    all_goals repeat' split
    all_goals
      refine Walk.bind (wk_liftMachine (by exact ht) _) ?_
      intro u hu
      refine Walk.bind (wk_assertDynamic ctx hu) ?_
      intro _ _
      unfold Frame.State.subtractBalance
      cases hb : u.world.subtractBalance ctx.recipient _ with
      | none => trivial
      | some w =>
        simp only [Option.map]
        have hw : WK (BalAt a v₀) (u.withWorld w) := wkb_subtractBalance (Ne.symm hd) hu hb
        split
        · exact selfdestructRefund_wk
            (wkb_setBalance (Ne.symm hd) (wkb_creditBeneficiary hdn hw _ _) _) _ _ _
        · exact wkb_creditBeneficiary hdn hw _ _
  | some state =>
    simp only [HaltOp.step, hs]
    apply catchHalt_wk
    refine Walk.bind (wk_assertDynamic ctx h) ?_
    intro _ _
    refine Walk.bind (wk_popTop h) ?_
    rintro ⟨donee, t⟩ ⟨ht, hdon⟩
    have hdn := hne donee hdon
    refine Walk.bind (Walk.assert (H := WK (BalAt a v₀)) ht) ?_
    intro _ _
    split <;> refine Walk.bind (wk_liftMachine (by exact ht) _) ?_ <;>
      intro u hu <;> refine Walk.bind (wk_liftMachine hu _) ?_ <;> intro v hv
    all_goals
      unfold Frame.State.subtractBalance
      cases hb : v.world.subtractBalance ctx.recipient _ with
      | none => trivial
      | some w =>
        simp only [Option.map]
        have hw : WK (BalAt a v₀) (v.withWorld w) := wkb_subtractBalance (Ne.symm hd) hv hb
        unfold Frame.State.emitTransferLog
        repeat' split
        all_goals exact wkb_setBalance hdn hw _

end Selfdestruct

/-- **J12, `SELFDESTRUCT`.** -/
theorem selfdestruct_balance : SelfdestructBalanceStatement := by
  intro a r e hs hop ha htop
  rw [step_of_halt hop] at hs
  have hrun : HaltOp.step r.context r.state .selfdestruct = .ok e := by
    cases hx : HaltOp.step r.context r.state .selfdestruct with
    | error f => rw [hx] at hs; cases hs
    | ok e' => rw [hx] at hs; cases hs; rfl
  have hw := selfdestruct_balAt (v₀ := balOf r.state.world a) r.context rfl ha htop
  rw [hrun] at hw
  exact hw

end Blanc.Chain

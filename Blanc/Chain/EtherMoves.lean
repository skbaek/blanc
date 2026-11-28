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

/-- **J12, `SELFDESTRUCT` (owed).** A `SELFDESTRUCT` step moves only the balances of the frame's
storage account and of the beneficiary (the word on top of the stack). Not proved by this unit. -/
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

end Blanc.Chain

import Blanc.Chain.EtherHistoryBalance

/-! Balances and payer information at the native checkpoints before execution starts. -/

namespace Blanc.Chain

open Jaune

/-- An unfunded message carries zero slack when its native value field is zero. For a paying
message from another account, its full value is credited exactly if the protected account is the
recipient, with no change to the protected balance otherwise. -/
theorem transfer_balance_incoming {m : Message} {w w' : World} {a : Address}
    (h : m.transfer w = .ok w') (hB : totalEther w.state < 2 ^ 256)
    (hcaller : m.context.caller ≠ a)
    (hpay : m.transfersValue = false → m.context.value = 0) :
    bal w'.state a = bal w.state a +
      if m.context.recipient = a then m.context.value.toNat else 0 := by
  by_cases hr : m.context.recipient = a
  · rw [ite_eq_left hr]
    by_cases hvalue : m.context.value = 0
    · unfold Message.transfer at h
      simp only [hvalue, ne_eq, not_true_eq_false, and_false, ↓reduceIte] at h
      cases h
      rw [hvalue]
      rfl
    · have hm : m.transfersValue = true := by
        cases ht : m.transfersValue
        · exact (hvalue (hpay ht)).elim
        · rfl
      have hc : m.context.caller ≠ m.context.recipient := fun he => hcaller (he.trans hr)
      rw [← hr]
      exact transfer_credit_exact h hB ⟨hm, hvalue⟩ hc
  · rw [ite_eq_right hr, Nat.add_zero]
    exact congrArg U256.toNat ((transfer_balance h a).1 (Ne.symm hcaller) (Ne.symm hr))

private theorem setCode_balance (s : State) (b a : Address) (code : ByteArray) :
    bal (s.setCode b code) a = bal s a := by
  unfold State.setCode bal
  by_cases h : b = a
  · subst b
    exact congrArg U256.toNat (State.get_writeAccount_balance _ _ _ _ rfl)
  · exact congrArg (fun ac : Account => ac.balance.toNat) (State.get_writeAccount_ne _ _ h _)

private theorem setCode_get_self (s : State) (a : Address) (code : ByteArray) :
    (s.setCode a code).getCode a = code := by
  unfold State.setCode State.getCode
  rw [State.writeAccount_erase_eq_clear, State.get_set_self, Account.clearIfEmpty_code]

private theorem writeDelegation_etherCuts (s : Frame.State) (authority target a : Address)
    {code : ByteArray} (hsize : 23 < code.size) :
    bal (s.writeDelegation authority target).world.state a = bal s.world.state a ∧
    ((s.writeDelegation authority target).world.state.getCode a = code → s.world.state.getCode a = code) := by
  let sc := if target = 0 then ByteArray.empty else (eoaDelegationMarker ++ target.toBytes).toByteArray
  change bal ((s.world.state.setCode authority sc).incrementNonce authority) a = bal s.world.state a ∧
    (((s.world.state.setCode authority sc).incrementNonce authority).getCode a = code →
      s.world.state.getCode a = code)
  refine ⟨?_, ?_⟩
  · exact (congrArg U256.toNat State.incrementNonce_get_balance).trans (setCode_balance _ _ _ _)
  · change (((s.world.state.setCode authority sc).incrementNonce authority).get a).code = code → _
    rw [State.incrementNonce_get_code]
    by_cases he : authority = a
    · subst authority
      change (s.world.state.setCode a sc).getCode a = code → _
      rw [setCode_get_self]
      intro hh
      rw [← hh] at hsize
      unfold sc at hsize
      split at hsize
      · exact (Nat.not_lt_zero _ hsize).elim
      · exact (Nat.lt_irrefl 23 hsize).elim
    · intro hc
      change (s.world.state.get a).code = code
      rwa [show (s.world.state.setCode authority sc).get a = s.world.state.get a from
        State.get_writeAccount_ne _ _ he _] at hc

private theorem authorizationStep_etherCuts {auth : Authorization} {input after : TopLevel.Input}
    {r r' : U256} (h : TopLevel.authorizationStep auth input r = .ok (after, r'))
    (a : Address) {code : ByteArray} (hsize : 23 < code.size) :
    bal after.checkpoint.world.state a = bal input.checkpoint.world.state a ∧
      (after.checkpoint.world.state.getCode a = code → input.checkpoint.world.state.getCode a = code) := by
  unfold TopLevel.authorizationStep at h
  dsimp only at h
  split_ifs at h
  · cases h; exact ⟨rfl, id⟩
  · cases h; exact ⟨rfl, id⟩
  · split at h
    · cases h; exact ⟨rfl, id⟩
    · cases h
    · rename_i authority _
      split at h
      · rw [← (Prod.mk.inj (Except.ok.inj h)).1]
        exact ⟨rfl, id⟩
      · split at h
        · rw [← (Prod.mk.inj (Except.ok.inj h)).1]
          exact ⟨rfl, id⟩
        · rw [← (Prod.mk.inj (Except.ok.inj h)).1]
          exact writeDelegation_etherCuts (input.checkpoint.addAccessedAddress authority)
            authority auth.address a hsize

private theorem authorizationLoop_etherCuts (auths : List Authorization) {input after : TopLevel.Input}
    {r r' : U256} (h : TopLevel.authorizationLoop auths input r = .ok (after, r'))
    (a : Address) {code : ByteArray} (hsize : 23 < code.size) :
    bal after.checkpoint.world.state a = bal input.checkpoint.world.state a ∧
      (after.checkpoint.world.state.getCode a = code → input.checkpoint.world.state.getCode a = code) := by
  induction auths generalizing input r with
  | nil => cases h; exact ⟨rfl, id⟩
  | cons auth rest ih =>
    unfold TopLevel.authorizationLoop at h
    obtain ⟨⟨mid, _⟩, hstep, h⟩ := Except.bind_eq_ok h
    obtain ⟨hbal, hcode⟩ := authorizationStep_etherCuts hstep a hsize
    obtain ⟨hbal', hcode'⟩ := ih (input := mid) h
    exact ⟨hbal'.trans hbal, fun hc => hcode (hcode' hc)⟩

private theorem applyAuthorizations_etherCuts {input after : TopLevel.Input} {r : Nat}
    (h : TopLevel.applyAuthorizations input = .ok (after, r))
    (a : Address) {code : ByteArray} (hsize : 23 < code.size) :
    bal after.checkpoint.world.state a = bal input.checkpoint.world.state a ∧
      (after.checkpoint.world.state.getCode a = code → input.checkpoint.world.state.getCode a = code) ∧
      after.message.context.caller = input.message.context.caller ∧
      after.message.context.value = input.message.context.value ∧
      after.message.transfersValue = input.message.transfersValue := by
  unfold TopLevel.applyAuthorizations at h
  split at h
  · cases h; exact ⟨rfl, id, rfl, rfl, rfl⟩
  · obtain ⟨⟨mid, _⟩, hloop, h⟩ := Except.bind_eq_ok h
    dsimp only at h
    split at h
    · cases h
    · cases h
      obtain ⟨hbal, hcode⟩ := authorizationLoop_etherCuts _ hloop a hsize
      have hmsg := authorizationLoop_message hloop
      exact ⟨hbal, hcode, congrArg (·.context.caller) hmsg, congrArg (·.context.value) hmsg,
        congrArg (·.transfersValue) hmsg⟩

/-- Top-level authorization and code resolution keep balances and payer fields. If the prepared
checkpoint has the protected runtime (longer than a designator), the input already had it. -/
theorem topPrepare_etherCuts {input : TopLevel.Input} {m : Message} {cp : Frame.State} {r : Nat}
    (hn : input.message.context.block.rules.stateGas = none)
    (h : TopLevel.prepare input = .ok (.frame m cp r))
    (a : Address) {code : ByteArray} (hsize : 23 < code.size) :
    bal cp.world.state a = bal input.checkpoint.world.state a ∧
      (cp.world.state.getCode a = code → input.checkpoint.world.state.getCode a = code) ∧
      m.context.caller = input.message.context.caller ∧ m.context.value = input.message.context.value ∧
      m.transfersValue = input.message.transfersValue := by
  simp only [TopLevel.prepare, hn, TopLevel.prepareWithoutStateGas] at h
  split at h
  · split at h
    · cases h
    · cases h; exact ⟨rfl, id, rfl, rfl, rfl⟩
  · obtain ⟨⟨mid, _⟩, ha, h⟩ := Except.bind_eq_ok h
    cases h
    obtain ⟨hbal, hcode, hcaller, hvalue, htransfer⟩ := applyAuthorizations_etherCuts ha a hsize
    unfold TopLevel.resolveCodeDelegation
    dsimp only
    split <;> exact ⟨hbal, hcode, hcaller, hvalue, htransfer⟩

end Blanc.Chain

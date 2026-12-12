import Blanc.Chain.PlainHistory

/-! Nonce growth during no-state-gas top-level preparation, including EIP-7702. -/

namespace Blanc.Chain

open Jaune

/-- Preparation either advances the nonce or keeps the account's nonce and code (as well as
its storage). The strict arm includes a delegation clear, even if the code was already empty. -/
def NonceAdvancesOrKept (a : Address) (before after : World) : Prop :=
  (before.state.get a).nonce < (after.state.get a).nonce ∨ AccountKept a before after

namespace NonceAdvancesOrKept

theorem le {a : Address} {w w' : World} (h : NonceAdvancesOrKept a w w') :
    (w.state.get a).nonce ≤ (w'.state.get a).nonce := by
  rcases h with h | h
  · exact UInt64.le_of_lt h
  · rw [h.nonce]

theorem trans {a : Address} {w₀ w₁ w₂ : World}
    (h₁ : NonceAdvancesOrKept a w₀ w₁) (h₂ : NonceAdvancesOrKept a w₁ w₂) :
    NonceAdvancesOrKept a w₀ w₂ := by
  rcases h₁ with h₁ | h₁
  · exact .inl (UInt64.lt_of_lt_of_le h₁ h₂.le)
  · rcases h₂ with h₂ | h₂
    · exact .inl (h₁.nonce ▸ h₂)
    · exact .inr (h₁.trans h₂)

end NonceAdvancesOrKept

private theorem writeDelegation_nonce_lt {s : Frame.State} {a target : Address}
    (hn : (s.world.state.get a).nonce ≠ 0) (hmax : (s.world.state.get a).nonce ≠ UInt64.max) :
    (s.world.state.get a).nonce < ((s.writeDelegation a target).world.state.get a).nonce := by
  unfold Frame.State.writeDelegation
  let code := if target = 0 then ByteArray.empty else (eoaDelegationMarker ++ target.toBytes).toByteArray
  let state := s.world.state.setCode a code
  have hcode : state.get a = { s.world.state.get a with code := code } :=
    State.get_writeAccount_erase_nonce _ _ _ hn
  have hmax' : (state.get a).nonce ≠ UInt64.max := by
    rw [hcode]
    exact hmax
  change (s.world.state.get a).nonce < ((state.incrementNonce a).get a).nonce
  rw [State.incrementNonce_get_self hmax', hcode]
  exact UInt64.lt_add_one (show (s.world.state.get a).nonce ≠ -1 from hmax)

/-- A successful authorization step preserves the nonce and code unless it applies a tuple
at the account itself. In that case it strictly increases the nonce. -/
theorem authorizationStep_nonceAdvancesOrKept {a : Address} {auth : Authorization}
    {input input' : TopLevel.Input} {refund refund' : U256}
    (hn : (input.checkpoint.world.state.get a).nonce ≠ 0)
    (h : TopLevel.authorizationStep auth input refund = .ok (input', refund')) :
    NonceAdvancesOrKept a input.checkpoint.world input'.checkpoint.world := by
  unfold TopLevel.authorizationStep at h
  dsimp only at h
  split_ifs at h with hchain hmax
  · cases h; exact .inr (AccountKept.refl _ _)
  · cases h; exact .inr (AccountKept.refl _ _)
  · split at h
    · cases h; exact .inr (AccountKept.refl _ _)
    · cases h
    · rename_i authority _
      split at h
      · cases h; exact .inr (AccountKept.refl _ _)
      · split at h
        · cases h; exact .inr (AccountKept.refl _ _)
        · rename_i hnonce
          cases h
          by_cases ha : authority = a
          · subst authority
            have he : (input.checkpoint.world.state.get a).nonce = auth.nonce :=
              Classical.byContradiction fun hne => hnonce (bne_iff_ne.mpr hne)
            exact .inl (writeDelegation_nonce_lt (s := input.checkpoint.addAccessedAddress a)
              hn (he ▸ hmax))
          · exact .inr (writeDelegation_kept (s := input.checkpoint.addAccessedAddress authority) ha)

theorem authorizationLoop_nonceAdvancesOrKept {a : Address} {auths : List Authorization}
    {input input' : TopLevel.Input} {refund refund' : U256}
    (hn : (input.checkpoint.world.state.get a).nonce ≠ 0)
    (h : TopLevel.authorizationLoop auths input refund = .ok (input', refund')) :
    NonceAdvancesOrKept a input.checkpoint.world input'.checkpoint.world := by
  induction auths generalizing input refund with
  | nil => cases h; exact .inr (AccountKept.refl _ _)
  | cons auth rest ih =>
    unfold TopLevel.authorizationLoop at h
    obtain ⟨⟨mid, rmid⟩, hs, ht⟩ := Except.bind_eq_ok h
    have hstep := authorizationStep_nonceAdvancesOrKept hn hs
    have hn' : (mid.checkpoint.world.state.get a).nonce ≠ 0 := by
      intro hz
      have hle := UInt64.le_iff_toNat_le.mp hstep.le
      rw [hz, UInt64.toNat_zero, Nat.le_zero] at hle
      exact hn (UInt64.toNat_inj.mp (hle.trans UInt64.toNat_zero.symm))
    exact hstep.trans (ih hn' ht)

theorem applyAuthorizations_nonceAdvancesOrKept {input input' : TopLevel.Input} {refund : Nat}
    {a : Address} (hn : (input.checkpoint.world.state.get a).nonce ≠ 0)
    (h : TopLevel.applyAuthorizations input = .ok (input', refund)) :
    NonceAdvancesOrKept a input.checkpoint.world input'.checkpoint.world := by
  unfold TopLevel.applyAuthorizations at h
  split at h
  · cases h; exact .inr (AccountKept.refl _ _)
  · obtain ⟨⟨mid, rmid⟩, hs, ht⟩ := Except.bind_eq_ok h
    dsimp only at ht
    split at ht
    · cases ht
    · cases ht
      exact authorizationLoop_nonceAdvancesOrKept (input' := mid) hn hs

/-- State-gas-free preparation keeps a positive nonce or increases it. If it keeps the
nonce, any authorizations applied during preparation leave the account's code alone. -/
theorem topLevel_prepare_nonceAdvancesOrKept {input : TopLevel.Input} {m : Message}
    {cp : Frame.State} {refund : Nat} {a : Address}
    (legacy : input.message.context.block.rules.stateGas = none)
    (hn : (input.checkpoint.world.state.get a).nonce ≠ 0)
    (h : TopLevel.prepare input = .ok (.frame m cp refund)) :
    NonceAdvancesOrKept a input.checkpoint.world cp.world := by
  simp only [TopLevel.prepare, legacy, TopLevel.prepareWithoutStateGas] at h
  split at h
  · split at h
    · cases h
    · cases h; exact .inr (AccountKept.refl _ _)
  · obtain ⟨⟨authorized, amount⟩, ha, h⟩ := Except.bind_eq_ok h
    cases h
    have kept := applyAuthorizations_nonceAdvancesOrKept hn ha
    unfold TopLevel.resolveCodeDelegation
    dsimp only
    split <;> exact kept


/-- A call to an account still holding empty code at the prepared checkpoint runs that empty
code. This works even when preparation ran an authorization list. -/
theorem prepare_call_code_of_plain_checkpoint {input : TopLevel.Input} {m : Message}
    {cp : Frame.State} {refund : Nat} {a : Address}
    (legacy : input.message.context.block.rules.stateGas = none) (hin : InputCodeOK input)
    (hp : TopLevel.prepare input = .ok (.frame m cp refund))
    (hempty : (cp.world.state.get a).code.size = 0)
    (hk : m.kind = .call) (hrec : m.context.recipient = a) :
    m.context.code.size = 0 := by
  simp only [TopLevel.prepare, legacy, TopLevel.prepareWithoutStateGas] at hp
  split at hp
  · rename_i hkind
    split at hp
    · cases hp
    · cases hp
      rw [hkind] at hk
      cases hk
  · rename_i hkind
    obtain ⟨⟨authorized, amount⟩, ha, hp⟩ := Except.bind_eq_ok hp
    cases hp
    have hc := (applyAuthorizations_code ha (hin hkind).1 (hin hkind).2).2
    unfold TopLevel.resolveCodeDelegation at hempty hrec ⊢
    dsimp only at hempty hrec ⊢
    cases hd : authorized.message.context.block.rules.delegatedCodeAddress
        authorized.message.context.code with
    | none =>
      rw [hd] at hempty hrec
      change authorized.message.context.recipient = a at hrec
      change (authorized.checkpoint.world.state.get a).code.size = 0 at hempty
      change authorized.message.context.code.size = 0
      rw [hc, hrec]
      exact hempty
    | some address =>
      rw [hd] at hempty hrec
      change authorized.message.context.recipient = a at hrec
      change (authorized.checkpoint.world.state.get a).code.size = 0 at hempty
      have hsize : authorized.message.context.code.size = 0 := by
        rw [hc, hrec]
        exact hempty
      have hnd : ¬ isValidDelegation authorized.message.context.code := by
        intro hvalid
        have hs := hvalid.1
        rw [hsize] at hs
        cases hs
      rw [delegatedCodeAddress_of_not_valid _ hnd] at hd
      cases hd

end Blanc.Chain

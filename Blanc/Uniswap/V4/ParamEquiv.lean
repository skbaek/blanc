import Blanc.Uniswap.V4.ParamRef
import Blanc.Uniswap.V4.Witness

/-!
# The parametrised statements mean what the old ones meant (temporary, not delivered)

Each of the five statements, as it now stands over the shared premises pinned to the manager, is
equivalent to its old form (`Blanc.V4Ref`, the verbatim copy at Blanc `1fae04ee`). The only
non-definitional step is the root's storage clause: the old form said "some `owner` is the word at
slot 0 and every other slot below `2^256` is zero"; `Blanc.Chain.Fresh` with `Blanc.V4.OwnerOnly`
says "every slot below `2^256` other than slot 0 is zero" (`rooted_iff`). Everything else (the
account readers by address, the token premise for holder `manager`, the hash premise for contract
`manager` with constants `constantPres` and plain slots `plainSlots = 7`, `RunsAs manager` for
`InManager`) is the old term after unfolding, which the kernel checks in each `exact` below.
-/

namespace Blanc.ParamEquiv

open Jaune

/-- The root: the new form and the old are equivalent at every place of every history. -/
theorem rooted_iff (tr : Blanc.Chain.History) (p : tr.Place) :
    Blanc.Chain.Rooted Blanc.V4.manager Blanc.V4.managerCode Blanc.V4.OwnerOnly tr p ↔
      Blanc.V4Ref.Rooted tr p := by
  constructor
  · rintro ⟨⟨hc, hs, ht⟩, hq⟩
    refine ⟨⟨hc, ⟨Blanc.Chain.sload Blanc.V4.manager (tr.world p) 0, fun k hk => ?_⟩, ht⟩, hq⟩
    by_cases h0 : k = Blanc.V4.ownerSlot
    · simp only [h0, ↓reduceIte]
      rfl
    · simp only [h0, ↓reduceIte]
      rcases hs k hk with h | h
      · exact absurd h h0
      · exact h
  · rintro ⟨⟨hc, ⟨owner, hs⟩, ht⟩, hq⟩
    refine ⟨⟨hc, fun k hk => ?_, ht⟩, hq⟩
    by_cases h0 : k = Blanc.V4.ownerSlot
    · exact Or.inl h0
    · refine Or.inr ?_
      have h := hs k hk
      simp only [h0, ↓reduceIte] at h
      exact h

/-- F4 for a token. -/
theorem v4_solvent_iff : Blanc.V4.v4_solvent ↔ Blanc.V4Ref.v4_solvent := by
  unfold Blanc.V4.v4_solvent Blanc.V4Ref.v4_solvent
  constructor
  · intro h tr c R hc p q hr
    exact h tr c R hc p q ((rooted_iff tr p).mpr hr)
  · intro h tr c R hc p q hr
    exact h tr c R hc p q ((rooted_iff tr p).mp hr)

/-- F4 for native ether. -/
theorem v4_solvent_ether_iff : Blanc.V4.v4_solvent_ether ↔ Blanc.V4Ref.v4_solvent_ether := by
  unfold Blanc.V4.v4_solvent_ether Blanc.V4Ref.v4_solvent_ether
  constructor
  · intro h tr p q hr
    exact h tr p q ((rooted_iff tr p).mpr hr)
  · intro h tr p q hr
    exact h tr p q ((rooted_iff tr p).mp hr)

/-- F3 for a token. -/
theorem v4_ledger_token_iff : Blanc.V4.v4_ledger_token ↔ Blanc.V4Ref.v4_ledger_token := by
  unfold Blanc.V4.v4_ledger_token Blanc.V4Ref.v4_ledger_token
  constructor
  · intro h tr c R hc p q hr
    exact h tr c R hc p q ((rooted_iff tr p).mpr hr)
  · intro h tr c R hc p q hr
    exact h tr c R hc p q ((rooted_iff tr p).mp hr)

/-- F3 for native ether. -/
theorem v4_ledger_ether_iff : Blanc.V4.v4_ledger_ether ↔ Blanc.V4Ref.v4_ledger_ether := by
  unfold Blanc.V4.v4_ledger_ether Blanc.V4Ref.v4_ledger_ether
  constructor
  · intro h tr p q hr
    exact h tr p q ((rooted_iff tr p).mpr hr)
  · intro h tr p q hr
    exact h tr p q ((rooted_iff tr p).mp hr)

/-- F11. -/
theorem v4_fees_accrue_iff : Blanc.V4.v4_fees_accrue ↔ Blanc.V4Ref.v4_fees_accrue := by
  unfold Blanc.V4.v4_fees_accrue Blanc.V4Ref.v4_fees_accrue
  constructor
  · intro h tr key lo hi i p r₁ r₂ hr
    exact h tr key lo hi i p r₁ r₂ ((rooted_iff tr p).mpr hr)
  · intro h tr key lo hi i p r₁ r₂ hr
    exact h tr key lo hi i p r₁ r₂ ((rooted_iff tr p).mp hr)

/-- The witness still proves the old root (and the new one, `Blanc.V4.createdHistory_rooted`). -/
theorem createdHistory_rooted_old :
    Blanc.V4Ref.Rooted Blanc.V4.createdHistory Blanc.V4.createdPlace :=
  (rooted_iff _ _).mp Blanc.V4.createdHistory_rooted

/-- The witness's negative check in its old form. -/
theorem rooted_not_imp_owner_zero_old :
    ¬ ∀ (tr : Blanc.Chain.History) (p : tr.Place), Blanc.V4Ref.Rooted tr p →
      Blanc.V4Ref.sload (tr.world p) 0 = 0 := fun h =>
  Blanc.V4.rooted_not_imp_owner_zero fun tr p hr => h tr p ((rooted_iff tr p).mp hr)

/-- The witness place is locked in the old reading too. -/
theorem createdPlace_locked_old :
    Blanc.V4Ref.Locked (Blanc.V4.createdHistory.world Blanc.V4.createdPlace) :=
  Blanc.V4.createdPlace_locked

/-- The other definitions the statements read, unchanged in meaning: equal by unfolding. -/
theorem obligations_eq : Blanc.V4.obligations = Blanc.V4Ref.obligations := rfl
theorem locked_eq : Blanc.V4.Locked = Blanc.V4Ref.Locked := rfl
theorem honestOn_eq {tok : Jaune.Address} (R : Blanc.Chain.Token.Reader tok) (tr : Blanc.Chain.History)
    (p q : tr.Place) : Blanc.Chain.Token.HonestOn Blanc.V4.manager R tr p q ↔
      Blanc.V4Ref.Token.HonestOn R tr p q := Iff.rfl
theorem slotsApart_eq (tr : Blanc.Chain.History) (p q : tr.Place) (L : List Jaune.Bytes) :
    Blanc.Chain.SlotsApart Blanc.V4.manager Blanc.V4.constantPres Blanc.V4.plainSlots tr p q L ↔
      Blanc.V4Ref.SlotsApart tr p q L := Iff.rfl
theorem credits_eq : @Blanc.V4.credits = @Blanc.V4Ref.credits := rfl
theorem ticksInitialisedBetween_eq :
    @Blanc.V4.TicksInitialisedBetween = @Blanc.V4Ref.TicksInitialisedBetween := rfl
theorem feeGrowthInside_eq : Blanc.V4.feeGrowthInside = Blanc.V4Ref.feeGrowthInside := rfl
theorem backedToken_eq : @Blanc.V4.BackedToken = @Blanc.V4Ref.BackedToken := rfl
theorem backedEther_eq : @Blanc.V4.BackedEther = @Blanc.V4Ref.BackedEther := rfl
theorem named_eq : @Blanc.V4.Named = @Blanc.V4Ref.Named := rfl

end Blanc.ParamEquiv

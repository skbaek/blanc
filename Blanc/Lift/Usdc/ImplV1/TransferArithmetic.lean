import Blanc.Lift.SpineStoreWalk
import Blanc.Lift.Usdc.ImplV1.Lift
import Jaune.WordFacts

/-! Exact natural arithmetic at the return of V1's certified SafeMath helpers. -/

namespace Blanc.Lift.Usdc.ImplV1

open Jaune Blanc.Lift

/-- Postcondition on the actual point where a certified internal helper returns. -/
private def AtReturn (Q : Frame.Run.Node → Prop) (_ : Frame.Run.Node)
    (endN : Option Frame.Run.Node) : Prop :=
  ∀ mid, endN = some mid → Q mid

private instance {Q : Frame.Run.Node → Prop} : SpineStep (AtReturn Q) where
  step _ _ _ _ returned := returned

private instance {Q : Frame.Run.Node → Prop} : SpineCut (AtReturn Q) where
  cut _ _ _ _ := fun _ eq => by cases eq

/-- V1 subtracts the exact natural amount on a return from the debit helper. -/
theorem transfer_debit_return {nd mid : Frame.Run.Node} {ctx : CallContext}
    {amount balance dest : U256} {rest : List U256} {m : Memory} {w : World}
    (hs : SFunc.RunSpine cert nd t_2e12_c44 (some mid))
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = amount :: balance :: dest :: rest)
    (hm : nd.start.state.memory.ByteEq m) (hw : nd.start.state.world = w) :
    (balance - amount).toNat + amount.toNat = balance.toNat ∧
      mid.start.state.stack = (balance - amount) :: rest ∧
      mid.start.state.memory.ByteEq m ∧ mid.start.state.world = w := by
  let Q := fun r : Frame.Run.Node =>
    (balance - amount).toNat + amount.toNat = balance.toNat ∧
      r.start.state.stack = (balance - amount) :: rest ∧
      r.start.state.memory.ByteEq m ∧ r.start.state.world = w
  suffices h : AtReturn Q nd (some mid) from h mid rfl
  have hs := hs.toPrefix
  dsimp only [t_2e12_c44] at hs
  step_spine_all
  apply cpsPre_branch hs hc hst hm hw
  · intro _ _ hs _ _ _ _
    dsimp only [t_2e1f_c44] at hs
    cases hs
  · intro nx passed hs hc hst hm hw
    dsimp only [t_2e20_c44] at hs
    step_spine_all
    apply cpsPre_ret hs hc hst hm hw
    intro _ eq _ hst hm hw _ same
    cases Option.some.inj (eq.symm.trans same)
    have checked : amount.gtCheck balance = 0 := by
      change (((amount.gtCheck balance).eqCheck 0).eqCheck 0).eqCheck 0 ≠ 0 at passed
      simpa only [U256.eqCheck_ne_zero_iff, U256.eqCheck_eq_zero_iff] using passed
    have bounded : amount ≤ balance := by
      rw [U256.le_iff_toNat_le_toNat]
      exact Nat.le_of_not_gt (fun h =>
        U256.gtCheck_eq_zero_iff.mp checked (U256.lt_of_toNat_lt_toNat h))
    have natural : (balance - amount).toNat + amount.toNat = balance.toNat := by
      rw [U256.toNat_sub_eq_of_le _ _ bounded, Nat.sub_add_cancel (U256.toNat_le_toNat bounded)]
    exact ⟨natural, hst, hm, hw⟩

/-- V1 adds the exact natural amount on a return from the credit helper. -/
theorem transfer_credit_return {nd mid : Frame.Run.Node} {ctx : CallContext}
    {amount balance dest : U256} {rest : List U256} {m : Memory} {w : World}
    (hs : SFunc.RunSpine cert nd t_2e2b_c45 (some mid))
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = amount :: balance :: dest :: rest)
    (hm : nd.start.state.memory.ByteEq m) (hw : nd.start.state.world = w) :
    (balance + amount).toNat = balance.toNat + amount.toNat ∧
      mid.start.state.stack = (balance + amount) :: rest ∧
      mid.start.state.memory.ByteEq m ∧ mid.start.state.world = w := by
  let Q := fun r : Frame.Run.Node =>
    (balance + amount).toNat = balance.toNat + amount.toNat ∧
      r.start.state.stack = (balance + amount) :: rest ∧
      r.start.state.memory.ByteEq m ∧ r.start.state.world = w
  suffices h : AtReturn Q nd (some mid) from h mid rfl
  have hs := hs.toPrefix
  dsimp only [t_2e2b_c45] at hs
  step_spine_all
  apply cpsPre_branch hs hc hst hm hw
  · intro _ _ hs _ _ _ _
    dsimp only [t_2e3d_c45] at hs
    cases hs
  · intro nx passed hs hc hst hm hw
    dsimp only [t_2e3e_c45] at hs
    step_spine_all
    apply cpsPre_ret hs hc hst hm hw
    intro _ eq _ hst hm hw _ same
    cases Option.some.inj (eq.symm.trans same)
    have checked : (balance + amount).ltCheck balance = 0 := by
      change ((((balance + amount).ltCheck balance).eqCheck 0).eqCheck 0).eqCheck 0 ≠ 0 at passed
      simpa only [U256.eqCheck_ne_zero_iff, U256.eqCheck_eq_zero_iff] using passed
    have valid := U256.ltCheck_eq_zero_iff.mp checked
    rw [U256.lt_iff_toNat_lt_toNat, U256.toNat_add, Nat.lowBits] at valid
    have balanceLt := U256.toNat_lt balance
    have amountLt := U256.toNat_lt amount
    have fits : balance.toNat + amount.toNat < 2 ^ 256 := by
      by_contra over
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at valid
      omega
    have natural : (balance + amount).toNat = balance.toNat + amount.toNat := by
      rw [U256.toNat_add, Nat.lowBits, Nat.mod_eq_of_lt fits]
    exact ⟨natural, hst, hm, hw⟩

end Blanc.Lift.Usdc.ImplV1

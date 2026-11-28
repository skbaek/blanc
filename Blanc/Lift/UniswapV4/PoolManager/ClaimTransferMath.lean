import Blanc.Lift.UniswapV4.PoolManager.SyncSettleSlice
import Blanc.Lift.WordBits

/-! Checked unsigned subtraction and addition used by the deployed ERC-6909 transfers. -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

private theorem debit_eq {x y : U256} (ok : (x - y).gtCheck x = 0) :
    (x - y).toNat + y.toNat = x.toNat := by
  have valid := U256.gtCheck_eq_zero_iff.mp ok
  rw [U256.lt_iff_toNat_lt_toNat] at valid
  have fits : y ≤ x := by
    rw [U256.le_iff_toNat_le_toNat]
    by_contra h
    have hx := U256.toNat_lt x
    have hy := U256.toNat_lt y
    rw [U256.toNat_sub, Nat.lowBits, Nat.mod_eq_of_lt (by omega)] at valid
    omega
  rw [U256.toNat_sub_eq_of_le _ _ fits]
  exact Nat.sub_add_cancel (U256.toNat_le_toNat fits)

private theorem credit_eq {x y : U256} (ok : x.gtCheck (x + y) = 0) :
    (x + y).toNat = x.toNat + y.toNat := by
  have valid := U256.gtCheck_eq_zero_iff.mp ok
  rw [U256.lt_iff_toNat_lt_toNat, U256.toNat_add, Nat.lowBits] at valid
  have hx := U256.toNat_lt x
  have hy := U256.toNat_lt y
  have fits : x.toNat + y.toNat < 2 ^ 256 := by
    by_contra h
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at valid
    omega
  rw [U256.toNat_add, Nat.lowBits, Nat.mod_eq_of_lt fits]

/-- A successful return from the checked debit helper subtracts the exact natural amount. -/
theorem claim_debit_run {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {x y ret : U256} {rest : List U256} {m : Memory} {w : World} {o : Outcome}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_2fed_c123 o)
    (hst : s.stack = x :: y :: ret :: rest) (hm : s.memory.ByteEq m) (hw : s.world = w) :
    ReturnsPred (fun st => (x - y).toNat + y.toNat = x.toNat ∧ st.stack = (x - y) :: rest ∧
      st.memory.ByteEq m ∧ st.world = w) o := by
  dsimp only [t_2fed_c123] at hs
  step_runp_all
  apply runp_branch hs hst hm hw
  · intro s ok hs hst hm hw
    dsimp only [t_2ff9_c123] at hs
    norm_stack_runp hst
    apply runp_ret hs hst hm hw
    intro _ hs' hm' hw'
    exact ⟨debit_eq ok, hs', hm', hw'⟩
  · intro _ _ hs _ _ _
    exact runp_revertOnly_ret (by decide +kernel) hs

/-- A successful return from the checked credit helper adds the exact natural amount. -/
theorem claim_credit_run {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {x y ret : U256} {rest : List U256} {m : Memory} {w : World} {o : Outcome}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_2ffa_c124 o)
    (hst : s.stack = x :: y :: ret :: rest) (hm : s.memory.ByteEq m) (hw : s.world = w) :
    ReturnsPred (fun st => (x + y).toNat = x.toNat + y.toNat ∧ st.stack = (x + y) :: rest ∧
      st.memory.ByteEq m ∧ st.world = w) o := by
  dsimp only [t_2ffa_c124] at hs
  step_runp_all
  apply runp_branch hs hst hm hw
  · intro s ok hs hst hm hw
    dsimp only [t_3006_c124] at hs
    norm_stack_runp hst
    apply runp_ret hs hst hm hw
    intro _ hs' hm' hw'
    exact ⟨credit_eq ok, hs', hm', hw'⟩
  · intro _ _ hs _ _ _
    exact runp_revertOnly_ret (by decide +kernel) hs

end Blanc.Lift.UniswapV4.PoolManager

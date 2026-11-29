import Blanc.Lift.UniswapV4.PoolManager.SwapIterCallees
import Blanc.Lift.UniswapV4.PoolManager.SyncSettleSlice

/-! Arithmetic used by the deployed donation body. -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits

/-- The donation's `SHL 128; DIV` computes the unwrapped floor on a checked amount. -/
theorem donate_div_eq_floor {amount liquidity : U256}
    (ha : amount.toNat < 2 ^ 127) (hl : liquidity ≠ 0) :
    ((amount <<< 128) / liquidity).toNat = amount.toNat * 2 ^ 128 / liquidity.toNat := by
  have hproduct : amount.toNat * 2 ^ 128 < 2 ^ 256 := by
    calc
      _ < 2 ^ 128 * 2 ^ 128 := Nat.mul_lt_mul_of_pos_right (by omega) (by decide)
      _ = _ := by decide
  rw [U256.toNat_div hl, U256.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hproduct]

private theorem donate_credit_floor {v : Blanc.CL.PoolView} {a₀ a₁ : Nat}
    (hL : v.liquidity ≠ 0) (h₀ : a₀ < 2 ^ 127) (h₁ : a₁ < 2 ^ 127) (i : Fin 2) :
    Blanc.CL.donateCredit v a₀ a₁ i =
      some ⟨v.tick, (if i = 0 then a₀ else a₁) * 2 ^ 128 / v.liquidity⟩ := by
  unfold Blanc.CL.donateCredit
  rw [ite_eq_right (by omega)]
  dsimp only
  have hsize : (if i = 0 then a₀ else a₁) < 2 ^ 128 := by
    split <;> omega
  by_cases hp : 0 < (if i = 0 then a₀ else a₁)
  · rw [ite_eq_left hp, Blanc.CL.growthCredit_eq hL hsize]
  · have hzero : (if i = 0 then a₀ else a₁) = 0 := by omega
    rw [ite_eq_right hp, hzero, Nat.zero_mul, Nat.zero_div]

/-- The checked body inputs determine both specification credits, including a zero side. -/
theorem donate_credit_word {v : Blanc.CL.PoolView} {a₀ a₁ L : U256}
    (hL : L ≠ 0) (hview : v.liquidity = L.toNat)
    (h₀ : a₀.toNat < 2 ^ 127) (h₁ : a₁.toNat < 2 ^ 127) (i : Fin 2) :
    Blanc.CL.donateCredit v a₀.toNat a₁.toNat i =
      some ⟨v.tick, (((if i = 0 then a₀ else a₁) <<< 128) / L).toNat⟩ := by
  have hL' : v.liquidity ≠ 0 := fun h => hL (U256.toNat_inj _ 0 (hview.symm.trans h))
  rw [donate_credit_floor hL' h₀ h₁]
  by_cases hi : i = 0
  · simp only [ite_eq_left hi, hview]
    exact congrArg (fun n => some (⟨v.tick, n⟩ : Blanc.CL.StepCredit)) (donate_div_eq_floor h₀ hL).symm
  · simp only [ite_eq_right hi, hview]
    exact congrArg (fun n => some (⟨v.tick, n⟩ : Blanc.CL.StepCredit)) (donate_div_eq_floor h₁ hL).symm

end Blanc.Lift.UniswapV4.PoolManager

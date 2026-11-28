import Blanc.Lift.UniswapV4.PoolManager.SwapIterCallees
import Blanc.Lift.UniswapV4.PoolManager.SyncSettleSlice

/-! Arithmetic and the checked cast used by the deployed donation body. -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits

/-- The existing `SafeCast.toInt128` proof applied at a certified spine return. -/
theorem donate_cast_spine {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P : Frame.Run.Node → Prop} {ctx : CallContext} {x retAddr : U256}
    {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_30aa_c128 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: retAddr :: rest) (hm : nd.start.state.memory.ByteEq mem) :
    SpineSeg P (fun mid => x.toNat < 2 ^ 127 ∧
      mid.start.state.stack = U256.signextend 15 x :: rest ∧
      mid.start.state.memory.ByteEq mem ∧ mid.start.state.world = nd.start.state.world) nd endN := by
  refine spineSeg_of_noSStoreEntry (k := 128) (by decide +kernel) rfl hs ?_
  intro mid he
  subst endN
  have hrun : SFunc.RunP (StepIn nd) cert.prog nd.start.context nd.start.state t_30aa_c128
      (.returned mid.start.state) :=
    hs.toRunP (ex := .finished [] nd.start.state) (VisitOf.self nd.run) (fun h => nomatch h)
  rw [hc] at hrun
  exact c128_spec hrun hst hm rfl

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

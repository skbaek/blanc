import Blanc.CL.Model.RefinesWitness

/-!
# The operation-level control: a removal that credits the principal rounded up breaks the law

Finding 3 of the model's review: the two controls of `Controls.lean` refute the step a proof
takes on a lemma instance, and mention no operation of the model. Here the law itself is refuted
for a variant of the model's operation.

`modifyLiquidityUp` is `modifyLiquidity` with one change: a removal credits the principal rounded
**up** (`principalUp`) instead of down (`principalDown`); everything else, the pool it leaves
included, is the model's. On the witness pool (`wPool`: well formed, one position of liquidity 1
over `[-60, 60)` at price `2^96`), removing the whole position is credited one unit of token 0
where the exact principal removed is below one unit, so the potential plus what it hands the
protocol exceeds the potential plus the charge: `control_modify_up`. The same removal under the
model's own `modifyLiquidity` satisfies the law (`modifyLiquidity_law`), and here it returns and
credits `0` (`control_modify_down`).

The checks are kernel evaluations of the concrete operation (`decide +kernel`): one position,
two ticks, small numbers.
-/

namespace Blanc.CL.Model

open TickMath SqrtPriceMath PositionKey

variable {K : Type} [PositionKey K] [DecidableEq K]

/-- **The variant**: `modifyLiquidity` whose removal credits the principal rounded up. -/
def modifyLiquidityUp (s : Pool K) (k : K) (d : Int) : Option (Pool K × Charge) :=
  (modifyLiquidity s k d).map fun r =>
    if d < 0 then
      (r.1, { r.2 with
        amount0 := r.2.amount0 - ((principalUp 0 d.natAbs (lower k) (upper k) s.sqrtPrice s.tick : Int)
          - principalDown 0 d.natAbs (lower k) (upper k) s.sqrtPrice s.tick)
        amount1 := r.2.amount1 - ((principalUp 1 d.natAbs (lower k) (upper k) s.sqrtPrice s.tick : Int)
          - principalDown 1 d.natAbs (lower k) (upper k) s.sqrtPrice s.tick) })
    else r

/-- Whether an operation's result breaks the law on side `i` from `s`. -/
def lawBroken (s : Pool K) (i : Fin 2) : Option (Pool K × Charge) → Bool
  | some (s', c) => decide (s.potential i + c.amount i < s'.potential i + c.protocol i)
  | none => false

/-- Whether an operation's result keeps the law on side `i` from `s`, with the charge `a`. -/
def lawKept (s : Pool K) (i : Fin 2) (a : Int) : Option (Pool K × Charge) → Bool
  | some (s', c) => decide (s'.potential i + c.protocol i ≤ s.potential i + c.amount i ∧ c.amount i = a)
  | none => false

theorem lawBroken_iff {s : Pool K} {i : Fin 2} {r : Option (Pool K × Charge)}
    (h : lawBroken s i r = true) :
    ∃ s' c, r = some (s', c) ∧ s.potential i + c.amount i < s'.potential i + c.protocol i := by
  match r, h with
  | some (s', c), h => exact ⟨s', c, rfl, of_decide_eq_true h⟩

/-- The concrete check: the variant's full removal from the witness pool breaks the law on
side 0. -/
theorem control_modify_up_check : lawBroken wPool 0 (modifyLiquidityUp wPool wKey (-1)) = true := by
  decide +kernel

/-- The concrete check: the model's own full removal keeps it, crediting nothing on side 0. -/
theorem control_modify_down_check : lawKept wPool 0 0 (modifyLiquidity wPool wKey (-1)) = true := by
  decide +kernel

/-- **The operation-level control (i).** At a well-formed state, the variant whose removal
credits the principal rounded up breaks fact (i): the potential plus what the removal hands the
protocol exceeds the potential plus its charge. -/
theorem control_modify_up :
    WellFormed wPool ∧ ∃ s' c, modifyLiquidityUp wPool wKey (-1) = some (s', c) ∧
      wPool.potential 0 + c.amount 0 < s'.potential 0 + c.protocol 0 :=
  ⟨wPool_wellFormed, lawBroken_iff control_modify_up_check⟩

end Blanc.CL.Model

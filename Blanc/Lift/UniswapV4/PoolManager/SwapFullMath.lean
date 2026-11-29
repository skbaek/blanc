import Blanc.Lift.UniswapV4.PoolManager.SwapIterRules
import Blanc.Lift.FullMathWord

/-!
# `FullMath.mulDiv` on the bytes (`c191`, `c177`, `c187`, `c182`)

Proves the bytecode specifications of the `FullMath` entries carried by `IterRules`:
* `c191_spec`: `FullMath.mulDiv(x, y, z)` (`t_5943_c191`), Remco Bloemen's 512-bit trick +
  2-adic splitting + 6-step Hensel-Newton inverse mod `2^256` (`mulDiv_word_formula` of the shared
  `Blanc.Lift.FullMathWord`);
* `c177_spec`: `FullMath.mulDiv(x, y, 10^6)` (`t_5785_c177`), with constant-folded `k = 6` and
  inverse mod `2^256` (`mulDiv_shift_formula`);
* `c187_spec`: `FullMath.mulDiv(x, Q96, y)` (`t_588a_c187`), instantiating the general 512-bit
  formula at `(x, Q96, y)`;
* `c182_spec`: `FullMath.mulDivRoundingUp(x, y, z)`, via `c182_of_c191`.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits Jaune.WordRepresentation Blanc.CL.FullMath
  Blanc.Lift.FullMathWord

/-! ### Constants, `cps_ternary`, and `Q96` shift -/

def q96W : U256 :=
  Bytes.toU256 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def e6W : U256 := Bytes.toU256 [15, 66, 64]

private def inv15625W : U256 :=
  Bytes.toU256 [222, 143, 108, 239, 237, 99, 69, 73, 182, 44, 119, 87, 79, 114, 46, 26, 197, 126,
    35, 242, 77, 143, 213, 203, 121, 15, 182, 86, 104, 194, 97, 57]

theorem q96W_toNat : q96W.toNat = Blanc.CL.SqrtPriceMath.q96 := by decide

theorem q96W_ne_zero : q96W ≠ 0 := by decide

private theorem e6W_ne_zero : e6W ≠ 0 := by decide

private theorem e6W_toNat : e6W.toNat = 1000000 := by decide

theorem q96W_def :
    Bytes.toU256 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = q96W := rfl

private theorem e6W_def : Bytes.toU256 [15, 66, 64] = e6W := rfl

private theorem inv15625W_def :
    Bytes.toU256 [222, 143, 108, 239, 237, 99, 69, 73, 182, 44, 119, 87, 79, 114, 46, 26, 197, 126,
      35, 242, 77, 143, 213, 203, 121, 15, 182, 86, 104, 194, 97, 57] = inv15625W := rfl

private theorem shiftLeft_q96 (x : U256) :
    x <<< (Bytes.toU256 [96]).toNat = x * q96W := by
  apply U256.toNat_inj
  rw [U256.toNat_shiftLeft, show (Bytes.toU256 [96]).toNat = 96 by decide, Nat.shiftLeft_eq,
    U256.toNat_mul, q96W_toNat, show Blanc.CL.SqrtPriceMath.q96 = 2 ^ 96 from rfl, Nat.lowBits_eq]

theorem cps_ternary {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {mem : Memory}
    {op : PlainOp} {fn : U256 → U256 → U256 → U256} {cost : Nat} {x y z : U256}
    {rest : List U256} (hne : op ≠ .sstore) (hf : PlainOp.family op = .word (.ternary fn cost))
    (hs : SFunc.RunSpine c nd (.next (.plain op) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: y :: z :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = fn x y z :: rest → nx.start.state.memory.ByteEq mem →
      SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN :=
  cpsW_ternary hne hf hs hctx hst hmem rfl (fun nx hs' hc' hst' hm' _ => k nx hs' hc' hst' hm')

/-! ### The constant-folded `10^6` divisor -/

/-- `c177`'s constant-folded `mulDiv(x, y, 10^6)`: `mulDiv_shift_formula` at `10^6 = 2^6 · 15625`. -/
private theorem mulDiv_e6_formula (x y : U256)
    (hlt : x.toNat * y.toNat / 2 ^ 256 < 1000000) :
    let p0 := x * y
    let p1 := U256.mulmod x y maxU256 - p0 - (U256.mulmod x y maxU256).ltCheck p0
    let rem := U256.mulmod x y e6W
    let p1' := p1 - rem.gtCheck p0
    let p0' := p0 - rem
    ((U256.or (p0' >>> (Bytes.toU256 [6]).toNat) (p1' <<< (Bytes.toU256 [250]).toNat)) *
        inv15625W).toNat = x.toNat * y.toNat / 1000000 := by
  rw [show (Bytes.toU256 [6]).toNat = 6 by decide, show (Bytes.toU256 [250]).toNat = 256 - 6 by decide,
    ← e6W_toNat]
  exact mulDiv_shift_formula x y e6W inv15625W 6 e6W_ne_zero (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by rw [e6W_toNat]; exact hlt)

/-! ### Bytecode walks for `c191`, `c177`, `c187`, `c182` -/

theorem c191_spec : c191Spec := by
  intro nd endN P x y z retA rest mem _ hs hst hm
  have hc : nd.start.context = nd.start.context := rfl
  dsimp only [t_5943_c191] at hs
  step_cps_all
  refine cps_ternary (by decide) rfl hs hc hst hm fun nx hs hc hst hm => ?_
  rw [maxU256_def] at hst
  step_cps_all
  try norm_stack hst
  apply cps_branch hs hc hst hm
  · intro nx hz hs hc hst hm
    have hlt : x.toNat * y.toNat / 2 ^ 256 < z.toNat := by
      have hgt0 := U256.eqCheck_eq_zero_iff.mp hz
      have := U256.gtCheck_ne_zero_iff.mp hgt0
      rw [U256.lt_iff_toNat_lt_toNat, mul512_hi] at this
      exact this
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, show (0 : U256).toNat = 0 from rfl] at hlt
      omega
    dsimp only [t_5981_c191] at hs
    step_cps_all
    apply cps_branch hs hc hst hm
    · intro nx _ hs hc hst hm
      dsimp only [t_5986_c191] at hs
      step_cps_all
      refine cps_ternary (by decide) rfl hs hc hst hm fun nx hs hc hst hm => ?_
      step_cps_all
      try norm_stack hst
      apply cps_ret hs hst hm
      intro mid _ _ hst' hm'
      refine ⟨_, ?_, hst', hm'⟩
      dsimp only
      rw [mulDiv_eq_of_hi hz0 hlt]
      exact congrArg some (mulDiv_word_formula x y z hz0 hlt).symm
    · intro nx hzf hs hc hst hm
      dsimp only [t_59da_c191] at hs
      step_cps_all
      try norm_stack hst
      apply cps_ret hs hst hm
      intro mid _ _ hst' hm'
      refine ⟨_, ?_, hst', hm'⟩
      exact mulDiv_fast_of_p1_zero hz0 hzf
  · intro nx _ hs _ _ _
    exact spineSeg_noSStore_alwaysHalts (by decide +kernel) (by decide) hs

theorem c177_spec : c177Spec := by
  intro nd endN P x y retA rest mem _ hs hst hm
  have hc : nd.start.context = nd.start.context := rfl
  dsimp only [t_5785_c177] at hs
  step_cps_all
  refine cps_ternary (by decide) rfl hs hc hst hm fun nx hs hc hst hm => ?_
  rw [maxU256_def] at hst
  step_cps_all
  rw [e6W_def] at hst
  try norm_stack hst
  apply cps_branch hs hc hst hm
  · intro nx hz hs hc hst hm
    have hlt : x.toNat * y.toNat / 2 ^ 256 < 1000000 := by
      have hgt0 := U256.eqCheck_eq_zero_iff.mp hz
      have := U256.gtCheck_ne_zero_iff.mp hgt0
      rw [U256.lt_iff_toNat_lt_toNat, mul512_hi, e6W_toNat] at this
      exact this
    dsimp only [t_57c5_c177] at hs
    step_cps_all
    apply cps_branch hs hc hst hm
    · intro nx _ hs hc hst hm
      dsimp only [t_57ca_c177] at hs
      step_cps_all
      refine cps_ternary (by decide) rfl hs hc hst hm fun nx hs hc hst hm => ?_
      step_cps_all
      rw [e6W_def, inv15625W_def] at hst
      try norm_stack hst
      apply cps_ret hs hst hm
      intro mid _ _ hst' hm'
      refine ⟨_, ?_, hst', hm'⟩
      dsimp only
      rw [← e6W_toNat, mulDiv_eq_of_hi e6W_ne_zero (by rw [e6W_toNat]; exact hlt), e6W_toNat]
      exact congrArg some (mulDiv_e6_formula x y hlt).symm
    · intro nx hzf hs hc hst hm
      dsimp only [t_5804_c177] at hs
      step_cps_all
      rw [e6W_def] at hst
      try norm_stack hst
      apply cps_ret hs hst hm
      intro mid _ _ hst' hm'
      refine ⟨_, ?_, hst', hm'⟩
      dsimp only
      rw [← e6W_toNat]
      exact mulDiv_fast_of_p1_zero e6W_ne_zero hzf
  · intro nx _ hs _ _ _
    exact spineSeg_noSStore_alwaysHalts (by decide +kernel) (by decide) hs

theorem c187_spec : c187Spec := by
  intro nd endN P x y retA rest mem _ hs hst hm
  have hc : nd.start.context = nd.start.context := rfl
  dsimp only [t_588a_c187] at hs
  step_cps_all
  refine cps_ternary (by decide) rfl hs hc hst hm fun nx hs hc hst hm => ?_
  rw [shiftLeft_q96, maxU256_def, q96W_def] at hst
  step_cps_all
  try norm_stack hst
  apply cps_branch hs hc hst hm
  · intro nx hz hs hc hst hm
    have hlt : x.toNat * q96W.toNat / 2 ^ 256 < y.toNat := by
      have hgt0 := U256.eqCheck_eq_zero_iff.mp hz
      have := U256.gtCheck_ne_zero_iff.mp hgt0
      rw [U256.lt_iff_toNat_lt_toNat, mul512_hi] at this
      exact this
    have hy0 : y ≠ 0 := by
      intro h
      rw [h, show (0 : U256).toNat = 0 from rfl] at hlt
      omega
    dsimp only [t_58d6_c187] at hs
    step_cps_all
    apply cps_branch hs hc hst hm
    · intro nx _ hs hc hst hm
      dsimp only [t_58db_c187] at hs
      step_cps_all
      refine cps_ternary (by decide) rfl hs hc hst hm fun nx hs hc hst hm => ?_
      rw [q96W_def] at hst
      step_cps_all
      try norm_stack hst
      apply cps_ret hs hst hm
      intro mid _ _ hst' hm'
      refine ⟨_, ?_, hst', hm'⟩
      dsimp only
      rw [← q96W_toNat, mulDiv_eq_of_hi hy0 hlt]
      exact congrArg some (mulDiv_word_formula x q96W y hy0 hlt).symm
    · intro nx hzf hs hc hst hm
      dsimp only [t_593c_c187] at hs
      step_cps_all
      try norm_stack hst
      apply cps_ret hs hst hm
      intro mid _ _ hst' hm'
      refine ⟨_, ?_, hst', hm'⟩
      dsimp only
      rw [← q96W_toNat]
      exact mulDiv_fast_of_p1_zero hy0 hzf
  · intro nx _ hs _ _ _
    exact spineSeg_noSStore_alwaysHalts (by decide +kernel) (by decide) hs

theorem c182_spec : c182Spec := c182_of_c191 c191_spec

end Blanc.Lift.UniswapV4.PoolManager

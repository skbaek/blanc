import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityPosition
import Blanc.Lift.UniswapV4.PoolManager.SwapSqrtPriceMath

/-!
# The deployed `modifyLiquidity` fees owed

`c162` is `FullMath.mulDiv(x, y, Q128)`, which `Position.update` uses for the fees owed on both
sides.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits Jaune.WordRepresentation Blanc.CL.FullMath
  Blanc.Lift.FullMathWord

/-- `Q128 = 2^128` as a word. -/
def q128ValW : U256 :=
  Bytes.toU256 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem q128ValW_toNat : q128ValW.toNat = 2 ^ 128 := by decide

theorem q128ValW_ne_zero : q128ValW ≠ 0 := by decide

theorem q128ValW_def :
    Bytes.toU256 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = q128ValW := rfl

def c162Spec : Prop :=
  EntryRule2 t_5703_c162 (fun _ _ => True) fun x y r =>
    Blanc.CL.FullMath.mulDiv x.toNat y.toNat (2 ^ 128) = some r.toNat

/-- `c162`'s constant-folded `mulDiv(x, y, Q128)`: `mulDiv_shift_formula` at `2^128`, whose odd
part `1` has inverse `1`. -/
private theorem mulDiv_q128_formula (a b : U256)
    (hlt : a.toNat * b.toNat / 2 ^ 256 < 2 ^ 128) :
    let p0 := a * b
    let p1 := U256.mulmod a b maxU256 - p0 - (U256.mulmod a b maxU256).ltCheck p0
    let rem := U256.mulmod a b q128ValW
    let p1' := p1 - rem.gtCheck p0
    let p0' := p0 - rem
    (U256.or (p0' >>> (Bytes.toU256 [128]).toNat) (p1' <<< (Bytes.toU256 [128]).toNat)).toNat =
      a.toNat * b.toNat / 2 ^ 128 := by
  intro p0 p1 rem p1' p0'
  have h := mulDiv_shift_formula a b q128ValW 1 128 q128ValW_ne_zero (by decide) (by decide) (by decide)
    (by decide) (by decide +kernel) (by rw [q128ValW_toNat]; exact hlt)
  dsimp only at h
  rw [U256.toNat_mul, show (1 : U256).toNat = 1 by decide, Nat.mul_one, Nat.lowBits_eq,
    Nat.mod_eq_of_lt (U256.toNat_lt _), q128ValW_toNat] at h
  rw [show (Bytes.toU256 [128]).toNat = 128 by decide]
  exact h

theorem c162_spec : c162Spec := by
  intro nd endN P x y retA rest mem _ hs hst hm
  have hc : nd.start.context = nd.start.context := rfl
  dsimp only [t_5703_c162] at hs
  step_cps_all
  refine cps_ternary (by decide) rfl hs hc hst hm fun nx hs hc hst hm => ?_
  rw [maxU256_def] at hst
  step_cps_all
  rw [q128ValW_def] at hst
  try norm_stack hst
  apply cps_branch hs hc hst hm
  · intro nx hz hs hc hst hm
    have hlt : x.toNat * y.toNat / 2 ^ 256 < 2 ^ 128 := by
      have hgt0 := U256.eqCheck_eq_zero_iff.mp hz
      have := U256.gtCheck_ne_zero_iff.mp hgt0
      rw [U256.lt_iff_toNat_lt_toNat, mul512_hi, q128ValW_toNat] at this
      exact this
    dsimp only [t_5752_c162] at hs
    step_cps_all
    apply cps_branch hs hc hst hm
    · intro nx _ hs hc hst hm
      dsimp only [t_5757_c162] at hs
      step_cps_all
      refine cps_ternary (by decide) rfl hs hc hst hm fun nx hs hc hst hm => ?_
      rw [q128ValW_def] at hst
      step_cps_all
      try norm_stack hst
      apply cps_ret hs hst hm
      intro mid _ _ hst' hm'
      refine ⟨_, ?_, hst', hm'⟩
      dsimp only
      have hfit : x.toNat * y.toNat / 2 ^ 128 < 2 ^ 256 := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 128), show (2 : Nat) ^ 256 * 2 ^ 128 = 2 ^ 128 * 2 ^ 256 by ring]
        exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 256)).mp hlt
      rw [Blanc.CL.FullMath.mulDiv_of_cond (by decide) hfit]
      exact congrArg some (mulDiv_q128_formula x y hlt).symm
    · intro nx hzf hs hc hst hm
      dsimp only [t_577c_c162] at hs
      step_cps_all
      try norm_stack hst
      apply cps_ret hs hst hm
      intro mid _ _ hst' hm'
      refine ⟨_, ?_, hst', hm'⟩
      dsimp only
      have hf := mulDiv_fast_of_p1_zero q128ValW_ne_zero hzf
      rw [q128ValW_toNat] at hf
      have hdiv : ((x * y) >>> (Bytes.toU256 [128]).toNat).toNat = (x * y / q128ValW).toNat := by
        rw [U256.toNat_shiftRight, show (Bytes.toU256 [128]).toNat = 128 by decide,
          Nat.shiftRight_eq_div_pow, U256.toNat_div q128ValW_ne_zero, q128ValW_toNat]
      rw [hdiv]
      exact hf
  · intro nx _ hs _ _ _
    exact spineSeg_noSStore_alwaysHalts (by decide +kernel) (by decide) hs

/-- `c128` (`SafeCast.toInt128(uint256)`) on the spine: it checks `x < 2^127` and returns the
word unchanged. -/
theorem c128_spine_spec {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {P : Frame.Run.Node → Prop}
    {ctx : CallContext} {x retA : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_30aa_c128 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: retA :: rest) (hm : nd.start.state.memory.ByteEq mem) :
    SpineSeg P
      (fun mid => ∃ r : U256, (x.toNat < 2 ^ 127 ∧ r = x) ∧
        mid.start.state.stack = r :: rest ∧ mid.start.state.memory.ByteEq mem)
      nd endN := by
  dsimp only [t_30aa_c128] at hs
  step_cps_all
  apply cps_branch hs hc hst hm
  · intro nx hz hs hc hst hm
    have hlt : x.toNat < 2 ^ 127 := by
      rw [U256.eqCheck_eq_zero_iff, U256.ltCheck_ne_zero_iff, U256.lt_iff_toNat_lt_toNat] at hz
      exact hz
    dsimp only [t_30c3_c128] at hs
    step_cps_all
    norm_stack hst
    apply cps_ret hs hst hm
    intro mid _ _ hst' hm'
    refine ⟨_, ⟨hlt, ?_⟩, hst', hm'⟩
    apply U256.toInt_inj
    have hi := toInt_of_toNat_lt (D := x) (by omega)
    rw [toInt_sx15, bmod_eq_self (k := 128) (by decide)] <;> rw [hi] <;> omega
  · intro nx _ hs _ _ _
    exact spineSeg_noSStore_alwaysHalts (by decide +kernel) (by decide) hs

/-- `Position.update`'s fees owed: `mulDiv(inside - last, liquidity, Q128)` on both sides, each
checked by `SafeCast.toInt128`, and the two last-growth words of the position set to the
current inside growths. -/
def FeesOwedAt (a : Address) (slot liq in0 in1 c0 c1 : U256) (W W' : World) : Prop :=
  Blanc.CL.FullMath.mulDiv (in0 - sget W a (slot + 1)).toNat liq.toNat (2 ^ 128) = some c0.toNat ∧
  Blanc.CL.FullMath.mulDiv (in1 - sget W a (slot + 2)).toNat liq.toNat (2 ^ 128) = some c1.toNat ∧
  c0.toNat < 2 ^ 127 ∧ c1.toNat < 2 ^ 127 ∧
  WorldKeeps a [slot + 1, slot + 2] W W' ∧ sget W' a (slot + 1) = in0 ∧ sget W' a (slot + 2) = in1

/-- The packed `BalanceDelta` of the fees owed: `c0` in the high and `c1` in the low 128 bits. -/
def feesDeltaWord (c0 c1 : U256) : U256 := (c0 <<< (Bytes.toU256 [128]).toNat).or (mask128W.and c1)

/-- From the fee-owed computation `t_173e_c19` to the principal or tick-clearing branch: both
fee amounts, their casts, the two last-growth stores, and the packed fee delta. -/
theorem liquidity_fees_walk {F m nd : Frame.Run.Node} {G : Prop} {ctx : CallContext} {W : World} {M : Memory}
    {liq in0 in1 slot d pid off len up lo : U256}
    (hs : SFunc.RunSpine cert nd t_173e_c19 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = [liq, in1, slot, Bytes.toU256 [0x17, 0x69],
        Bytes.toU256 [0x17, 0x6f], in0, up, d, 0, Nat.toU256 0x140, pid, Nat.toU256 0x280, off, len,
        Bytes.toU256 [0x18, 0x4e], Bytes.toU256 [0x18, 0x60], lo, Nat.toU256 0xa0, Bytes.toU256 [0x40],
        Nat.toU256 0x5a6bcfda])
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W) (valid : Blanc.CL.InI 128 d.toInt)
    (k : ∀ nx c0 c1 (neg : Bool), SFunc.RunSpine cert nx (bif neg then t_19dc_c19 else t_1794_c20) none →
      nx.start.context = ctx →
      nx.start.state.stack = [Nat.toU256 0x280, lo, up, d, 0, Nat.toU256 0x140, pid, feesDeltaWord c0 c1, off, len,
        Bytes.toU256 [0x18, 0x4e], Bytes.toU256 [0x18, 0x60], feesDeltaWord c0 c1, Nat.toU256 0xa0,
        Bytes.toU256 [0x40], Nat.toU256 0x5a6bcfda] →
      nx.start.state.memory.ByteEq M → (neg = true ↔ d.toInt < 0) →
      FeesOwedAt ctx.recipient slot liq in0 in1 c0 c1 W nx.start.state.world → SwapInputWalk F m G nx none) :
    SwapInputWalk F m G nd none := by
  have sign : (Bytes.toU256 [15]).signextend d = d := by
    apply U256.toInt_inj
    rw [toInt_sx15, bmod_eq_self (k := 128) (by decide) valid.1 valid.2]
  dsimp only [t_173e_c19] at hs
  step_spine_all
  refine WithQuietPrefix.readCall (g := t_5703_c162) (entry := fun _ => false) (fun _ _ h _ => by cases h)
    rfl (by decide +kernel) entriesNoWorldWrite_ok (by decide +kernel) hs hc hst hm hw
    (fun _ _ run _ st mem _ => (c162_spec _ _ (fun _ => True) _ _ _ _ _ trivial run st mem).2 _ rfl) ?_
  intro nx hs hc data hw
  obtain ⟨f0, mul0, hst, hm⟩ := data
  dsimp only [t_1755_c19] at hs
  step_spine_all
  norm_stack hst
  refine WithQuietPrefix.readCall (g := t_5703_c162) (entry := fun _ => false) (fun _ _ h _ => by cases h)
    rfl (by decide +kernel) entriesNoWorldWrite_ok (by decide +kernel) hs hc hst hm hw
    (fun _ _ run _ st mem _ => (c162_spec _ _ (fun _ => True) _ _ _ _ _ trivial run st mem).2 _ rfl) ?_
  intro nx hs hc data hw
  obtain ⟨f1, mul1, hst, hm⟩ := data
  dsimp only [t_1761_c19] at hs
  step_spine_all
  refine liquidity_store (ks := [slot + Bytes.toU256 [1]]) hs hc hst hm hw (List.mem_singleton_self _) ?_
  intro nx hs hc hst hm first keeps1
  have hw := rfl (a := nx.start.state.world)
  refine liquidity_store (ks := [slot + Bytes.toU256 [2]]) hs hc hst hm hw (List.mem_singleton_self _) ?_
  intro nx hs hc hst hm second keeps2
  obtain ⟨W2, hw⟩ : ∃ W2, nx.start.state.world = W2 := ⟨_, rfl⟩
  rw [hw] at second keeps2
  step_spine_all
  norm_stack hst
  refine WithQuietPrefix.readCall (g := t_30aa_c128) (entry := fun _ => false) (fun _ _ h _ => by cases h)
    rfl (by decide +kernel) entriesNoWorldWrite_ok (by decide +kernel) hs hc hst hm hw
    (fun _ _ run cx st mem _ => (c128_spine_spec (P := fun _ => True) run cx st mem).2 _ rfl) ?_
  intro nx hs hc data hw
  obtain ⟨c0, ⟨cast0, rfl⟩, hst, hm⟩ := data
  dsimp only [t_1769_c19] at hs
  step_spine_all
  refine WithQuietPrefix.readCall (g := t_30aa_c128) (entry := fun _ => false) (fun _ _ h _ => by cases h)
    rfl (by decide +kernel) entriesNoWorldWrite_ok (by decide +kernel) hs hc hst hm hw
    (fun _ _ run cx st mem _ => (c128_spine_spec (P := fun _ => True) run cx st mem).2 _ rfl) ?_
  intro nx hs hc data hw
  obtain ⟨c1, ⟨cast1, rfl⟩, hst, hm⟩ := data
  dsimp only [t_176f_c19] at hs
  step_spine_all
  norm_stack hst
  rw [sign] at hst
  have ne12 : slot + Bytes.toU256 [1] ≠ slot + Bytes.toU256 [2] := fun h => by
    have e := congrArg U256.toNat h
    rw [U256.toNat_add, U256.toNat_add, show (Bytes.toU256 [1]).toNat = 1 by decide,
      show (Bytes.toU256 [2]).toNat = 2 by decide] at e
    have := U256.toNat_lt slot
    unfold Nat.lowBits at e
    omega
  have fees (W' : World) (hw : W' = W2) : FeesOwedAt ctx.recipient slot liq in0 in1 c0 c1 W W' := by
    subst hw
    refine ⟨mul0, mul1, cast0, cast1, ?_, ?_, second⟩
    · refine ⟨keeps2.transient.trans keeps1.transient, fun a h => (keeps2.others a h).trans (keeps1.others a h),
        fun j hj => (keeps2.storage j (fun h => hj (List.mem_cons_of_mem _ h))).trans
          (keeps1.storage j (fun h => hj ?_))⟩
      rw [List.mem_singleton.mp h]
      exact List.mem_cons_self ..
    · exact (keeps2.storage _ (fun h => ne12 (List.mem_singleton.mp h))).trans first
  apply cpsStep_branch hs hc hst hm hw
  · intro nx nonneg hs hc hst hm hw
    refine k nx c0 c1 false hs hc hst hm ⟨fun h => absurd h (by decide), fun h => ?_⟩ (fees _ hw)
    exact absurd (U256.sltCheck_ne_zero_iff.mpr h) (fun ne => ne nonneg)
  · intro nx neg hs hc hst hm hw
    exact k nx c0 c1 true hs hc hst hm (iff_of_true rfl (U256.sltCheck_ne_zero_iff.mp neg)) (fees _ hw)

end Blanc.Lift.UniswapV4.PoolManager

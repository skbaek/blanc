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
    {liq in0 in1 slot d pid off len up lo tp : U256}
    (hs : SFunc.RunSpine cert nd t_173e_c19 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = [liq, in1, slot, Bytes.toU256 [0x17, 0x69],
        Bytes.toU256 [0x17, 0x6f], in0, up, d, 0, Nat.toU256 0x140, pid, tp, off, len,
        Bytes.toU256 [0x18, 0x4e], Bytes.toU256 [0x18, 0x60], lo, Nat.toU256 0xa0, Bytes.toU256 [0x40],
        Nat.toU256 0x5a6bcfda])
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W) (valid : Blanc.CL.InI 128 d.toInt)
    (k : ∀ nx c0 c1 (neg : Bool), SFunc.RunSpine cert nx (bif neg then t_19dc_c19 else t_1794_c20) none →
      nx.start.context = ctx →
      nx.start.state.stack = [tp, lo, up, d, 0, Nat.toU256 0x140, pid, feesDeltaWord c0 c1, off, len,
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

namespace Blanc.Lift.UniswapV4.PoolManager.GasModify

open Jaune Blanc.Lift Blanc.Lift.WordBits Blanc.Lift.FullMathWord Jaune.WordRepresentation
open Blanc.Lift.UniswapV4.PoolManager.GasUnlock (nextAt_trie jumpAt_trie)

variable {ctx : CallContext} {P : Frame.Running → Prop} {W : World}

/-- The fee quotient word on the range accepted by `SafeCast.toInt128`. -/
def feeMulDivWord (x y : U256) : U256 := (x * y) >>> U256.toNat 0x80

private theorem feeProductFits {x y : U256}
    (fits : x.toNat * y.toNat / 2 ^ 128 < 2 ^ 127) : x.toNat * y.toNat < 2 ^ 256 :=
  lt_trans ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 128)).mp fits) (by decide)

theorem feeMulDivWord_toNat {x y : U256}
    (fits : x.toNat * y.toNat / 2 ^ 128 < 2 ^ 127) :
    (feeMulDivWord x y).toNat = x.toNat * y.toNat / 2 ^ 128 := by
  unfold feeMulDivWord
  rw [U256.toNat_shiftRight, show (0x80 : U256).toNat = 128 by decide,
    Nat.shiftRight_eq_div_pow, U256.toNat_mul, Nat.lowBits_eq, Nat.mod_eq_of_lt (feeProductFits fits)]

/-- The deployed fee division on a quotient that fits its later signed cast. Its product fits in
one word, so the high-word guard passes and the routine returns through the fast path. -/
theorem fee_muldiv_forward {s : Frame.State} {m : Memory} {G c : Nat} {S : List U256}
    {x y ret : U256} (hc : ctx.code = code)
    (h : Sh W s (x :: y :: ret :: S) m G c)
    (shifts : ctx.block.rules.opcodes.shifts = true)
    (fits : x.toNat * y.toNat / 2 ^ 128 < 2 ^ 127)
    (dest : jumpdestOk code ret.toNat = true) (gas : c + 136 ≤ G)
    (room : S.length + 8 < 1024)
    (k : ∀ t, Sh W t (feeMulDivWord x y :: S) m G (c + 136) →
      Reach ⟨ret.toNat, ctx, t⟩ P) :
    Reach ⟨0x5703, ctx, s⟩ P := by
  let product := x * y
  let mm := U256.mulmod x y maxU256
  let carry := U256.ltCheck mm product
  let diff := mm - product
  let high := diff - carry
  have highNat : high.toNat = 0 :=
    (mul512_hi x y).trans (Nat.div_eq_of_lt (feeProductFits fits))
  have highZero : high = 0 := U256.toNat_inj _ _ highNat
  have highOK : U256.gtCheck q128ValW high = 1 := by rw [highZero]; decide
  have fast : U256.eqCheck diff carry ≠ 0 :=
    U256.eqCheck_ne_zero_iff.mpr (U256.sub_eq_zero_iff'.mp highZero)
  refine h.jumpdest hc (pc := 0x5703) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 1) rfl fun _ h1 => ?_
  refine h1.swap hc 0 rfl (pc := 0x5704) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 4) rfl fun _ h4 => ?_
  refine h4.dup hc 0 rfl (pc := 0x5705) (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 3 < 1024; omega)
    (c + 7) rfl fun _ h7 => ?_
  refine h7.dup hc 2 rfl (pc := 0x5706) (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 4 < 1024; omega)
    (c + 10) rfl fun _ h10 => ?_
  refine h10.binLow hc (pc := 0x5707) (op := .mul) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 3 < 1024; omega) product rfl
    (c + 15) rfl fun _ h15 => ?_
  refine h15.swap hc 1 rfl (pc := 0x5708) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 18) rfl fun _ h18 => ?_
  refine h18.push hc (pc := 0x5709)
    [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change S.length + 4 < 1024; omega) maxU256
    (c + 21) rfl rfl fun _ h21 => ?_
  refine h21.dup hc 2 rfl (pc := 0x572a) (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 5 < 1024; omega)
    (c + 24) rfl fun _ h24 => ?_
  refine h24.dup hc 2 rfl (pc := 0x572b) (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 6 < 1024; omega)
    (c + 27) rfl fun _ h27 => ?_
  refine h27.tern hc (pc := 0x572c) (op := .mulmod) (cost := 8) rfl (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 4 < 1024; omega) mm rfl
    (c + 35) rfl fun _ h35 => ?_
  refine h35.swap hc 1 rfl (pc := 0x572d) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 38) rfl fun _ h38 => ?_
  refine h38.dup hc 3 rfl (pc := 0x572e) (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 5 < 1024; omega)
    (c + 41) rfl fun _ h41 => ?_
  refine h41.dup hc 0 rfl (pc := 0x572f) (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 6 < 1024; omega)
    (c + 44) rfl fun _ h44 => ?_
  refine h44.dup hc 4 rfl (pc := 0x5730) (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 7 < 1024; omega)
    (c + 47) rfl fun _ h47 => ?_
  refine h47.bin hc (pc := 0x5731) (op := .lt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 6 < 1024; omega) carry rfl
    (c + 50) rfl fun _ h50 => ?_
  refine h50.swap hc 3 rfl (pc := 0x5732) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 53) rfl fun _ h53 => ?_
  refine h53.bin hc (pc := 0x5733) (op := .sub) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 5 < 1024; omega) diff rfl
    (c + 56) rfl fun _ h56 => ?_
  refine h56.swap hc 2 rfl (pc := 0x5734) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 59) rfl fun _ h59 => ?_
  refine h59.dup hc 0 rfl (pc := 0x5735) (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 6 < 1024; omega)
    (c + 62) rfl fun _ h62 => ?_
  refine h62.dup hc 4 rfl (pc := 0x5736) (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 7 < 1024; omega)
    (c + 65) rfl fun _ h65 => ?_
  refine h65.bin hc (pc := 0x5737) (op := .sub) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 6 < 1024; omega) high rfl
    (c + 68) rfl fun _ h68 => ?_
  refine h68.swap hc 3 rfl (pc := 0x5738) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 71) rfl fun _ h71 => ?_
  refine h71.dup hc 4 rfl (pc := 0x5739) (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 7 < 1024; omega)
    (c + 74) rfl fun _ h74 => ?_
  refine h74.push hc (pc := 0x573a)
    [0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change S.length + 8 < 1024; omega) q128ValW
    (c + 77) rfl rfl fun _ h77 => ?_
  refine h77.bin hc (pc := 0x574c) (op := .gt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 7 < 1024; omega) 1 highOK
    (c + 80) rfl fun _ h80 => ?_
  refine h80.un hc (pc := 0x574d) (op := .iszero) rfl (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 7 < 1024; omega) 0 (by decide)
    (c + 83) rfl fun _ h83 => ?_
  refine h83.push hc (pc := 0x574e) [0x03, 0x30] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change S.length + 8 < 1024; omega) 0x0330
    (c + 86) rfl rfl fun _ h86 => ?_
  refine h86.jumpi_fall hc (pc := 0x5751) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 96) rfl fun _ h96 => ?_
  refine h96.bin hc (pc := 0x5752) (op := .eq) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 5 < 1024; omega) (U256.eqCheck diff carry) rfl
    (c + 99) rfl fun _ h99 => ?_
  refine h99.push hc (pc := 0x5753) [0x57, 0x7c] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change S.length + 6 < 1024; omega) 0x577c
    (c + 102) rfl rfl fun _ h102 => ?_
  refine h102.jumpi_taken hc (pc := 0x5756) (jumpAt_trie (by decide +kernel)) fast (by decide +kernel)
    (by omega) 0x577c
    (c + 112) rfl rfl fun _ h112 => ?_
  refine h112.jumpdest hc (pc := 0x577c) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 113) rfl fun _ h113 => ?_
  refine h113.pop hc (pc := 0x577d) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 115) rfl fun _ h115 => ?_
  refine h115.pop hc (pc := 0x577e) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 117) rfl fun _ h117 => ?_
  refine h117.pop hc (pc := 0x577f) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 119) rfl fun _ h119 => ?_
  refine h119.push hc (pc := 0x5780) [0x80] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change S.length + 2 < 1024; omega) 0x80
    (c + 122) rfl rfl fun _ h122 => ?_
  refine h122.shrv hc (pc := 0x5782) (nextAt_trie (by decide +kernel)) shifts (by omega) (by change S.length + 1 < 1024; omega)
    (feeMulDivWord x y) rfl
    (c + 125) rfl fun _ h125 => ?_
  refine h125.swap hc 0 rfl (pc := 0x5783) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 128) rfl fun _ h128 => ?_
  exact h128.jump hc (pc := 0x5784) (jumpAt_trie (by decide +kernel)) dest (by omega) ret.toNat
    (c + 136) rfl rfl k

/-- Set up the first fee division from the position-update boundary. `liq` is the old liquidity
carried on the stack by the position update. The checkpoint reads use the current world. -/
theorem position_fee0_entry {s : Frame.State} {m : Memory} {G c : Nat}
    {liq in0 in1 slot d pid off len up lo tp : U256}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s [liq, in1, slot, 0x1769, 0x176f, in0, up, d, 0, 0x140, pid, tp, off, len,
      0x184e, 0x1860, lo, 0xa0, 0x40, 0x5a6bcfda] m G c)
    (gas : c + 2145 ≤ G)
    (k : ∀ t G', G ≤ G' → G' ≤ G + 2000 →
      Sh W t [in0 - sget W ctx (slot + 1), liq, 0x1755, 2, 0x1761, in0, liq, in1, slot,
        0x1769, 0x176f, slot + 1, up, d, 0, 0x140, pid, tp, off, len, 0x184e, 0x1860,
        lo, 0xa0, 0x40, 0x5a6bcfda] m G' (c + 2145) →
      Reach ⟨0x5703, ctx, t⟩ P) :
    Reach ⟨0x173e, ctx, s⟩ P := by
  refine h.jumpdest hc (pc := 0x173e) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 1) rfl fun _ h1 => ?_
  refine h1.push hc (pc := 0x173f) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 20 < 1024; decide) 0x01
    (c + 4) rfl rfl fun _ h4 => ?_
  refine h4.dup hc 3 rfl (pc := 0x1741) (nextAt_trie (by decide +kernel)) (by omega) (by change 21 < 1024; decide)
    (c + 7) rfl fun _ h7 => ?_
  refine h7.bin hc (pc := 0x1742) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 20 < 1024; decide) (slot + 1) rfl
    (c + 10) rfl fun _ h10 => ?_
  refine h10.swap hc 5 rfl (pc := 0x1743) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 13) rfl fun _ h13 => ?_
  refine h13.push hc (pc := 0x1744) [0x17, 0x61] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 21 < 1024; decide) 0x1761
    (c + 16) rfl rfl fun _ h16 => ?_
  refine h16.push hc (pc := 0x1747) [0x02] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 22 < 1024; decide) 0x02
    (c + 19) rfl rfl fun _ h19 => ?_
  refine h19.push hc (pc := 0x1749) [0x17, 0x55] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 23 < 1024; decide) 0x1755
    (c + 22) rfl rfl fun _ h22 => ?_
  refine h22.dup hc 4 rfl (pc := 0x174c) (nextAt_trie (by decide +kernel)) (by omega) (by change 24 < 1024; decide)
    (c + 25) rfl fun _ h25 => ?_
  refine h25.dup hc 10 rfl (pc := 0x174d) (nextAt_trie (by decide +kernel)) (by omega) (by change 25 < 1024; decide)
    (c + 28) rfl fun _ h28 => ?_
  refine h28.sload hc (pc := 0x174e) (nextAt_trie (by decide +kernel)) fork (by omega) (by change 25 < 1024; decide)
    (c + 2128) rfl fun _ G' hG hG' h2128 => ?_
  refine h2128.dup hc 5 rfl (pc := 0x174f) (nextAt_trie (by decide +kernel)) (by omega) (by change 26 < 1024; decide)
    (c + 2131) rfl fun _ h2131 => ?_
  refine h2131.bin hc (pc := 0x1750) (op := .sub) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 25 < 1024; decide) (in0 - sget W ctx (slot + 1)) rfl
    (c + 2134) rfl fun _ h2134 => ?_
  refine h2134.push hc (pc := 0x1751) [0x57, 0x03] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 26 < 1024; decide) 0x5703
    (c + 2137) rfl rfl fun _ h2137 => ?_
  exact h2137.jump hc (pc := 0x1754) (jumpAt_trie (by decide +kernel)) (by decide +kernel) (by omega) 0x5703
    (c + 2145) rfl rfl fun t ready => k t G' hG hG' ready

/-- Set up the second fee division after the first result returns to `0x1755`. -/
theorem position_fee1_entry {s : Frame.State} {m : Memory} {G c : Nat}
    {f0 liq in0 in1 slot d pid off len up lo tp : U256}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s [f0, 2, 0x1761, in0, liq, in1, slot, 0x1769, 0x176f, slot + 1, up, d,
      0, 0x140, pid, tp, off, len, 0x184e, 0x1860, lo, 0xa0, 0x40, 0x5a6bcfda] m G c)
    (gas : c + 2130 ≤ G)
    (k : ∀ t G', G ≤ G' → G' ≤ G + 2000 →
      Sh W t [in1 - sget W ctx (slot + 2), liq, 0x1761, in0, slot + 2, in1, f0, 0x1769,
        0x176f, slot + 1, up, d, 0, 0x140, pid, tp, off, len, 0x184e, 0x1860, lo, 0xa0,
        0x40, 0x5a6bcfda] m G' (c + 2130) → Reach ⟨0x5703, ctx, t⟩ P) :
    Reach ⟨0x1755, ctx, s⟩ P := by
  refine h.jumpdest hc (pc := 0x1755) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 1) rfl fun _ h1 => ?_
  refine h1.swap hc 5 rfl (pc := 0x1756) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 4) rfl fun _ h4 => ?_
  refine h4.bin hc (pc := 0x1757) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 22 < 1024; decide) (slot + 2) rfl
    (c + 7) rfl fun _ h7 => ?_
  refine h7.swap hc 2 rfl (pc := 0x1758) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 10) rfl fun _ h10 => ?_
  refine h10.dup hc 3 rfl (pc := 0x1759) (nextAt_trie (by decide +kernel)) (by omega) (by change 23 < 1024; decide)
    (c + 13) rfl fun _ h13 => ?_
  refine h13.sload hc (pc := 0x175a) (nextAt_trie (by decide +kernel)) fork (by omega) (by change 23 < 1024; decide)
    (c + 2113) rfl fun _ G' hG hG' h2113 => ?_
  refine h2113.dup hc 5 rfl (pc := 0x175b) (nextAt_trie (by decide +kernel)) (by omega) (by change 24 < 1024; decide)
    (c + 2116) rfl fun _ h2116 => ?_
  refine h2116.bin hc (pc := 0x175c) (op := .sub) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 23 < 1024; decide) (in1 - sget W ctx (slot + 2)) rfl
    (c + 2119) rfl fun _ h2119 => ?_
  refine h2119.push hc (pc := 0x175d) [0x57, 0x03] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 24 < 1024; decide) 0x5703
    (c + 2122) rfl rfl fun _ h2122 => ?_
  exact h2122.jump hc (pc := 0x1760) (jumpAt_trie (by decide +kernel)) (by decide +kernel) (by omega) 0x5703
    (c + 2130) rfl rfl fun t ready => k t G' hG hG' ready

/-- The world after writing the two fee-growth checkpoints in deployed order. -/
def positionCheckpointWorld (W : World) (a : Address) (slot in0 in1 : U256) : World :=
  sstoreWorld (sstoreWorld W a (slot + 1) in0) a (slot + 2) in1

private theorem position_fees_checkpoint_fromZero {s : Frame.State} {m : Memory} {G : Nat}
    {f0 f1 in0 in1 slot d pid off len up lo tp : U256}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (notStatic : ctx.isStatic = false)
    (h : Sh W s [f1, in0, slot + 2, in1, f0, 0x1769, 0x176f, slot + 1, up, d,
      0, 0x140, pid, tp, off, len, 0x184e, 0x1860, lo, 0xa0, 0x40, 0x5a6bcfda] m G 0)
    (gas : 44204 ≤ G)
    (k : ∀ t G', G ≤ G' → G' ≤ G + 44200 →
      Sh (positionCheckpointWorld W ctx.recipient slot in0 in1) t
        [f0, 0x1769, 0x176f, f1, up, d, 0, 0x140, pid, tp, off, len, 0x184e, 0x1860,
          lo, 0xa0, 0x40, 0x5a6bcfda] m G' 44204 → Reach ⟨0x1765, ctx, t⟩ P) :
    Reach ⟨0x1761, ctx, s⟩ P := by
  refine h.jumpdest hc (pc := 0x1761) (jumpAt_trie (by decide +kernel)) (by omega)
    1 rfl fun _ h1 => ?_
  refine h1.swap hc 6 rfl (pc := 0x1762) (nextAt_trie (by decide +kernel)) (by omega)
    4 rfl fun _ h4 => ?_
  refine h4.sstore hc (pc := 0x1763) (nextAt_trie (by decide +kernel)) fork notStatic (by omega)
    22104 rfl fun _ G1 hG1 hG1' h22104 => ?_
  exact h22104.sstore hc (pc := 0x1764) (nextAt_trie (by decide +kernel)) fork notStatic
    (by omega) 44204 rfl fun t G2 hG2 hG2' h44204 =>
    k t G2 (by omega) (by omega) h44204

/-- The two fee-growth checkpoint writes (at `0x1763` and `0x1764`). -/
theorem position_fees_checkpoint {s : Frame.State} {m : Memory} {G c : Nat}
    {f0 f1 in0 in1 slot d pid off len up lo tp : U256}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (notStatic : ctx.isStatic = false)
    (h : Sh W s [f1, in0, slot + 2, in1, f0, 0x1769, 0x176f, slot + 1, up, d,
      0, 0x140, pid, tp, off, len, 0x184e, 0x1860, lo, 0xa0, 0x40, 0x5a6bcfda] m G c)
    (gas : c + 44204 ≤ G)
    (k : ∀ t G', G ≤ G' → G' ≤ G + 44200 →
      Sh (positionCheckpointWorld W ctx.recipient slot in0 in1) t
        [f0, 0x1769, 0x176f, f1, up, d, 0, 0x140, pid, tp, off, len, 0x184e, 0x1860,
          lo, 0xa0, 0x40, 0x5a6bcfda] m G' (c + 44204) → Reach ⟨0x1765, ctx, t⟩ P) :
    Reach ⟨0x1761, ctx, s⟩ P := by
  have fresh := h.regas (G' := G - c) (c' := 0) (Nat.zero_le _) (Nat.sub_zero _).symm
  refine position_fees_checkpoint_fromZero hc fork notStatic fresh (by omega) fun t G' lower upper written => ?_
  exact k t (G' + c) (by omega) (by omega)
    (written.regas (G' := G' + c) (c' := c + 44204) (by omega) (by omega))

/-- The successful deployed `SafeCast.toInt128` return, at the supplied internal return address. -/
theorem fee_safe_cast_forward {s : Frame.State} {m : Memory} {G c : Nat} {S : List U256}
    {f ret : U256} (hc : ctx.code = code) (h : Sh W s (f :: ret :: S) m G c)
    (fits : f.toNat < 2 ^ 127)
    (dest : jumpdestOk code ret.toNat = true) (gas : c + 45 ≤ G)
    (room : S.length + 4 < 1024)
    (k : ∀ t, Sh W t (f :: S) m G (c + 45) → Reach ⟨ret.toNat, ctx, t⟩ P) :
    Reach ⟨0x30aa, ctx, s⟩ P := by
  let limit : U256 := 0x80000000000000000000000000000000
  have limitNat : limit.toNat = 2 ^ 127 := by decide
  have unsignedFit : f.toNat < limit.toNat := by
    rw [limitNat]
    exact fits
  have limitFits : f < limit := U256.lt_iff_toNat_lt_toNat.mpr unsignedFit
  have sign : U256.signextend 0xf f = f := by
    apply U256.toInt_inj
    have hi := toInt_of_toNat_lt (D := f) (by omega)
    change ((Bytes.toU256 [15]).signextend f).toInt = f.toInt
    rw [toInt_sx15, bmod_eq_self (k := 128) (by decide)] <;> rw [hi] <;> omega
  refine h.jumpdest hc (pc := 0x30aa) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 1) rfl fun _ h1 => ?_
  refine h1.push hc (pc := 0x30ab)
    [0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change S.length + 2 < 1024; omega) limit
    (c + 4) rfl rfl fun _ h4 => ?_
  refine h4.dup hc 1 rfl (pc := 0x30bc) (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 3 < 1024; omega)
    (c + 7) rfl fun _ h7 => ?_
  refine h7.bin hc (pc := 0x30bd) (op := .lt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 2 < 1024; omega) 1 (by rw [U256.ltCheck, ite_eq_left limitFits])
    (c + 10) rfl fun _ h10 => ?_
  refine h10.un hc (pc := 0x30be) (op := .iszero) rfl (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 2 < 1024; omega) 0 (by decide)
    (c + 13) rfl fun _ h13 => ?_
  refine h13.push hc (pc := 0x30bf) [0x30, 0xc8] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change S.length + 3 < 1024; omega) 0x30c8
    (c + 16) rfl rfl fun _ h16 => ?_
  refine h16.jumpi_fall hc (pc := 0x30c2) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 26) rfl fun _ h26 => ?_
  refine h26.push hc (pc := 0x30c3) [0x0f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change S.length + 2 < 1024; omega) 0x0f
    (c + 29) rfl rfl fun _ h29 => ?_
  refine h29.binLow hc (pc := 0x30c5) (op := .signextend) rfl (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 1 < 1024; omega) f sign
    (c + 34) rfl fun _ h34 => ?_
  refine h34.swap hc 0 rfl (pc := 0x30c6) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 37) rfl fun _ h37 => ?_
  exact h37.jump hc (pc := 0x30c7) (jumpAt_trie (by decide +kernel)) dest (by omega) ret.toNat
    (c + 45) rfl rfl k

/-- The deployed entry reached after packing the fee delta. -/
def positionFeeExitPc (d : U256) : Nat :=
  if d.toInt < 0 then 0x19dc else 0x1794

/-- From immediately after the second checkpoint write through both signed casts and fee
packing. The continuation sees the checkpoint world and memory unchanged. -/
theorem position_fees_finish {s : Frame.State} {m : Memory} {G c : Nat}
    {f0 f1 pid tp off len up d lo : U256}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s [f0, 0x1769, 0x176f, f1, up, d, 0, 0x140, pid, tp, off, len, 0x184e, 0x1860,
      lo, 0xa0, 0x40, 0x5a6bcfda] m G c)
    (fits0 : f0.toNat < 2 ^ 127) (fits1 : f1.toNat < 2 ^ 127)
    (valid : Blanc.CL.InI 128 d.toInt) (gas : c + 173 ≤ G)
    (k : ∀ t, Sh W t [tp, lo, up, d, 0, 0x140, pid, feesDeltaWord f0 f1, off, len,
      0x184e, 0x1860, feesDeltaWord f0 f1, 0xa0, 0x40, 0x5a6bcfda] m G (c + 173) →
      Reach ⟨positionFeeExitPc d, ctx, t⟩ P) :
    Reach ⟨0x1765, ctx, s⟩ P := by
  have opcodes := forks_opcodes _ fork
  have sign : U256.signextend 0xf d = d := by
    apply U256.toInt_inj
    change ((Bytes.toU256 [15]).signextend d).toInt = d.toInt
    rw [toInt_sx15, bmod_eq_self (k := 128) (by decide) valid.1 valid.2]
  refine h.push hc (pc := 0x1765) [0x30, 0xaa] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 18 < 1024; decide) 0x30aa
    (c + 3) rfl rfl fun _ h3 => ?_
  refine h3.jump hc (pc := 0x1768) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x30aa (c + 11) rfl rfl fun _ h11 => ?_
  refine fee_safe_cast_forward hc h11 fits0 (by decide +kernel) (by omega)
    (by change 16 + 4 < 1024; decide) fun _ h56 => ?_
  refine h56.jumpdest hc (pc := 0x1769) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 57) rfl fun _ h57 => ?_
  refine h57.swap hc 1 rfl (pc := 0x176a) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 60) rfl fun _ h60 => ?_
  refine h60.push hc (pc := 0x176b) [0x30, 0xaa] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 17 < 1024; decide) 0x30aa
    (c + 63) rfl rfl fun _ h63 => ?_
  refine h63.jump hc (pc := 0x176e) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x30aa (c + 71) rfl rfl fun _ h71 => ?_
  refine fee_safe_cast_forward hc h71 fits1 (by decide +kernel) (by omega)
    (by change 15 + 4 < 1024; decide) fun _ h116 => ?_
  refine h116.jumpdest hc (pc := 0x176f) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 117) rfl fun _ h117 => ?_
  refine h117.push hc (pc := 0x1770)
    [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 16 < 1024; decide) mask128W
    (c + 120) rfl rfl fun _ h120 => ?_
  refine h120.bin hc (pc := 0x1781) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 15 < 1024; decide) (U256.and mask128W f1) rfl
    (c + 123) rfl fun _ h123 => ?_
  refine h123.swap hc 0 rfl (pc := 0x1782) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 126) rfl fun _ h126 => ?_
  refine h126.push hc (pc := 0x1783) [0x80] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 16 < 1024; decide) 0x80
    (c + 129) rfl rfl fun _ h129 => ?_
  refine h129.shl hc (pc := 0x1785) (nextAt_trie (by decide +kernel)) opcodes.2
    (by omega) (by change 15 < 1024; decide) (f0 <<< U256.toNat 0x80) rfl
    (c + 132) rfl fun _ h132 => ?_
  refine h132.bin hc (pc := 0x1786) (op := .or) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 14 < 1024; decide) (feesDeltaWord f0 f1) rfl
    (c + 135) rfl fun _ h135 => ?_
  refine h135.swap hc 10 rfl (pc := 0x1787) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 138) rfl fun _ h138 => ?_
  refine h138.dup hc 11 rfl (pc := 0x1788) (nextAt_trie (by decide +kernel)) (by omega) (by change 15 < 1024; decide)
    (c + 141) rfl fun _ h141 => ?_
  refine h141.swap hc 6 rfl (pc := 0x1789) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 144) rfl fun _ h144 => ?_
  refine h144.push0 hc (pc := 0x178a) (by decide) (nextAt_trie (by decide +kernel)) opcodes.1 (by omega) (by change 16 < 1024; decide)
    (c + 146) rfl fun _ h146 => ?_
  refine h146.dup hc 4 rfl (pc := 0x178b) (nextAt_trie (by decide +kernel)) (by omega) (by change 17 < 1024; decide)
    (c + 149) rfl fun _ h149 => ?_
  refine h149.push hc (pc := 0x178c) [0x0f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 18 < 1024; decide) 0x0f
    (c + 152) rfl rfl fun _ h152 => ?_
  refine h152.binLow hc (pc := 0x178e) (op := .signextend) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 17 < 1024; decide) d sign
    (c + 157) rfl fun _ h157 => ?_
  refine h157.bin hc (pc := 0x178f) (op := .slt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 16 < 1024; decide) (U256.sltCheck d 0) rfl
    (c + 160) rfl fun _ h160 => ?_
  refine h160.push hc (pc := 0x1790) [0x19, 0xdc] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 17 < 1024; decide) 0x19dc
    (c + 163) rfl rfl fun _ h163 => ?_
  by_cases neg : d.toInt < 0
  · simp only [positionFeeExitPc, ite_eq_left neg] at k
    have taken : U256.sltCheck d 0 ≠ 0 := U256.sltCheck_ne_zero_iff.mpr neg
    exact h163.jumpi_taken hc (pc := 0x1793) (jumpAt_trie (by decide +kernel))
      taken (by decide +kernel) (by omega) 0x19dc (c + 173) rfl rfl k
  · simp only [positionFeeExitPc, ite_eq_right neg] at k
    have fall : U256.sltCheck d 0 = 0 := U256.sltCheck_eq_zero_iff.mpr neg
    exact (h163.snd_eq fall).jumpi_fall hc (pc := 0x1793) (jumpAt_trie (by decide +kernel))
      (by omega) (c + 173) rfl k

/-- The exact checkpoint world and fee words satisfy the existing position-fee model. -/
theorem position_checkpoint_fees_owed (W : World) (ctx : CallContext) (slot liq in0 in1 : U256)
    (fits0 : (in0 - sget W ctx (slot + 1)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127)
    (fits1 : (in1 - sget W ctx (slot + 2)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127) :
    FeesOwedAt ctx.recipient slot liq in0 in1
      (feeMulDivWord (in0 - sget W ctx (slot + 1)) liq)
      (feeMulDivWord (in1 - sget W ctx (slot + 2)) liq)
      W (positionCheckpointWorld W ctx.recipient slot in0 in1) := by
  let a := ctx.recipient
  let k0 := slot + 1
  let k1 := slot + 2
  let X := W.state.setStorageValue a k0 in0
  let Y := X.setStorageValue a k1 in1
  have distinct : k0 ≠ k1 := by
    intro eq
    have e : (slot + 1).toNat = (slot + 2).toNat := congrArg U256.toNat eq
    rw [U256.toNat_add, U256.toNat_add, show (1 : U256).toNat = 1 by decide,
      show (2 : U256).toNat = 2 by decide] at e
    have := U256.toNat_lt slot
    unfold Nat.lowBits at e
    omega
  have arithmetic (x : U256) (fit : x.toNat * liq.toNat / 2 ^ 128 < 2 ^ 127) :
      Blanc.CL.FullMath.mulDiv x.toNat liq.toNat (2 ^ 128) =
        some (feeMulDivWord x liq).toNat := by
    rw [feeMulDivWord_toNat fit]
    exact Blanc.CL.FullMath.mulDiv_of_cond (by decide) (lt_trans fit (by decide))
  refine ⟨arithmetic _ fits0, arithmetic _ fits1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [feeMulDivWord_toNat fits0]
    exact fits0
  · rw [feeMulDivWord_toNat fits1]
    exact fits1
  · refine ⟨rfl, ?_, ?_⟩
    · intro a' other
      change Y.get a' = W.state.get a'
      dsimp only [Y, X]
      rw [State.setStorageValue_get_ne _ other.symm, State.setStorageValue_get_ne _ other.symm]
    · intro q outside
      have off0 : k0 ≠ q := fun e =>
        outside (List.mem_cons.mpr (Or.inl e.symm))
      have off1 : k1 ≠ q := fun e =>
        outside (List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr e.symm)))
      change (Y.get a).storage.get q = (W.state.get a).storage.get q
      dsimp only [Y, X]
      rw [State.setStorageValue_get_self, Storage.get_set_ne _ off1,
        State.setStorageValue_get_self, Storage.get_set_ne _ off0]
  · change (Y.get a).storage.get k0 = in0
    dsimp only [Y, X]
    rw [State.setStorageValue_get_self, Storage.get_set_ne _ distinct.symm,
      State.setStorageValue_get_self, Storage.get_set_self]
  · change (Y.get a).storage.get k1 = in1
    dsimp only [Y]
    rw [State.setStorageValue_get_self, Storage.get_set_self]

private theorem fee0_return : jumpdestOk code (0x1755 : U256).toNat = true := by decide +kernel
private theorem fee1_return : jumpdestOk code (0x1761 : U256).toNat = true := by decide +kernel

private theorem position_fees_forward_fromZero {s : Frame.State} {m : Memory} {G : Nat}
    {liq in0 in1 slot d pid off len up lo tp : U256}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (notStatic : ctx.isStatic = false)
    (h : Sh W s [liq, in1, slot, 0x1769, 0x176f, in0, up, d, 0, 0x140, pid, tp, off, len,
      0x184e, 0x1860, lo, 0xa0, 0x40, 0x5a6bcfda] m G 0)
    (fits0 : (in0 - sget W ctx (slot + 1)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127)
    (fits1 : (in1 - sget W ctx (slot + 2)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127)
    (valid : Blanc.CL.InI 128 d.toInt) (gas : 48924 ≤ G)
    (k : ∀ t G' f0 f1, G ≤ G' → G' ≤ G + 48200 →
      FeesOwedAt ctx.recipient slot liq in0 in1 f0 f1 W
        (positionCheckpointWorld W ctx.recipient slot in0 in1) →
      Sh (positionCheckpointWorld W ctx.recipient slot in0 in1) t
        [tp, lo, up, d, 0, 0x140, pid, feesDeltaWord f0 f1, off, len,
          0x184e, 0x1860, feesDeltaWord f0 f1, 0xa0, 0x40, 0x5a6bcfda] m G' 48924 →
      Reach ⟨positionFeeExitPc d, ctx, t⟩ P) :
    Reach ⟨0x173e, ctx, s⟩ P := by
  have shifts := (forks_opcodes _ fork).2
  have cast0 : (feeMulDivWord (in0 - sget W ctx (slot + 1)) liq).toNat < 2 ^ 127 := by
    rw [feeMulDivWord_toNat fits0]
    exact fits0
  have cast1 : (feeMulDivWord (in1 - sget W ctx (slot + 2)) liq).toNat < 2 ^ 127 := by
    rw [feeMulDivWord_toNat fits1]
    exact fits1
  refine position_fee0_entry hc fork h (by omega) fun _ G1 hG1 hG1' entry0 => ?_
  refine fee_muldiv_forward hc entry0 shifts fits0 fee0_return (by omega)
    (by change 23 + 8 < 1024; decide) fun _ fee0 => ?_
  refine position_fee1_entry hc fork fee0 (by omega) fun _ G2 hG2 hG2' entry1 => ?_
  refine fee_muldiv_forward hc entry1 shifts fits1 fee1_return (by omega)
    (by change 21 + 8 < 1024; decide) fun _ fee1 => ?_
  refine position_fees_checkpoint hc fork notStatic fee1 (by omega) fun _ G3 hG3 hG3' stored => ?_
  refine position_fees_finish hc fork stored cast0 cast1 valid (by omega) fun t fees => ?_
  exact k t G3 _ _ (by omega) (by omega)
    (position_checkpoint_fees_owed W ctx slot liq in0 in1 fits0 fits1) fees

/-- The full local position-fee calculation from `0x173e`. Both divisions take the fast
path under the successful cast bounds. The final state retains the exact checkpoint world
and input memory. The continuation receives the saving from the two reads and two writes. -/
theorem position_fees_forward {s : Frame.State} {m : Memory} {G c : Nat}
    {liq in0 in1 slot d pid off len up lo tp : U256}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (notStatic : ctx.isStatic = false)
    (h : Sh W s [liq, in1, slot, 0x1769, 0x176f, in0, up, d, 0, 0x140, pid, tp, off, len,
      0x184e, 0x1860, lo, 0xa0, 0x40, 0x5a6bcfda] m G c)
    (fits0 : (in0 - sget W ctx (slot + 1)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127)
    (fits1 : (in1 - sget W ctx (slot + 2)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127)
    (valid : Blanc.CL.InI 128 d.toInt) (gas : c + 48924 ≤ G)
    (k : ∀ t G' f0 f1, G ≤ G' → G' ≤ G + 48200 →
      FeesOwedAt ctx.recipient slot liq in0 in1 f0 f1 W
        (positionCheckpointWorld W ctx.recipient slot in0 in1) →
      Sh (positionCheckpointWorld W ctx.recipient slot in0 in1) t
        [tp, lo, up, d, 0, 0x140, pid, feesDeltaWord f0 f1, off, len,
          0x184e, 0x1860, feesDeltaWord f0 f1, 0xa0, 0x40, 0x5a6bcfda] m G' (c + 48924) →
      Reach ⟨positionFeeExitPc d, ctx, t⟩ P) :
    Reach ⟨0x173e, ctx, s⟩ P := by
  have fresh := h.regas (G' := G - c) (c' := 0) (Nat.zero_le _) (Nat.sub_zero _).symm
  refine position_fees_forward_fromZero hc fork notStatic fresh fits0 fits1 valid (by omega)
    fun t G' f0 f1 lower upper owed fees => ?_
  exact k t (G' + c) f0 f1 (by omega) (by omega) owed
    (fees.regas (G' := G' + c) (c' := c + 48924) (by omega) (by omega))

/-! ### The fee checkpoints, priced by what the walk knows

The two fee-growth checkpoint words of the position (`slot + 1`, `slot + 2`) are read at `0x174e`
and `0x175a` before they are written at `0x1763` and `0x1764`; the stretch between makes no call,
so both writes are to warm slots and cost at most `20000` each (`Sh.sstore_warm`) in place of
`22100`. The words may go from zero to nonzero, so no cheaper price is claimed. -/

/-- `position_fee0_entry`, handing on the warmth of the first checkpoint word (`slot + 1`). -/
theorem position_fee0_entry_mark {s : Frame.State} {m : Memory} {G c : Nat}
    {liq in0 in1 slot d pid off len up lo tp : U256}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s [liq, in1, slot, 0x1769, 0x176f, in0, up, d, 0, 0x140, pid, tp, off, len,
      0x184e, 0x1860, lo, 0xa0, 0x40, 0x5a6bcfda] m G c)
    (gas : c + 2145 ≤ G)
    (k : ∀ t G', G ≤ G' → G' ≤ G + 2000 →
      Sh W t [in0 - sget W ctx (slot + 1), liq, 0x1755, 2, 0x1761, in0, liq, in1, slot,
        0x1769, 0x176f, slot + 1, up, d, 0, 0x140, pid, tp, off, len, 0x184e, 0x1860,
        lo, 0xa0, 0x40, 0x5a6bcfda] m G' (c + 2145) →
      (ctx.recipient, slot + 1) ∈ t.accessedStorageKeys →
      Reach ⟨0x5703, ctx, t⟩ P) :
    Reach ⟨0x173e, ctx, s⟩ P := by
  refine h.jumpdest hc (pc := 0x173e) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 1) rfl fun _ h1 => ?_
  refine h1.push hc (pc := 0x173f) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 20 < 1024; decide) 0x01
    (c + 4) rfl rfl fun _ h4 => ?_
  refine h4.dup hc 3 rfl (pc := 0x1741) (nextAt_trie (by decide +kernel)) (by omega) (by change 21 < 1024; decide)
    (c + 7) rfl fun _ h7 => ?_
  refine h7.bin hc (pc := 0x1742) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 20 < 1024; decide) (slot + 1) rfl
    (c + 10) rfl fun _ h10 => ?_
  refine h10.swap hc 5 rfl (pc := 0x1743) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 13) rfl fun _ h13 => ?_
  refine h13.push hc (pc := 0x1744) [0x17, 0x61] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 21 < 1024; decide) 0x1761
    (c + 16) rfl rfl fun _ h16 => ?_
  refine h16.push hc (pc := 0x1747) [0x02] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 22 < 1024; decide) 0x02
    (c + 19) rfl rfl fun _ h19 => ?_
  refine h19.push hc (pc := 0x1749) [0x17, 0x55] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 23 < 1024; decide) 0x1755
    (c + 22) rfl rfl fun _ h22 => ?_
  refine h22.dup hc 4 rfl (pc := 0x174c) (nextAt_trie (by decide +kernel)) (by omega) (by change 24 < 1024; decide)
    (c + 25) rfl fun _ h25 => ?_
  refine h25.dup hc 10 rfl (pc := 0x174d) (nextAt_trie (by decide +kernel)) (by omega) (by change 25 < 1024; decide)
    (c + 28) rfl fun _ h28 => ?_
  refine h28.sload_mark hc (pc := 0x174e) (nextAt_trie (by decide +kernel)) fork (by omega) (by change 25 < 1024; decide)
    (c + 2128) rfl fun _ G' hG hG' h2128 hot => ?_
  refine Sh.warm (pc' := 0x5703) (R := fun t => Sh W t [in0 - sget W ctx (slot + 1), liq, 0x1755, 2,
      0x1761, in0, liq, in1, slot, 0x1769, 0x176f, slot + 1, up, d, 0, 0x140, pid, tp, off, len,
      0x184e, 0x1860, lo, 0xa0, 0x40, 0x5a6bcfda] m G' (c + 2145)) hot ?_
    fun t ready warm => k t G' hG hG' ready warm
  intro P' kw
  refine h2128.dup hc 5 rfl (pc := 0x174f) (nextAt_trie (by decide +kernel)) (by omega) (by change 26 < 1024; decide)
    (c + 2131) rfl fun _ h2131 => ?_
  refine h2131.bin hc (pc := 0x1750) (op := .sub) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 25 < 1024; decide) (in0 - sget W ctx (slot + 1)) rfl
    (c + 2134) rfl fun _ h2134 => ?_
  refine h2134.push hc (pc := 0x1751) [0x57, 0x03] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 26 < 1024; decide) 0x5703
    (c + 2137) rfl rfl fun _ h2137 => ?_
  exact h2137.jump hc (pc := 0x1754) (jumpAt_trie (by decide +kernel)) (by decide +kernel) (by omega) 0x5703
    (c + 2145) rfl rfl kw

/-- `position_fee1_entry`, handing on the warmth of the second checkpoint word (`slot + 2`). -/
theorem position_fee1_entry_mark {s : Frame.State} {m : Memory} {G c : Nat}
    {f0 liq in0 in1 slot d pid off len up lo tp : U256}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s [f0, 2, 0x1761, in0, liq, in1, slot, 0x1769, 0x176f, slot + 1, up, d,
      0, 0x140, pid, tp, off, len, 0x184e, 0x1860, lo, 0xa0, 0x40, 0x5a6bcfda] m G c)
    (gas : c + 2130 ≤ G)
    (k : ∀ t G', G ≤ G' → G' ≤ G + 2000 →
      Sh W t [in1 - sget W ctx (slot + 2), liq, 0x1761, in0, slot + 2, in1, f0, 0x1769,
        0x176f, slot + 1, up, d, 0, 0x140, pid, tp, off, len, 0x184e, 0x1860, lo, 0xa0,
        0x40, 0x5a6bcfda] m G' (c + 2130) →
      (ctx.recipient, slot + 2) ∈ t.accessedStorageKeys → Reach ⟨0x5703, ctx, t⟩ P) :
    Reach ⟨0x1755, ctx, s⟩ P := by
  refine h.jumpdest hc (pc := 0x1755) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 1) rfl fun _ h1 => ?_
  refine h1.swap hc 5 rfl (pc := 0x1756) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 4) rfl fun _ h4 => ?_
  refine h4.bin hc (pc := 0x1757) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 22 < 1024; decide) (slot + 2) rfl
    (c + 7) rfl fun _ h7 => ?_
  refine h7.swap hc 2 rfl (pc := 0x1758) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 10) rfl fun _ h10 => ?_
  refine h10.dup hc 3 rfl (pc := 0x1759) (nextAt_trie (by decide +kernel)) (by omega) (by change 23 < 1024; decide)
    (c + 13) rfl fun _ h13 => ?_
  refine h13.sload_mark hc (pc := 0x175a) (nextAt_trie (by decide +kernel)) fork (by omega) (by change 23 < 1024; decide)
    (c + 2113) rfl fun _ G' hG hG' h2113 hot => ?_
  refine Sh.warm (pc' := 0x5703) (R := fun t => Sh W t [in1 - sget W ctx (slot + 2), liq, 0x1761,
      in0, slot + 2, in1, f0, 0x1769, 0x176f, slot + 1, up, d, 0, 0x140, pid, tp, off, len,
      0x184e, 0x1860, lo, 0xa0, 0x40, 0x5a6bcfda] m G' (c + 2130)) hot ?_
    fun t ready warm => k t G' hG hG' ready warm
  intro P' kw
  refine h2113.dup hc 5 rfl (pc := 0x175b) (nextAt_trie (by decide +kernel)) (by omega) (by change 24 < 1024; decide)
    (c + 2116) rfl fun _ h2116 => ?_
  refine h2116.bin hc (pc := 0x175c) (op := .sub) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 23 < 1024; decide) (in1 - sget W ctx (slot + 2)) rfl
    (c + 2119) rfl fun _ h2119 => ?_
  refine h2119.push hc (pc := 0x175d) [0x57, 0x03] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 24 < 1024; decide) 0x5703
    (c + 2122) rfl rfl fun _ h2122 => ?_
  exact h2122.jump hc (pc := 0x1760) (jumpAt_trie (by decide +kernel)) (by decide +kernel) (by omega) 0x5703
    (c + 2130) rfl rfl kw

private theorem position_fees_checkpoint_warm_fromZero {s : Frame.State} {m : Memory} {G : Nat}
    {f0 f1 in0 in1 slot d pid off len up lo tp : U256}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (notStatic : ctx.isStatic = false)
    (h : Sh W s [f1, in0, slot + 2, in1, f0, 0x1769, 0x176f, slot + 1, up, d,
      0, 0x140, pid, tp, off, len, 0x184e, 0x1860, lo, 0xa0, 0x40, 0x5a6bcfda] m G 0)
    (hot1 : (ctx.recipient, slot + 1) ∈ s.accessedStorageKeys)
    (hot2 : (ctx.recipient, slot + 2) ∈ s.accessedStorageKeys)
    (gas : 40004 ≤ G)
    (k : ∀ t G', G ≤ G' → G' ≤ G + 40000 →
      Sh (positionCheckpointWorld W ctx.recipient slot in0 in1) t
        [f0, 0x1769, 0x176f, f1, up, d, 0, 0x140, pid, tp, off, len, 0x184e, 0x1860,
          lo, 0xa0, 0x40, 0x5a6bcfda] m G' 40004 → Reach ⟨0x1765, ctx, t⟩ P) :
    Reach ⟨0x1761, ctx, s⟩ P := by
  refine Sh.warm (pc' := 0x1764) (R := fun t => ∃ G1, G ≤ G1 ∧ G1 ≤ G + 20000 ∧
      Sh (sstoreWorld W ctx.recipient (slot + 1) in0) t [slot + 2, in1, f0, 0x1769, 0x176f, f1,
        up, d, 0, 0x140, pid, tp, off, len, 0x184e, 0x1860, lo, 0xa0, 0x40, 0x5a6bcfda]
        m G1 20004) hot2 ?_ ?_
  · intro P' kw
    refine Sh.warm (pc' := 0x1763) (R := fun t => Sh W t [slot + 1, in0, slot + 2, in1, f0, 0x1769,
        0x176f, f1, up, d, 0, 0x140, pid, tp, off, len, 0x184e, 0x1860, lo, 0xa0, 0x40,
        0x5a6bcfda] m G 4) hot1 ?_ ?_
    · intro P'' kw'
      refine h.jumpdest hc (pc := 0x1761) (jumpAt_trie (by decide +kernel)) (by omega)
        1 rfl fun _ h1 => ?_
      exact h1.swap hc 6 rfl (pc := 0x1762) (nextAt_trie (by decide +kernel)) (by omega)
        4 rfl kw'
    · intro _ h4 hot
      exact h4.sstore_warm hc (pc := 0x1763) (nextAt_trie (by decide +kernel)) fork notStatic hot
        (by omega) 20004 rfl fun t G1 lower upper h1 => kw t ⟨G1, lower, upper, h1⟩
  · rintro _ ⟨G1, lower1, upper1, h1⟩ hot
    exact h1.sstore_warm hc (pc := 0x1764) (nextAt_trie (by decide +kernel)) fork notStatic hot
      (by omega) 40004 rfl fun t G2 lower2 upper2 h2 =>
      k t G2 (by omega) (by omega) h2

/-- **The two fee-growth checkpoint writes on warm slots**: `position_fees_checkpoint` with both
words already accessed, `40004` gas in place of `44204`. -/
theorem position_fees_checkpoint_warm {s : Frame.State} {m : Memory} {G c : Nat}
    {f0 f1 in0 in1 slot d pid off len up lo tp : U256}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (notStatic : ctx.isStatic = false)
    (h : Sh W s [f1, in0, slot + 2, in1, f0, 0x1769, 0x176f, slot + 1, up, d,
      0, 0x140, pid, tp, off, len, 0x184e, 0x1860, lo, 0xa0, 0x40, 0x5a6bcfda] m G c)
    (hot1 : (ctx.recipient, slot + 1) ∈ s.accessedStorageKeys)
    (hot2 : (ctx.recipient, slot + 2) ∈ s.accessedStorageKeys)
    (gas : c + 40004 ≤ G)
    (k : ∀ t G', G ≤ G' → G' ≤ G + 40000 →
      Sh (positionCheckpointWorld W ctx.recipient slot in0 in1) t
        [f0, 0x1769, 0x176f, f1, up, d, 0, 0x140, pid, tp, off, len, 0x184e, 0x1860,
          lo, 0xa0, 0x40, 0x5a6bcfda] m G' (c + 40004) → Reach ⟨0x1765, ctx, t⟩ P) :
    Reach ⟨0x1761, ctx, s⟩ P := by
  have fresh := h.regas (G' := G - c) (c' := 0) (Nat.zero_le _) (Nat.sub_zero _).symm
  refine position_fees_checkpoint_warm_fromZero hc fork notStatic fresh hot1 hot2 (by omega)
    fun t G' lower upper written => ?_
  exact k t (G' + c) (by omega) (by omega)
    (written.regas (G' := G' + c) (c' := c + 40004) (by omega) (by omega))

private theorem position_fees_forward_fromZero_priced {s : Frame.State} {m : Memory} {G : Nat}
    {liq in0 in1 slot d pid off len up lo tp : U256}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (notStatic : ctx.isStatic = false)
    (h : Sh W s [liq, in1, slot, 0x1769, 0x176f, in0, up, d, 0, 0x140, pid, tp, off, len,
      0x184e, 0x1860, lo, 0xa0, 0x40, 0x5a6bcfda] m G 0)
    (fits0 : (in0 - sget W ctx (slot + 1)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127)
    (fits1 : (in1 - sget W ctx (slot + 2)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127)
    (valid : Blanc.CL.InI 128 d.toInt) (gas : 44724 ≤ G)
    (k : ∀ t G' f0 f1, G ≤ G' → G' ≤ G + 44000 →
      FeesOwedAt ctx.recipient slot liq in0 in1 f0 f1 W
        (positionCheckpointWorld W ctx.recipient slot in0 in1) →
      Sh (positionCheckpointWorld W ctx.recipient slot in0 in1) t
        [tp, lo, up, d, 0, 0x140, pid, feesDeltaWord f0 f1, off, len,
          0x184e, 0x1860, feesDeltaWord f0 f1, 0xa0, 0x40, 0x5a6bcfda] m G' 44724 →
      Reach ⟨positionFeeExitPc d, ctx, t⟩ P) :
    Reach ⟨0x173e, ctx, s⟩ P := by
  have shifts := (forks_opcodes _ fork).2
  have cast0 : (feeMulDivWord (in0 - sget W ctx (slot + 1)) liq).toNat < 2 ^ 127 := by
    rw [feeMulDivWord_toNat fits0]
    exact fits0
  have cast1 : (feeMulDivWord (in1 - sget W ctx (slot + 2)) liq).toNat < 2 ^ 127 := by
    rw [feeMulDivWord_toNat fits1]
    exact fits1
  let f0 := feeMulDivWord (in0 - sget W ctx (slot + 1)) liq
  let f1 := feeMulDivWord (in1 - sget W ctx (slot + 2)) liq
  refine position_fee0_entry_mark hc fork h (by omega) fun _ G1 hG1 hG1' entry0 hot0 => ?_
  refine Sh.warm (pc' := 0x1755) (R := fun t => Sh W t [f0, 2, 0x1761, in0, liq, in1, slot, 0x1769,
      0x176f, slot + 1, up, d, 0, 0x140, pid, tp, off, len, 0x184e, 0x1860, lo, 0xa0, 0x40,
      0x5a6bcfda] m G1 2281) hot0
    (fun kw => fee_muldiv_forward hc entry0 shifts fits0 fee0_return (by omega)
      (by change 23 + 8 < 1024; decide) kw) fun _ fee0 hot0 => ?_
  refine Sh.warm (pc' := 0x5703) (R := fun t => ∃ G2, G1 ≤ G2 ∧ G2 ≤ G1 + 2000 ∧
      Sh W t [in1 - sget W ctx (slot + 2), liq, 0x1761, in0, slot + 2, in1, f0, 0x1769,
        0x176f, slot + 1, up, d, 0, 0x140, pid, tp, off, len, 0x184e, 0x1860, lo, 0xa0,
        0x40, 0x5a6bcfda] m G2 4411 ∧ (ctx.recipient, slot + 2) ∈ t.accessedStorageKeys) hot0
    (fun kw => position_fee1_entry_mark hc fork fee0 (by omega)
      fun t G2 lower upper ready hot => kw t ⟨G2, lower, upper, ready, hot⟩) ?_
  rintro _ ⟨G2, hG2, hG2', entry1, hot2⟩ hot1
  let R1 := fun t => Sh W t [f1, in0, slot + 2, in1, f0, 0x1769, 0x176f, slot + 1, up, d, 0,
    0x140, pid, tp, off, len, 0x184e, 0x1860, lo, 0xa0, 0x40, 0x5a6bcfda] m G2 4547
  refine Sh.warm (pc' := 0x1761) (R := fun t => R1 t ∧ (ctx.recipient, slot + 1) ∈ t.accessedStorageKeys)
    hot2
    (fun kw => Sh.warm (pc' := 0x1761) (R := R1) hot1
      (fun kw' => fee_muldiv_forward hc entry1 shifts fits1 fee1_return (by omega)
        (by change 21 + 8 < 1024; decide) kw')
      fun t fee1 warm1 => kw t ⟨fee1, warm1⟩) ?_
  rintro _ ⟨fee1, hot1⟩ hot2
  refine position_fees_checkpoint_warm hc fork notStatic fee1 hot1 hot2 (by omega)
    fun _ G3 hG3 hG3' stored => ?_
  refine position_fees_finish hc fork stored cast0 cast1 valid (by omega) fun t fees => ?_
  exact k t G3 _ _ (by omega) (by omega)
    (position_checkpoint_fees_owed W ctx slot liq in0 in1 fits0 fits1) fees

/-- **The position's fees owed, priced**: `position_fees_forward` with both checkpoint words read
before they are written, so each write is warm: `44724` gas in place of `48924`. -/
theorem position_fees_forward_priced {s : Frame.State} {m : Memory} {G c : Nat}
    {liq in0 in1 slot d pid off len up lo tp : U256}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (notStatic : ctx.isStatic = false)
    (h : Sh W s [liq, in1, slot, 0x1769, 0x176f, in0, up, d, 0, 0x140, pid, tp, off, len,
      0x184e, 0x1860, lo, 0xa0, 0x40, 0x5a6bcfda] m G c)
    (fits0 : (in0 - sget W ctx (slot + 1)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127)
    (fits1 : (in1 - sget W ctx (slot + 2)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127)
    (valid : Blanc.CL.InI 128 d.toInt) (gas : c + 44724 ≤ G)
    (k : ∀ t G' f0 f1, G ≤ G' → G' ≤ G + 44000 →
      FeesOwedAt ctx.recipient slot liq in0 in1 f0 f1 W
        (positionCheckpointWorld W ctx.recipient slot in0 in1) →
      Sh (positionCheckpointWorld W ctx.recipient slot in0 in1) t
        [tp, lo, up, d, 0, 0x140, pid, feesDeltaWord f0 f1, off, len,
          0x184e, 0x1860, feesDeltaWord f0 f1, 0xa0, 0x40, 0x5a6bcfda] m G' (c + 44724) →
      Reach ⟨positionFeeExitPc d, ctx, t⟩ P) :
    Reach ⟨0x173e, ctx, s⟩ P := by
  have fresh := h.regas (G' := G - c) (c' := 0) (Nat.zero_le _) (Nat.sub_zero _).symm
  refine position_fees_forward_fromZero_priced hc fork notStatic fresh fits0 fits1 valid (by omega)
    fun t G' f0 f1 lower upper owed fees => ?_
  exact k t (G' + c) f0 f1 (by omega) (by omega) owed
    (fees.regas (G' := G' + c) (c' := c + 44724) (by omega) (by omega))

end Blanc.Lift.UniswapV4.PoolManager.GasModify

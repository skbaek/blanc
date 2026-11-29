import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityJoin

/-!
# The deployed `modifyLiquidity` words against the model

Bridges from the walk's word-level facts to `Blanc.CL`'s functions:

* `AmountsAt.model`: the principal amounts and the active liquidity are
  `Blanc.CL.modifyLiquidityDelta` and `Blanc.CL.modifyLiquidityActive` at the stored tick, price
  and liquidity.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits Jaune.WordRepresentation Blanc.Chain

theorem packedLow128_toNat (x L : U256) :
    ((x.and highMask128W).or (L.and mask128W)).toNat % 2 ^ 128 = L.toNat % 2 ^ 128 := by
  rw [U256.toNat_or, Nat.or_mod_two_pow, U256.toNat_and, U256.toNat_and, Nat.and_mod_two_pow,
    Nat.and_mod_two_pow, show highMask128W.toNat % 2 ^ 128 = 0 by decide,
    show mask128W.toNat % 2 ^ 128 = 2 ^ 128 - 1 by decide, Nat.and_zero, Nat.zero_or,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]

theorem feesDeltaWord_zero_right (a : U256) : feesDeltaWord a 0 = a <<< (Bytes.toU256 [128]).toNat := by
  apply U256.toNat_inj
  rw [feesDeltaWord, U256.toNat_or, U256.toNat_and, show (0 : U256).toNat = 0 by decide, Nat.and_zero,
    Nat.or_zero]

theorem feesDeltaWord_zero_left (b : U256) : feesDeltaWord 0 b = mask128W.and b := by
  apply U256.toNat_inj
  rw [feesDeltaWord, U256.toNat_or, show ((0 : U256) <<< (Bytes.toU256 [128]).toNat).toNat = 0 by decide,
    Nat.zero_or]

/-- **The principal amounts and the active liquidity are the model's.** The packed principal
delta `pd` holds `modifyLiquidityDelta`'s two amounts at the stored tick and price, and the
stored active liquidity afterwards is `modifyLiquidityActive` of the stored one; only the
liquidity word may move. -/
theorem AmountsAt.model {W W' : World} {pool : V4.PoolKey} {lo up d pd : U256}
    (h : AmountsAt V4.manager (liftBase pool) lo up d pd W W') (fits : Blanc.CL.InI 128 d.toInt)
    (ticks : Blanc.CL.checkTicks lo.toInt up.toInt) :
    ∃ a0 a1 : U256, ∃ act : Nat,
      Blanc.CL.modifyLiquidityDelta (V4.tick W pool) lo.toInt up.toInt (V4.sqrtPrice W pool) d.toInt =
        some (a0.toInt, a1.toInt) ∧
      Blanc.CL.modifyLiquidityActive (V4.tick W pool) lo.toInt up.toInt (V4.liquidity W pool) d.toInt = some act ∧
      pd = feesDeltaWord a0 a1 ∧ V4.liquidity W' pool = act ∧
      WorldKeeps V4.manager [liftBase pool + 3] W W' := by
  obtain ⟨order, low, high⟩ := ticks
  have p24 : (2 : Int) ^ (24 - 1) = 8388608 := by decide
  have sign : (Bytes.toU256 [15]).signextend d = d := by
    apply U256.toInt_inj
    rw [toInt_sx15, bmod_eq_self (k := 128) (by decide) fits.1 fits.2]
  have dB : d.toInt.bmod (2 ^ 128) = d.toInt := bmod_eq_self (k := 128) (by decide) fits.1 fits.2
  have loB : lo.toInt.bmod (2 ^ 24) = lo.toInt := bmod_eq_self (k := 24) (by decide) (by rw [p24]; omega) (by rw [p24]; omega)
  have upB : up.toInt.bmod (2 ^ 24) = up.toInt := bmod_eq_self (k := 24) (by decide) (by rw [p24]; omega) (by rw [p24]; omega)
  have tickW : ((Bytes.toU256 [2]).signextend (sget W V4.manager (liftBase pool) >>> (Bytes.toU256 [160]).toNat)).toInt =
      V4.tick W pool := by
    rw [tick_eq]
    rfl
  have priceW : ((sget W V4.manager (liftBase pool)).and mask160W).toNat = V4.sqrtPrice W pool := by
    rw [sqrtPrice_eq]
    rfl
  have liqW (X : World) : (sget X V4.manager (liftBase pool + 3)).toNat % 2 ^ 128 = V4.liquidity X pool := by
    rw [liquidity_eq, toNat_and_lowMask _ (by decide)]
    rfl
  have dZero : d = 0 ↔ d.toInt = 0 :=
    ⟨fun e => by rw [e]; rfl, fun e => U256.toInt_inj (e.trans (by decide))⟩
  have ckT : Blanc.CL.checkTicks lo.toInt up.toInt := ⟨order, low, high⟩
  unfold AmountsAt at h
  dsimp only at h
  rw [sign, tickW, priceW] at h
  unfold Blanc.CL.modifyLiquidityDelta Blanc.CL.modifyLiquidityActive
  rw [ite_eq_right (not_not.mpr ckT)]
  rcases h with ⟨zero, rfl, hW⟩ | ⟨nonzero, h⟩
  · have z := dZero.mp zero
    rw [hW]
    refine ⟨0, 0, V4.liquidity W pool, ?_, ?_, ?_, rfl, WorldKeeps.refl _ _ _⟩
    · rw [ite_eq_left z]; rfl
    · rw [ite_eq_right (fun c => c.1 z)]
    · exact (feesDeltaWord_zero_right 0).trans (by decide)
  have nz : d.toInt ≠ 0 := fun e => nonzero (dZero.mpr e)
  rw [ite_eq_right nz]
  rcases h with ⟨below, hW, p0, p1, a0, sq0, sq1, amt, cast, rfl⟩ |
    ⟨ge, lt, p0, p1, a0, a1, L, sq0, sq1, amt0, cast0, amt1, cast1, add, stored, keeps, rfl⟩ |
    ⟨ge, ge', hW, p0, p1, a1, sq0, sq1, amt, cast, rfl⟩
  · rw [loB] at sq0
    rw [upB] at sq1
    rw [dB] at amt
    rw [hW]
    refine ⟨a0, 0, V4.liquidity W pool, ?_, ?_, (feesDeltaWord_zero_right a0).symm, rfl, WorldKeeps.refl _ _ _⟩
    · rw [sq0, sq1]
      dsimp only
      rw [ite_eq_left below, amt]
      dsimp only [Option.bind]
      rw [cast]
      rfl
    · rw [ite_eq_right (fun c => absurd below (Int.not_lt.mpr c.2.1))]
  · rw [loB] at sq0
    rw [upB] at sq1
    rw [dB] at amt0 amt1 add
    rw [liqW] at add
    have Lfit := (Blanc.CL.LiquidityMath.addDelta_eq add).2
    refine ⟨a0, a1, L.toNat, ?_, ?_, rfl, ?_, keeps⟩
    · rw [sq0, sq1]
      dsimp only
      rw [ite_eq_right ge, ite_eq_left lt, amt0, amt1]
      dsimp only [Option.bind]
      rw [cast0, cast1]
      rfl
    · rw [ite_eq_left ⟨nz, Int.not_lt.mp ge, lt⟩]
      exact add
    · rw [← liqW, stored, packedLow128_toNat, Nat.mod_eq_of_lt Lfit]
  · rw [loB] at sq0
    rw [upB] at sq1
    rw [dB] at amt
    rw [hW]
    refine ⟨0, a1, V4.liquidity W pool, ?_, ?_, (feesDeltaWord_zero_left a1).symm, rfl, WorldKeeps.refl _ _ _⟩
    · rw [sq0, sq1]
      dsimp only
      rw [ite_eq_right ge, ite_eq_right ge', amt]
      dsimp only [Option.bind]
      rw [cast]
      rfl
    · rw [ite_eq_right (fun c => ge' c.2.2)]

/-- A word whose signed reading is a nonnegative `v` has number `v`. -/
theorem toNat_of_toInt_nonneg {x : U256} {v : Int} (h : x.toInt = v) (nonneg : 0 ≤ v) : (x.toNat : Int) = v := by
  have := U256.toNat_lt x
  unfold U256.toInt at h
  split at h <;> omega

private theorem small_bmod {v : Int} (lo : -2 ^ 200 ≤ v) (hi : v < 2 ^ 200) : v.bmod (2 ^ 256) = v :=
  bmod_eq_self (k := 256) (by decide) (by omega) (by omega)

/-- **The per-tick cap is the model's.** For a spacing in `[1, 32767]`, the deployed
`tickSpacingToMaxLiquidityPerTick` word is `Model.maxLiquidityPerTick`. -/
theorem liquidityCapWord_toNat {spacing : U256}
    (lo : 1 ≤ ((Bytes.toU256 [2]).signextend spacing).toInt)
    (hi : ((Bytes.toU256 [2]).signextend spacing).toInt ≤ 32767) :
    (liquidityCapWord spacing).toNat =
      Blanc.CL.Model.maxLiquidityPerTick ((Bytes.toU256 [2]).signextend spacing).toInt := by
  generalize hsp : (Bytes.toU256 [2]).signextend spacing = sp at lo hi
  generalize hs : sp.toInt = s at lo hi
  have qMax : 0 ≤ Int.tdiv 887272 s ∧ Int.tdiv 887272 s ≤ 887272 := by
    rw [Int.tdiv_eq_ediv_of_nonneg (by decide)]
    exact ⟨Int.ediv_nonneg (by decide) (by omega), Int.ediv_le_self _ (by decide)⟩
  have qMin : -887272 ≤ Int.tdiv (-887272) s ∧ Int.tdiv (-887272) s ≤ 0 := by
    rw [Int.neg_tdiv, Int.tdiv_eq_ediv_of_nonneg (by decide)]
    have a := Int.ediv_nonneg (a := 887272) (b := s) (by decide) (by omega)
    have b := Int.ediv_le_self (a := 887272) s (by decide)
    omega
  unfold liquidityCapWord Blanc.CL.Model.maxLiquidityPerTick
  dsimp only
  rw [hsp]
  generalize hmx : Bytes.toU256 [13, 137, 232] = mx
  generalize hmt : Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 242, 118, 24] = mt
  have maxW : mx.toInt = 887272 := by rw [← hmx]; decide
  have minW : mt.toInt = -887272 := by rw [← hmt]; decide
  have sdivMax : (mx.sdiv sp).toInt = Int.tdiv 887272 s := by
    rw [U256.toInt_sdiv, maxW, hs, ite_eq_right (fun h => absurd h.1 (by decide))]
  have sdivMin : (mt.sdiv sp).toInt = Int.tdiv (-887272) s := by
    rw [U256.toInt_sdiv, minW, hs, ite_eq_right (fun h => absurd h.1 (by decide))]
  have cW : ((mt.smod sp).sltCheck (Bytes.toU256 [])).toInt =
      (if Int.tmod (-887272) s < 0 then (1 : Int) else 0) := by
    have smodMin : (mt.smod sp).toInt = Int.tmod (-887272) s := by
      rw [U256.toInt_smod, minW, hs, ite_eq_right (by omega)]
    rw [sltCheck_eq, smodMin, show (Bytes.toU256 []).toInt = 0 by decide]
    split <;> decide
  generalize hc : (if Int.tmod (-887272) s < 0 then (1 : Int) else 0) = c at cW ⊢
  have cB : 0 ≤ c ∧ c ≤ 1 := by rw [← hc]; split <;> omega
  generalize Int.tdiv 887272 s = qa at qMax sdivMax ⊢
  generalize Int.tdiv (-887272) s = qb at qMin sdivMin ⊢
  generalize hN : mx.sdiv sp - (mt.sdiv sp - (mt.smod sp).sltCheck (Bytes.toU256 [])) + Bytes.toU256 [1] = N
  have NInt : N.toInt = qa - (qb - c) + 1 := by
    rw [← hN, U256.toInt_add, U256.toInt_sub, U256.toInt_sub, sdivMax, sdivMin, cW,
      show (Bytes.toU256 [1]).toInt = 1 by decide, small_bmod (v := qb - c) (by omega) (by omega),
      small_bmod (v := qa - (qb - c)) (by omega) (by omega), small_bmod (by omega) (by omega)]
  have NNat := toNat_of_toInt_nonneg NInt (by omega)
  have Npos : N ≠ 0 := fun e => by
    rw [e, show (0 : U256).toInt = 0 by decide] at NInt
    omega
  rw [toNat_and_mask128, U256.toNat_div Npos,
    show (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]).toNat =
      2 ^ 128 - 1 by decide]
  have same : N.toNat = (qa - (qb - c) + 1).toNat := by omega
  rw [same, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide))]

/-- An `int24`-range word reads back as itself through `tickOf`. -/
theorem tickOf_val_of_range {x : U256} (lo : -(2 : Int) ^ 23 ≤ x.toInt) (hi : x.toInt < 2 ^ 23) :
    (tickOf x).val = x.toInt := by
  change (U256.signextend 2 x).toInt = x.toInt
  conv_lhs => rw [eq_wordOfInt (x := x) rfl]
  rw [signextend_two_wordOfInt lo hi, ← eq_wordOfInt (x := x) rfl]

/-- **The deployed fee growth inside is the statement's** (`V4.feeGrowthInsideAt`), side `j` read
at word offset `1 + j`, for ticks whose words are their `int24` readings. -/
theorem insideWord_toNat (W : World) (pool : V4.PoolKey) {lo up : U256} (j : Fin 2)
    (hlo : (tickOf lo).val = lo.toInt) (hup : (tickOf up).val = up.toInt) :
    (insideWord W V4.manager (liftBase pool) lo up (Nat.toU256 (1 + j.val))).toNat =
      V4.feeGrowthInsideAt W pool j (tickOf lo) (tickOf up) := by
  have outL := tickInfo_eq W pool lo
  have outU := tickInfo_eq W pool up
  have glob := feeGrowthGlobal_eq W pool j
  unfold V4.feeGrowthInsideAt
  rw [outL, outU, glob, tick_eq, hlo, hup]
  unfold insideWord Blanc.CL.getFeeGrowthInside
  dsimp only
  have outside (t : U256) : (Blanc.CL.TickInfo.outside
      { liquidityGross := (liftWord W (tickWord (liftBase pool) t 0) &&& lowMask 128).toNat
        liquidityNet := ((liftWord W (tickWord (liftBase pool) t 0)).arithmeticShiftRight 128).toInt
        feeGrowthOutside0 := (liftWord W (tickWord (liftBase pool) t 1)).toNat
        feeGrowthOutside1 := (liftWord W (tickWord (liftBase pool) t 2)).toNat } j) =
      (sget W V4.manager (tickSlot (liftBase pool) t + Nat.toU256 (1 + j.val))).toNat := by
    rcases j with ⟨_ | _ | _, hj⟩
    · rfl
    · rfl
    · omega
  rw [outside lo, outside up, show (Bytes.toU256 [2]) = (2 : U256) by decide,
    show liftWord W (liftBase pool) = sget W V4.manager (liftBase pool) from rfl,
    show liftWord W (liftBase pool + Nat.toU256 (1 + j.val)) =
      sget W V4.manager (liftBase pool + Nat.toU256 (1 + j.val)) from rfl]
  split_ifs
  · exact toNat_sub_eq_subW _ _
  · exact toNat_sub_eq_subW _ _
  · rw [toNat_sub_eq_subW, toNat_sub_eq_subW]

/-- Word `j` of a tick record, read at the lift key `liquidityTickKey`. -/
theorem sload_tickPre (X : World) (pool : V4.PoolKey) (tick u : U256) {j : Nat} (hu : u.toNat = j) :
    sload V4.manager X (hashSlot (V4.tickPre pool tick.toInt) j) =
      (sget X V4.manager (liquidityTickKey pool tick + u)).toNat := by
  unfold sload hashSlot keccakN
  rw [← hu, show (V4.tickPre pool tick.toInt).keccak = liquidityTickKey pool tick from rfl]
  rw [show (liquidityTickKey pool tick).toNat + u.toNat = (liquidityTickKey pool tick + u).toNat +
      2 ^ 256 * (((liquidityTickKey pool tick).toNat + u.toNat) / 2 ^ 256) by
    rw [U256.toNat_add]; unfold Nat.lowBits; omega]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (U256.toNat_lt _), toU256_toNat]
  rfl

/-- **A cleared tick's record is empty.** -/
theorem ClearAt.tickInfo {pool : V4.PoolKey} {flag tick : U256} {W W' : World}
    (h : ClearAt V4.manager pool flag tick W W') (flagged : flag ≠ 0) :
    V4.tickInfo W' pool tick.toInt = default := by
  obtain ⟨z0, z1, z2, _⟩ := h.2 flagged
  have r0 := sload_tickPre W' pool tick 0 (j := 0) rfl
  have r1 := sload_tickPre W' pool tick 1 (j := 1) rfl
  have r2 := sload_tickPre W' pool tick 2 (j := 2) rfl
  rw [U256.add_zero, z0] at r0
  rw [z1] at r1
  rw [z2] at r2
  unfold V4.tickInfo
  dsimp only
  rw [r0, r1, r2, show (0 : U256).toNat = 0 by decide]
  rfl

/-- **An unflagged clear moves nothing.** -/
theorem ClearAt.kept {a : Address} {pool : V4.PoolKey} {flag tick : U256} {W W' : World}
    (h : ClearAt a pool flag tick W W') (zero : flag = 0) : W' = W := h.1 zero

end Blanc.Lift.UniswapV4.PoolManager

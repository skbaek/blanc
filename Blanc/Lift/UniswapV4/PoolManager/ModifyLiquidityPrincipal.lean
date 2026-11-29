import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityFees

/-!
# The deployed `modifyLiquidity` principal amounts

`c165` and `c166` are the signed `SqrtPriceMath.getAmount0Delta` and `getAmount1Delta` on an
`int128` liquidity change (`Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned` and
`getAmount1DeltaSigned`).
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits Jaune.WordRepresentation Blanc.CL.SqrtPriceMath

theorem liquidity_mask_lt (z : U256) : (mask128W.and z).toNat < 2 ^ 128 := by
  rw [show mask128W.and z = z.and mask128W from U256.and_comm _ _, toNat_and_mask128]
  exact Nat.mod_lt _ (by decide)

/-- The `uint128` magnitude of an `int128` liquidity change, as the two branches of `c165` and
`c166` compute it: the masked word when nonnegative, the masked negation when negative. -/
theorem liquidity_abs_word (z : U256) :
    (0 ≤ z.toInt.bmod (2 ^ 128) → ((mask128W.and z).toNat : Int) = z.toInt.bmod (2 ^ 128)) ∧
      (z.toInt.bmod (2 ^ 128) < 0 → ((mask128W.and (Bytes.toU256 [] - z)).toNat : Int) = -z.toInt.bmod (2 ^ 128)) := by
  have comm (x : U256) : mask128W.and x = x.and mask128W := U256.and_comm _ _
  rw [comm, comm, toNat_and_mask128, toNat_and_mask128, toNat_sub_eq_subW, ← bmod_toNat_eq z (by decide),
    Int.bmod_def]
  have hz := U256.toNat_lt z
  unfold Blanc.CL.subW Blanc.CL.wrapU
  rw [show (Bytes.toU256 []).toNat = 0 by decide]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · split_ifs at h ⊢ <;> omega
  · split_ifs at h ⊢ <;> omega

/-- A word read as `int256` that is nonnegative negates exactly. -/
theorem liquidity_neg_toInt {r : U256} (h : r.toNat < 2 ^ 255) : (Bytes.toU256 [] - r).toInt = -(r.toNat : Int) := by
  rw [U256.toInt_sub, show (Bytes.toU256 []).toInt = 0 by decide, toInt_of_toNat_lt h, Int.zero_sub]
  exact bmod_eq_self (k := 256) (by decide) (by omega) (by omega)

/-- **The signed `getAmount0Delta` on the bytes** (`c165`): with prices `a`, `b` and the `int128`
liquidity change word `z` on the stack, `c165` returns `getAmount0DeltaSigned` at the change. -/
theorem c165_spec {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {P : Frame.Run.Node → Prop}
    {a b z retA : U256} {rest : List U256} {mem : Memory}
    (ha : a.toNat < 2 ^ 160) (hb : b.toNat < 2 ^ 160)
    (hs : SFunc.RunSpine cert nd t_4527_c165 endN)
    (hst : nd.start.state.stack = a :: b :: z :: retA :: rest) (hm : nd.start.state.memory.ByteEq mem) :
    SpineSeg P (fun mid => ∃ r : U256,
        getAmount0DeltaSigned a.toNat b.toNat ((z.toInt).bmod (2 ^ 128)) = some r.toInt ∧
        mid.start.state.stack = r :: rest ∧ mid.start.state.memory.ByteEq mem) nd endN := by
  have hc : nd.start.context = nd.start.context := rfl
  dsimp only [t_4527_c165] at hs
  step_cps_all
  apply cps_branch hs hc hst hm
  · intro nx hz hs hc hst hm
    have neg : z.toInt.bmod (2 ^ 128) < 0 := by
      have := U256.sltCheck_ne_zero_iff.mp (U256.eqCheck_eq_zero_iff.mp hz).symm
      rw [toInt_sx15, show (Bytes.toU256 []).toInt = 0 by decide] at this
      exact this
    dsimp only [t_4535_c165] at hs
    norm_stack hst
    step_cps_all
    try norm_stack hst
    refine cps_callNext hs hc hst hm
      (fun nx g endK hg hs' _ hst' hm' => by
        rw [show cert.prog[181]? = some t_5b34_c181 from rfl] at hg
        obtain ⟨rfl⟩ := Option.some.inj hg
        exact c181_spec nx endK P _ _ _ _ _ mem ⟨ha, hb, liquidity_mask_lt _⟩ hs' hst' hm')
      fun nx mid e he _ _ _ _ hmctx hq hs2 => ?_
    obtain ⟨r, hr, hst2, hm2⟩ := hq
    have hs := hs2
    dsimp only [t_44f5_c165] at hs
    have hc := hmctx
    have hst := hst2
    have hm := hm2
    step_cps_all
    apply cps_branch hs hc hst hm
    · intro nx hz hs hc hst hm
      have hpos : r.toNat < 2 ^ 255 := by
        have := U256.sltCheck_eq_zero_iff.mp hz
        rw [show (Bytes.toU256 []).toInt = 0 by decide] at this
        exact toNat_lt_of_toInt_nonneg (by omega)
      dsimp only [t_44fd_c165] at hs
      step_cps_all
      apply cps_ret hs hst hm
      intro mid _ _ hst' hm'
      refine ⟨_, ?_, hst', hm'⟩
      have L := (liquidity_abs_word z).2 neg
      unfold getAmount0DeltaSigned
      rw [ite_eq_left neg, toInt_of_toNat_lt hpos,
        show (z.toInt.bmod (2 ^ 128)).natAbs = (mask128W.and (Bytes.toU256 [] - z)).toNat by omega, hr]
      unfold Blanc.CL.toInt256
      rw [Option.bind_some, ite_eq_left hpos]
    · intro nx _ hs _ _ _
      exact spineSeg_noSStore_alwaysHalts (by decide +kernel) (by decide) hs
  · intro nx hnz hs hc hst hm
    dsimp only [t_4552_c165] at hs
    step_cps_all
    norm_stack hst
    refine cps_callNext hs hc hst hm
      (fun nx g endK hg hs' _ hst' hm' => by
        rw [show cert.prog[178]? = some t_5a7d_c178 from rfl] at hg
        obtain ⟨rfl⟩ := Option.some.inj hg
        exact c178_spec nx endK P _ _ _ _ _ mem ⟨ha, hb, liquidity_mask_lt z⟩ hs' hst' hm')
      fun nx mid e he _ _ _ _ hmctx hq hs2 => ?_
    obtain ⟨r, hr, hst2, hm2⟩ := hq
    have hs := hs2
    dsimp only [t_451b_c165] at hs
    have hc := hmctx
    have hst := hst2
    have hm := hm2
    step_cps_all
    have nonneg : 0 ≤ z.toInt.bmod (2 ^ 128) := by
      have := U256.sltCheck_eq_zero_iff.mp (U256.eqCheck_ne_zero_iff.mp hnz).symm
      rw [toInt_sx15, show (Bytes.toU256 []).toInt = 0 by decide] at this
      omega
    apply cps_branch hs hc hst hm
    · intro nx hz hs hc hst hm
      have hpos : r.toNat < 2 ^ 255 := by
        have := U256.sltCheck_eq_zero_iff.mp hz
        rw [show (Bytes.toU256 []).toInt = 0 by decide] at this
        exact toNat_lt_of_toInt_nonneg (by omega)
      dsimp only [t_4523_c165] at hs
      step_cps_all
      apply cps_ret hs hst hm
      intro mid _ _ hst' hm'
      refine ⟨_, ?_, hst', hm'⟩
      have L := (liquidity_abs_word z).1 nonneg
      unfold getAmount0DeltaSigned
      rw [ite_eq_right (by omega), liquidity_neg_toInt hpos,
        show (z.toInt.bmod (2 ^ 128)).natAbs = (mask128W.and z).toNat by omega, hr]
      unfold Blanc.CL.toInt256
      rw [Option.bind_some, ite_eq_left hpos]
      rfl
    · intro nx _ hs _ _ _
      exact spineSeg_noSStore_alwaysHalts (by decide +kernel) (by decide) hs

/-- **The signed `getAmount1Delta` on the bytes** (`c166`): with prices `a`, `b` and the `int128`
liquidity change word `z` on the stack, `c165` returns `getAmount1DeltaSigned` at the change. -/
theorem c166_spec {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {P : Frame.Run.Node → Prop}
    {a b z retA : U256} {rest : List U256} {mem : Memory}
    (ha : a.toNat < 2 ^ 160) (hb : b.toNat < 2 ^ 160)
    (hs : SFunc.RunSpine cert nd t_44ca_c166 endN)
    (hst : nd.start.state.stack = a :: b :: z :: retA :: rest) (hm : nd.start.state.memory.ByteEq mem) :
    SpineSeg P (fun mid => ∃ r : U256,
        getAmount1DeltaSigned a.toNat b.toNat ((z.toInt).bmod (2 ^ 128)) = some r.toInt ∧
        mid.start.state.stack = r :: rest ∧ mid.start.state.memory.ByteEq mem) nd endN := by
  have hc : nd.start.context = nd.start.context := rfl
  dsimp only [t_44ca_c166] at hs
  step_cps_all
  apply cps_branch hs hc hst hm
  · intro nx hz hs hc hst hm
    have neg : z.toInt.bmod (2 ^ 128) < 0 := by
      have := U256.sltCheck_ne_zero_iff.mp (U256.eqCheck_eq_zero_iff.mp hz).symm
      rw [toInt_sx15, show (Bytes.toU256 []).toInt = 0 by decide] at this
      exact this
    dsimp only [t_44d8_c166] at hs
    norm_stack hst
    step_cps_all
    try norm_stack hst
    refine cps_callNext hs hc hst hm
      (fun nx g endK hg hs' _ hst' hm' => by
        rw [show cert.prog[180]? = some t_5a3d_c180 from rfl] at hg
        obtain ⟨rfl⟩ := Option.some.inj hg
        exact c180_spec nx endK P _ _ _ _ _ mem ⟨ha, hb, liquidity_mask_lt _⟩ hs' hst' hm')
      fun nx mid e he _ _ _ _ hmctx hq hs2 => ?_
    obtain ⟨r, hr, hst2, hm2⟩ := hq
    have hs := hs2
    dsimp only [t_44f5_c166] at hs
    have hc := hmctx
    have hst := hst2
    have hm := hm2
    step_cps_all
    apply cps_branch hs hc hst hm
    · intro nx hz hs hc hst hm
      have hpos : r.toNat < 2 ^ 255 := by
        have := U256.sltCheck_eq_zero_iff.mp hz
        rw [show (Bytes.toU256 []).toInt = 0 by decide] at this
        exact toNat_lt_of_toInt_nonneg (by omega)
      dsimp only [t_44fd_c166] at hs
      step_cps_all
      apply cps_ret hs hst hm
      intro mid _ _ hst' hm'
      refine ⟨_, ?_, hst', hm'⟩
      have L := (liquidity_abs_word z).2 neg
      unfold getAmount1DeltaSigned
      rw [ite_eq_left neg, toInt_of_toNat_lt hpos,
        show (z.toInt.bmod (2 ^ 128)).natAbs = (mask128W.and (Bytes.toU256 [] - z)).toNat by omega, hr]
      unfold Blanc.CL.toInt256
      rw [Option.bind_some, ite_eq_left hpos]
    · intro nx _ hs _ _ _
      exact spineSeg_noSStore_alwaysHalts (by decide +kernel) (by decide) hs
  · intro nx hnz hs hc hst hm
    dsimp only [t_44ff_c166] at hs
    step_cps_all
    norm_stack hst
    refine cps_callNext hs hc hst hm
      (fun nx g endK hg hs' _ hst' hm' => by
        rw [show cert.prog[179]? = some t_59e2_c179 from rfl] at hg
        obtain ⟨rfl⟩ := Option.some.inj hg
        exact c179_spec nx endK P _ _ _ _ _ mem ⟨ha, hb, liquidity_mask_lt z⟩ hs' hst' hm')
      fun nx mid e he _ _ _ _ hmctx hq hs2 => ?_
    obtain ⟨r, hr, hst2, hm2⟩ := hq
    have hs := hs2
    dsimp only [t_451b_c166] at hs
    have hc := hmctx
    have hst := hst2
    have hm := hm2
    step_cps_all
    have nonneg : 0 ≤ z.toInt.bmod (2 ^ 128) := by
      have := U256.sltCheck_eq_zero_iff.mp (U256.eqCheck_ne_zero_iff.mp hnz).symm
      rw [toInt_sx15, show (Bytes.toU256 []).toInt = 0 by decide] at this
      omega
    apply cps_branch hs hc hst hm
    · intro nx hz hs hc hst hm
      have hpos : r.toNat < 2 ^ 255 := by
        have := U256.sltCheck_eq_zero_iff.mp hz
        rw [show (Bytes.toU256 []).toInt = 0 by decide] at this
        exact toNat_lt_of_toInt_nonneg (by omega)
      dsimp only [t_4523_c166] at hs
      step_cps_all
      apply cps_ret hs hst hm
      intro mid _ _ hst' hm'
      refine ⟨_, ?_, hst', hm'⟩
      have L := (liquidity_abs_word z).1 nonneg
      unfold getAmount1DeltaSigned
      rw [ite_eq_right (by omega), liquidity_neg_toInt hpos,
        show (z.toInt.bmod (2 ^ 128)).natAbs = (mask128W.and z).toNat by omega, hr]
      unfold Blanc.CL.toInt256
      rw [Option.bind_some, ite_eq_left hpos]
      rfl
    · intro nx _ hs _ _ _
      exact spineSeg_noSStore_alwaysHalts (by decide +kernel) (by decide) hs

end Blanc.Lift.UniswapV4.PoolManager

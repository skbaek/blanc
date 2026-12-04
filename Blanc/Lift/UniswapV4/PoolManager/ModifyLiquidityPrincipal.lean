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

open Blanc.Lift.FullMathWord
open Blanc.Lift.UniswapV4.PoolManager.GasUnlock (nextAt_trie jumpAt_trie)

private def amount1MulDivWord (x y : U256) : U256 := (x * y) >>> (0x60 : U256).toNat

private theorem amount1MulDivWord_toNat {x y : U256} (fits : x.toNat * y.toNat < 2 ^ 256) :
    (amount1MulDivWord x y).toNat = x.toNat * y.toNat / q96 := by
  unfold amount1MulDivWord
  rw [U256.toNat_shiftRight, show (0x60 : U256).toNat = 96 by decide,
    Nat.shiftRight_eq_div_pow, U256.toNat_mul, Nat.lowBits_eq, Nat.mod_eq_of_lt fits,
    show q96 = 2 ^ 96 from rfl]

/-- c201 takes the low-word path when the product fits one word. -/
private theorem amount1_muldiv_forward {s : Frame.State} {m : Memory} {G c : Nat} {S : List U256}
    {ctx : CallContext} {W : World} {P : Frame.Running → Prop}
    {x y ret : U256} (hc : ctx.code = code)
    (h : Sh W s (x :: y :: ret :: S) m G c)
    (shifts : ctx.block.rules.opcodes.shifts = true)
    (fits : x.toNat * y.toNat < 2 ^ 256)
    (dest : jumpdestOk code ret.toNat = true) (gas : c + 136 ≤ G)
    (room : S.length + 8 < 1024)
    (k : ∀ t, Sh W t (amount1MulDivWord x y :: S) m G (c + 136) →
      Reach ⟨ret.toNat, ctx, t⟩ P) :
    Reach ⟨0x5810, ctx, s⟩ P := by
  let product := x * y
  let mm := U256.mulmod x y maxU256
  let carry := U256.ltCheck mm product
  let diff := mm - product
  let high := diff - carry
  have highNat : high.toNat = 0 :=
    (mul512_hi x y).trans (Nat.div_eq_of_lt fits)
  have highZero : high = 0 := U256.toNat_inj _ _ highNat
  have highOK : U256.gtCheck q96W high = 1 := by rw [highZero] <;> decide
  have fast : U256.eqCheck diff carry ≠ 0 :=
    U256.eqCheck_ne_zero_iff.mpr (U256.sub_eq_zero_iff'.mp highZero)
  refine h.jumpdest hc (pc := 0x5810) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 1) rfl fun _ h1 => ?_
  refine h1.swap hc 0 rfl (pc := 0x5811) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 4) rfl fun _ h4 => ?_
  refine h4.dup hc 0 rfl (pc := 0x5812) (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 3 < 1024; omega)
    (c + 7) rfl fun _ h7 => ?_
  refine h7.dup hc 2 rfl (pc := 0x5813) (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 4 < 1024; omega)
    (c + 10) rfl fun _ h10 => ?_
  refine h10.binLow hc (pc := 0x5814) (op := .mul) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 3 < 1024; omega) product rfl
    (c + 15) rfl fun _ h15 => ?_
  refine h15.swap hc 1 rfl (pc := 0x5815) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 18) rfl fun _ h18 => ?_
  refine h18.push hc (pc := 0x5816)
    [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change S.length + 4 < 1024; omega) maxU256
    (c + 21) rfl rfl fun _ h21 => ?_
  refine h21.dup hc 2 rfl (pc := 0x5837) (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 5 < 1024; omega)
    (c + 24) rfl fun _ h24 => ?_
  refine h24.dup hc 2 rfl (pc := 0x5838) (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 6 < 1024; omega)
    (c + 27) rfl fun _ h27 => ?_
  refine h27.tern hc (pc := 0x5839) (op := .mulmod) (cost := 8) rfl (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 4 < 1024; omega) mm rfl
    (c + 35) rfl fun _ h35 => ?_
  refine h35.swap hc 1 rfl (pc := 0x583a) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 38) rfl fun _ h38 => ?_
  refine h38.dup hc 3 rfl (pc := 0x583b) (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 5 < 1024; omega)
    (c + 41) rfl fun _ h41 => ?_
  refine h41.dup hc 0 rfl (pc := 0x583c) (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 6 < 1024; omega)
    (c + 44) rfl fun _ h44 => ?_
  refine h44.dup hc 4 rfl (pc := 0x583d) (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 7 < 1024; omega)
    (c + 47) rfl fun _ h47 => ?_
  refine h47.bin hc (pc := 0x583e) (op := .lt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 6 < 1024; omega) carry rfl
    (c + 50) rfl fun _ h50 => ?_
  refine h50.swap hc 3 rfl (pc := 0x583f) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 53) rfl fun _ h53 => ?_
  refine h53.bin hc (pc := 0x5840) (op := .sub) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 5 < 1024; omega) diff rfl
    (c + 56) rfl fun _ h56 => ?_
  refine h56.swap hc 2 rfl (pc := 0x5841) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 59) rfl fun _ h59 => ?_
  refine h59.dup hc 0 rfl (pc := 0x5842) (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 6 < 1024; omega)
    (c + 62) rfl fun _ h62 => ?_
  refine h62.dup hc 4 rfl (pc := 0x5843) (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 7 < 1024; omega)
    (c + 65) rfl fun _ h65 => ?_
  refine h65.bin hc (pc := 0x5844) (op := .sub) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 6 < 1024; omega) high rfl
    (c + 68) rfl fun _ h68 => ?_
  refine h68.swap hc 3 rfl (pc := 0x5845) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 71) rfl fun _ h71 => ?_
  refine h71.dup hc 4 rfl (pc := 0x5846) (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 7 < 1024; omega)
    (c + 74) rfl fun _ h74 => ?_
  refine h74.push hc (pc := 0x5847)
    [0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change S.length + 8 < 1024; omega) q96W
    (c + 77) rfl rfl fun _ h77 => ?_
  refine h77.bin hc (pc := 0x5855) (op := .gt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 7 < 1024; omega) 1 highOK
    (c + 80) rfl fun _ h80 => ?_
  refine h80.un hc (pc := 0x5856) (op := .iszero) rfl (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 7 < 1024; omega) 0 (by decide)
    (c + 83) rfl fun _ h83 => ?_
  refine h83.push hc (pc := 0x5857) [0x03, 0x30] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change S.length + 8 < 1024; omega) 0x0330
    (c + 86) rfl rfl fun _ h86 => ?_
  refine h86.jumpi_fall hc (pc := 0x585a) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 96) rfl fun _ h96 => ?_
  refine h96.bin hc (pc := 0x585b) (op := .eq) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 5 < 1024; omega) (U256.eqCheck diff carry) rfl
    (c + 99) rfl fun _ h99 => ?_
  refine h99.push hc (pc := 0x585c) [0x58, 0x81] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change S.length + 6 < 1024; omega) 0x5881
    (c + 102) rfl rfl fun _ h102 => ?_
  refine h102.jumpi_taken hc (pc := 0x585f) (jumpAt_trie (by decide +kernel)) fast (by decide +kernel)
    (by omega) 0x5881
    (c + 112) rfl rfl fun _ h112 => ?_
  refine h112.jumpdest hc (pc := 0x5881) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 113) rfl fun _ h113 => ?_
  refine h113.pop hc (pc := 0x5882) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 115) rfl fun _ h115 => ?_
  refine h115.pop hc (pc := 0x5883) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 117) rfl fun _ h117 => ?_
  refine h117.pop hc (pc := 0x5884) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 119) rfl fun _ h119 => ?_
  refine h119.push hc (pc := 0x5885) [0x60] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change S.length + 2 < 1024; omega) 0x60
    (c + 122) rfl rfl fun _ h122 => ?_
  refine h122.shrv hc (pc := 0x5887) (nextAt_trie (by decide +kernel)) shifts (by omega) (by change S.length + 1 < 1024; omega)
    (amount1MulDivWord x y) rfl
    (c + 125) rfl fun _ h125 => ?_
  refine h125.swap hc 0 rfl (pc := 0x5888) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 128) rfl fun _ h128 => ?_
  exact h128.jump hc (pc := 0x5889) (jumpAt_trie (by decide +kernel)) dest (by omega) ret.toNat
    (c + 136) rfl rfl k

private def amount1AbsDiffWord (a b : U256) : U256 :=
  let d := a - b
  let mask := d.arithmeticShiftRight (Bytes.toU256 [255]).toNat
  (mask + d).xor mask

private def removalLiqWord (z : U256) : U256 := mask128W.and (Bytes.toU256 [] - z)

private structure RemovalAmountEntryCode (pc : Nat)
    (positiveHi positiveLo targetHi targetLo : UInt8) : Prop where
  entry : jumpAt code pc .jumpdest = true
  swapPrices : nextAt code (pc + 1) (.plain (.swap 0)) = true
  pushSignedZero : nextAt code (pc + 2) (.push [] (by decide)) = true
  dupChange : nextAt code (pc + 3) (.plain (.dup 3)) = true
  pushWidth : nextAt code (pc + 4) (.push [0x0f] (by decide)) = true
  extendChange : nextAt code (pc + 6) (.plain .signextend) = true
  testSigned : nextAt code (pc + 7) (.plain .slt) = true
  pushTestZero : nextAt code (pc + 8) (.push [] (by decide)) = true
  invertTest : nextAt code (pc + 9) (.plain .eq) = true
  pushPositive : nextAt code (pc + 10) (.push [positiveHi, positiveLo] (by change 2 ≤ 32; decide)) = true
  testJump : jumpAt code (pc + 13) .jumpi = true
  pushReturn : nextAt code (pc + 14) (.push [0x44, 0xf5] (by decide)) = true
  swapChange : nextAt code (pc + 17) (.plain (.swap 2)) = true
  pushNegationZero : nextAt code (pc + 18) (.push [] (by decide)) = true
  negateChange : nextAt code (pc + 19) (.plain .sub) = true
  pushMask : nextAt code (pc + 20) (.push (List.replicate 16 255) (by decide)) = true
  maskMagnitude : nextAt code (pc + 37) (.plain .and) = true
  swapMagnitude : nextAt code (pc + 38) (.plain (.swap 1)) = true
  pushTarget : nextAt code (pc + 39) (.push [targetHi, targetLo] (by change 2 ≤ 32; decide)) = true
  jumpTarget : jumpAt code (pc + 42) .jump = true
  targetValid : jumpdestOk code (Bytes.toU256 [targetHi, targetLo]).toNat = true

private theorem removal_amount_entry_forward
    {pc : Nat} {positiveHi positiveLo targetHi targetLo : UInt8}
    (decoded : RemovalAmountEntryCode pc positiveHi positiveLo targetHi targetLo)
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {a b z ret : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (push0 : ctx.block.rules.opcodes.push0 = true)
    (h : Sh W s (a :: b :: z :: ret :: S) m G c)
    (neg : z.toInt.bmod (2 ^ 128) < 0) (gas : c + 69 ≤ G) (room : S.length + 10 < 1024)
    (k : ∀ t, Sh W t (a :: b :: removalLiqWord z :: 0x44f5 :: ret :: S) m G (c + 69) →
      Reach ⟨(Bytes.toU256 [targetHi, targetLo]).toNat, ctx, t⟩ P) : Reach ⟨pc, ctx, s⟩ P := by
  let sx := U256.signextend (Bytes.toU256 [15]) z
  have sign : U256.sltCheck sx 0 ≠ 0 := by
    apply U256.sltCheck_ne_zero_iff.mpr
    change (U256.signextend (Bytes.toU256 [15]) z).toInt < (0 : U256).toInt
    rw [toInt_sx15, show (0 : U256).toInt = 0 by decide]
    exact neg
  have fall : U256.eqCheck 0 (U256.sltCheck sx 0) = 0 :=
    U256.eqCheck_eq_zero_iff.mpr sign.symm
  refine h.jumpdest hc (pc := pc) decoded.entry
    (by omega) (c + 1) (by omega) fun _ h1 => ?_
  refine h1.swap hc (pc := pc + 1) 0 (S' := b :: a :: z :: ret :: S)
    rfl decoded.swapPrices (by omega) (c + 4) (by omega) fun _ h4 => ?_
  refine h4.push0 hc (pc := pc + 2) (by decide) decoded.pushSignedZero push0
    (by omega) (by simp only [List.length_cons]; omega) (c + 6) (by omega) fun _ h6 => ?_
  refine h6.dup hc (pc := pc + 3) 3 (v := z) rfl decoded.dupChange
    (by omega) (by simp only [List.length_cons]; omega) (c + 9) (by omega) fun _ h9 => ?_
  refine h9.push hc (pc := pc + 4) [0x0f] (by decide) decoded.pushWidth
    (by decide) (by omega) (by simp only [List.length_cons]; omega) (Bytes.toU256 [15])
    (c + 12) rfl (by omega) fun _ h12 => ?_
  refine h12.binLow hc (pc := pc + 6) (op := .signextend) rfl decoded.extendChange
    (by omega) (by simp only [List.length_cons]; omega) sx rfl (c + 17) (by omega) fun _ h17 => ?_
  refine h17.bin hc (pc := pc + 7) (op := .slt) rfl decoded.testSigned
    (by omega) (by simp only [List.length_cons]; omega) (U256.sltCheck sx 0) rfl
    (c + 20) (by omega) fun _ h20 => ?_
  refine h20.push0 hc (pc := pc + 8) (by decide) decoded.pushTestZero push0
    (by omega) (by simp only [List.length_cons]; omega) (c + 22) (by omega) fun _ h22 => ?_
  refine h22.bin hc (pc := pc + 9) (op := .eq) rfl decoded.invertTest
    (by omega) (by simp only [List.length_cons]; omega) 0 fall (c + 25) (by omega) fun _ h25 => ?_
  refine h25.push hc (pc := pc + 10) [positiveHi, positiveLo] (by change 2 ≤ 32; decide) decoded.pushPositive
    (List.cons_ne_nil _ _) (by omega) (by simp only [List.length_cons]; omega) (Bytes.toU256 [positiveHi, positiveLo])
    (c + 28) rfl (by omega) fun _ h28 => ?_
  refine h28.jumpi_fall hc (pc := pc + 13) decoded.testJump
    (by omega) (c + 38) (by omega) fun _ h38 => ?_
  refine h38.push hc (pc := pc + 14) [0x44, 0xf5] (by decide) decoded.pushReturn
    (by decide) (by omega) (by simp only [List.length_cons]; omega) 0x44f5
    (c + 41) rfl (by omega) fun _ h41 => ?_
  refine h41.swap hc (pc := pc + 17) 2 (S' := z :: b :: a :: 0x44f5 :: ret :: S)
    rfl decoded.swapChange (by omega) (c + 44) (by omega) fun _ h44 => ?_
  refine h44.push0 hc (pc := pc + 18) (by decide) decoded.pushNegationZero push0
    (by omega) (by simp only [List.length_cons]; omega) (c + 46) (by omega) fun _ h46 => ?_
  refine h46.bin hc (pc := pc + 19) (op := .sub) rfl decoded.negateChange
    (by omega) (by simp only [List.length_cons]; omega) (Bytes.toU256 [] - z) rfl
    (c + 49) (by omega) fun _ h49 => ?_
  refine h49.push hc (pc := pc + 20) (List.replicate 16 255) (by decide +kernel)
    decoded.pushMask (by decide +kernel) (by omega)
    (by simp only [List.length_cons]; omega) mask128W (c + 52) rfl (by omega) fun _ h52 => ?_
  refine h52.bin hc (pc := pc + 37) (op := .and) rfl decoded.maskMagnitude
    (by omega) (by simp only [List.length_cons]; omega) (removalLiqWord z) rfl
    (c + 55) (by omega) fun _ h55 => ?_
  refine h55.swap hc (pc := pc + 38) 1 (S' := a :: b :: removalLiqWord z :: 0x44f5 :: ret :: S)
    rfl decoded.swapMagnitude (by omega) (c + 58) (by omega) fun _ h58 => ?_
  refine h58.push hc (pc := pc + 39) [targetHi, targetLo] (by change 2 ≤ 32; decide) decoded.pushTarget
    (List.cons_ne_nil _ _) (by omega) (by simp only [List.length_cons]; omega) (Bytes.toU256 [targetHi, targetLo])
    (c + 61) rfl (by omega) fun _ h61 => ?_
  exact h61.jump hc (pc := pc + 42) decoded.jumpTarget decoded.targetValid
    (by omega) (Bytes.toU256 [targetHi, targetLo]).toNat (c + 69) rfl (by omega) k

private theorem amount1RemovalEntryCode :
  RemovalAmountEntryCode 0x44ca 0x44 0xff 0x5a 0x3d :=
  { entry := jumpAt_trie (by decide +kernel)
    swapPrices := nextAt_trie (by decide +kernel)
    pushSignedZero := nextAt_trie (by decide +kernel)
    dupChange := nextAt_trie (by decide +kernel)
    pushWidth := nextAt_trie (by decide +kernel)
    extendChange := nextAt_trie (by decide +kernel)
    testSigned := nextAt_trie (by decide +kernel)
    pushTestZero := nextAt_trie (by decide +kernel)
    invertTest := nextAt_trie (by decide +kernel)
    pushPositive := nextAt_trie (by decide +kernel)
    testJump := jumpAt_trie (by decide +kernel)
    pushReturn := nextAt_trie (by decide +kernel)
    swapChange := nextAt_trie (by decide +kernel)
    pushNegationZero := nextAt_trie (by decide +kernel)
    negateChange := nextAt_trie (by decide +kernel)
    pushMask := nextAt_trie (by decide +kernel)
    maskMagnitude := nextAt_trie (by decide +kernel)
    swapMagnitude := nextAt_trie (by decide +kernel)
    pushTarget := nextAt_trie (by decide +kernel)
    jumpTarget := jumpAt_trie (by decide +kernel)
    targetValid := (show jumpdestOk code (0x5a3d : U256).toNat = true by decide +kernel) }

private theorem amount1_negative_entry_forward
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {a b z ret : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (push0 : ctx.block.rules.opcodes.push0 = true)
    (h : Sh W s (a :: b :: z :: ret :: S) m G c)
    (neg : z.toInt.bmod (2 ^ 128) < 0) (gas : c + 69 ≤ G) (room : S.length + 10 < 1024)
    (k : ∀ t, Sh W t (a :: b :: removalLiqWord z :: 0x44f5 :: ret :: S) m G (c + 69) →
      Reach ⟨0x5a3d, ctx, t⟩ P) : Reach ⟨0x44ca, ctx, s⟩ P :=
  removal_amount_entry_forward amount1RemovalEntryCode hc push0 h neg gas room k

private theorem amount0RemovalEntryCode :
  RemovalAmountEntryCode 0x4527 0x45 0x52 0x5b 0x34 :=
  { entry := jumpAt_trie (by decide +kernel)
    swapPrices := nextAt_trie (by decide +kernel)
    pushSignedZero := nextAt_trie (by decide +kernel)
    dupChange := nextAt_trie (by decide +kernel)
    pushWidth := nextAt_trie (by decide +kernel)
    extendChange := nextAt_trie (by decide +kernel)
    testSigned := nextAt_trie (by decide +kernel)
    pushTestZero := nextAt_trie (by decide +kernel)
    invertTest := nextAt_trie (by decide +kernel)
    pushPositive := nextAt_trie (by decide +kernel)
    testJump := jumpAt_trie (by decide +kernel)
    pushReturn := nextAt_trie (by decide +kernel)
    swapChange := nextAt_trie (by decide +kernel)
    pushNegationZero := nextAt_trie (by decide +kernel)
    negateChange := nextAt_trie (by decide +kernel)
    pushMask := nextAt_trie (by decide +kernel)
    maskMagnitude := nextAt_trie (by decide +kernel)
    swapMagnitude := nextAt_trie (by decide +kernel)
    pushTarget := nextAt_trie (by decide +kernel)
    jumpTarget := jumpAt_trie (by decide +kernel)
    targetValid := (show jumpdestOk code (0x5b34 : U256).toNat = true by decide +kernel) }

private theorem amount0_negative_entry_forward
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {a b z ret : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (push0 : ctx.block.rules.opcodes.push0 = true)
    (h : Sh W s (a :: b :: z :: ret :: S) m G c)
    (neg : z.toInt.bmod (2 ^ 128) < 0) (gas : c + 69 ≤ G) (room : S.length + 10 < 1024)
    (k : ∀ t, Sh W t (a :: b :: removalLiqWord z :: 0x44f5 :: ret :: S) m G (c + 69) →
      Reach ⟨0x5b34, ctx, t⟩ P) : Reach ⟨0x4527, ctx, s⟩ P :=
  removal_amount_entry_forward amount0RemovalEntryCode hc push0 h neg gas room k

private theorem amount1_floor_muldiv_entry_forward
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {a b L ret : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (shifts : ctx.block.rules.opcodes.shifts = true)
    (h : Sh W s (a :: b :: L :: ret :: S) m G c)
    (ha : a.toNat < 2 ^ 160) (hb : b.toNat < 2 ^ 160) (hL : L.toNat < 2 ^ 128)
    (gas : c + 72 ≤ G) (room : S.length + 8 < 1024)
    (k : ∀ t, Sh W t (L :: amount1AbsDiffWord a b :: 0x364f :: ret :: S) m G (c + 72) →
      Reach ⟨0x5810, ctx, t⟩ P) : Reach ⟨0x5a3d, ctx, s⟩ P := by
  let d := a - b
  let mask := d.arithmeticShiftRight (Bytes.toU256 [255]).toNat
  refine h.jumpdest hc (pc := 0x5a3d) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) (by omega) fun _ h1 => ?_
  refine h1.push hc (pc := 0x5a3e) (List.replicate 16 255) (by decide +kernel)
    (nextAt_trie (by decide +kernel)) (by decide +kernel) (by omega)
    (by simp only [List.length_cons]; omega) mask128W (c + 4) rfl (by omega) fun _ h4 => ?_
  refine h4.swap hc (pc := 0x5a4f) 0 (S' := a :: mask128W :: b :: L :: ret :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 7) (by omega) fun _ h7 => ?_
  refine h7.push hc (pc := 0x5a50) (List.replicate 20 255) (by decide +kernel)
    (nextAt_trie (by decide +kernel)) (by decide +kernel) (by omega)
    (by simp only [List.length_cons]; omega) mask160W (c + 10) rfl (by omega) fun _ h10 => ?_
  refine h10.dup hc (pc := 0x5a65) 0 (v := mask160W) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 13) (by omega) fun _ h13 => ?_
  refine h13.push hc (pc := 0x5a66) [0x36, 0x4f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega) 0x364f
    (c + 16) rfl (by omega) fun _ h16 => ?_
  refine h16.swap hc (pc := 0x5a69) 5
    (S' := L :: mask160W :: mask160W :: a :: mask128W :: b :: 0x364f :: ret :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 19) (by omega) fun _ h19 => ?_
  refine h19.swap hc (pc := 0x5a6a) 4
    (S' := b :: mask160W :: mask160W :: a :: mask128W :: L :: 0x364f :: ret :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 22) (by omega) fun _ h22 => ?_
  refine h22.bin hc (pc := 0x5a6b) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) b (and_mask160_of_lt hb)
    (c + 25) (by omega) fun _ h25 => ?_
  refine h25.swap hc (pc := 0x5a6c) 1
    (S' := a :: mask160W :: b :: mask128W :: L :: 0x364f :: ret :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 28) (by omega) fun _ h28 => ?_
  refine h28.bin hc (pc := 0x5a6d) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) a (and_mask160_of_lt ha)
    (c + 31) (by omega) fun _ h31 => ?_
  refine h31.bin hc (pc := 0x5a6e) (op := .sub) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) d rfl (c + 34) (by omega) fun _ h34 => ?_
  refine h34.dup hc (pc := 0x5a6f) 0 (v := d) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 37) (by omega) fun _ h37 => ?_
  refine h37.push hc (pc := 0x5a70) [0xff] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega) (Bytes.toU256 [255])
    (c + 40) rfl (by omega) fun _ h40 => ?_
  refine h40.sar hc (pc := 0x5a72) (nextAt_trie (by decide +kernel)) shifts
    (by omega) (by simp only [List.length_cons]; omega) mask rfl (c + 43) (by omega) fun _ h43 => ?_
  refine h43.swap hc (pc := 0x5a73) 0 (S' := d :: mask :: mask128W :: L :: 0x364f :: ret :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 46) (by omega) fun _ h46 => ?_
  refine h46.dup hc (pc := 0x5a74) 1 (v := mask) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 49) (by omega) fun _ h49 => ?_
  refine h49.bin hc (pc := 0x5a75) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (mask + d) rfl (c + 52) (by omega) fun _ h52 => ?_
  refine h52.bin hc (pc := 0x5a76) (op := .xor) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (amount1AbsDiffWord a b) rfl
    (c + 55) (by omega) fun _ h55 => ?_
  refine h55.swap hc (pc := 0x5a77) 1
    (S' := L :: mask128W :: amount1AbsDiffWord a b :: 0x364f :: ret :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 58) (by omega) fun _ h58 => ?_
  refine h58.bin hc (pc := 0x5a78) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) L (and_mask128_of_lt hL)
    (c + 61) (by omega) fun _ h61 => ?_
  refine h61.push hc (pc := 0x5a79) [0x58, 0x10] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega) 0x5810
    (c + 64) rfl (by omega) fun _ h64 => ?_
  exact h64.jump hc (pc := 0x5a7c) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x5810 (c + 72) rfl (by omega) k

/-- Both internal return blocks, with the c166 `toInt256` guard on the rounded word. -/
private theorem signed_removal_amount_return_forward
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {r ret : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (push0 : ctx.block.rules.opcodes.push0 = true)
    (h : Sh W s (r :: 0x44f5 :: ret :: S) m G c)
    (hr : r.toNat < 2 ^ 255) (dest : jumpdestOk code ret.toNat = true)
    (gas : c + 45 ≤ G) (room : S.length + 4 < 1024)
    (k : ∀ t, Sh W t (r :: S) m G (c + 45) → Reach ⟨ret.toNat, ctx, t⟩ P) :
    Reach ⟨0x364f, ctx, s⟩ P := by
  have clear : U256.sltCheck r 0 = 0 := by
    apply U256.sltCheck_eq_zero_iff.mpr
    rw [toInt_of_toNat_lt hr, show (0 : U256).toInt = 0 by decide]
    omega
  refine h.jumpdest hc (pc := 0x364f) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) (by omega) fun _ h1 => ?_
  refine h1.swap hc (pc := 0x3650) 0 (S' := 0x44f5 :: r :: ret :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 4) (by omega) fun _ h4 => ?_
  refine h4.jump hc (pc := 0x3651) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x44f5 (c + 12) rfl (by omega) fun _ h12 => ?_
  refine h12.jumpdest hc (pc := 0x44f5) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 13) (by omega) fun _ h13 => ?_
  refine h13.push0 hc (pc := 0x44f6) (by decide) (nextAt_trie (by decide +kernel)) push0
    (by omega) (by simp only [List.length_cons]; omega) (c + 15) (by omega) fun _ h15 => ?_
  refine h15.dup hc (pc := 0x44f7) 1 (v := r) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 18) (by omega) fun _ h18 => ?_
  refine h18.bin hc (pc := 0x44f8) (op := .slt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0 clear (c + 21) (by omega) fun _ h21 => ?_
  refine h21.push hc (pc := 0x44f9) [0x30, 0xc8] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega) 0x30c8
    (c + 24) rfl (by omega) fun _ h24 => ?_
  refine h24.jumpi_fall hc (pc := 0x44fc) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 34) (by omega) fun _ h34 => ?_
  refine h34.swap hc (pc := 0x44fd) 0 (S' := ret :: r :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 37) (by omega) fun _ h37 => ?_
  exact h37.jump hc (pc := 0x44fe) (jumpAt_trie (by decide +kernel)) dest
    (by omega) ret.toNat (c + 45) rfl (by omega) k

private theorem removalLiqWord_toNat {z : U256} (neg : z.toInt.bmod (2 ^ 128) < 0) :
    (removalLiqWord z).toNat = (z.toInt.bmod (2 ^ 128)).natAbs := by
  have h := (liquidity_abs_word z).2 neg
  unfold removalLiqWord
  omega

/-- A signed amount1 that passes the principal's int128 cast has a one-word product
on the negative-liquidity branch. -/
theorem amount1_negative_product_fits_of_cast {a b z : U256} {n : Int}
    (ha : a.toNat < 2 ^ 160) (hb : b.toNat < 2 ^ 160) (neg : z.toInt.bmod (2 ^ 128) < 0)
    (math : getAmount1DeltaSigned a.toNat b.toNat (z.toInt.bmod (2 ^ 128)) = some n)
    (cast : Blanc.CL.toInt128 n = some n) :
    (z.toInt.bmod (2 ^ 128)).natAbs * absDiff a.toNat b.toNat < 2 ^ 256 := by
  have mag : (z.toInt.bmod (2 ^ 128)).natAbs < 2 ^ 128 := by
    rw [← removalLiqWord_toNat neg]
    exact liquidity_mask_lt _
  have amount := Blanc.CL.getAmount1DeltaSigned_eq ha hb mag math
  rw [ite_eq_left neg] at amount
  have width := (Blanc.CL.toInt128_some cast).2.2
  change n < (2 : Int) ^ 127 at width
  have diff : absDiff a.toNat b.toNat = max a.toNat b.toNat - min a.toNat b.toNat := by
    unfold absDiff
    omega
  have small : (z.toInt.bmod (2 ^ 128)).natAbs * absDiff a.toNat b.toNat / q96 < 2 ^ 127 := by
    rw [amount, Blanc.CL.amount1Down, amount1Floor, ← diff] at width
    change (((z.toInt.bmod (2 ^ 128)).natAbs * absDiff a.toNat b.toNat / q96 : Nat) : Int) <
      ((2 ^ 127 : Nat) : Int) at width
    exact_mod_cast width
  exact lt_trans ((Nat.div_lt_iff_lt_mul (show 0 < q96 by decide)).mp small) (by decide)

/-- The deployed signed amount1 helper on negative int128 liquidity, along the
one-word Q96 product route. It preserves memory and world and returns in exactly 322 gas. -/
theorem amount1_negative_forward
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {a b z ret : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (fork : ctx.block.fork ∈ Blanc.Chain.forks)
    (h : Sh W s (a :: b :: z :: ret :: S) m G c)
    (ha : a.toNat < 2 ^ 160) (hb : b.toNat < 2 ^ 160) (neg : z.toInt.bmod (2 ^ 128) < 0)
    (fits : (z.toInt.bmod (2 ^ 128)).natAbs * absDiff a.toNat b.toNat < 2 ^ 256)
    (dest : jumpdestOk code ret.toNat = true) (gas : c + 322 ≤ G) (room : S.length + 10 < 1024)
    (k : ∀ t (r : U256), getAmount1DeltaSigned a.toNat b.toNat (z.toInt.bmod (2 ^ 128)) = some r.toInt →
      Sh W t (r :: S) m G (c + 322) → Reach ⟨ret.toNat, ctx, t⟩ P) :
    Reach ⟨0x44ca, ctx, s⟩ P := by
  let L := removalLiqWord z
  let diff := amount1AbsDiffWord a b
  let q := amount1MulDivWord L diff
  have mag : L.toNat = (z.toInt.bmod (2 ^ 128)).natAbs := removalLiqWord_toNat neg
  have hL : L.toNat < 2 ^ 128 := liquidity_mask_lt _
  have hd : diff.toNat = absDiff a.toNat b.toNat := toNat_absDiff_word ha hb
  have prod : L.toNat * diff.toNat < 2 ^ 256 := by rwa [mag, hd]
  have qnat : q.toNat = L.toNat * absDiff a.toNat b.toNat / q96 := by
    change (amount1MulDivWord L diff).toNat = _
    rw [amount1MulDivWord_toNat prod, hd]
  have qbound : q.toNat < 2 ^ 160 := by
    rw [qnat, ← hd, Nat.div_lt_iff_lt_mul (show 0 < q96 by decide),
      show 2 ^ 160 * q96 = 2 ^ 256 by decide]
    exact prod
  have qsign : q.toNat < 2 ^ 255 := lt_trans qbound (by decide)
  have floor : q.toNat = amount1Floor L.toNat (min a.toNat b.toNat) (max a.toNat b.toNat) := by
    have diffNat : absDiff a.toNat b.toNat = max a.toNat b.toNat - min a.toNat b.toNat := by
      unfold absDiff
      omega
    rw [qnat, diffNat, amount1Floor, q96]
  have spec : getAmount1DeltaSigned a.toNat b.toNat (z.toInt.bmod (2 ^ 128)) = some q.toInt := by
    unfold getAmount1DeltaSigned
    rw [ite_eq_left neg, ← mag, getAmount1Delta_down_eq hL ha hb, ← floor, Option.bind_some, Blanc.CL.toInt256,
      ite_eq_left qsign, toInt_of_toNat_lt qsign]
  have push0 := (forks_opcodes _ fork).1
  have shifts := (forks_opcodes _ fork).2
  refine amount1_negative_entry_forward hc push0 h neg (by omega) room fun _ h69 => ?_
  refine amount1_floor_muldiv_entry_forward hc shifts h69 ha hb hL (by omega)
    (by simp only [List.length_cons]; omega) fun _ h141 => ?_
  refine amount1_muldiv_forward hc h141 shifts prod (by decide +kernel) (by omega)
    (by simp only [List.length_cons]; omega) fun _ h277 => ?_
  refine signed_removal_amount_return_forward hc push0 h277 qsign dest (by omega) (by omega) fun t ht => ?_
  have exactGas : c + 69 + 72 + 136 + 45 = c + 322 := by omega
  exact k t q spec (exactGas ▸ ht)

/-! ### General deployed FullMath with a dynamic denominator -/

section

variable {ctx : CallContext} {P : Frame.Running → Prop} {W : World}

/-- The preliminary difference of the modular and low product words. -/
def c191ProductDiff (x y : U256) : U256 := U256.mulmod x y maxU256 - x * y

/-- The borrow needed for the high product word. -/
def c191ProductBorrow (x y : U256) : U256 := (U256.mulmod x y maxU256).ltCheck (x * y)

/-- The high product word used by the denominator and fast-path tests. -/
def c191ProductHigh (x y : U256) : U256 := c191ProductDiff x y - c191ProductBorrow x y

/-- The common deployed FullMath entry through the denominator guard, before testing whether
the high word is zero. -/
theorem c191Head_walk {s : Frame.State} {m : Memory} {G c : Nat} {S : List U256}
    {x y z ret : U256} (hc : ctx.code = code) (push0 : ctx.block.rules.opcodes.push0 = true)
    (h : Sh W s (x :: y :: z :: ret :: S) m G c)
    (fits : x.toNat * y.toNat / 2 ^ 256 < z.toNat)
    (gas : c + 96 ≤ G) (room : S.length + 10 < 1024)
    (k : ∀ t, Sh W t (c191ProductDiff x y :: c191ProductBorrow x y :: x :: y :: z ::
      (x * y) :: c191ProductHigh x y :: ret :: S) m G (c + 96) → Reach ⟨0x5981, ctx, t⟩ P) :
    Reach ⟨0x5943, ctx, s⟩ P := by
  let p0 := x * y
  let mm := U256.mulmod x y maxU256
  let diff := c191ProductDiff x y
  let borrow := c191ProductBorrow x y
  let p1 := c191ProductHigh x y
  have highNat : p1.toNat = x.toNat * y.toNat / 2 ^ 256 := mul512_hi x y
  have highOK : U256.gtCheck z p1 ≠ 0 :=
    U256.gtCheck_ne_zero_iff.mpr (U256.lt_iff_toNat_lt_toNat.mpr (by rw [highNat]; exact fits))
  refine h.jumpdest hc (pc := 0x5943) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 1) (by omega) fun _ h1 => ?_
  refine h1.swap hc (pc := 0x5944) 1 (S' := z :: y :: x :: ret :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega)
    (c + 4) (by omega) fun _ h4 => ?_
  refine h4.dup hc (pc := 0x5945) 1 (v := y) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 4 < 1024; omega)
    (c + 7) (by omega) fun _ h7 => ?_
  refine h7.dup hc (pc := 0x5946) 3 (v := x) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 5 < 1024; omega)
    (c + 10) (by omega) fun _ h10 => ?_
  refine h10.binLow hc (pc := 0x5947) (op := .mul) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 4 < 1024; omega) p0 rfl
    (c + 15) (by omega) fun _ h15 => ?_
  refine h15.swap hc (pc := 0x5948) 1 (S' := y :: z :: p0 :: x :: ret :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega)
    (c + 18) (by omega) fun _ h18 => ?_
  refine h18.push hc (pc := 0x5949)
    [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change S.length + 5 < 1024; omega) maxU256
    (c + 21) rfl (by omega) fun _ h21 => ?_
  refine h21.dup hc (pc := 0x596a) 1 (v := y) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 6 < 1024; omega)
    (c + 24) (by omega) fun _ h24 => ?_
  refine h24.dup hc (pc := 0x596b) 5 (v := x) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 7 < 1024; omega)
    (c + 27) (by omega) fun _ h27 => ?_
  refine h27.tern hc (pc := 0x596c) (op := .mulmod) (cost := 8) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 5 < 1024; omega) mm rfl
    (c + 35) (by omega) fun _ h35 => ?_
  refine h35.swap hc (pc := 0x596d) 3 (S' := x :: y :: z :: p0 :: mm :: ret :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega)
    (c + 38) (by omega) fun _ h38 => ?_
  refine h38.dup hc (pc := 0x596e) 3 (v := p0) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 6 < 1024; omega)
    (c + 41) (by omega) fun _ h41 => ?_
  refine h41.dup hc (pc := 0x596f) 0 (v := p0) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 7 < 1024; omega)
    (c + 44) (by omega) fun _ h44 => ?_
  refine h44.dup hc (pc := 0x5970) 6 (v := mm) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 8 < 1024; omega)
    (c + 47) (by omega) fun _ h47 => ?_
  refine h47.bin hc (pc := 0x5971) (op := .lt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 7 < 1024; omega) borrow rfl
    (c + 50) (by omega) fun _ h50 => ?_
  refine h50.swap hc (pc := 0x5972) 5 (S' := mm :: p0 :: x :: y :: z :: p0 :: borrow :: ret :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega)
    (c + 53) (by omega) fun _ h53 => ?_
  refine h53.bin hc (pc := 0x5973) (op := .sub) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 6 < 1024; omega) diff rfl
    (c + 56) (by omega) fun _ h56 => ?_
  refine h56.swap hc (pc := 0x5974) 4 (S' := borrow :: x :: y :: z :: p0 :: diff :: ret :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega)
    (c + 59) (by omega) fun _ h59 => ?_
  refine h59.dup hc (pc := 0x5975) 0 (v := borrow) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 7 < 1024; omega)
    (c + 62) (by omega) fun _ h62 => ?_
  refine h62.dup hc (pc := 0x5976) 6 (v := diff) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 8 < 1024; omega)
    (c + 65) (by omega) fun _ h65 => ?_
  refine h65.bin hc (pc := 0x5977) (op := .sub) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 7 < 1024; omega) p1 rfl
    (c + 68) (by omega) fun _ h68 => ?_
  refine h68.swap hc (pc := 0x5978) 5 (S' := diff :: borrow :: x :: y :: z :: p0 :: p1 :: ret :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega)
    (c + 71) (by omega) fun _ h71 => ?_
  refine h71.dup hc (pc := 0x5979) 6 (v := p1) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 8 < 1024; omega)
    (c + 74) (by omega) fun _ h74 => ?_
  refine h74.dup hc (pc := 0x597a) 5 (v := z) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 9 < 1024; omega)
    (c + 77) (by omega) fun _ h77 => ?_
  refine h77.bin hc (pc := 0x597b) (op := .gt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 8 < 1024; omega) (U256.gtCheck z p1) rfl
    (c + 80) (by omega) fun _ h80 => ?_
  refine h80.un hc (pc := 0x597c) (op := .iszero) rfl (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 8 < 1024; omega)
    0 (U256.eqCheck_eq_zero_iff.mpr highOK)
    (c + 83) (by omega) fun _ h83 => ?_
  refine h83.push hc (pc := 0x597d) [0x03, 0x30] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change S.length + 9 < 1024; omega) 0x0330
    (c + 86) rfl (by omega) fun _ h86 => ?_
  exact h86.jumpi_fall hc (pc := 0x5980) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 96) (by omega) k

private def c191NewtonStep (odd inv : U256) : U256 :=
  (2 - odd * inv) * inv

/-- A six-instruction Newton round that keeps the odd denominator below the inverse. -/
private theorem c191Newton_keep {pc : Nat} {s : Frame.State} {m : Memory} {G c : Nat}
    {S : List U256} {odd inv : U256} (hc : ctx.code = code)
    (h : Sh W s (inv :: odd :: S) m G c) (gas : c + 22 ≤ G)
    (room : S.length + 3 < 1024) (hb : ([2] : Bytes).length ≤ 32)
    (d0 : nextAt code pc (.plain (.dup 0)) = true)
    (d1 : nextAt code (pc + 1) (.plain (.dup 2)) = true)
    (d2 : nextAt code (pc + 2) (.plain .mul) = true)
    (d3 : nextAt code (pc + 3) (.push [2] hb) = true)
    (d5 : nextAt code (pc + 5) (.plain .sub) = true)
    (d6 : nextAt code (pc + 6) (.plain .mul) = true)
    (k : ∀ t, Sh W t (c191NewtonStep odd inv :: odd :: S) m G (c + 22) →
      Reach ⟨pc + 7, ctx, t⟩ P) :
    Reach ⟨pc, ctx, s⟩ P := by
  refine h.dup hc 0 (v := inv) rfl d0 (by omega)
    (by simp only [List.length_cons]; omega) (c + 3) (by omega) fun _ h3 => ?_
  refine h3.dup hc 2 (v := odd) rfl d1 (by omega)
    (by simp only [List.length_cons]; omega) (c + 6) (by omega) fun _ h6 => ?_
  refine h6.binLow hc (op := .mul) rfl d2 (by omega) (by simp only [List.length_cons]; omega)
    (odd * inv) rfl (c + 11) (by omega) fun _ h11 => ?_
  refine h11.push hc [2] hb d3 (by decide) (by omega) (by simp only [List.length_cons]; omega)
    2 (c + 14) rfl (by omega) fun _ h14 => ?_
  refine h14.bin hc (op := .sub) rfl d5 (by omega) (by simp only [List.length_cons]; omega)
    (2 - odd * inv) rfl (c + 17) (by omega) fun _ h17 => ?_
  exact h17.binLow hc (op := .mul) rfl d6 (by omega) (by simp only [List.length_cons]; omega)
    (c191NewtonStep odd inv) rfl (c + 22) (by omega) k

/-- Deployed c191 seed and six Newton rounds, with the quotient scratch kept abstract. The
arithmetic meaning of the result comes from `FullMathWord.mulDiv_word_formula`. -/
theorem c191Newton_walk {s : Frame.State} {m : Memory} {G c : Nat}
    {S : List U256} {odd : U256} (hc : ctx.code = code)
    (h : Sh W s (odd :: S) m G c) (gas : c + 149 ≤ G) (room : S.length + 3 < 1024)
    (k : ∀ t, Sh W t (newton6 odd :: S) m G (c + 149) → Reach ⟨0x59c3, ctx, t⟩ P) :
    Reach ⟨0x5992, ctx, s⟩ P := by
  let i0 := (3 * odd).xor 2
  let i1 := c191NewtonStep odd i0
  let i2 := c191NewtonStep odd i1
  let i3 := c191NewtonStep odd i2
  let i4 := c191NewtonStep odd i3
  let i5 := c191NewtonStep odd i4
  refine h.push hc (pc := 0x5992) [2] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (by simp only [List.length_cons]; omega) 2
    (c + 3) rfl (by omega) fun _ h3 => ?_
  refine h3.dup hc 1 (v := odd) rfl (pc := 0x5994) (nextAt_trie (by decide +kernel)) (by omega)
    (by simp only [List.length_cons]; omega) (c + 6) (by omega) fun _ h6 => ?_
  refine h6.push hc (pc := 0x5995) [3] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (by simp only [List.length_cons]; omega) 3
    (c + 9) rfl (by omega) fun _ h9 => ?_
  refine h9.binLow hc (pc := 0x5997) (op := .mul) rfl (nextAt_trie (by decide +kernel)) (by omega)
    (by simp only [List.length_cons]; omega) (3 * odd) rfl (c + 14) (by omega) fun _ h14 => ?_
  refine h14.bin hc (pc := 0x5998) (op := .xor) rfl (nextAt_trie (by decide +kernel)) (by omega)
    (by simp only [List.length_cons]; omega) i0 rfl (c + 17) (by omega) fun _ h17 => ?_
  refine c191Newton_keep (pc := 0x5999) (inv := i0) hc h17 (by omega) room (by decide)
    (nextAt_trie (by decide +kernel)) (nextAt_trie (by decide +kernel)) (nextAt_trie (by decide +kernel))
    (nextAt_trie (by decide +kernel)) (nextAt_trie (by decide +kernel)) (nextAt_trie (by decide +kernel)) fun _ round1 => ?_
  have h39 := round1.regas (G' := G) (c' := c + 39) (by omega) (by omega)
  refine c191Newton_keep (pc := 0x59a0) (inv := i1) hc h39 (by omega) room (by decide)
    (nextAt_trie (by decide +kernel)) (nextAt_trie (by decide +kernel)) (nextAt_trie (by decide +kernel))
    (nextAt_trie (by decide +kernel)) (nextAt_trie (by decide +kernel)) (nextAt_trie (by decide +kernel)) fun _ round2 => ?_
  have h61 := round2.regas (G' := G) (c' := c + 61) (by omega) (by omega)
  refine c191Newton_keep (pc := 0x59a7) (inv := i2) hc h61 (by omega) room (by decide)
    (nextAt_trie (by decide +kernel)) (nextAt_trie (by decide +kernel)) (nextAt_trie (by decide +kernel))
    (nextAt_trie (by decide +kernel)) (nextAt_trie (by decide +kernel)) (nextAt_trie (by decide +kernel)) fun _ round3 => ?_
  have h83 := round3.regas (G' := G) (c' := c + 83) (by omega) (by omega)
  refine c191Newton_keep (pc := 0x59ae) (inv := i3) hc h83 (by omega) room (by decide)
    (nextAt_trie (by decide +kernel)) (nextAt_trie (by decide +kernel)) (nextAt_trie (by decide +kernel))
    (nextAt_trie (by decide +kernel)) (nextAt_trie (by decide +kernel)) (nextAt_trie (by decide +kernel)) fun _ round4 => ?_
  have h105 := round4.regas (G' := G) (c' := c + 105) (by omega) (by omega)
  refine c191Newton_keep (pc := 0x59b5) (inv := i4) hc h105 (by omega) room (by decide)
    (nextAt_trie (by decide +kernel)) (nextAt_trie (by decide +kernel)) (nextAt_trie (by decide +kernel))
    (nextAt_trie (by decide +kernel)) (nextAt_trie (by decide +kernel)) (nextAt_trie (by decide +kernel)) fun _ round5 => ?_
  have h127 := round5.regas (G' := G) (c' := c + 127) (by omega) (by omega)
  refine h127.dup hc 0 (v := i5) rfl (pc := 0x59bc) (nextAt_trie (by decide +kernel)) (by omega)
    (by simp only [List.length_cons]; omega) (c + 130) (by omega) fun _ h130 => ?_
  refine h130.swap hc 1 (S' := odd :: i5 :: i5 :: S) rfl (pc := 0x59bd)
    (nextAt_trie (by decide +kernel)) (by omega) (c + 133) (by omega) fun _ h133 => ?_
  refine h133.binLow hc (pc := 0x59be) (op := .mul) rfl (nextAt_trie (by decide +kernel)) (by omega)
    (by simp only [List.length_cons]; omega) (odd * i5) rfl (c + 138) (by omega) fun _ h138 => ?_
  refine h138.push hc (pc := 0x59bf) [2] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (by simp only [List.length_cons]; omega) 2
    (c + 141) rfl (by omega) fun _ h141 => ?_
  refine h141.bin hc (pc := 0x59c1) (op := .sub) rfl (nextAt_trie (by decide +kernel)) (by omega)
    (by simp only [List.length_cons]; omega) (2 - odd * i5) rfl (c + 144) (by omega) fun _ h144 => ?_
  exact h144.binLow hc (pc := 0x59c2) (op := .mul) rfl (nextAt_trie (by decide +kernel)) (by omega)
    (by omega) (newton6 odd) rfl (c + 149) (by omega) k

/-- Select the concrete fast or wide continuation after the unrounded quotient guard. -/
theorem c191Branch_walk {s : Frame.State} {m : Memory} {G c : Nat} {S : List U256}
    {x y z ret : U256} (hc : ctx.code = code)
    (h : Sh W s (c191ProductDiff x y :: c191ProductBorrow x y :: x :: y :: z ::
      (x * y) :: c191ProductHigh x y :: ret :: S) m G c)
    (gas : c + 16 ≤ G) (room : S.length + 10 < 1024)
    (k : ∀ t, Sh W t (x :: y :: z :: (x * y) :: c191ProductHigh x y :: ret :: S) m G (c + 16) →
      Reach ⟨if c191ProductHigh x y = 0 then 0x59da else 0x5986, ctx, t⟩ P) :
    Reach ⟨0x5981, ctx, s⟩ P := by
  let diff := c191ProductDiff x y
  let borrow := c191ProductBorrow x y
  refine h.bin hc (pc := 0x5981) (op := .eq) rfl (nextAt_trie (by decide +kernel)) (by omega)
    (by change S.length + 6 < 1024; omega) (U256.eqCheck diff borrow) rfl (c + 3) (by omega)
    fun _ h3 => ?_
  refine h3.push hc (pc := 0x5982) [0x59, 0xda] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (by change S.length + 7 < 1024; omega) 0x59da (c + 6) rfl (by omega)
    fun _ h6 => ?_
  by_cases zero : c191ProductHigh x y = 0
  · simp only [ite_eq_left zero] at k
    have branch : U256.eqCheck diff borrow ≠ 0 :=
      U256.eqCheck_ne_zero_iff.mpr (U256.sub_eq_zero_iff'.mp zero)
    exact h6.jumpi_taken hc (pc := 0x5985) (jumpAt_trie (by decide +kernel)) branch (by decide +kernel)
      (by omega) 0x59da (c + 16) rfl (by omega) k
  · simp only [ite_eq_right zero] at k
    have branch : U256.eqCheck diff borrow = 0 :=
      U256.eqCheck_eq_zero_iff.mpr (fun eq => zero (U256.sub_eq_zero_iff'.mpr eq))
    exact (h6.snd_eq branch).jumpi_fall hc (pc := 0x5985) (jumpAt_trie (by decide +kernel))
      (by omega) (c + 16) (by omega) k

/-- The low-product DIV path, including the supplied return jump. -/
theorem c191Fast_walk {s : Frame.State} {m : Memory} {G c : Nat} {S : List U256}
    {x y z p0 p1 ret : U256} (hc : ctx.code = code)
    (h : Sh W s (x :: y :: z :: p0 :: p1 :: ret :: S) m G c)
    (dest : jumpdestOk code ret.toNat = true) (gas : c + 26 ≤ G)
    (room : S.length + 10 < 1024)
    (k : ∀ t, Sh W t ((p0 / z) :: S) m G (c + 26) → Reach ⟨ret.toNat, ctx, t⟩ P) :
    Reach ⟨0x59da, ctx, s⟩ P := by
  refine h.jumpdest hc (pc := 0x59da) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 1) (by omega) fun _ h1 => ?_
  refine h1.pop hc (pc := 0x59db) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 3) (by omega) fun _ h3 => ?_
  refine h3.pop hc (pc := 0x59dc) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 5) (by omega) fun _ h5 => ?_
  refine h5.swap hc (pc := 0x59dd) 1 (S' := p1 :: p0 :: z :: ret :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega)
    (c + 8) (by omega) fun _ h8 => ?_
  refine h8.pop hc (pc := 0x59de) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 10) (by omega) fun _ h10 => ?_
  refine h10.binLow hc (pc := 0x59df) (op := .div) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 1 < 1024; omega) (p0 / z) rfl
    (c + 15) (by omega) fun _ h15 => ?_
  refine h15.swap hc (pc := 0x59e0) 0 (S' := ret :: (p0 / z) :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega)
    (c + 18) (by omega) fun _ h18 => ?_
  exact h18.jump hc (pc := 0x59e1) (jumpAt_trie (by decide +kernel)) dest (by omega) ret.toNat
    (c + 26) rfl (by omega) k

/-- The divisor's low power of two used by the exact 512-bit division. -/
def c191DivisorTwos (z : U256) : U256 := (0 - z).and z

/-- Compute the remainder, remove the divisor's factor of two, and enter the inverse block. -/
theorem c191WidePrep_walk {s : Frame.State} {m : Memory} {G c : Nat} {S : List U256}
    {x y z p0 p1 ret : U256} (hc : ctx.code = code) (push0 : ctx.block.rules.opcodes.push0 = true)
    (h : Sh W s (x :: y :: z :: p0 :: p1 :: ret :: S) m G c)
    (gas : c + 42 ≤ G) (room : S.length + 10 < 1024)
    (k : ∀ t, Sh W t ((z / c191DivisorTwos z) :: U256.mulmod x y z :: c191DivisorTwos z ::
      p0 :: p1 :: ret :: S) m G (c + 42) → Reach ⟨0x5992, ctx, t⟩ P) :
    Reach ⟨0x5986, ctx, s⟩ P := by
  let rem := U256.mulmod x y z
  let twos := c191DivisorTwos z
  let odd := z / twos
  refine h.swap hc (pc := 0x5986) 0 (S' := y :: x :: z :: p0 :: p1 :: ret :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega)
    (c + 3) (by omega) fun _ h3 => ?_
  refine h3.dup hc (pc := 0x5987) 2 (v := z) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 6 < 1024; omega)
    (c + 6) (by omega) fun _ h6 => ?_
  refine h6.swap hc (pc := 0x5988) 1 (S' := x :: y :: z :: z :: p0 :: p1 :: ret :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega)
    (c + 9) (by omega) fun _ h9 => ?_
  refine h9.tern hc (pc := 0x5989) (op := .mulmod) (cost := 8) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 4 < 1024; omega) rem rfl
    (c + 17) (by omega) fun _ h17 => ?_
  refine h17.dup hc (pc := 0x598a) 1 (v := z) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 5 < 1024; omega)
    (c + 20) (by omega) fun _ h20 => ?_
  refine h20.dup hc (pc := 0x598b) 0 (v := z) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 6 < 1024; omega)
    (c + 23) (by omega) fun _ h23 => ?_
  refine h23.push0 hc (pc := 0x598c) (by decide) (nextAt_trie (by decide +kernel)) push0 (by omega) (by change S.length + 7 < 1024; omega)
    (c + 25) (by omega) fun _ h25 => ?_
  refine h25.bin hc (pc := 0x598d) (op := .sub) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 6 < 1024; omega) (0 - z) rfl
    (c + 28) (by omega) fun _ h28 => ?_
  refine h28.bin hc (pc := 0x598e) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 5 < 1024; omega) twos rfl
    (c + 31) (by omega) fun _ h31 => ?_
  refine h31.dup hc (pc := 0x598f) 0 (v := twos) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 6 < 1024; omega)
    (c + 34) (by omega) fun _ h34 => ?_
  refine h34.swap hc (pc := 0x5990) 2 (S' := z :: twos :: rem :: twos :: p0 :: p1 :: ret :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega)
    (c + 37) (by omega) fun _ h37 => ?_
  exact h37.binLow hc (pc := 0x5991) (op := .div) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 5 < 1024; omega) odd rfl
    (c + 42) (by omega) k

/-- The word returned by the deployed wide tail from the two product words, remainder, divisor's
power-of-two factor, and inverse of the odd part. -/
def c191WideResult (p0 p1 rem twos inv : U256) : U256 :=
  let inv2 := (0 - twos) / twos + 1
  let p1' := p1 - rem.gtCheck p0
  let p0' := p0 - rem
  let num := (p0' / twos).or (p1' * inv2)
  num * inv

/-- Form the adjusted 512-bit numerator and return the exact quotient word. -/
theorem c191WideTail_walk {s : Frame.State} {m : Memory} {G c : Nat} {S : List U256}
    {inv rem twos p0 p1 ret : U256} (hc : ctx.code = code) (push0 : ctx.block.rules.opcodes.push0 = true)
    (h : Sh W s (inv :: rem :: twos :: p0 :: p1 :: ret :: S) m G c)
    (dest : jumpdestOk code ret.toNat = true) (gas : c + 78 ≤ G) (room : S.length + 10 < 1024)
    (k : ∀ t, Sh W t (c191WideResult p0 p1 rem twos inv :: S) m G (c + 78) →
      Reach ⟨ret.toNat, ctx, t⟩ P) :
    Reach ⟨0x59c3, ctx, s⟩ P := by
  let inv2 := (0 - twos) / twos + 1
  let p1' := p1 - rem.gtCheck p0
  let p0' := p0 - rem
  let num := (p0' / twos).or (p1' * inv2)
  refine h.swap hc (pc := 0x59c3) 3 (S' := p1 :: rem :: twos :: p0 :: inv :: ret :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega)
    (c + 3) (by omega) fun _ h3 => ?_
  refine h3.push hc (pc := 0x59c4) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change S.length + 6 < 1024; omega) 1
    (c + 6) rfl (by omega) fun _ h6 => ?_
  refine h6.dup hc (pc := 0x59c6) 3 (v := twos) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 7 < 1024; omega)
    (c + 9) (by omega) fun _ h9 => ?_
  refine h9.dup hc (pc := 0x59c7) 0 (v := twos) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 8 < 1024; omega)
    (c + 12) (by omega) fun _ h12 => ?_
  refine h12.push0 hc (pc := 0x59c8) (by decide) (nextAt_trie (by decide +kernel)) push0 (by omega) (by change S.length + 9 < 1024; omega)
    (c + 14) (by omega) fun _ h14 => ?_
  refine h14.bin hc (pc := 0x59c9) (op := .sub) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 8 < 1024; omega) (0 - twos) rfl
    (c + 17) (by omega) fun _ h17 => ?_
  refine h17.binLow hc (pc := 0x59ca) (op := .div) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 7 < 1024; omega) ((0 - twos) / twos) rfl
    (c + 22) (by omega) fun _ h22 => ?_
  refine h22.bin hc (pc := 0x59cb) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 6 < 1024; omega) inv2 rfl
    (c + 25) (by omega) fun _ h25 => ?_
  refine h25.swap hc (pc := 0x59cc) 0 (S' := p1 :: inv2 :: rem :: twos :: p0 :: inv :: ret :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega)
    (c + 28) (by omega) fun _ h28 => ?_
  refine h28.dup hc (pc := 0x59cd) 4 (v := p0) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 7 < 1024; omega)
    (c + 31) (by omega) fun _ h31 => ?_
  refine h31.dup hc (pc := 0x59ce) 3 (v := rem) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 8 < 1024; omega)
    (c + 34) (by omega) fun _ h34 => ?_
  refine h34.bin hc (pc := 0x59cf) (op := .gt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 7 < 1024; omega) (rem.gtCheck p0) rfl
    (c + 37) (by omega) fun _ h37 => ?_
  refine h37.swap hc (pc := 0x59d0) 0 (S' := p1 :: (rem.gtCheck p0) :: inv2 :: rem :: twos :: p0 :: inv :: ret :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega)
    (c + 40) (by omega) fun _ h40 => ?_
  refine h40.bin hc (pc := 0x59d1) (op := .sub) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 6 < 1024; omega) p1' rfl
    (c + 43) (by omega) fun _ h43 => ?_
  refine h43.binLow hc (pc := 0x59d2) (op := .mul) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 5 < 1024; omega) (p1' * inv2) rfl
    (c + 48) (by omega) fun _ h48 => ?_
  refine h48.swap hc (pc := 0x59d3) 2 (S' := p0 :: rem :: twos :: (p1' * inv2) :: inv :: ret :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega)
    (c + 51) (by omega) fun _ h51 => ?_
  refine h51.bin hc (pc := 0x59d4) (op := .sub) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 4 < 1024; omega) p0' rfl
    (c + 54) (by omega) fun _ h54 => ?_
  refine h54.binLow hc (pc := 0x59d5) (op := .div) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 3 < 1024; omega) (p0' / twos) rfl
    (c + 59) (by omega) fun _ h59 => ?_
  refine h59.bin hc (pc := 0x59d6) (op := .or) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 2 < 1024; omega) num rfl
    (c + 62) (by omega) fun _ h62 => ?_
  refine h62.binLow hc (pc := 0x59d7) (op := .mul) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 1 < 1024; omega) (c191WideResult p0 p1 rem twos inv) rfl
    (c + 67) (by omega) fun _ h67 => ?_
  refine h67.swap hc (pc := 0x59d8) 0 (S' := ret :: (c191WideResult p0 p1 rem twos inv) :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega)
    (c + 70) (by omega) fun _ h70 => ?_
  exact h70.jump hc (pc := 0x59d9) (jumpAt_trie (by decide +kernel)) dest (by omega) ret.toNat
    (c + 78) rfl (by omega) k

/-- Exact deployed FullMath reserve through the internal return, selected by the high word. -/
def c191Gas (x y : U256) : Nat :=
  if c191ProductHigh x y = 0 then 138 else 381

theorem c191Gas_le (x y : U256) : c191Gas x y ≤ 381 := by
  unfold c191Gas
  split <;> decide

/-- Deployed FullMath from its entry to its supplied return address. The word returned by each
branch is the checked mathematical quotient. This routine preserves world and memory. -/
theorem c191_walk {s : Frame.State} {m : Memory} {G c : Nat} {S : List U256}
    {x y z ret : U256} (hc : ctx.code = code) (push0 : ctx.block.rules.opcodes.push0 = true)
    (h : Sh W s (x :: y :: z :: ret :: S) m G c)
    (fits : x.toNat * y.toNat / 2 ^ 256 < z.toNat)
    (dest : jumpdestOk code ret.toNat = true) (gas : c + c191Gas x y ≤ G)
    (room : S.length + 10 < 1024)
    (k : ∀ t value, Blanc.CL.FullMath.mulDiv x.toNat y.toNat z.toNat = some value.toNat →
      Sh W t (value :: S) m G (c + c191Gas x y) → Reach ⟨ret.toNat, ctx, t⟩ P) :
    Reach ⟨0x5943, ctx, s⟩ P := by
  have zNat : z.toNat ≠ 0 := ((Blanc.CL.FullMath.mulDiv_cond_iff x.toNat y.toNat z.toNat).mp fits).1
  have zNonzero : z ≠ 0 := fun eq => zNat (by rw [eq]; rfl)
  have commonGas : c + 112 ≤ G := by
    unfold c191Gas at gas
    split at gas <;> omega
  refine c191Head_walk hc push0 h fits (by omega) room fun _ headed => ?_
  refine c191Branch_walk hc headed (by omega) room fun t branched => ?_
  have h112 := branched.regas (G' := G) (c' := c + 112) (by omega) (by omega)
  by_cases zero : c191ProductHigh x y = 0
  · simp only [c191Gas, ite_eq_left zero] at gas k ⊢
    have fast : U256.eqCheck (c191ProductDiff x y) (c191ProductBorrow x y) ≠ 0 :=
      U256.eqCheck_ne_zero_iff.mpr (U256.sub_eq_zero_iff'.mp zero)
    have valueOK : Blanc.CL.FullMath.mulDiv x.toNat y.toNat z.toNat =
        some ((x * y) / z).toNat := mulDiv_fast_of_p1_zero zNonzero fast
    refine c191Fast_walk hc h112 dest (by omega) room fun r returned => ?_
    exact k r _ valueOK (returned.regas (G' := G) (c' := c + 138) (by omega) (by omega))
  · simp only [c191Gas, ite_eq_right zero] at gas k ⊢
    let p0 := x * y
    let p1 := c191ProductHigh x y
    let rem := U256.mulmod x y z
    let twos := c191DivisorTwos z
    let odd := z / twos
    have valueOK : Blanc.CL.FullMath.mulDiv x.toNat y.toNat z.toNat =
        some (c191WideResult p0 p1 rem twos (newton6 odd)).toNat := by
      rw [mulDiv_eq_of_hi zNonzero fits]
      exact congrArg some (mulDiv_word_formula x y z zNonzero fits).symm
    refine c191WidePrep_walk hc push0 h112 (by omega) room fun _ prepared => ?_
    have h154 := prepared.regas (G' := G) (c' := c + 154) (by omega) (by omega)
    refine c191Newton_walk hc h154 (by omega)
      (by change S.length + 5 + 3 < 1024; omega) fun _ inverse => ?_
    have h303 := inverse.regas (G' := G) (c' := c + 303) (by omega) (by omega)
    refine c191WideTail_walk hc push0 h303 dest (by omega) room fun r returned => ?_
    exact k r _ valueOK (returned.regas (G' := G) (c' := c + 381) (by omega) (by omega))

end

/-! ### Forward execution of a signed token-0 withdrawal amount -/

/-- These bounds discharge c191's denominator guard and c165's final int256 test. -/
theorem negativeAmount0_division_bounds {A B L : Nat}
    (positive : 0 < A) (ordered : A ≤ B) (liquidity : L < 2 ^ 128) :
    let x := L * 2 ^ 96
    let y := B - A
    x * y / 2 ^ 256 < B ∧ x * y / B / A < 2 ^ 255 ∧
      x * y / B / A = Blanc.CL.SqrtPriceMath.amount0Floor L A B := by
  intro x y
  have positiveB := Nat.lt_of_lt_of_le positive ordered
  have first : x * y / B < 2 ^ 224 :=
    Blanc.CL.SqrtPriceMath.amount0_quot_lt (A := A) (B := B) liquidity
  have guard : x * y / 2 ^ 256 < B :=
    (Blanc.CL.FullMath.mulDiv_cond_iff x y B).mpr
      ⟨Nat.ne_of_gt positiveB, Nat.lt_trans first (by decide)⟩
  have signed : x * y / B / A < 2 ^ 255 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.lt_trans first (by decide))
  exact ⟨guard, signed, by rw [Nat.div_div_eq_div_mul] <;> rfl⟩

/-- Exact gas to sort the two endpoint prices and reach c120 from c181. -/
def amount0SortGas (a b : U256) : Nat := if a.toNat ≤ b.toNat then 35 else 50

theorem amount0SortGas_le (a b : U256) : amount0SortGas a b ≤ 50 := by
  unfold amount0SortGas
  split <;> omega

/-- c181 compares the masked prices and routes the ordered pair to c120. -/
theorem amount0_sort_forward
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {a b L retA : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (h : Sh W s (a :: b :: L :: retA :: S) m G c)
    (ha : a.toNat < 2 ^ 160) (hb : b.toNat < 2 ^ 160)
    (gas : c + amount0SortGas a b ≤ G) (room : S.length + 6 < 1024)
    (ordered : ∀ t, a.toNat ≤ b.toNat → Sh W t (a :: b :: L :: retA :: S) m G (c + 35) →
      Reach ⟨0x5b68, ctx, t⟩ P)
    (swapped : ∀ t, b.toNat < a.toNat → Sh W t (b :: a :: L :: retA :: S) m G (c + 50) →
      Reach ⟨0x5b68, ctx, t⟩ P) :
    Reach ⟨0x5b34, ctx, s⟩ P := by
  have testGas : c + 35 ≤ G := by
    unfold amount0SortGas at gas
    split at gas <;> omega
  refine h.jumpdest hc (pc := 0x5b34) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) (by omega) fun _ h1 => ?_
  refine h1.push hc (pc := 0x5b35) (List.replicate 20 255) (by decide +kernel)
    (nextAt_trie (by decide +kernel)) (by decide +kernel) (by omega)
    (by simp only [List.length_cons]; omega) mask160W (c + 4) rfl (by omega) fun _ h4 => ?_
  refine h4.dup hc (pc := 0x5b4a) 2 (v := b) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 7) (by omega) fun _ h7 => ?_
  refine h7.bin hc (pc := 0x5b4b) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) b (and_mask160_of_lt hb)
    (c + 10) (by omega) fun _ h10 => ?_
  refine h10.push hc (pc := 0x5b4c) (List.replicate 20 255) (by decide +kernel)
    (nextAt_trie (by decide +kernel)) (by decide +kernel) (by omega)
    (by simp only [List.length_cons]; omega) mask160W (c + 13) rfl (by omega) fun _ h13 => ?_
  refine h13.dup hc (pc := 0x5b61) 2 (v := a) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 16) (by omega) fun _ h16 => ?_
  refine h16.bin hc (pc := 0x5b62) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) a (and_mask160_of_lt ha)
    (c + 19) (by omega) fun _ h19 => ?_
  refine h19.bin hc (pc := 0x5b63) (op := .gt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (U256.gtCheck a b) rfl
    (c + 22) (by omega) fun _ h22 => ?_
  refine h22.push hc (pc := 0x5b64) [0x5b, 0xd5] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega) 0x5bd5
    (c + 25) rfl (by omega) fun _ h25 => ?_
  by_cases le : a.toNat ≤ b.toNat
  · have clear : U256.gtCheck a b = 0 := by
      apply U256.gtCheck_eq_zero_iff.mpr
      rw [U256.lt_iff_toNat_lt_toNat]
      omega
    exact (h25.snd_eq clear).jumpi_fall hc (pc := 0x5b67) (jumpAt_trie (by decide +kernel))
      (by omega) (c + 35) (by omega) fun t ht => ordered t le ht
  · have lt : b.toNat < a.toNat := by omega
    have set : U256.gtCheck a b ≠ 0 := U256.gtCheck_ne_zero_iff.mpr (by
      rw [U256.lt_iff_toNat_lt_toNat]
      exact lt)
    have swapGas : c + 50 ≤ G := by simpa only [amount0SortGas, if_neg le] using gas
    refine h25.jumpi_taken hc (pc := 0x5b67) (jumpAt_trie (by decide +kernel)) set (by decide +kernel)
      (by omega) 0x5bd5 (c + 35) rfl (by omega) fun _ h35 => ?_
    refine h35.jumpdest hc (pc := 0x5bd5) (jumpAt_trie (by decide +kernel))
      (by omega) (c + 36) (by omega) fun _ h36 => ?_
    refine h36.swap hc (pc := 0x5bd6) 0 (S' := b :: a :: L :: retA :: S)
      rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 39) (by omega) fun _ h39 => ?_
    refine h39.push hc (pc := 0x5bd7) [0x5b, 0x68] (by decide) (nextAt_trie (by decide +kernel))
      (by decide) (by omega) (by simp only [List.length_cons]; omega) 0x5b68
      (c + 42) rfl (by omega) fun _ h42 => ?_
    exact h42.jump hc (pc := 0x5bda) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
      (by omega) 0x5b68 (c + 50) rfl (by omega) fun t ht => swapped t lt ht

/-- With clean ordered prices and nonzero lower endpoint, c120 prepares the
`mulDiv(L * Q96, B - A, B)` call and keeps the lower price for the later division. -/
theorem amount0_floor_muldiv_entry_forward
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {A B L retA : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (shifts : ctx.block.rules.opcodes.shifts = true)
    (h : Sh W s (A :: B :: L :: retA :: S) m G c)
    (hA : A.toNat < 2 ^ 160) (hB : B.toNat < 2 ^ 160) (hL : L.toNat < 2 ^ 128)
    (ordered : A.toNat ≤ B.toNat) (nonzero : A ≠ 0)
    (gas : c + 91 ≤ G) (room : S.length + 10 < 1024)
    (k : ∀ t, Sh W t
      ((L * q96W) :: (B - A) :: B :: 0x5bd0 :: A :: 0x364f :: retA :: S) m G (c + 91) →
      Reach ⟨0x5943, ctx, t⟩ P) : Reach ⟨0x5b68, ctx, s⟩ P := by
  have diffClean : (B - A).toNat < 2 ^ 160 := by
    rw [toNat_sub_of_le ordered]
    exact lt_of_le_of_lt (Nat.sub_le _ _) hB
  have valid : U256.eqCheck A 0 = 0 := U256.eqCheck_eq_zero_iff.mpr nonzero
  refine h.jumpdest hc (pc := 0x5b68) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) (by omega) fun _ h1 => ?_
  refine h1.push hc (pc := 0x5b69) (List.replicate 20 255) (by decide +kernel)
    (nextAt_trie (by decide +kernel)) (by decide +kernel) (by omega)
    (by simp only [List.length_cons]; omega) mask160W (c + 4) rfl (by omega) fun _ h4 => ?_
  refine h4.dup hc (pc := 0x5b7e) 1 (v := A) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 7) (by omega) fun _ h7 => ?_
  refine h7.bin hc (pc := 0x5b7f) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) A (and_mask160_of_lt hA)
    (c + 10) (by omega) fun _ h10 => ?_
  refine h10.swap hc (pc := 0x5b80) 1 (S' := B :: A :: A :: L :: retA :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 13) (by omega) fun _ h13 => ?_
  refine h13.dup hc (pc := 0x5b81) 2 (v := A) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 16) (by omega) fun _ h16 => ?_
  refine h16.un hc (pc := 0x5b82) (op := .iszero) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0 valid
    (c + 19) (by omega) fun _ h19 => ?_
  refine h19.push hc (pc := 0x5b83) [0x5b, 0x22] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega) 0x5b22
    (c + 22) rfl (by omega) fun _ h22 => ?_
  refine h22.jumpi_fall hc (pc := 0x5b86) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 32) (by omega) fun _ h32 => ?_
  refine h32.push hc (pc := 0x5b87) [0x36, 0x4f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega) 0x364f
    (c + 35) rfl (by omega) fun _ h35 => ?_
  refine h35.swap hc (pc := 0x5b8a) 3 (S' := L :: B :: A :: A :: 0x364f :: retA :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 38) (by omega) fun _ h38 => ?_
  refine h38.push hc (pc := 0x5b8b) (List.replicate 16 255 ++ List.replicate 12 0) (by decide +kernel)
    (nextAt_trie (by decide +kernel)) (by decide +kernel) (by omega)
    (by simp only [List.length_cons]; omega) mask128Shl96W (c + 41) rfl (by omega) fun _ h41 => ?_
  refine h41.push hc (pc := 0x5ba8) (List.replicate 20 255) (by decide +kernel)
    (nextAt_trie (by decide +kernel)) (by decide +kernel) (by omega)
    (by simp only [List.length_cons]; omega) mask160W (c + 44) rfl (by omega) fun _ h44 => ?_
  refine h44.push hc (pc := 0x5bbd) [0x5b, 0xd0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega) 0x5bd0
    (c + 47) rfl (by omega) fun _ h47 => ?_
  refine h47.swap hc (pc := 0x5bc0) 4
    (S' := A :: mask160W :: mask128Shl96W :: L :: B :: 0x5bd0 :: A :: 0x364f :: retA :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 50) (by omega) fun _ h50 => ?_
  refine h50.dup hc (pc := 0x5bc1) 1 (v := mask160W) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 53) (by omega) fun _ h53 => ?_
  refine h53.dup hc (pc := 0x5bc2) 5 (v := B) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 56) (by omega) fun _ h56 => ?_
  refine h56.bin hc (pc := 0x5bc3) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) B (and_mask160_of_lt hB)
    (c + 59) (by omega) fun _ h59 => ?_
  refine h59.swap hc (pc := 0x5bc4) 4
    (S' := B :: A :: mask160W :: mask128Shl96W :: L :: B :: 0x5bd0 :: A :: 0x364f :: retA :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 62) (by omega) fun _ h62 => ?_
  refine h62.bin hc (pc := 0x5bc5) (op := .sub) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (B - A) rfl
    (c + 65) (by omega) fun _ h65 => ?_
  refine h65.bin hc (pc := 0x5bc6) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (B - A) (and_mask160_of_lt diffClean)
    (c + 68) (by omega) fun _ h68 => ?_
  refine h68.swap hc (pc := 0x5bc7) 1
    (S' := L :: mask128Shl96W :: (B - A) :: B :: 0x5bd0 :: A :: 0x364f :: retA :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 71) (by omega) fun _ h71 => ?_
  refine h71.push hc (pc := 0x5bc8) [0x60] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega) (Bytes.toU256 [96])
    (c + 74) rfl (by omega) fun _ h74 => ?_
  refine h74.shl hc (pc := 0x5bca) (nextAt_trie (by decide +kernel)) shifts
    (by omega) (by simp only [List.length_cons]; omega) (L <<< (Bytes.toU256 [96]).toNat) rfl
    (c + 77) (by omega) fun _ h77 => ?_
  refine h77.bin hc (pc := 0x5bcb) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (L * q96W) (and_mask128Shl96 hL)
    (c + 80) (by omega) fun _ h80 => ?_
  refine h80.push hc (pc := 0x5bcc) [0x59, 0x43] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega) 0x5943
    (c + 83) rfl (by omega) fun _ h83 => ?_
  exact h83.jump hc (pc := 0x5bcf) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x5943 (c + 91) rfl (by omega) k

/-- The deployed checked word division, on the route with a nonzero denominator. -/
private theorem amount0_divide_word_forward
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {numerator denominator ret : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (h : Sh W s (numerator :: denominator :: ret :: S) m G c)
    (nonzero : denominator ≠ 0) (dest : jumpdestOk code ret.toNat = true)
    (gas : c + 36 ≤ G) (room : S.length + 4 < 1024)
    (k : ∀ t, Sh W t (numerator / denominator :: S) m G (c + 36) →
      Reach ⟨ret.toNat, ctx, t⟩ P) : Reach ⟨0x4922, ctx, s⟩ P := by
  have test : U256.eqCheck denominator 0 = 0 := U256.eqCheck_eq_zero_iff.mpr nonzero
  refine h.jumpdest hc (pc := 0x4922) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) (by omega) fun _ h1 => ?_
  refine h1.dup hc (pc := 0x4923) 1 (v := denominator) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 3 < 1024; omega) (c + 4) (by omega) fun _ h4 => ?_
  refine h4.un hc (pc := 0x4924) (op := .iszero) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 3 < 1024; omega) 0 test (c + 7) (by omega) fun _ h7 => ?_
  refine h7.push hc (pc := 0x4925) [0x49, 0x2c] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change S.length + 4 < 1024; omega)
    0x492c (c + 10) rfl (by omega) fun _ h10 => ?_
  refine h10.jumpi_fall hc (pc := 0x4928) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 20) (by omega) fun _ h20 => ?_
  refine h20.binLow hc (pc := 0x4929) (op := .div) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 1 < 1024; omega) (numerator / denominator) rfl
    (c + 25) (by omega) fun _ h25 => ?_
  refine h25.swap hc (pc := 0x492a) 0 (S' := ret :: numerator / denominator :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 28) (by omega) fun _ h28 => ?_
  exact h28.jump hc (pc := 0x492b) (jumpAt_trie (by decide +kernel)) dest
    (by omega) ret.toNat (c + 36) rfl (by omega) k

/-- Divide the first FullMath quotient by the lower endpoint and return to the
shared signed amount guard. -/
private theorem amount0_divide_forward
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {quotient lower ret : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (h : Sh W s (quotient :: lower :: 0x364f :: 0x44f5 :: ret :: S) m G c)
    (nonzero : lower ≠ 0) (gas : c + 48 ≤ G) (room : S.length + 6 < 1024)
    (k : ∀ t, Sh W t (quotient / lower :: 0x44f5 :: ret :: S) m G (c + 48) →
      Reach ⟨0x364f, ctx, t⟩ P) : Reach ⟨0x5bd0, ctx, s⟩ P := by
  refine h.jumpdest hc (pc := 0x5bd0) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) (by omega) fun _ h1 => ?_
  refine h1.push hc (pc := 0x5bd1) [0x49, 0x22] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change S.length + 5 < 1024; omega)
    0x4922 (c + 4) rfl (by omega) fun _ h4 => ?_
  refine h4.jump hc (pc := 0x5bd4) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x4922 (c + 12) rfl (by omega) fun _ h12 => ?_
  refine amount0_divide_word_forward hc h12 nonzero (by decide +kernel)
    (by omega) (by change S.length + 6 < 1024; omega) fun t ht => k t ?_
  have charge : c + 12 + 36 = c + 48 := by omega
  exact charge ▸ ht

/-- Exact gas on a successful signed token-0 removal. The sorted price difference
selects the deployed FullMath fast or wide path. -/
def amount0NegativeGas (a b z : U256) : Nat :=
  let x := removalLiqWord z * q96W
  253 + amount0SortGas a b +
    (if a.toNat ≤ b.toNat then c191Gas x (b - a) else c191Gas x (a - b))

theorem amount0NegativeGas_le (a b z : U256) : amount0NegativeGas a b z ≤ 684 := by
  have sorted := amount0SortGas_le a b
  unfold amount0NegativeGas
  dsimp only
  split
  · have division := c191Gas_le (removalLiqWord z * q96W) (b - a)
    omega
  · have division := c191Gas_le (removalLiqWord z * q96W) (a - b)
    omega

/-- The c120 path for already-sorted prices, including the shared signed return. -/
private theorem amount0_sorted_negative_forward
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {A B z ret : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (fork : ctx.block.fork ∈ Blanc.Chain.forks)
    (h : Sh W s (A :: B :: removalLiqWord z :: 0x44f5 :: ret :: S) m G c)
    (hA : A.toNat < 2 ^ 160) (hB : B.toNat < 2 ^ 160)
    (ordered : A.toNat ≤ B.toNat) (positive : 0 < A.toNat)
    (neg : z.toInt.bmod (2 ^ 128) < 0)
    (dest : jumpdestOk code ret.toNat = true)
    (gas : c + 184 + c191Gas (removalLiqWord z * q96W) (B - A) ≤ G)
    (room : S.length + 14 < 1024)
    (k : ∀ t (r : U256), getAmount0DeltaSigned A.toNat B.toNat (z.toInt.bmod (2 ^ 128)) = some r.toInt →
      Sh W t (r :: S) m G (c + 184 + c191Gas (removalLiqWord z * q96W) (B - A)) →
      Reach ⟨ret.toNat, ctx, t⟩ P) :
    Reach ⟨0x5b68, ctx, s⟩ P := by
  let L := removalLiqWord z
  let x := L * q96W
  let y := B - A
  let fullGas := c191Gas x y
  change c + 184 + fullGas ≤ G at gas
  have clean : L.toNat < 2 ^ 128 := liquidity_mask_lt _
  have mag : L.toNat = (z.toInt.bmod (2 ^ 128)).natAbs := removalLiqWord_toNat neg
  have nonzero : A ≠ 0 := fun eq => by rw [eq] at positive; exact Nat.not_lt_zero 0 positive
  have xNat : x.toNat = L.toNat * 2 ^ 96 := by
    change (L * q96W).toNat = _
    rw [U256.toNat_mul, q96W_toNat, show q96 = 2 ^ 96 from rfl, Nat.lowBits_eq,
      Nat.mod_eq_of_lt (by omega)]
  have yNat : y.toNat = B.toNat - A.toNat := toNat_sub_of_le ordered
  have ⟨guard, int256, value⟩ := negativeAmount0_division_bounds positive ordered clean
  have fits : x.toNat * y.toNat / 2 ^ 256 < B.toNat := by rwa [xNat, yNat]
  have minimum : min A.toNat B.toNat = A.toNat := Nat.min_eq_left ordered
  have maximum : max A.toNat B.toNat = B.toNat := Nat.max_eq_right ordered
  have minPos : 0 < min A.toNat B.toNat := Eq.mpr (congrArg (fun n : Nat => 0 < n) minimum) positive
  have roundDown : getAmount0Delta A.toNat B.toNat L.toNat false =
      some (amount0Floor L.toNat A.toNat B.toNat) := by
    have raw := getAmount0Delta_down_eq (a := A.toNat) (b := B.toNat) clean minPos
    rw [minimum, maximum] at raw
    exact raw
  have shifts := (forks_opcodes _ fork).2
  have push0 := (forks_opcodes _ fork).1
  refine amount0_floor_muldiv_entry_forward hc shifts h hA hB clean ordered nonzero
    (by omega) (by change S.length + 11 < 1024; omega) fun _ h91 => ?_
  refine c191_walk (x := x) (y := y) hc push0 h91 fits (by decide +kernel) (by omega)
    (by change S.length + 14 < 1024; omega) fun _ q quotient hQ => ?_
  have qNat := Blanc.CL.FullMath.mulDiv_eq_some quotient
  have rNat : (q / A).toNat = L.toNat * 2 ^ 96 * (B.toNat - A.toNat) / B.toNat / A.toNat := by
    rw [U256.toNat_div nonzero, qNat, xNat, yNat]
  have isSigned : (q / A).toNat < 2 ^ 255 := by rwa [rNat]
  have quantity : (q / A).toNat = amount0Floor L.toNat A.toNat B.toNat := rNat.trans value
  have cast : Blanc.CL.toInt256 (q / A).toNat = some (q / A).toInt := by
    unfold Blanc.CL.toInt256
    rw [ite_eq_left isSigned, toInt_of_toNat_lt isSigned]
  have spec : getAmount0DeltaSigned A.toNat B.toNat (z.toInt.bmod (2 ^ 128)) = some (q / A).toInt := by
    unfold getAmount0DeltaSigned
    rw [ite_eq_left neg, ← mag, roundDown, ← quantity, Option.bind_some]
    exact cast
  refine amount0_divide_forward hc hQ nonzero (by omega) (by omega) fun _ hD => ?_
  refine signed_removal_amount_return_forward hc push0 hD isSigned dest (by omega) (by omega) fun t ht => ?_
  have exactCharge : c + 91 + fullGas + 48 + 45 = c + 184 + fullGas := by omega
  exact k t _ spec (exactCharge ▸ ht)

/-- The deployed signed amount0 helper on negative int128 liquidity. It sorts
prices, executes the applicable FullMath path, and returns the model amount. -/
theorem amount0_negative_forward
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {a b z ret : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (fork : ctx.block.fork ∈ Blanc.Chain.forks)
    (h : Sh W s (a :: b :: z :: ret :: S) m G c)
    (ha : a.toNat < 2 ^ 160) (hb : b.toNat < 2 ^ 160)
    (positive : 0 < min a.toNat b.toNat) (neg : z.toInt.bmod (2 ^ 128) < 0)
    (dest : jumpdestOk code ret.toNat = true)
    (gas : c + amount0NegativeGas a b z ≤ G) (room : S.length + 14 < 1024)
    (k : ∀ t (r : U256), getAmount0DeltaSigned a.toNat b.toNat (z.toInt.bmod (2 ^ 128)) = some r.toInt →
      Sh W t (r :: S) m G (c + amount0NegativeGas a b z) → Reach ⟨ret.toNat, ctx, t⟩ P) :
    Reach ⟨0x4527, ctx, s⟩ P := by
  let x := removalLiqWord z * q96W
  have sortGas : c + 69 + amount0SortGas a b ≤ G := by
    change c + (253 + amount0SortGas a b +
      (if a.toNat ≤ b.toNat then c191Gas x (b - a) else c191Gas x (a - b))) ≤ G at gas
    omega
  refine amount0_negative_entry_forward hc (forks_opcodes _ fork).1 h neg (by omega) (by omega)
    fun _ h69 => ?_
  refine amount0_sort_forward hc h69 ha hb sortGas (by change S.length + 7 < 1024; omega) ?_ ?_
  · intro u ordered h35
    have loPos : 0 < a.toNat := by rwa [Nat.min_eq_left ordered] at positive
    have charge : c + 69 + 35 + 184 + c191Gas x (b - a) = c + amount0NegativeGas a b z := by
      simp only [amount0NegativeGas, amount0SortGas, ite_eq_left ordered, x]
      omega
    refine amount0_sorted_negative_forward hc fork h35 ha hb ordered loPos neg dest
      (by change c + 69 + 35 + 184 + c191Gas x (b - a) ≤ G; omega) room
      fun t r spec ht => k t r spec (charge ▸ ht)
  · intro u swapped h50
    have ordered := Nat.le_of_lt swapped
    have loPos : 0 < b.toNat := by rwa [Nat.min_eq_right ordered] at positive
    have charge : c + 69 + 50 + 184 + c191Gas x (a - b) = c + amount0NegativeGas a b z := by
      simp only [amount0NegativeGas, amount0SortGas, ite_eq_right (Nat.not_le.mpr swapped), x]
      omega
    have same : getAmount0DeltaSigned b.toNat a.toNat (z.toInt.bmod (2 ^ 128)) =
        getAmount0DeltaSigned a.toNat b.toNat (z.toInt.bmod (2 ^ 128)) := by
      unfold getAmount0DeltaSigned getAmount0Delta
      rw [Nat.min_comm b.toNat a.toNat, Nat.max_comm b.toNat a.toNat]
    refine amount0_sorted_negative_forward hc fork h50 hb ha ordered loPos neg dest
      (by change c + 69 + 50 + 184 + c191Gas x (a - b) ≤ G; omega) room
      fun t r spec ht => k t r (same ▸ spec) (charge ▸ ht)

end Blanc.Lift.UniswapV4.PoolManager

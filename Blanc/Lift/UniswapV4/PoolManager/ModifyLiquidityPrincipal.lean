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

private def amount1RemovalLiq (z : U256) : U256 := mask128W.and (Bytes.toU256 [] - z)

private theorem amount1_negative_entry_forward
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {a b z ret : U256} {S : List U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (push0 : ctx.block.rules.opcodes.push0 = true)
    (h : Sh W s (a :: b :: z :: ret :: S) m G c)
    (neg : z.toInt.bmod (2 ^ 128) < 0) (gas : c + 69 ≤ G) (room : S.length + 10 < 1024)
    (k : ∀ t, Sh W t (a :: b :: amount1RemovalLiq z :: 0x44f5 :: ret :: S) m G (c + 69) →
      Reach ⟨0x5a3d, ctx, t⟩ P) : Reach ⟨0x44ca, ctx, s⟩ P := by
  let sx := U256.signextend (Bytes.toU256 [15]) z
  have sign : U256.sltCheck sx 0 ≠ 0 := by
    apply U256.sltCheck_ne_zero_iff.mpr
    change (U256.signextend (Bytes.toU256 [15]) z).toInt < (0 : U256).toInt
    rw [toInt_sx15, show (0 : U256).toInt = 0 by decide]
    exact neg
  have fall : U256.eqCheck 0 (U256.sltCheck sx 0) = 0 :=
    U256.eqCheck_eq_zero_iff.mpr sign.symm
  refine h.jumpdest hc (pc := 0x44ca) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) (by omega) fun _ h1 => ?_
  refine h1.swap hc (pc := 0x44cb) 0 (S' := b :: a :: z :: ret :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 4) (by omega) fun _ h4 => ?_
  refine h4.push0 hc (pc := 0x44cc) (by decide) (nextAt_trie (by decide +kernel)) push0
    (by omega) (by simp only [List.length_cons]; omega) (c + 6) (by omega) fun _ h6 => ?_
  refine h6.dup hc (pc := 0x44cd) 3 (v := z) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 9) (by omega) fun _ h9 => ?_
  refine h9.push hc (pc := 0x44ce) [0x0f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega) (Bytes.toU256 [15])
    (c + 12) rfl (by omega) fun _ h12 => ?_
  refine h12.binLow hc (pc := 0x44d0) (op := .signextend) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) sx rfl (c + 17) (by omega) fun _ h17 => ?_
  refine h17.bin hc (pc := 0x44d1) (op := .slt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (U256.sltCheck sx 0) rfl
    (c + 20) (by omega) fun _ h20 => ?_
  refine h20.push0 hc (pc := 0x44d2) (by decide) (nextAt_trie (by decide +kernel)) push0
    (by omega) (by simp only [List.length_cons]; omega) (c + 22) (by omega) fun _ h22 => ?_
  refine h22.bin hc (pc := 0x44d3) (op := .eq) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0 fall (c + 25) (by omega) fun _ h25 => ?_
  refine h25.push hc (pc := 0x44d4) [0x44, 0xff] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega) 0x44ff
    (c + 28) rfl (by omega) fun _ h28 => ?_
  refine h28.jumpi_fall hc (pc := 0x44d7) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 38) (by omega) fun _ h38 => ?_
  refine h38.push hc (pc := 0x44d8) [0x44, 0xf5] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega) 0x44f5
    (c + 41) rfl (by omega) fun _ h41 => ?_
  refine h41.swap hc (pc := 0x44db) 2 (S' := z :: b :: a :: 0x44f5 :: ret :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 44) (by omega) fun _ h44 => ?_
  refine h44.push0 hc (pc := 0x44dc) (by decide) (nextAt_trie (by decide +kernel)) push0
    (by omega) (by simp only [List.length_cons]; omega) (c + 46) (by omega) fun _ h46 => ?_
  refine h46.bin hc (pc := 0x44dd) (op := .sub) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (Bytes.toU256 [] - z) rfl
    (c + 49) (by omega) fun _ h49 => ?_
  refine h49.push hc (pc := 0x44de) (List.replicate 16 255) (by decide +kernel)
    (nextAt_trie (by decide +kernel)) (by decide +kernel) (by omega)
    (by simp only [List.length_cons]; omega) mask128W (c + 52) rfl (by omega) fun _ h52 => ?_
  refine h52.bin hc (pc := 0x44ef) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (amount1RemovalLiq z) rfl
    (c + 55) (by omega) fun _ h55 => ?_
  refine h55.swap hc (pc := 0x44f0) 1 (S' := a :: b :: amount1RemovalLiq z :: 0x44f5 :: ret :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 58) (by omega) fun _ h58 => ?_
  refine h58.push hc (pc := 0x44f1) [0x5a, 0x3d] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega) 0x5a3d
    (c + 61) rfl (by omega) fun _ h61 => ?_
  exact h61.jump hc (pc := 0x44f4) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x5a3d (c + 69) rfl (by omega) k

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
private theorem amount1_negative_return_forward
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

private theorem amount1RemovalLiq_toNat {z : U256} (neg : z.toInt.bmod (2 ^ 128) < 0) :
    (amount1RemovalLiq z).toNat = (z.toInt.bmod (2 ^ 128)).natAbs := by
  have h := (liquidity_abs_word z).2 neg
  unfold amount1RemovalLiq
  omega

/-- A signed amount1 that passes the principal's int128 cast has a one-word product
on the negative-liquidity branch. -/
theorem amount1_negative_product_fits_of_cast {a b z : U256} {n : Int}
    (ha : a.toNat < 2 ^ 160) (hb : b.toNat < 2 ^ 160) (neg : z.toInt.bmod (2 ^ 128) < 0)
    (math : getAmount1DeltaSigned a.toNat b.toNat (z.toInt.bmod (2 ^ 128)) = some n)
    (cast : Blanc.CL.toInt128 n = some n) :
    (z.toInt.bmod (2 ^ 128)).natAbs * absDiff a.toNat b.toNat < 2 ^ 256 := by
  have mag : (z.toInt.bmod (2 ^ 128)).natAbs < 2 ^ 128 := by
    rw [← amount1RemovalLiq_toNat neg]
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
  let L := amount1RemovalLiq z
  let diff := amount1AbsDiffWord a b
  let q := amount1MulDivWord L diff
  have mag : L.toNat = (z.toInt.bmod (2 ^ 128)).natAbs := amount1RemovalLiq_toNat neg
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
  refine amount1_negative_return_forward hc push0 h277 qsign dest (by omega) (by omega) fun t ht => ?_
  have exactGas : c + 69 + 72 + 136 + 45 = c + 322 := by omega
  exact k t q spec (exactGas ▸ ht)

end Blanc.Lift.UniswapV4.PoolManager

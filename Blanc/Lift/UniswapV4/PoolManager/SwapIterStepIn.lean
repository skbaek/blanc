import Blanc.Lift.UniswapV4.PoolManager.SwapIterHead

/-!
# Slice 3 (`swap`), the iteration: `computeSwapStep` for an exact input (`c93`–`c96`)

From pc `0x4c89`: `amountRemainingLessFee = mulDiv(-amountRemaining, 10^6 − fee, 10^6)` (`c177`),
the input to the target (`getAmount0Delta`/`getAmount1Delta` rounded up, `c178`/`c179`), then
either the target is reached (`c94`, the fee `mulDivRoundingUp` by `c182` unless the fee is 100%)
or the remaining input is exhausted (`getNextSqrtPriceFromInput`: `c183` leftward, `c184`/`c187`,
`c124`, `c185` rightward), and the output (`c180`/`c181`, rounded down) at `c96`.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits Jaune.WordRepresentation
open Blanc.CL Blanc.CL.SwapMath Blanc.CL.SqrtPriceMath

variable [origin : SpineOrigin]

/-- **`c96`: the step's output**, rounded down: `getAmount1Delta(next, price, L)` leftward (`c180`),
`getAmount0Delta(price, next, L)` rightward (`c181`). -/
theorem seg96 {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {Z n1 L price n2 ain fee s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : U256} {rest : List U256}
    (hR : IterRules)
    (hs : SFunc.RunSpine cert nd t_4cf1_c96 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = Z :: n1 :: L :: price :: s9 :: Bytes.toU256 [160] :: fee :: ain ::
        n2 :: mask160W :: s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: s8 :: s9 :: s10 :: s11 :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (hn : n1.toNat < 2 ^ 160) (hp : price.toNat < 2 ^ 160) (hL : L.toNat < 2 ^ 128)
    (k : ∀ nx (aout : U256), SFunc.RunSpine cert nx t_4d02_c97 endN → nx.start.context = ctx →
      nx.start.state.stack = fee :: s9 :: Bytes.toU256 [160] :: aout :: ain :: n2 :: mask160W ::
        s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: s8 :: s9 :: s10 :: s11 :: rest →
      nx.start.state.memory.ByteEq M → nx.start.state.world = W →
      (if Z ≠ 0 then getAmount1Delta n1.toNat price.toNat L.toNat false
        else getAmount0Delta price.toNat n1.toNat L.toNat false) = some aout.toNat →
      SpineSegAt P Q nx endN) :
    SpineSegAt P Q nd endN := by
  dsimp only [t_4cf1_c96] at hs
  step_w_all
  apply cpsW_branch hs hc hst hm hw
  · intro nx hz hs hc hst hm hw
    have hZ : Z ≠ 0 := fun h => absurd hz (by rw [h]; decide)
    try dsimp only [t_4cf7_c96] at hs
    step_w_all
    try norm_stack hst
    refine cpsW_call3 hR.c180 ⟨hn, hp, hL⟩ nw_ok rfl hs hc hst hm hw ?_
    intro nx r hr hs hc hst hm hw
    try dsimp only [t_4d00_c96] at hs
    step_w
    step_w
    try norm_stack hst
    exact k nx r hs hc hst hm hw (by rw [if_pos hZ]; exact hr)
  · intro nx hz hs hc hst hm hw
    have hZ : Z = 0 := by
      by_contra h
      exact hz (U256.eqCheck_eq_zero_iff.mpr h)
    try dsimp only [t_4f90_c96] at hs
    step_w_all
    try norm_stack hst
    refine cpsW_call3 hR.c181 ⟨hp, hn, hL⟩ nw_ok rfl hs hc hst hm hw ?_
    intro nx r hr hs hc hst hm hw
    try dsimp only [t_4f99_c96] at hs
    step_w_all
    apply cpsW_jump hs hc hst hm hw
    intro nx g hg hs hc hst hm hw
    rw [show cert.prog[189]? = some t_4d00_c189 from rfl] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    dsimp only [t_4d00_c189] at hs
    step_w
    step_w
    try norm_stack hst
    exact k nx r hs hc hst hm hw (by rw [if_neg (not_not.mpr hZ)]; exact hr)

/-! ### `computeSwapStep` for an exact input, after the input to the target -/

/-- `computeSwapStep`'s exact-input branch once `amountRemainingLessFee` and the input to the
target are known (the `Blanc/CL` code, verbatim). -/
def inTail (p target L absRem lessFee ainT feePips : Nat) : Option StepResult :=
  let zeroForOne := decide (target ≤ p)
  let reached : Option (Nat × Nat × Nat) :=
    if ainT ≤ lessFee then
      if feePips = maxSwapFee then some (target, ainT, ainT)
      else (FullMath.mulDivRoundingUp ainT feePips (subW maxSwapFee feePips)).map
        fun fee => (target, ainT, fee)
    else
      (getNextSqrtPriceFromInput p L lessFee zeroForOne).map
        fun next => (next, lessFee, subW absRem lessFee)
  match reached with
  | none => none
  | some (next, amountIn, fee) =>
    let out :=
      if zeroForOne then getAmount1Delta next p L false else getAmount0Delta p next L false
    out.map fun amountOut => ⟨next, amountIn, amountOut, fee⟩

theorem computeSwapStep_in {p t L sf lf a : Nat} {R : Int} (hR : R < 0)
    (hlf : FullMath.mulDiv (wrapU 256 (-R)) (subW maxSwapFee sf) maxSwapFee = some lf)
    (ha : (if decide (t ≤ p) = true then getAmount0Delta t p L true else getAmount1Delta p t L true) =
      some a) :
    computeSwapStep p t L R sf = inTail p t L (wrapU 256 (-R)) lf a sf := by
  unfold computeSwapStep
  rw [if_pos hR]
  dsimp only
  rw [hlf]
  dsimp only
  rw [ha]
  rfl

theorem out_conv {Z : U256} {t p : Nat} {X Y : Option Nat} {o : Nat} (hZ : Z ≠ 0 ↔ t ≤ p)
    (h : (if Z ≠ 0 then X else Y) = some o) : (if decide (t ≤ p) = true then X else Y) = some o := by
  by_cases hz : Z ≠ 0
  · rw [if_pos hz] at h; rw [if_pos (decide_eq_true (hZ.mp hz))]; exact h
  · rw [if_neg hz] at h
    rw [if_neg (by rw [decide_eq_true_iff]; exact fun h' => hz (hZ.mpr h'))]; exact h

theorem next0_up_lt {p L amt r : Nat} (hp : p < 2 ^ 160)
    (h : getNextSqrtPriceFromAmount0RoundingUp p L amt true = some r) : r < 2 ^ 160 := by
  unfold getNextSqrtPriceFromAmount0RoundingUp at h
  split at h
  · obtain ⟨rfl⟩ := Option.some.inj h; exact hp
  · dsimp only at h
    rw [if_pos rfl] at h
    split at h
    · rcases hm : FullMath.mulDivRoundingUp (L * 2 ^ 96) p
        (addW (L * 2 ^ 96) (mulW amt p)) with _ | q
      · rw [hm] at h; cases h
      · rw [hm] at h
        obtain ⟨rfl⟩ := Option.some.inj h
        exact Nat.mod_lt _ (by decide)
    · split at h
      · cases h
      · split at h
        · cases h
        · obtain ⟨rfl⟩ := Option.some.inj h
          exact Nat.mod_lt _ (by decide)

theorem fee_rest (s0 lf : U256) :
    (Bytes.toU256 [] - (s0 + lf)).toNat = subW (Bytes.toU256 [] - s0).toNat lf.toNat := by
  rw [toNat_sub_eq_subW, toNat_sub_eq_subW, toNat_add_lt, show (Bytes.toU256 []).toNat = 0 by decide]
  unfold subW wrapU
  have h1 := U256.toNat_lt s0
  have h2 := U256.toNat_lt lf
  omega

/-- **`c94`–`c96` for an exact input**: the target reached or the input exhausted, and the output. -/
theorem seg94In {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {lf T price Z a L s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : U256} {rest : List U256} {sf : Nat}
    (hR : IterRules)
    (hs : SFunc.RunSpine cert nd t_4cb3_c94 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = lf :: T ::
        (Bytes.toU256 [15, 66, 64] - s5.and (Bytes.toU256 [255, 255, 255])) :: price :: s9 :: Z ::
        a :: s5 :: L :: s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: s8 :: s9 :: s10 :: s11 :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (hp : price.toNat < 2 ^ 160) (hT : T.toNat < 2 ^ 160) (hL : L.toNat < 2 ^ 128)
    (hZ : Z ≠ 0 ↔ T.toNat ≤ price.toNat) (hsf : (s5.and (Bytes.toU256 [255, 255, 255])).toNat = sf)
    (k : ∀ nx (fee ain aout nxt : U256), SFunc.RunSpine cert nx t_4d02_c97 endN →
      nx.start.context = ctx →
      nx.start.state.stack = fee :: s9 :: Bytes.toU256 [160] :: aout :: ain :: nxt :: mask160W ::
        s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: s8 :: s9 :: s10 :: s11 :: rest →
      nx.start.state.memory.ByteEq M → nx.start.state.world = W → nxt.toNat < 2 ^ 160 →
      inTail price.toNat T.toNat L.toNat (Bytes.toU256 [] - s0).toNat lf.toNat a.toNat sf =
        some ⟨nxt.toNat, ain.toNat, aout.toNat, fee.toNat⟩ →
      SpineSegAt P Q nx endN) :
    SpineSegAt P Q nd endN := by
  dsimp only [t_4cb3_c94] at hs
  step_w_all
  apply cpsW_branch hs hc hst hm hw
  · -- the target is reached: `amountIn ≤ amountRemainingLessFee`
    intro nx hz hs hc hst hm hw
    have hle : a.toNat ≤ lf.toNat := by
      have := U256.ltCheck_eq_zero_iff.mp hz
      rw [U256.lt_iff_toNat_lt_toNat] at this; omega
    try dsimp only [t_4cbb_c94] at hs
    step_w_all
    try norm_stack hst
    apply cpsW_branch hs hc hst hm hw
    · intro nx hz2 hs hc hst hm hw
      have hf : sf = maxSwapFee := by
        have := eqCheck_zero_eqCheck.mp hz2
        rw [← hsf, this]; rfl
      try dsimp only [t_4cec_c94] at hs
      iterate 5 step_w
      try norm_stack hst
      refine seg96 hR hs hc hst hm hw hT hp hL fun nx aout hs hc hst hm hw hout => ?_
      refine k nx _ _ _ _ hs hc hst hm hw hT ?_
      unfold inTail
      dsimp only
      rw [if_pos hle, if_pos hf]
      dsimp only
      rw [out_conv hZ hout]
      rfl
    · intro nx hz2 hs hc hst hm hw
      have hf : sf ≠ maxSwapFee := by
        intro h; apply hz2; apply eqCheck_zero_eqCheck.mpr
        apply U256.toNat_inj; rw [hsf, h]; rfl
      try dsimp only [t_4f9e_c94] at hs
      step_w_all
      try norm_stack hst
      refine cpsW_call3 (c182_of_c191 hR.c191) trivial nw_ok rfl hs hc hst hm hw ?_
      intro nx r hr hs hc hst hm hw
      step_w_all
      apply cpsW_jump hs hc hst hm hw
      intro nx g hg hs hc hst hm hw
      rw [show cert.prog[95]? = some t_4cef_c95 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      dsimp only [t_4cef_c95] at hs
      step_w
      step_w
      try norm_stack hst
      refine seg96 hR hs hc hst hm hw hT hp hL fun nx aout hs hc hst hm hw hout => ?_
      refine k nx _ _ _ _ hs hc hst hm hw hT ?_
      unfold inTail
      dsimp only
      rw [toNat_sub_eq_subW, hsf, show (Bytes.toU256 [15, 66, 64]).toNat = 1000000 by decide] at hr
      rw [if_pos hle, if_neg hf]
      rw [show maxSwapFee = 1000000 from rfl, hr]
      dsimp only [Option.map_some]
      rw [out_conv hZ hout]
      rfl
  · -- the remaining input is exhausted
    intro nx hnz hs hc hst hm hw
    have hlt : ¬ a.toNat ≤ lf.toNat := by
      have := U256.ltCheck_ne_zero_iff.mp hnz
      rw [U256.lt_iff_toNat_lt_toNat] at this; omega
    try dsimp only [t_4fb2_c94] at hs
    step_w_all
    try norm_stack hst
    apply cpsW_branch hs hc hst hm hw
    swap
    · intro nx _ hs _ _ _ _
      exact SpineSegAt.of_at fun _ => spineSeg_noSStore_alwaysHalts (by decide +kernel) (by decide) hs
    intro nx hz0 hs hc hst hm hw
    have hp0 : price.toNat ≠ 0 ∧ L.toNat ≠ 0 := by
      have h := congrArg U256.toNat hz0
      rw [U256.toNat_or, show (0 : U256).toNat = 0 from rfl, Nat.or_eq_zero_iff] at h
      have h1 : price.eqCheck 0 = 0 := U256.toNat_inj _ _ h.1
      have h2 : L.eqCheck 0 = 0 := U256.toNat_inj _ _ h.2
      exact ⟨fun e => U256.eqCheck_eq_zero_iff.mp h1 (U256.toNat_inj _ _ e),
        fun e => U256.eqCheck_eq_zero_iff.mp h2 (U256.toNat_inj _ _ e)⟩
    try dsimp only [t_4fc5_c94] at hs
    step_w_all
    try norm_stack hst
    apply cpsW_branch hs hc hst hm hw
    · intro nx hz hs hc hst hm hw
      have hZ1 : Z ≠ 0 := by
        intro h; rw [eqCheck_zero_left, if_pos h] at hz; exact absurd hz (by decide)
      try dsimp only [t_4fe6_c94] at hs
      step_w_all
      try norm_stack hst
      refine cpsW_call3 hR.c183 ⟨hp, hL⟩ nw_ok rfl hs hc hst hm hw ?_
      intro nx r hr hs hc hst hm hw
      have hrlt := next0_up_lt hp hr
      step_w_all
      apply cpsW_jump hs hc hst hm hw
      intro nx g hg hs hc hst hm hw
      rw [show cert.prog[96]? = some t_4cf1_c96 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      try norm_stack hst
      refine seg96 hR hs hc hst hm hw hrlt hp hL fun nx aout hs hc hst hm hw hout => ?_
      refine k nx _ _ _ _ hs hc hst hm hw hrlt ?_
      unfold inTail
      dsimp only
      rw [if_neg hlt]
      unfold getNextSqrtPriceFromInput
      rw [if_neg (by omega), if_pos (decide_eq_true (hZ.mp hZ1)), hr]
      dsimp only [Option.map_some]
      rw [out_conv hZ hout, fee_rest]
      rfl
    · intro nx hz hs hc hst hm hw
      have hZ0 : Z = 0 := by
        by_contra h; rw [eqCheck_zero_left, if_neg h] at hz; exact hz rfl
      try dsimp only [t_4ffc_c94] at hs
      step_w_all
      try norm_stack hst
      apply cpsW_branch hs hc hst hm hw
      · intro nx hz2 hs hc hst hm hw
        try dsimp only [t_5004_c94] at hs
        step_w_all
        try norm_stack hst
        refine cpsW_call2 c184_rule trivial nw_ok rfl hs hc hst hm hw ?_
        intro nx q hq hs hc hst hm hw
        have hle : lf.toNat ≤ 2 ^ 160 - 1 := by
          have := U256.gtCheck_eq_zero_iff.mp hz2
          rw [U256.lt_iff_toNat_lt_toNat, show (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255,
            255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]).toNat = 2 ^ 160 - 1 by decide] at this
          omega
        rw [U256.toNat_shiftLeft, show (Bytes.toU256 [96]).toNat = 96 by decide, toNat_and_mask128,
          Nat.mod_eq_of_lt hL, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by
            have : lf.toNat * 2 ^ 96 ≤ (2 ^ 160 - 1) * 2 ^ 96 := Nat.mul_le_mul_right _ hle
            omega)] at hq
        try dsimp only [t_5028_c94] at hs
        step_w_all
        try norm_stack hst
        rw [and_mask160_of_lt hp] at hst
        refine cpsW_call2 c124_rule trivial nw_ok rfl hs hc hst hm hw ?_
        intro nx r2 hr2 hs hc hst hm hw
        step_w_all
        refine cpsW_call1 c185_rule trivial nw_ok rfl hs hc hst hm hw ?_
        intro nx r3 hr3 hs hc hst hm hw
        have hr3lt : r3.toNat < 2 ^ 160 := by
          unfold toUint160 at hr3
          by_cases h1 : r2.toNat < 2 ^ 160
          · rw [if_pos h1] at hr3; have := Option.some.inj hr3; omega
          · rw [if_neg h1] at hr3; exact absurd hr3 (by intro h; cases h)
        step_w_all
        apply cpsW_jump hs hc hst hm hw
        intro nx g hg hs hc hst hm hw
        rw [show cert.prog[186]? = some t_4ff0_c186 from rfl] at hg
        obtain ⟨rfl⟩ := Option.some.inj hg
        dsimp only [t_4ff0_c186] at hs
        step_w_all
        apply cpsW_jump hs hc hst hm hw
        intro nx g hg hs hc hst hm hw
        rw [show cert.prog[96]? = some t_4cf1_c96 from rfl] at hg
        obtain ⟨rfl⟩ := Option.some.inj hg
        try norm_stack hst
        refine seg96 hR hs hc hst hm hw hr3lt hp hL fun nx aout hs hc hst hm hw hout => ?_
        refine k nx _ _ _ _ hs hc hst hm hw hr3lt ?_
        unfold inTail
        dsimp only
        rw [if_neg hlt]
        unfold getNextSqrtPriceFromInput getNextSqrtPriceFromAmount1RoundingDown
        rw [if_neg (by omega), if_neg (by rw [decide_eq_true_iff]; exact fun h' => (hZ.mpr h') hZ0),
          if_pos rfl]
        dsimp only
        rw [if_pos hle, hq]
        dsimp only
        rw [hr2]
        dsimp only
        rw [hr3]
        dsimp only [Option.map_some]
        rw [out_conv hZ hout, fee_rest]
        rfl
      · intro nx hz2 hs hc hst hm hw
        have hgt : ¬ lf.toNat ≤ 2 ^ 160 - 1 := by
          have := U256.gtCheck_ne_zero_iff.mp hz2
          rw [U256.lt_iff_toNat_lt_toNat, show (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255,
            255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]).toNat = 2 ^ 160 - 1 by decide] at this
          omega
        try dsimp only [t_503a_c94] at hs
        step_w_all
        try norm_stack hst
        refine cpsW_call2 hR.c187 trivial nw_ok rfl hs hc hst hm hw ?_
        intro nx q hq hs hc hst hm hw
        rw [toNat_and_mask128, Nat.mod_eq_of_lt hL] at hq
        step_w_all
        apply cpsW_jump hs hc hst hm hw
        intro nx g hg hs hc hst hm hw
        rw [show cert.prog[188]? = some t_5028_c188 from rfl] at hg
        obtain ⟨rfl⟩ := Option.some.inj hg
        dsimp only [t_5028_c188] at hs
        step_w_all
        try norm_stack hst
        rw [and_mask160_of_lt hp] at hst
        refine cpsW_call2 c124_rule trivial nw_ok rfl hs hc hst hm hw ?_
        intro nx r2 hr2 hs hc hst hm hw
        step_w_all
        refine cpsW_call1 c185_rule trivial nw_ok rfl hs hc hst hm hw ?_
        intro nx r3 hr3 hs hc hst hm hw
        have hr3lt : r3.toNat < 2 ^ 160 := by
          unfold toUint160 at hr3
          by_cases h1 : r2.toNat < 2 ^ 160
          · rw [if_pos h1] at hr3; have := Option.some.inj hr3; omega
          · rw [if_neg h1] at hr3; exact absurd hr3 (by intro h; cases h)
        step_w_all
        apply cpsW_jump hs hc hst hm hw
        intro nx g hg hs hc hst hm hw
        rw [show cert.prog[186]? = some t_4ff0_c186 from rfl] at hg
        obtain ⟨rfl⟩ := Option.some.inj hg
        dsimp only [t_4ff0_c186] at hs
        step_w_all
        apply cpsW_jump hs hc hst hm hw
        intro nx g hg hs hc hst hm hw
        rw [show cert.prog[96]? = some t_4cf1_c96 from rfl] at hg
        obtain ⟨rfl⟩ := Option.some.inj hg
        try norm_stack hst
        refine seg96 hR hs hc hst hm hw hr3lt hp hL fun nx aout hs hc hst hm hw hout => ?_
        refine k nx _ _ _ _ hs hc hst hm hw hr3lt ?_
        unfold inTail
        dsimp only
        rw [if_neg hlt]
        unfold getNextSqrtPriceFromInput getNextSqrtPriceFromAmount1RoundingDown
        rw [if_neg (by omega), if_neg (by rw [decide_eq_true_iff]; exact fun h' => (hZ.mpr h') hZ0),
          if_pos rfl]
        dsimp only
        rw [if_neg hgt, hq]
        dsimp only
        rw [hr2]
        dsimp only
        rw [hr3]
        dsimp only [Option.map_some]
        rw [out_conv hZ hout, fee_rest]
        rfl

theorem neg_word_toNat (s0 : U256) : (Bytes.toU256 [] - s0).toNat = wrapU 256 (-s0.toInt) := by
  rw [toNat_sub_eq_subW, show (Bytes.toU256 []).toNat = 0 by decide]
  unfold subW wrapU U256.toInt
  have := U256.toNat_lt s0
  split <;> omega

/-- **`computeSwapStep` for an exact input on the bytes** (`amountRemaining < 0`), from pc `0x4c89`
to `c97`, against `Blanc/CL`'s `SwapMath.computeSwapStep`. -/
theorem cssIn {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {price T L s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : U256} {rest : List U256} {sf : Nat}
    (hR : IterRules)
    (hs : SFunc.RunSpine cert nd t_4c89_c93 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = price :: s9 :: (price.ltCheck T).eqCheck 0 :: T :: s5 :: L ::
        s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: s8 :: s9 :: s10 :: s11 :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (hp : price.toNat < 2 ^ 160) (hT : T.toNat < 2 ^ 160) (hL : L.toNat < 2 ^ 128)
    (hneg : s0.toInt < 0) (hsf : (s5.and (Bytes.toU256 [255, 255, 255])).toNat = sf)
    (k : ∀ nx (fee ain aout nxt : U256), SFunc.RunSpine cert nx t_4d02_c97 endN →
      nx.start.context = ctx →
      nx.start.state.stack = fee :: s9 :: Bytes.toU256 [160] :: aout :: ain :: nxt :: mask160W ::
        s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: s8 :: s9 :: s10 :: s11 :: rest →
      nx.start.state.memory.ByteEq M → nx.start.state.world = W → nxt.toNat < 2 ^ 160 →
      computeSwapStep price.toNat T.toNat L.toNat s0.toInt sf =
        some ⟨nxt.toNat, ain.toNat, aout.toNat, fee.toNat⟩ →
      SpineSegAt P Q nx endN) :
    SpineSegAt P Q nd endN := by
  have hZ : (price.ltCheck T).eqCheck 0 ≠ 0 ↔ T.toNat ≤ price.toNat := by
    rw [ltCheck_eq]
    by_cases h : price.toNat < T.toNat
    · rw [if_pos h]; exact ⟨fun h' => absurd (by decide) h', fun h' => absurd h (by omega)⟩
    · rw [if_neg h]; exact ⟨fun _ => by omega, fun _ => by decide⟩
  dsimp only [t_4c89_c93] at hs
  step_w_all
  refine cpsW_call2 hR.c177 trivial nw_ok rfl hs hc hst hm hw ?_
  intro nx lf hlf hs hc hst hm hw
  rw [neg_word_toNat, toNat_sub_eq_subW, hsf, show (Bytes.toU256 [15, 66, 64]).toNat = 1000000 by decide]
    at hlf
  have hlf' : FullMath.mulDiv (wrapU 256 (-s0.toInt)) (subW maxSwapFee sf) maxSwapFee = some lf.toNat := hlf
  try dsimp only [t_4c9f_c93] at hs
  step_w_all
  try norm_stack hst
  apply cpsW_branch hs hc hst hm hw
  · intro nx hz hs hc hst hm hw
    have hZ1 : (price.ltCheck T).eqCheck 0 ≠ 0 := fun h => absurd hz (by rw [h]; decide)
    try dsimp only [t_4ca7_c93] at hs
    step_w_all
    try norm_stack hst
    refine cpsW_call3 hR.c178 ⟨hT, hp, hL⟩ nw_ok rfl hs hc hst hm hw ?_
    intro nx a hra hs hc hst hm hw
    try dsimp only [t_4cb1_c93] at hs
    step_w
    step_w
    try norm_stack hst
    refine seg94In hR hs hc hst hm hw hp hT hL hZ hsf fun nx fee ain aout nxt hs hc hst hm hw hn htl => ?_
    refine k nx fee ain aout nxt hs hc hst hm hw hn ?_
    rw [computeSwapStep_in hneg hlf' (by rw [if_pos (decide_eq_true (hZ.mp hZ1))]; exact hra),
      ← neg_word_toNat]
    exact htl
  · intro nx hz hs hc hst hm hw
    have hZ0 : (price.ltCheck T).eqCheck 0 = 0 := by
      by_contra h; exact hz (U256.eqCheck_eq_zero_iff.mpr h)
    try dsimp only [t_506e_c93] at hs
    step_w_all
    try norm_stack hst
    refine cpsW_call3 hR.c179 ⟨hp, hT, hL⟩ nw_ok rfl hs hc hst hm hw ?_
    intro nx a hra hs hc hst hm hw
    try dsimp only [t_5079_c93] at hs
    step_w_all
    apply cpsW_jump hs hc hst hm hw
    intro nx g hg hs hc hst hm hw
    rw [show cert.prog[94]? = some t_4cb3_c94 from rfl] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    try norm_stack hst
    refine seg94In hR hs hc hst hm hw hp hT hL hZ hsf fun nx fee ain aout nxt hs hc hst hm hw hn htl => ?_
    refine k nx fee ain aout nxt hs hc hst hm hw hn ?_
    rw [computeSwapStep_in hneg hlf' (by
        rw [if_neg (by rw [decide_eq_true_iff]; exact fun h' => (hZ.mpr h') hZ0)]; exact hra),
      ← neg_word_toNat]
    exact htl

end Blanc.Lift.UniswapV4.PoolManager

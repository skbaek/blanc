import Blanc.Lift.UniswapV4.PoolManager.SwapIterStepIn

/-!
# Slice 3 (`swap`), the iteration: `computeSwapStep` for an exact output (`c93`, `c108`–`c112`)

From pc `0x507f`: the output to the target (`getAmount1Delta`/`getAmount0Delta` rounded down,
`c180`/`c181`); then either the target is reached or the price moves by the remaining output
(`getNextSqrtPriceFromOutput`: `c192` rightward; leftward `divRoundingUp` inlined or `c191` with the
rounding up inlined, and the `NotEnoughLiquidity` check at `c111`); the input (`c178`/`c179`,
rounded up, `c109`) and the fee (`c182`, `c110`).
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits Jaune.WordRepresentation
open Blanc.CL Blanc.CL.SwapMath Blanc.CL.SqrtPriceMath

/-- `computeSwapStep`'s exact-output end once the next price and the output are known: the input
rounded up and the fee (the `Blanc/CL` code, verbatim). -/
def outFinish (p L next amountOut feePips : Nat) (zf : Bool) : Option StepResult :=
  let inp := if zf then getAmount0Delta next p L true else getAmount1Delta p next L true
  match inp with
  | none => none
  | some amountIn =>
    (FullMath.mulDivRoundingUp amountIn feePips (subW maxSwapFee feePips)).map
      fun fee => ⟨next, amountIn, amountOut, fee⟩

/-- **`c109`/`c110`**: the input to the price reached, rounded up (`c178` leftward, `c179`
rightward), and the fee `mulDivRoundingUp(amountIn, fee, 10^6 − fee)` (`c182`). -/
theorem seg109 {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {Z n1 L price aout s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : U256} {rest : List U256}
    {sf : Nat} {zfb : Bool}
    (hR : IterRules)
    (hs : SFunc.RunSpine cert nd t_50bb_c109 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = Z :: n1 :: L :: price :: Bytes.toU256 [160] :: aout :: s9 :: n1 ::
        mask160W :: s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: s8 :: s9 :: s10 :: s11 :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (hn : n1.toNat < 2 ^ 160) (hp : price.toNat < 2 ^ 160) (hL : L.toNat < 2 ^ 128)
    (hZ : Z ≠ 0 ↔ zfb = true) (hsf : (s5.and (Bytes.toU256 [255, 255, 255])).toNat = sf)
    (k : ∀ nx (fee ain : U256), SFunc.RunSpine cert nx t_4d02_c97 endN → nx.start.context = ctx →
      nx.start.state.stack = fee :: s9 :: Bytes.toU256 [160] :: aout :: ain :: n1 :: mask160W ::
        s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: s8 :: s9 :: s10 :: s11 :: rest →
      nx.start.state.memory.ByteEq M → nx.start.state.world = W →
      outFinish price.toNat L.toNat n1.toNat aout.toNat sf zfb =
        some ⟨n1.toNat, ain.toNat, aout.toNat, fee.toNat⟩ →
      SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  have tail : ∀ nx (a : U256), (if zfb then getAmount0Delta n1.toNat price.toNat L.toNat true
      else getAmount1Delta price.toNat n1.toNat L.toNat true) = some a.toNat →
      SFunc.RunSpine cert nx t_50cc_c110 endN → nx.start.context = ctx →
      nx.start.state.stack = s9 :: Bytes.toU256 [160] :: aout :: a :: n1 :: mask160W ::
        s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: s8 :: s9 :: s10 :: s11 :: rest →
      nx.start.state.memory.ByteEq M → nx.start.state.world = W → SpineSeg P Q nx endN := by
    intro nx a hra hs hc hst hm hw
    dsimp only [t_50cc_c110] at hs
    step_w_all
    try norm_stack hst
    refine cpsW_call3 (c182_of_c191 hR.c191) trivial nw_ok rfl hs hc hst hm hw ?_
    intro nx f hf hs hc hst hm hw
    step_w_all
    apply cpsW_jump hs hc hst hm hw
    intro nx g hg hs hc hst hm hw
    rw [show cert.prog[97]? = some t_4d02_c97 from rfl] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    try norm_stack hst
    refine k nx f a hs hc hst hm hw ?_
    unfold outFinish
    dsimp only
    rw [hra]
    rw [toNat_sub_eq_subW, hsf, show (Bytes.toU256 [15, 66, 64]).toNat = 1000000 by decide] at hf
    dsimp only
    rw [show maxSwapFee = 1000000 from rfl, hf]
    rfl
  dsimp only [t_50bb_c109] at hs
  step_w_all
  apply cpsW_branch hs hc hst hm hw
  · intro nx hz hs hc hst hm hw
    have hZ1 : Z ≠ 0 := fun h => absurd hz (by rw [h]; decide)
    try dsimp only [t_50c1_c109] at hs
    step_w_all
    try norm_stack hst
    refine cpsW_call3 hR.c178 ⟨hn, hp, hL⟩ nw_ok rfl hs hc hst hm hw ?_
    intro nx a hra hs hc hst hm hw
    try dsimp only [t_50ca_c109] at hs
    step_w
    step_w
    try norm_stack hst
    exact tail nx a (by rw [if_pos (hZ.mp hZ1)]; exact hra) hs hc hst hm hw
  · intro nx hz hs hc hst hm hw
    have hZ0 : ¬ Z ≠ 0 := fun h => hz (U256.eqCheck_eq_zero_iff.mpr h)
    try dsimp only [t_50e8_c109] at hs
    step_w_all
    try norm_stack hst
    refine cpsW_call3 hR.c179 ⟨hp, hn, hL⟩ nw_ok rfl hs hc hst hm hw ?_
    intro nx a hra hs hc hst hm hw
    try dsimp only [t_50f1_c109] at hs
    step_w_all
    apply cpsW_jump hs hc hst hm hw
    intro nx g hg hs hc hst hm hw
    rw [show cert.prog[110]? = some t_50cc_c110 from rfl] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    try norm_stack hst
    exact tail nx a (by
      rw [if_neg (fun h => hZ0 (hZ.mpr h))]; exact hra) hs hc hst hm hw

/-- **`c111`/`c112`**: `NotEnoughLiquidity` unless `quotient < price`, the next price
`price − quotient`, then `c109`. -/
theorem seg111 {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {q price Z L s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : U256} {rest : List U256}
    {sf : Nat} {zfb : Bool}
    (hR : IterRules)
    (hs : SFunc.RunSpine cert nd t_5148_c111 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = q :: s0 :: price :: Z :: L ::
        s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: s8 :: s9 :: s10 :: s11 :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (hp : price.toNat < 2 ^ 160) (hL : L.toNat < 2 ^ 128)
    (hZ : Z ≠ 0 ↔ zfb = true) (hsf : (s5.and (Bytes.toU256 [255, 255, 255])).toNat = sf)
    (k : ∀ nx (fee ain n : U256), SFunc.RunSpine cert nx t_4d02_c97 endN → nx.start.context = ctx →
      nx.start.state.stack = fee :: s9 :: Bytes.toU256 [160] :: s0 :: ain :: n :: mask160W ::
        s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: s8 :: s9 :: s10 :: s11 :: rest →
      nx.start.state.memory.ByteEq M → nx.start.state.world = W → n.toNat < 2 ^ 160 →
      (if q.toNat < price.toNat then some (price.toNat - q.toNat) else none) = some n.toNat →
      outFinish price.toNat L.toNat n.toNat s0.toNat sf zfb =
        some ⟨n.toNat, ain.toNat, s0.toNat, fee.toNat⟩ →
      SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  dsimp only [t_5148_c111] at hs
  step_w_all
  rw [and_mask160_of_lt hp] at hst
  apply cpsW_branch hs hc hst hm hw
  swap
  · intro nx _ hs _ _ _ _
    exact spineSeg_noSStore_alwaysHalts (by decide +kernel) (by decide) hs
  intro nx hz hs hc hst hm hw
  have hqp : q.toNat < price.toNat := by
    have := U256.gtCheck_ne_zero_iff.mp (fun h => absurd hz (by rw [h]; decide))
    rw [U256.lt_iff_toNat_lt_toNat] at this; exact this
  try dsimp only [t_5169_c111] at hs
  step_w_all
  try norm_stack hst
  have hsub : (price - q).toNat = price.toNat - q.toNat := toNat_sub_of_le (by omega)
  have hn : (price - q).and mask160W = price - q := and_mask160_of_lt (by omega)
  rw [hn] at hst
  apply cpsW_jump hs hc hst hm hw
  intro nx g hg hs hc hst hm hw
  rw [show cert.prog[109]? = some t_50bb_c109 from rfl] at hg
  obtain ⟨rfl⟩ := Option.some.inj hg
  try norm_stack hst
  refine seg109 hR hs hc hst hm hw (by omega) hp hL hZ hsf
    fun nx fee ain hs hc hst hm hw hfin => ?_
  exact k nx fee ain _ hs hc hst hm hw (by omega) (by rw [if_pos hqp, hsub]) hfin

/-- `computeSwapStep`'s exact-output branch once the output to the target is known. -/
def outTail (p target L rem outT feePips : Nat) : Option StepResult :=
  let zeroForOne := decide (target ≤ p)
  let reached : Option (Nat × Nat) :=
    if rem ≥ outT then some (target, outT)
    else (getNextSqrtPriceFromOutput p L rem zeroForOne).map fun next => (next, rem)
  match reached with
  | none => none
  | some (next, amountOut) => outFinish p L next amountOut feePips zeroForOne

theorem computeSwapStep_out {p t L sf a : Nat} {R : Int} (hR : ¬ R < 0)
    (ha : (if decide (t ≤ p) = true then getAmount1Delta t p L false else getAmount0Delta p t L false) =
      some a) :
    computeSwapStep p t L R sf = outTail p t L R.toNat a sf := by
  unfold computeSwapStep
  rw [if_neg hR]
  dsimp only
  rw [ha]
  rfl

theorem next0_down_lt {p L amt r : Nat} (hp : p < 2 ^ 160)
    (h : getNextSqrtPriceFromAmount0RoundingUp p L amt false = some r) : r < 2 ^ 160 := by
  unfold getNextSqrtPriceFromAmount0RoundingUp at h
  split at h
  · obtain ⟨rfl⟩ := Option.some.inj h; exact hp
  · dsimp only at h
    rw [if_neg (by decide)] at h
    split at h
    · split at h
      · cases h
      · unfold toUint160 at h
        split at h
        · rename_i h1; have := Option.some.inj h; omega
        · cases h
    · cases h

theorem mdru_exact {a b d r : Nat} (h : FullMath.mulDiv a b d = some r) (h0 : a * b % d = 0) :
    FullMath.mulDivRoundingUp a b d = some r := by
  unfold FullMath.mulDivRoundingUp
  rw [h]
  exact if_pos h0

theorem mdru_up {a b d r : Nat} (h : FullMath.mulDiv a b d = some r) (h0 : a * b % d ≠ 0)
    (h1 : r + 1 < 2 ^ 256) : FullMath.mulDivRoundingUp a b d = some (r + 1) := by
  unfold FullMath.mulDivRoundingUp
  rw [h]
  show (if a * b % d = 0 then some r else if r + 1 < 2 ^ 256 then some (r + 1) else none) = _
  rw [if_neg h0, if_pos h1]

/-- `div(x, y) + iszero(iszero(mod(x, y)))` is `UnsafeMath.divRoundingUp` for a nonzero `y`. -/
theorem divRoundingUp_word {x y : U256} (hy : y ≠ 0) :
    (x / y + ((x % y).eqCheck 0).eqCheck 0).toNat = UnsafeMath.divRoundingUp x.toNat y.toNat := by
  have hy' : y.toNat ≠ 0 := fun h => hy (U256.toNat_inj _ _ (by rw [h]; rfl))
  unfold UnsafeMath.divRoundingUp evmDiv evmMod
  rw [if_neg hy', if_neg hy', iszero_iszero, toNat_add_lt, U256.toNat_div hy]
  have hx := U256.toNat_lt x
  by_cases hm : x % y = 0
  · have : x.toNat % y.toNat = 0 := by rw [← U256.toNat_mod hy, hm]; rfl
    rw [if_pos hm, if_neg (by omega)]
    try rw [show (0 : U256).toNat = 0 from rfl]
    try simp only [Nat.add_zero]
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hx)
  · have hne : x.toNat % y.toNat ≠ 0 := by
      intro h; apply hm; apply U256.toNat_inj; rw [U256.toNat_mod hy, h]; rfl
    rw [if_neg hm, if_pos (by omega), show (1 : U256).toNat = 1 from rfl]
    have h2 : 2 ≤ y.toNat := by
      rcases Nat.lt_or_ge y.toNat 2 with h | h
      · exfalso; apply hne
        have : y.toNat = 1 := by omega
        rw [this, Nat.mod_one]
      · exact h
    have : x.toNat / y.toNat < 2 ^ 255 := by
      calc x.toNat / y.toNat ≤ x.toNat / 2 := Nat.div_le_div_left h2 (by decide)
        _ < 2 ^ 255 := by omega
    rw [Nat.mod_eq_of_lt (by omega)]

/-- **`c108`–`c112` for an exact output**: the target reached or the price moved by the remaining
output, then the input and the fee. -/
theorem seg108 {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {T price a Z L s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : U256} {rest : List U256} {sf : Nat}
    (hR : IterRules)
    (hs : SFunc.RunSpine cert nd t_5097_c108 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = T :: price :: a :: s9 :: Z :: L ::
        s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: s8 :: s9 :: s10 :: s11 :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (hp : price.toNat < 2 ^ 160) (hT : T.toNat < 2 ^ 160) (hL : L.toNat < 2 ^ 128)
    (hZ : Z ≠ 0 ↔ T.toNat ≤ price.toNat) (hsf : (s5.and (Bytes.toU256 [255, 255, 255])).toNat = sf)
    (k : ∀ nx (fee ain aout nxt : U256), SFunc.RunSpine cert nx t_4d02_c97 endN →
      nx.start.context = ctx →
      nx.start.state.stack = fee :: s9 :: Bytes.toU256 [160] :: aout :: ain :: nxt :: mask160W ::
        s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: s8 :: s9 :: s10 :: s11 :: rest →
      nx.start.state.memory.ByteEq M → nx.start.state.world = W → nxt.toNat < 2 ^ 160 →
      outTail price.toNat T.toNat L.toNat s0.toNat a.toNat sf =
        some ⟨nxt.toNat, ain.toNat, aout.toNat, fee.toNat⟩ →
      SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  have hZb : Z ≠ 0 ↔ decide (T.toNat ≤ price.toNat) = true := by rw [decide_eq_true_iff]; exact hZ
  dsimp only [t_5097_c108] at hs
  step_w_all
  apply cpsW_branch hs hc hst hm hw
  · -- the target is reached
    intro nx hz hs hc hst hm hw
    have hle : a.toNat ≤ s0.toNat := by
      have := U256.ltCheck_eq_zero_iff.mp hz
      rw [U256.lt_iff_toNat_lt_toNat] at this; omega
    try dsimp only [t_509f_c108] at hs
    iterate 7 step_w
    try norm_stack hst
    refine seg109 hR hs hc hst hm hw hT hp hL hZb hsf fun nx fee ain hs hc hst hm hw hfin => ?_
    refine k nx fee ain a T hs hc hst hm hw hT ?_
    unfold outTail
    dsimp only
    rw [if_pos hle]
    exact hfin
  · -- the price moves by the remaining output
    intro nx hnz hs hc hst hm hw
    have hlt : ¬ a.toNat ≤ s0.toNat := by
      have := U256.ltCheck_ne_zero_iff.mp hnz
      rw [U256.lt_iff_toNat_lt_toNat] at this; omega
    try dsimp only [t_50f7_c108] at hs
    step_w_all
    try norm_stack hst
    apply cpsW_branch hs hc hst hm hw
    swap
    · intro nx _ hs _ _ _ _
      exact spineSeg_noSStore_alwaysHalts (by decide +kernel) (by decide) hs
    intro nx hz0 hs hc hst hm hw
    have hp0 : price.toNat ≠ 0 ∧ L.toNat ≠ 0 := by
      have h := congrArg U256.toNat hz0
      rw [U256.toNat_or, show (0 : U256).toNat = 0 from rfl, Nat.or_eq_zero_iff] at h
      have h1 : price.eqCheck 0 = 0 := U256.toNat_inj _ _ h.1
      have h2 : L.eqCheck 0 = 0 := U256.toNat_inj _ _ h.2
      exact ⟨fun e => U256.eqCheck_eq_zero_iff.mp h1 (U256.toNat_inj _ _ e),
        fun e => U256.eqCheck_eq_zero_iff.mp h2 (U256.toNat_inj _ _ e)⟩
    have hL0 : L ≠ 0 := fun h => hp0.2 (by rw [h]; rfl)
    have hLm : L.and mask128W = L := and_mask128_of_lt hL
    try dsimp only [t_5106_c108] at hs
    step_w_all
    try norm_stack hst
    apply cpsW_branch hs hc hst hm hw
    · -- leftward: `getNextSqrtPriceFromAmount1RoundingDown(price, L, amountOut, false)`
      intro nx hz hs hc hst hm hw
      have hZ1 : Z ≠ 0 := fun h => absurd hz (by rw [h]; decide)
      have hfin_eq : ∀ (q n : U256) (ain fee : U256), (if s0.toNat ≤ 2 ^ 160 - 1 then
            some (UnsafeMath.divRoundingUp (s0.toNat * 2 ^ 96) L.toNat)
          else FullMath.mulDivRoundingUp s0.toNat q96 L.toNat) = some q.toNat →
          (if q.toNat < price.toNat then some (price.toNat - q.toNat) else none) = some n.toNat →
          outFinish price.toNat L.toNat n.toNat s0.toNat sf (decide (T.toNat ≤ price.toNat)) =
            some ⟨n.toNat, ain.toNat, s0.toNat, fee.toNat⟩ →
          outTail price.toNat T.toNat L.toNat s0.toNat a.toNat sf =
            some ⟨n.toNat, ain.toNat, s0.toNat, fee.toNat⟩ := by
        intro q n ain fee hq hn hfin
        unfold outTail
        dsimp only
        rw [if_neg hlt]
        unfold getNextSqrtPriceFromOutput getNextSqrtPriceFromAmount1RoundingDown
        rw [if_neg (by omega), if_pos (decide_eq_true (hZ.mp hZ1)), if_neg (by decide)]
        dsimp only
        rw [hq]
        dsimp only
        rw [hn]
        exact hfin
      try dsimp only [t_510d_c108] at hs
      step_w_all
      apply cpsW_branch hs hc hst hm hw
      · intro nx hz2 hs hc hst hm hw
        have hle : s0.toNat ≤ 2 ^ 160 - 1 := by
          have := U256.gtCheck_eq_zero_iff.mp hz2
          rw [U256.lt_iff_toNat_lt_toNat, show (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255,
            255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]).toNat = 2 ^ 160 - 1 by decide] at this
          omega
        try dsimp only [t_5129_c108] at hs
        iterate 14 step_w
        try norm_stack hst
        rw [hLm] at hst
        have hsh : (s0 <<< (Bytes.toU256 [96]).toNat).toNat = s0.toNat * 2 ^ 96 := by
          rw [U256.toNat_shiftLeft, show (Bytes.toU256 [96]).toNat = 96 by decide, Nat.shiftLeft_eq,
            Nat.mod_eq_of_lt (by
              have : s0.toNat * 2 ^ 96 ≤ (2 ^ 160 - 1) * 2 ^ 96 := Nat.mul_le_mul_right _ hle
              omega)]
        have hq := divRoundingUp_word (x := s0 <<< (Bytes.toU256 [96]).toNat) hL0
        rw [hsh] at hq
        refine seg111 hR hs hc hst hm hw hp hL hZb hsf fun nx fee ain n hs hc hst hm hw hn hnq hfin => ?_
        exact k nx fee ain s0 n hs hc hst hm hw hn (hfin_eq _ n ain fee (by rw [if_pos hle, ← hq]) hnq hfin)
      · intro nx hz2 hs hc hst hm hw
        have hgt : ¬ s0.toNat ≤ 2 ^ 160 - 1 := by
          have := U256.gtCheck_ne_zero_iff.mp hz2
          rw [U256.lt_iff_toNat_lt_toNat, show (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255,
            255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]).toNat = 2 ^ 160 - 1 by decide] at this
          omega
        try dsimp only [t_519c_c108] at hs
        step_w_all
        try norm_stack hst
        rw [hLm] at hst
        refine cpsW_call3 hR.c191 trivial nw_ok rfl hs hc hst hm hw ?_
        intro nx r hr hs hc hst hm hw
        try dsimp only [t_51c7_c108] at hs
        step_w_all
        apply cpsW_branch hs hc hst hm hw
        swap
        · intro nx hz3 _ _ _ _ _
          exact absurd (U256.eqCheck_ne_zero_iff.mp hz3) hL0
        intro nx _ hs hc hst hm hw
        try dsimp only [t_51cf_c108] at hs
        step_w_all
        have hmm := U256.toNat_mulmod (x := s0) (y := Bytes.toU256 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
          hL0
        rw [show (Bytes.toU256 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).toNat = q96 by decide] at hmm hr
        apply cpsW_branchTo hs hc hst hm hw
        · intro nx hz4 hs hc hst hm hw
          have hmm0 : s0.toNat * q96 % L.toNat ≠ 0 := by
            intro h
            have h' := U256.toNat_inj (U256.mulmod s0 (Bytes.toU256 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) L)
              0 (by rw [hmm]; exact h)
            rw [h'] at hz4; exact absurd hz4 (by decide)
          try dsimp only [t_51e4_c108] at hs
          step_w_all
          apply cpsW_branchTo hs hc hst hm hw
          · intro nx _ hs _ _ _ _
            exact spineSeg_noSStore_alwaysHalts (by decide +kernel) (by decide) hs
          · intro nx g hr1 hg hs hc hst hm hw
            rw [show cert.prog[111]? = some t_5148_c111 from rfl] at hg
            obtain ⟨rfl⟩ := Option.some.inj hg
            have hr1' : r.toNat + 1 < 2 ^ 256 := by
              by_contra h
              apply hr1
              apply U256.toNat_inj
              rw [toNat_add_lt, show (Bytes.toU256 [1]).toNat = 1 by decide]
              have := U256.toNat_lt r
              rw [show 1 + r.toNat = 2 ^ 256 by omega]
              rfl
            refine seg111 hR hs hc hst hm hw hp hL hZb hsf fun nx fee ain n hs hc hst hm hw hn hnq hfin => ?_
            refine k nx fee ain s0 n hs hc hst hm hw hn (hfin_eq _ n ain fee ?_ hnq hfin)
            rw [if_neg hgt, mdru_up hr hmm0 hr1', toNat_add_lt,
              show (Bytes.toU256 [1]).toNat = 1 by decide, Nat.add_comm 1, Nat.mod_eq_of_lt hr1']
        · intro nx g hz4 hg hs hc hst hm hw
          rw [show cert.prog[111]? = some t_5148_c111 from rfl] at hg
          obtain ⟨rfl⟩ := Option.some.inj hg
          have hmm0 : s0.toNat * q96 % L.toNat = 0 := by
            rw [← hmm, U256.eqCheck_ne_zero_iff.mp hz4]
            rfl
          refine seg111 hR hs hc hst hm hw hp hL hZb hsf fun nx fee ain n hs hc hst hm hw hn hnq hfin => ?_
          refine k nx fee ain s0 n hs hc hst hm hw hn (hfin_eq _ n ain fee ?_ hnq hfin)
          rw [if_neg hgt]
          exact mdru_exact hr hmm0
    · -- rightward: `getNextSqrtPriceFromAmount0RoundingUp(price, L, amountOut, false)`
      intro nx hz hs hc hst hm hw
      have hZ0 : ¬ Z ≠ 0 := fun h => hz (U256.eqCheck_eq_zero_iff.mpr h)
      try dsimp only [t_51ef_c108] at hs
      step_w_all
      try norm_stack hst
      refine cpsW_call3 hR.c192 ⟨hp, hL⟩ nw_ok rfl hs hc hst hm hw ?_
      intro nx r hr hs hc hst hm hw
      have hrlt := next0_down_lt hp hr
      try dsimp only [t_5214_c108] at hs
      step_w_all
      apply cpsW_jump hs hc hst hm hw
      intro nx g hg hs hc hst hm hw
      rw [show cert.prog[112]? = some t_5188_c112 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      dsimp only [t_5188_c112] at hs
      step_w_all
      apply cpsW_jump hs hc hst hm hw
      intro nx g hg hs hc hst hm hw
      rw [show cert.prog[109]? = some t_50bb_c109 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      try norm_stack hst
      refine seg109 hR hs hc hst hm hw hrlt hp hL hZb hsf fun nx fee ain hs hc hst hm hw hfin => ?_
      refine k nx fee ain s0 r hs hc hst hm hw hrlt ?_
      unfold outTail
      dsimp only
      rw [if_neg hlt]
      unfold getNextSqrtPriceFromOutput
      rw [if_neg (by omega), if_neg (fun h => hZ0 (hZb.mpr h)), hr]
      exact hfin

theorem toInt_toNat_of_nonneg {s0 : U256} (h : ¬ s0.toInt < 0) : s0.toInt.toNat = s0.toNat := by
  unfold U256.toInt at h ⊢
  have := U256.toNat_lt s0
  split at h <;> omega

/-- **`computeSwapStep` for an exact output on the bytes** (`amountRemaining ≥ 0`), from pc `0x507f`
to `c97`, against `Blanc/CL`'s `SwapMath.computeSwapStep`. -/
theorem cssOut {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {price T L s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : U256} {rest : List U256} {sf : Nat}
    (hR : IterRules)
    (hs : SFunc.RunSpine cert nd t_507f_c93 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = price :: s9 :: (price.ltCheck T).eqCheck 0 :: T :: s5 :: L ::
        s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: s8 :: s9 :: s10 :: s11 :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (hp : price.toNat < 2 ^ 160) (hT : T.toNat < 2 ^ 160) (hL : L.toNat < 2 ^ 128)
    (hpos : ¬ s0.toInt < 0) (hsf : (s5.and (Bytes.toU256 [255, 255, 255])).toNat = sf)
    (k : ∀ nx (fee ain aout nxt : U256), SFunc.RunSpine cert nx t_4d02_c97 endN →
      nx.start.context = ctx →
      nx.start.state.stack = fee :: s9 :: Bytes.toU256 [160] :: aout :: ain :: nxt :: mask160W ::
        s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: s8 :: s9 :: s10 :: s11 :: rest →
      nx.start.state.memory.ByteEq M → nx.start.state.world = W → nxt.toNat < 2 ^ 160 →
      computeSwapStep price.toNat T.toNat L.toNat s0.toInt sf =
        some ⟨nxt.toNat, ain.toNat, aout.toNat, fee.toNat⟩ →
      SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  have hZ : (price.ltCheck T).eqCheck 0 ≠ 0 ↔ T.toNat ≤ price.toNat := by
    rw [ltCheck_eq]
    by_cases h : price.toNat < T.toNat
    · rw [if_pos h]; exact ⟨fun h' => absurd (by decide) h', fun h' => absurd h (by omega)⟩
    · rw [if_neg h]; exact ⟨fun _ => by omega, fun _ => by decide⟩
  dsimp only [t_507f_c93] at hs
  step_w_all
  apply cpsW_branch hs hc hst hm hw
  · intro nx hz hs hc hst hm hw
    have hZ1 : (price.ltCheck T).eqCheck 0 ≠ 0 := fun h => absurd hz (by rw [h]; decide)
    try dsimp only [t_508b_c93] at hs
    step_w_all
    try norm_stack hst
    refine cpsW_call3 hR.c180 ⟨hT, hp, hL⟩ nw_ok rfl hs hc hst hm hw ?_
    intro nx a hra hs hc hst hm hw
    try dsimp only [t_5095_c93] at hs
    step_w
    step_w
    try norm_stack hst
    refine seg108 hR hs hc hst hm hw hp hT hL hZ hsf fun nx fee ain aout nxt hs hc hst hm hw hn htl => ?_
    refine k nx fee ain aout nxt hs hc hst hm hw hn ?_
    rw [computeSwapStep_out hpos (by rw [if_pos (decide_eq_true (hZ.mp hZ1))]; exact hra),
      toInt_toNat_of_nonneg hpos]
    exact htl
  · intro nx hz hs hc hst hm hw
    have hZ0 : (price.ltCheck T).eqCheck 0 = 0 := by
      by_contra h; exact hz (U256.eqCheck_eq_zero_iff.mpr h)
    try dsimp only [t_5219_c93] at hs
    step_w_all
    try norm_stack hst
    refine cpsW_call3 hR.c181 ⟨hp, hT, hL⟩ nw_ok rfl hs hc hst hm hw ?_
    intro nx a hra hs hc hst hm hw
    try dsimp only [t_5224_c93] at hs
    step_w_all
    apply cpsW_jump hs hc hst hm hw
    intro nx g hg hs hc hst hm hw
    rw [show cert.prog[108]? = some t_5097_c108 from rfl] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    try norm_stack hst
    refine seg108 hR hs hc hst hm hw hp hT hL hZ hsf fun nx fee ain aout nxt hs hc hst hm hw hn htl => ?_
    refine k nx fee ain aout nxt hs hc hst hm hw hn ?_
    rw [computeSwapStep_out hpos (by
        rw [if_neg (by rw [decide_eq_true_iff]; exact fun h' => (hZ.mpr h') hZ0)]; exact hra),
      toInt_toNat_of_nonneg hpos]
    exact htl

end Blanc.Lift.UniswapV4.PoolManager

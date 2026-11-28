import Blanc.Lift.UniswapV4.PoolManager.DonateMath
import Blanc.Lift.UniswapV4.PoolManager.SwapIterRel

/-! The two deployed donation growth writes, through their common continuation. -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits

private theorem donate_sload {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {f : SFunc} {slot : U256} {rest : List U256} {mem : Memory} {W : World}
    {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.next (.plain .sload) f) o)
    (hst : s.stack = slot :: rest) (hm : s.memory.ByteEq mem) (hw : s.world = W)
    (k : ∀ s', SFunc.RunP (StepIn T) cert.prog ctx s' f o →
      s'.stack = sget W ctx.recipient slot :: rest → s'.memory.ByteEq mem → s'.world = W → Q o) :
    Q o := by
  cases hs with
  | next hstep hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_sload hst hstep.run
    rw [hw] at hst'
    exact k _ hs' hst' (by rw [hm']; exact hm) (hw'.trans hw)

private theorem donate_sstore {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {f : SFunc} {slot val : U256} {rest : List U256} {mem : Memory} {W : World}
    {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.next (.plain .sstore) f) o)
    (hst : s.stack = slot :: val :: rest) (hm : s.memory.ByteEq mem) (hw : s.world = W)
    (k : ∀ s', SFunc.RunP (StepIn T) cert.prog ctx s' f o → s'.stack = rest →
      s'.memory.ByteEq mem → sget s'.world ctx.recipient slot = val →
      (∀ x, x ≠ slot → sget s'.world ctx.recipient x = sget W ctx.recipient x) →
      s'.world.transientStorage = W.transientStorage →
      (∀ a, a ≠ ctx.recipient → s'.world.state.get a = W.state.get a) →
      (∀ a, (s'.world.state.get a).balance = (W.state.get a).balance) → Q o) :
    Q o := by
  cases hs with
  | next hstep hs' =>
    obtain ⟨hst', hm', htr, hval, hother, hothera, hbal⟩ := step_sstore_world hst hstep.run
    rw [hw] at htr hother hothera hbal
    exact k _ hs' hst' (by rw [hm']; exact hm) hval hother htr hothera hbal

/-- The nonzero side zero arm adds its Q128 quotient to the first global growth word. -/
theorem donate_body_growth0 {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {base L x₀ x₁ x₂ x₃ a₀ a₁ : U256} {rest : List U256} {mem : Memory} {W : World}
    {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_2907_c37 o)
    (hst : s.stack = base :: L :: x₀ :: x₁ :: x₂ :: x₃ :: a₁ :: a₀ :: rest)
    (hm : s.memory.ByteEq mem) (hw : s.world = W)
    (k : ∀ s', SFunc.RunP (StepIn T) cert.prog ctx s' t_2826_c38 o →
      s'.stack = base :: L :: x₀ :: x₁ :: x₂ :: x₃ :: a₁ :: a₀ :: rest → s'.memory.ByteEq mem →
      sget s'.world ctx.recipient (base + 1) = sget W ctx.recipient (base + 1) + (a₀ <<< 128) / L →
      (∀ x, x ≠ base + 1 → sget s'.world ctx.recipient x = sget W ctx.recipient x) →
      s'.world.transientStorage = W.transientStorage →
      (∀ a, a ≠ ctx.recipient → s'.world.state.get a = W.state.get a) →
      (∀ a, (s'.world.state.get a).balance = (W.state.get a).balance) → Q o) :
    Q o := by
  dsimp only [t_2907_c37] at hs
  step_runp_all
  apply donate_sload hs hst hm hw
  intro s hs hst hm hw
  step_runp_all
  try norm_stack_runp hst
  apply donate_sstore hs hst hm hw
  intro s hs hst hm hval hother htr hothera hbal
  have hw : s.world = s.world := rfl
  step_runp_all
  apply runp_jump hs hst hm hw
  intro s' g hg hs hst hm hw
  have hg' : cert.prog[38]? = some t_2826_c38 := rfl
  rw [hg'] at hg
  obtain ⟨rfl⟩ := Option.some.inj hg
  have hone : Bytes.toU256 [1] = (1 : U256) := by decide
  have hshift : (Bytes.toU256 [128]).toNat = 128 := by decide
  apply k s' hs hst hm
  · rw [hw]; simpa only [hone, hshift, U256.add_comm] using hval
  · rw [hw]; simpa only [hone] using hother
  · rw [hw]; exact htr
  · rw [hw]; exact hothera
  · rw [hw]; exact hbal

/-- The nonzero side one arm adds its Q128 quotient to the second global growth word. -/
theorem donate_body_growth1 {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {base L x₀ x₁ x₂ x₃ a₁ x₄ x₅ x₆ x₇ x₈ : U256} {rest : List U256} {mem : Memory} {W : World}
    {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_28f2_c38 o)
    (hst : s.stack = base :: L :: x₀ :: x₁ :: x₂ :: x₃ :: a₁ :: x₄ :: x₅ :: x₆ :: x₇ :: x₈ :: rest)
    (hm : s.memory.ByteEq mem) (hw : s.world = W)
    (k : ∀ s', SFunc.RunP (StepIn T) cert.prog ctx s' t_282c_c39 o →
      s'.stack = x₈ :: x₈ :: x₀ :: x₁ :: x₂ :: x₃ :: a₁ :: x₄ :: x₅ :: x₆ :: x₇ :: x₈ :: rest →
      s'.memory.ByteEq mem →
      sget s'.world ctx.recipient (base + 2) = sget W ctx.recipient (base + 2) + (a₁ <<< 128) / L →
      (∀ x, x ≠ base + 2 → sget s'.world ctx.recipient x = sget W ctx.recipient x) →
      s'.world.transientStorage = W.transientStorage →
      (∀ a, a ≠ ctx.recipient → s'.world.state.get a = W.state.get a) →
      (∀ a, (s'.world.state.get a).balance = (W.state.get a).balance) → Q o) :
    Q o := by
  dsimp only [t_28f2_c38] at hs
  step_runp_all
  try norm_stack_runp hst
  apply donate_sload hs hst hm hw
  intro s hs hst hm hw
  step_runp_all
  try norm_stack_runp hst
  apply donate_sstore hs hst hm hw
  intro s hs hst hm hval hother htr hothera hbal
  have hw : s.world = s.world := rfl
  step_runp_all
  apply runp_jump hs hst hm hw
  intro s' g hg hs hst hm hw
  have hg' : cert.prog[39]? = some t_282c_c39 := rfl
  rw [hg'] at hg
  obtain ⟨rfl⟩ := Option.some.inj hg
  have htwo : Bytes.toU256 [2] = (2 : U256) := by decide
  have hshift : (Bytes.toU256 [128]).toNat = 128 := by decide
  apply k s' hs hst hm
  · rw [hw]; simpa only [htwo, hshift, U256.add_comm] using hval
  · rw [hw]; simpa only [htwo, U256.add_comm] using hother
  · rw [hw]; exact htr
  · rw [hw]; exact hothera
  · rw [hw]; exact hbal

/-- The two growth words, and the world frame outside them, through the body. -/
structure DonationGrowth (recipient : Address) (base a₀ a₁ L : U256) (before after : World) : Prop where
  first : sget after recipient (base + 1) = sget before recipient (base + 1) + (a₀ <<< 128) / L
  second : sget after recipient (base + 2) = sget before recipient (base + 2) + (a₁ <<< 128) / L
  other : ∀ x, x ≠ base + 1 → x ≠ base + 2 → sget after recipient x = sget before recipient x
  transient : after.transientStorage = before.transientStorage
  otherAcct : ∀ a, a ≠ recipient → after.state.get a = before.state.get a
  balances : ∀ a, (after.state.get a).balance = (before.state.get a).balance

/-- Packed `BalanceDelta` encoding `(-a₀, -a₁)` produced by `donate`. -/
def donatePackedDelta (a₀ a₁ : U256) : U256 :=
  ((0 - a₀) <<< (Bytes.toU256 [0x80]).toNat).or (mask128W.and (0 - a₁))

private theorem donate_toInt_lt {x : U256} (hx : x.toNat < 2 ^ 255) :
    x.toInt = (x.toNat : Int) := by
  unfold U256.toInt
  exact ite_eq_left hx

private theorem donate_toInt_ge {x : U256} (hx : 2 ^ 255 ≤ x.toNat) :
    x.toInt = (x.toNat : Int) - 2 ^ 256 := by
  unfold U256.toInt
  exact ite_eq_right (by omega)

private theorem donate_signextend15_lt {x : U256} (hx : x.toNat < 2 ^ 127) :
    U256.signextend 15 x = x := by
  have h255 : (2 : Nat) ^ 127 < 2 ^ 255 := by decide
  have hxlt : x.toNat < 2 ^ 255 := lt_trans hx h255
  apply U256.toInt_inj
  rw [U256.toInt_signextend, show 8 * (min (15 : U256).toNat 31 + 1) = 128 by decide,
    donate_toInt_lt hxlt]
  have emod : (x.toNat : Int) % ((2 ^ 128 : Nat) : Int) = x.toInt % ((2 ^ 128 : Nat) : Int) := by
    exact_mod_cast toNat_emod_eq_toInt_emod x (by decide : 128 ≤ 256)
  rw [Int.bmod_def, emod, ← Int.bmod_def, donate_toInt_lt hxlt]
  exact bmod_eq_self (k := 128) (by decide) (by omega) (by omega)

private theorem donate_neg_toNat_mod128 {x : U256} (hx : x.toNat < 2 ^ 127) :
    (0 - x).toNat % 2 ^ 128 = if x = 0 then 0 else 2 ^ 128 - x.toNat := by
  by_cases h0 : x = 0
  · subst h0; simp only [U256.sub_zero, ↓reduceIte]; decide
  · rw [ite_eq_right h0]
    have hpos : 0 < x.toNat := by
      rcases Nat.eq_zero_or_pos x.toNat with hz | hp
      · exact absurd (U256.toNat_inj _ _ hz) h0
      · exact hp
    have hsub : (0 - x).toNat = 2 ^ 256 - x.toNat := by
      rw [U256.toNat_sub, Nat.lowBits_eq]
      have hxlt : x.toNat < 2 ^ 256 := U256.toNat_lt x
      show (2 ^ 256 + (0 : U256).toNat - x.toNat) % 2 ^ 256 = 2 ^ 256 - x.toNat
      have hzero : (0 : U256).toNat = 0 := rfl
      rw [hzero]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hsub]
    have hd : 2 ^ 256 = (2 ^ 128 - 1) * 2 ^ 128 + 2 ^ 128 := by decide
    omega

private theorem donate_neg_toInt {x : U256} (hx : x.toNat < 2 ^ 127) :
    (0 - x).toInt = -(x.toNat : Int) := by
  have h255 : (2 : Nat) ^ 127 < 2 ^ 255 := by decide
  have h := donate_toInt_lt (lt_trans hx h255)
  rw [WordBits.U256.toInt_sub, show (0 : U256).toInt = 0 from rfl, h, Int.zero_sub]
  exact bmod_eq_self (k := 256) (by decide) (by omega) (by omega)

private theorem donate_packed_delta_toNat {a₀ a₁ : U256} :
    (donatePackedDelta a₀ a₁).toNat =
      ((0 - a₀).toNat % 2 ^ 128) * 2 ^ 128 + (0 - a₁).toNat % 2 ^ 128 := by
  have hsh : (Bytes.toU256 [0x80]).toNat = 128 := by decide
  have hmask : mask128W.toNat = 2 ^ 128 - 1 := by decide
  have hlo : (mask128W.and (0 - a₁)).toNat = (0 - a₁).toNat % 2 ^ 128 := by
    rw [U256.toNat_and, hmask, Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod]
  have hhi : ((0 - a₀) <<< (Bytes.toU256 [0x80]).toNat).toNat =
      ((0 - a₀).toNat % 2 ^ 128) * 2 ^ 128 := by
    rw [hsh, U256.toNat_shiftLeft, Nat.shiftLeft_eq]
    have hpow : 2 ^ 256 = 2 ^ 128 * 2 ^ 128 := by decide
    rw [hpow, Nat.mul_mod_mul_right]
  unfold donatePackedDelta
  rw [U256.toNat_or, hhi, hlo]
  set q := (0 - a₀).toNat % 2 ^ 128
  set r := (0 - a₁).toNat % 2 ^ 128
  have hrlt : r < 2 ^ 128 := Nat.mod_lt _ (by decide)
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  by_cases hi : i < 128
  · have hmod : (q * 2 ^ 128 + r) % 2 ^ 128 = r := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrlt]
    have hbf : (q * 2 ^ 128).testBit i = false := by
      rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
      simp only [show ¬ 128 ≤ i by omega, decide_false, Bool.false_and]
    rw [hbf, Bool.false_or]
    conv_lhs => rw [← hmod, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
  · have haf : r.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hrlt (Nat.pow_le_pow_right (by omega) (by omega)))
    have hdiv : (q * 2 ^ 128 + r) / 2 ^ 128 = q := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 128),
        Nat.div_eq_of_lt hrlt, Nat.zero_add]
    have hshr1 : (q * 2 ^ 128 + r).testBit i = q.testBit (i - 128) := by
      conv_lhs => rw [show i = 128 + (i - 128) by omega]
      rw [← Nat.testBit_shiftRight, Nat.shiftRight_eq_div_pow, hdiv]
    have hshr2 : (q * 2 ^ 128).testBit i = q.testBit (i - 128) := by
      rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, decide_eq_true (by omega), Bool.true_and]
    rw [haf, Bool.or_false, hshr1, hshr2]

/-- Arithmetic right shift by `0x80` recovers `-a₀` from `donatePackedDelta a₀ a₁`. -/
theorem donate_packed_delta_sar {a₀ a₁ : U256}
    (h₀ : a₀.toNat < 2 ^ 127) (_h₁ : a₁.toNat < 2 ^ 127) :
    (donatePackedDelta a₀ a₁).arithmeticShiftRight (Bytes.toU256 [0x80]).toNat = 0 - a₀ := by
  have hsh : (Bytes.toU256 [0x80]).toNat = 128 := by decide
  apply U256.toInt_inj
  rw [hsh, U256.toInt_arithmeticShiftRight, Int.shiftRight_eq_div_pow, donate_neg_toInt h₀]
  have hnat := donate_packed_delta_toNat (a₀ := a₀) (a₁ := a₁)
  have hq := donate_neg_toNat_mod128 h₀
  have hr_lt : (0 - a₁).toNat % 2 ^ 128 < 2 ^ 128 := Nat.mod_lt _ (by decide)
  by_cases ha0 : a₀ = 0
  · rw [ite_eq_left ha0] at hq
    rw [hq, Nat.zero_mul, Nat.zero_add] at hnat
    have h128 : (2 : Nat) ^ 128 < 2 ^ 255 := by decide
    have hlt255 : (donatePackedDelta a₀ a₁).toNat < 2 ^ 255 := lt_of_lt_of_le (by omega) (le_of_lt h128)
    rw [donate_toInt_lt hlt255, hnat, ha0]
    have hzero : (0 : U256).toNat = 0 := rfl
    rw [hzero, Int.natCast_zero, Int.neg_zero]
    exact Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hr_lt)
  · rw [ite_eq_right ha0] at hq
    have hpos : 0 < a₀.toNat := by
      rcases Nat.eq_zero_or_pos a₀.toNat with hz | hp
      · exact absurd (U256.toNat_inj _ _ hz) ha0
      · exact hp
    have hge255 : 2 ^ 255 ≤ (donatePackedDelta a₀ a₁).toNat := by
      have h128 : (2 ^ 128 - 2 ^ 127) * 2 ^ 128 = 2 ^ 255 := by decide
      have hmul : (2 ^ 128 - 2 ^ 127) * 2 ^ 128 ≤ (2 ^ 128 - a₀.toNat) * 2 ^ 128 :=
        Nat.mul_le_mul_right _ (by omega)
      rw [hnat, hq]
      exact Nat.le_trans (le_of_eq h128.symm) (Nat.le_trans hmul (Nat.le_add_right _ _))
    rw [donate_toInt_ge hge255, hnat, hq]
    have h256 : ((2 : Int) ^ 256) = ((2 ^ 128 : Nat) : Int) * ((2 ^ 128 : Nat) : Int) := by
      decide
    have hsub : ((2 ^ 128 - a₀.toNat : Nat) : Int) = ((2 ^ 128 : Nat) : Int) - (a₀.toNat : Int) :=
      Int.ofNat_sub (by omega)
    have hnum :
        (((2 ^ 128 - a₀.toNat) * 2 ^ 128 + (0 - a₁).toNat % 2 ^ 128 : Nat) : Int) -
            (2 ^ 256 : Int) =
          (-(a₀.toNat : Int)) * ((2 ^ 128 : Nat) : Int) +
            (((0 - a₁).toNat % 2 ^ 128 : Nat) : Int) := by
      rw [Int.natCast_add, Int.natCast_mul, hsub, Int.sub_mul, ← h256]
      ring
    rw [hnum, Int.add_ediv_of_dvd_left (Int.dvd_mul_left _ _),
      Int.mul_ediv_cancel _ (by decide),
      Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hr_lt),
      Int.add_zero]

/-- `signextend 15` recovers `-a₁` from `donatePackedDelta a₀ a₁`. -/
theorem donate_packed_delta_low {a₀ a₁ : U256}
    (_h₀ : a₀.toNat < 2 ^ 127) (h₁ : a₁.toNat < 2 ^ 127) :
    (Bytes.toU256 [0x0f]).signextend (donatePackedDelta a₀ a₁) = 0 - a₁ := by
  apply U256.toInt_inj
  have hbyte : (Bytes.toU256 [0x0f]).toNat = 15 := by decide
  rw [U256.toInt_signextend, hbyte, show 8 * (min 15 31 + 1) = 128 by decide,
    donate_neg_toInt h₁, donate_packed_delta_toNat]
  have hr := donate_neg_toNat_mod128 h₁
  have hr_lt : (0 - a₁).toNat % 2 ^ 128 < 2 ^ 128 := Nat.mod_lt _ (by decide)
  have hmod :
      (((0 - a₀).toNat % 2 ^ 128 * 2 ^ 128 + (0 - a₁).toNat % 2 ^ 128 : Nat) : Int) %
          ((2 ^ 128 : Nat) : Int) =
        (((0 - a₁).toNat % 2 ^ 128 : Nat) : Int) := by
    norm_cast
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
  rw [Int.bmod_def, hmod]
  by_cases ha1 : a₁ = 0
  · rw [ite_eq_left ha1] at hr
    rw [hr, ha1]
    decide
  · rw [ite_eq_right ha1] at hr
    have hpos : 0 < a₁.toNat := by
      rcases Nat.eq_zero_or_pos a₁.toNat with hz | hp
      · exact absurd (U256.toNat_inj _ _ hz) ha1
      · exact hp
    rw [hr, Int.ofNat_sub (by omega)]
    have hlt256 : ¬ ((2 ^ 128 : Nat) - (a₁.toNat : Int)) < (((2 ^ 128 : Nat) + 1) / 2 : Int) := by
      have : (((2 ^ 128 : Nat) + 1 : Int) / 2) = 2 ^ 127 := by decide
      omega
    rw [ite_eq_right hlt256]
    omega

private theorem donate_offset_two_ne_one (base : U256) : base + 2 ≠ base + 1 := by
  intro h
  have e := congrArg U256.toNat h
  rw [toNat_add_lt, toNat_add_lt,
    show (1 : U256).toNat = 1 by decide, show (2 : U256).toNat = 2 by decide] at e
  have hb := U256.toNat_lt base
  omega

private theorem donate_zero_div {L : U256} (hL : L ≠ 0) : ((0 : U256) <<< 128) / L = 0 := by
  apply U256.toNat_inj
  rw [U256.toNat_div hL, U256.toNat_shiftLeft]
  exact Nat.zero_div _

private theorem donate_add_zero_credit {a L x : U256} (hL : L ≠ 0) (ha : a = 0) :
    x + (a <<< 128) / L = x := by
  rw [ha, donate_zero_div hL, U256.add_zero]

private theorem donate_body_second {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {base L x₀ x₁ x₂ x₃ a₁ a₀ x₄ delta x₅ x₆ : U256} {rest : List U256}
    {mem : Memory} {W W₁ : World} {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_2826_c38 o)
    (hst : s.stack = base :: L :: x₀ :: x₁ :: x₂ :: x₃ :: a₁ :: a₀ :: x₄ :: delta ::
      x₅ :: x₆ :: rest)
    (hm : s.memory.ByteEq mem) (hw : s.world = W₁) (hL : L ≠ 0)
    (hfirst : sget W₁ ctx.recipient (base + 1) = sget W ctx.recipient (base + 1) + (a₀ <<< 128) / L)
    (hrest : ∀ x, x ≠ base + 1 → sget W₁ ctx.recipient x = sget W ctx.recipient x)
    (htr : W₁.transientStorage = W.transientStorage)
    (hothera : ∀ a, a ≠ ctx.recipient → W₁.state.get a = W.state.get a)
    (hbal : ∀ a, (W₁.state.get a).balance = (W.state.get a).balance)
    (k : ∀ s' d₀ d₁, SFunc.RunP (StepIn T) cert.prog ctx s' t_282c_c39 o →
      s'.stack = d₀ :: d₁ :: x₀ :: x₁ :: x₂ :: x₃ :: a₁ :: a₀ :: x₄ :: delta :: x₅ ::
        x₆ :: rest →
      s'.memory.ByteEq mem → DonationGrowth ctx.recipient base a₀ a₁ L W s'.world → Q o) :
    Q o := by
  dsimp only [t_2826_c38] at hs
  step_runp_all
  apply runp_branch hs hst hm hw
  · intro s ha hs hst hm hw
    refine k s _ _ hs hst hm ?_
    rw [hw]
    refine ⟨hfirst, ?_, fun x hx _ => hrest x hx, htr, hothera, hbal⟩
    rw [donate_add_zero_credit hL ha]
    exact hrest _ (donate_offset_two_ne_one base)
  · intro s _ hs hst hm hw
    apply donate_body_growth1 hs hst hm hw
    intro s' hs hst hm hsecond hother htr' hothera' hbal'
    refine k s' _ _ hs hst hm ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hother _ (donate_offset_two_ne_one base).symm).trans hfirst
    · rw [hrest _ (donate_offset_two_ne_one base)] at hsecond
      exact hsecond
    · intro x h₁ h₂
      exact (hother x h₂).trans (hrest x h₁)
    · exact htr'.trans htr
    · intro a ha
      exact (hothera' a ha).trans (hothera a ha)
    · intro a
      exact (hbal' a).trans (hbal a)

/-- On a finishing donation, the guarded body checks a positive liquidity and both amount
bounds, computes its growth and exact packed delta, and hands control to `t_282c_c39`. -/
theorem donate_body_checked_delta {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {x₀ x₁ x₂ x₃ x₄ a₁ a₀ x₅ base x₆ x₇ : U256} {rest : List U256}
    {mem : Memory} {W : World} {o : Outcome} {Q : Bytes → Frame.State → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_27cf_c37 o)
    (hst : s.stack = x₀ :: x₁ :: x₂ :: x₃ :: x₄ :: a₁ :: a₀ :: x₅ :: base ::
      x₆ :: x₇ :: rest) (hm : s.memory.ByteEq mem) (hw : s.world = W)
    (k : ∀ s' d₀ d₁, SFunc.RunP (StepIn T) cert.prog ctx s' t_282c_c39 o →
      s'.stack = d₀ :: d₁ :: x₆ :: x₂ :: x₃ :: x₄ :: a₁ :: a₀ :: x₅ ::
        donatePackedDelta a₀ a₁ :: Bytes.toU256 [0x20] :: x₇ :: rest →
      s'.memory.ByteEq mem →
      let L := (sget W ctx.recipient (base + 3)).and mask128W
      L ≠ 0 → a₀.toNat < 2 ^ 127 → a₁.toNat < 2 ^ 127 →
      DonationGrowth ctx.recipient base a₀ a₁ L W s'.world → FinishedPred Q o) :
    FinishedPred Q o := by
  let L := (sget W ctx.recipient (base + 3)).and mask128W
  have hthree : Bytes.toU256 [3] = (3 : U256) := by decide
  dsimp only [t_27cf_c37] at hs
  step_runp_all
  rw [hthree] at hst
  apply donate_sload hs hst hm hw
  intro s hs hst hm hw
  step_runp_all
  norm_stack_runp hst
  change s.stack = _ :: L.eqCheck 0 :: _ at hst
  apply runp_branch hs hst hm hw
  · intro s hz hs hst hm hw
    have hL := U256.eqCheck_eq_zero_iff.mp hz
    dsimp only [t_27f0_c37] at hs
    step_runp_all
    norm_stack_runp hst
    refine runp_callNext_fin (Pc := fun _ t => a₀.toNat < 2 ^ 127 ∧
      t.stack = U256.signextend 15 a₀ :: L :: x₆ :: x₂ :: x₃ :: x₄ :: a₁ :: a₀ :: x₅ :: base ::
        Bytes.toU256 [0x20] :: x₇ :: rest ∧ t.memory.ByteEq mem ∧ t.world = W)
      hs hst hm hw (fun s g out hg hst hm hw hs => ?_) ?_
    · rw [show cert.prog[128]? = some t_30aa_c128 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      exact c128_spec hs hst hm hw
    intro s s' _ _ _ ⟨ha₀, hst, hm, hw⟩ hs
    dsimp only [t_27fb_c37] at hs
    step_runp_all
    refine runp_callNext_fin (Pc := fun _ t => a₁.toNat < 2 ^ 127 ∧
      t.stack = U256.signextend 15 a₁ :: (Bytes.toU256 [] - U256.signextend 15 a₀) :: L :: x₆ :: x₂ ::
        x₃ :: x₄ :: a₁ :: a₀ :: x₅ :: base :: Bytes.toU256 [0x20] :: x₇ :: rest ∧
      t.memory.ByteEq mem ∧ t.world = W) hs hst hm hw (fun s g out hg hst hm hw hs => ?_) ?_
    · rw [show cert.prog[128]? = some t_30aa_c128 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      exact c128_spec hs hst hm hw
    intro s s' _ _ _ ⟨ha₁, hst, hm, hw⟩ hs
    dsimp only [t_2806_c37] at hs
    step_runp_all
    norm_stack_runp hst
    have hse0 := donate_signextend15_lt ha₀
    have hse1 := donate_signextend15_lt ha₁
    have hzero : Bytes.toU256 [] = (0 : U256) := rfl
    have hmask : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff] = mask128W := rfl
    rw [hse0, hse1, hzero, hmask] at hst
    change s.stack = _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ ::
      donatePackedDelta a₀ a₁ :: _ at hst
    apply runp_branch hs hst hm hw
    · intro s ha hs hst hm hw
      refine donate_body_second hs hst hm hw hL ?_ (fun _ _ => rfl) rfl (fun _ _ => rfl)
        (fun _ => rfl) ?_
      · exact (donate_add_zero_credit hL ha).symm
      · intro s' d₀ d₁ hs hst hm hg
        exact k s' d₀ d₁ hs hst hm hL ha₀ ha₁ hg
    · intro s _ hs hst hm hw
      apply donate_body_growth0 hs hst hm hw
      intro s' hs hst hm hfirst hrest htr hothera hbal
      refine donate_body_second hs hst hm rfl hL hfirst hrest htr hothera hbal ?_
      intro s' d₀ d₁ hs hst hm hg
      exact k s' d₀ d₁ hs hst hm hL ha₀ ha₁ hg
  · intro s _ hs hst hm hw
    dsimp only [t_291b_c37] at hs
    step_runp_all
    exact runp_last_revert_fin hs

/-- On a finishing donation, the guarded body checks a positive liquidity and both amount
bounds, computes its growth, and hands control to the actual post-write entry. -/
theorem donate_body_checked {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {x₀ x₁ x₂ x₃ x₄ a₁ a₀ x₅ base x₆ x₇ : U256} {rest : List U256}
    {mem : Memory} {W : World} {o : Outcome} {Q : Bytes → Frame.State → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_27cf_c37 o)
    (hst : s.stack = x₀ :: x₁ :: x₂ :: x₃ :: x₄ :: a₁ :: a₀ :: x₅ :: base ::
      x₆ :: x₇ :: rest) (hm : s.memory.ByteEq mem) (hw : s.world = W)
    (k : ∀ s' d₀ d₁ delta, SFunc.RunP (StepIn T) cert.prog ctx s' t_282c_c39 o →
      s'.stack = d₀ :: d₁ :: x₆ :: x₂ :: x₃ :: x₄ :: a₁ :: a₀ :: x₅ :: delta ::
        Bytes.toU256 [0x20] :: x₇ :: rest →
      s'.memory.ByteEq mem →
      let L := (sget W ctx.recipient (base + 3)).and mask128W
      L ≠ 0 → a₀.toNat < 2 ^ 127 → a₁.toNat < 2 ^ 127 →
      DonationGrowth ctx.recipient base a₀ a₁ L W s'.world → FinishedPred Q o) :
    FinishedPred Q o :=
  donate_body_checked_delta hs hst hm hw fun s' d₀ d₁ hs' hst' hm' hL ha₀ ha₁ hg =>
    k s' d₀ d₁ _ hs' hst' hm' hL ha₀ ha₁ hg

end Blanc.Lift.UniswapV4.PoolManager

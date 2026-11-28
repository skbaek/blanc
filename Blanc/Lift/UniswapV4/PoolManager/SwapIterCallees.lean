import Blanc.Lift.UniswapV4.PoolManager.SwapIterKit
import Blanc.CL.Swap
import Blanc.CL.Principal

/-!
# Slice 3 (`swap`), the iteration: the small callees on the bytes

`c161` (`LiquidityMath.addDelta`), `c124` (checked `uint256` addition), `c173` (checked `int256`
addition), `c184` (checked division) and `c185` (`SafeCast.toUint160`), each against its `Blanc/CL`
function.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits Jaune.WordRepresentation

/-- The `uint128` mask word. -/
abbrev mask128W : U256 :=
  Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]

theorem toNat_and_mask128 (x : U256) : (x.and mask128W).toNat = x.toNat % 2 ^ 128 := by
  rw [show mask128W = Nat.toU256 (2 ^ 128 - 1) by decide]
  exact toNat_and_lowMask x (by decide)

theorem toNat_and_mask160 (x : U256) : (x.and mask160W).toNat = x.toNat % 2 ^ 160 := by
  rw [show mask160W = Nat.toU256 (2 ^ 160 - 1) by decide]
  exact toNat_and_lowMask x (by decide)

/-- `SIGNEXTEND 15` (`int128`). -/
theorem toInt_sx15 (w : U256) :
    (U256.signextend (Bytes.toU256 [15]) w).toInt = (w.toInt).bmod (2 ^ 128) := by
  rw [U256.toInt_signextend, show (Bytes.toU256 [15]).toNat = 15 by decide]
  exact bmod_toNat_eq w (by decide)

theorem toNat_eq_toInt_of_nonneg {v : U256} (h : 0 ≤ v.toInt) : (v.toNat : Int) = v.toInt := by
  unfold U256.toInt at h ⊢
  have := U256.toNat_lt v
  split at h
  · rw [if_pos ‹_›]
  · omega

theorem toNat_ge_of_toInt_neg {v : U256} (h : v.toInt < 0) : 2 ^ 255 ≤ v.toNat := by
  unfold U256.toInt at h
  split at h <;> omega

theorem bmod128_bounds (x : Int) : -2 ^ 127 ≤ x.bmod (2 ^ 128) ∧ x.bmod (2 ^ 128) < 2 ^ 127 := by
  have h1 := Int.le_bmod (x := x) (m := 2 ^ 128) (by decide)
  have h2 := Int.bmod_lt (x := x) (m := 2 ^ 128) (by decide)
  norm_num only at h1 h2 ⊢
  omega

/-- **`LiquidityMath.addDelta` on the bytes** (`c161`): with the liquidity word `x` and the
`liquidityNet` word `y` on the stack, the callee returns `addDelta(uint128(x), int128(y))` and
reverts where `Blanc/CL` reverts. -/
theorem c161_spec {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {P : Frame.Run.Node → Prop}
    {ctx : CallContext} {x y retA : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_456e_c161 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: y :: retA :: rest) (hm : nd.start.state.memory.ByteEq mem) :
    SpineSeg P
      (fun mid => ∃ r : U256,
        Blanc.CL.LiquidityMath.addDelta (x.toNat % 2 ^ 128) ((y.toInt).bmod (2 ^ 128)) =
          some r.toNat ∧
        mid.start.state.stack = r :: rest ∧ mid.start.state.memory.ByteEq mem)
      nd endN := by
  dsimp only [t_456e_c161] at hs
  step_cps_all
  apply cps_branch hs hc hst hm
  · intro nx hz hs hc hst hm
    dsimp only [t_4591_c161] at hs
    norm_stack hst
    apply cps_ret hs hst hm
    intro mid _ _ hst' hm'
    refine ⟨_, ?_, hst', hm'⟩
    generalize hv : x.and mask128W + (Bytes.toU256 [15]).signextend y = v at hz
    have hlt : v.toNat < 2 ^ 128 := by
      have h0 : (v >>> (Bytes.toU256 [128]).toNat).toNat = 0 := by rw [hz]; rfl
      rw [U256.toNat_shiftRight, show (Bytes.toU256 [128]).toNat = 128 by decide,
        Nat.shiftRight_eq_div_pow] at h0
      have := Nat.div_eq_zero_iff.mp h0
      omega
    have hti : v.toInt = (x.toNat % 2 ^ 128 : Nat) + (y.toInt).bmod (2 ^ 128) := by
      rw [← hv, U256.toInt_add, toInt_sx15, toInt_of_toNat_lt (by rw [toNat_and_mask128]; omega),
        toNat_and_mask128]
      have hb := bmod128_bounds y.toInt
      have h3 : x.toNat % 2 ^ 128 < 2 ^ 128 := Nat.mod_lt _ (by decide)
      norm_num only at hb h3
      exact bmod_eq_self (k := 256) (by decide) (by push_cast; norm_num only; omega)
        (by push_cast; norm_num only; omega)
    have hv' : v.toInt = (v.toNat : Int) := toInt_of_toNat_lt (by omega)
    unfold Blanc.CL.LiquidityMath.addDelta
    rw [← hti, hv', if_pos (by omega)]
    rfl
  · intro nx _ hs _ _ _
    exact spineSeg_noSStore_alwaysHalts (by decide +kernel) (by decide) hs

theorem toNat_mask128_and (x : U256) : (mask128W.and x).toNat = x.toNat % 2 ^ 128 := by
  rw [U256.toNat_and, Nat.land_comm, ← U256.toNat_and, toNat_and_mask128]

theorem toNat_mask160_and (x : U256) : (mask160W.and x).toNat = x.toNat % 2 ^ 160 := by
  rw [U256.toNat_and, Nat.land_comm, ← U256.toNat_and, toNat_and_mask160]

theorem and_mask160_of_lt {x : U256} (h : x.toNat < 2 ^ 160) : x.and mask160W = x :=
  U256.toNat_inj _ _ (by rw [toNat_and_mask160, Nat.mod_eq_of_lt h])

theorem and_mask128_of_lt {x : U256} (h : x.toNat < 2 ^ 128) : x.and mask128W = x :=
  U256.toNat_inj _ _ (by rw [toNat_and_mask128, Nat.mod_eq_of_lt h])

theorem eqCheck_zero_eqCheck {x y : U256} : (Bytes.toU256 []).eqCheck (x.eqCheck y) = 0 ↔ x = y := by
  rw [eqCheck_zero_left]
  by_cases h : x = y
  · have : x.eqCheck y ≠ 0 := U256.eqCheck_ne_zero_iff.mpr h
    rw [if_neg this]; exact ⟨fun _ => h, fun _ => rfl⟩
  · have : x.eqCheck y = 0 := U256.eqCheck_eq_zero_iff.mpr h
    rw [if_pos this]; exact ⟨fun h' => absurd h' (by decide), fun h' => absurd h' h⟩

/-- `wrapI 24` of an `int24`-sign-extended word reads its signed value modulo `2^24`. -/
theorem wrapI24_sx2 (X : U256) :
    Blanc.CL.wrapI 24 (U256.signextend (Bytes.toU256 [2]) X).toNat = (X.toInt).bmod (2 ^ 24) := by
  rw [wrapI_eq_bmod (by decide), bmod_toNat_eq _ (by decide), toInt_sx2, Int.bmod_bmod]

theorem U256.sub_eq_zero_iff' {x y : U256} : x - y = 0 ↔ x = y := by
  constructor
  · intro h
    have h1 : encode x - encode y = 0 := by rw [← encode_sub, h]; rfl
    have h2 : encode x = encode y := by
      have := congrArg (· + encode y) h1
      rw [BitVec.sub_add_cancel] at this
      rw [this]; exact BitVec.zero_add _
    apply U256.toNat_inj
    rw [← encode_toNat, h2, encode_toNat]
  · rintro rfl
    apply U256.toNat_inj
    rw [← encode_toNat, encode_sub, BitVec.sub_self]
    rfl

theorem toNat_add_lt (x y : U256) : (x + y).toNat = (x.toNat + y.toNat) % 2 ^ 256 := by
  rw [U256.toNat_add, Nat.lowBits_eq]

/-- **Checked `uint256` addition on the bytes** (`c124`). -/
theorem c124_spec {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {P : Frame.Run.Node → Prop}
    {ctx : CallContext} {x y retA : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_2ffa_c124 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: y :: retA :: rest) (hm : nd.start.state.memory.ByteEq mem) :
    SpineSeg P
      (fun mid => ∃ r : U256, Blanc.CL.checkedAddW x.toNat y.toNat = some r.toNat ∧
        mid.start.state.stack = r :: rest ∧ mid.start.state.memory.ByteEq mem)
      nd endN := by
  dsimp only [t_2ffa_c124] at hs
  step_cps_all
  apply cps_branch hs hc hst hm
  · intro nx hz hs hc hst hm
    dsimp only [t_3006_c124] at hs
    norm_stack hst
    apply cps_ret hs hst hm
    intro mid _ _ hst' hm'
    refine ⟨_, ?_, hst', hm'⟩
    have hle := U256.gtCheck_eq_zero_iff.mp hz
    rw [U256.lt_iff_toNat_lt_toNat, toNat_add_lt] at hle
    have hx := U256.toNat_lt x
    have hy := U256.toNat_lt y
    unfold Blanc.CL.checkedAddW
    have hlt : x.toNat + y.toNat < 2 ^ 256 := by
      by_contra h
      apply hle
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [if_pos hlt, toNat_add_lt, Nat.mod_eq_of_lt hlt]
  · intro nx _ hs _ _ _
    exact spineSeg_noSStore_alwaysHalts (by decide +kernel) (by decide) hs

/-- **Checked division on the bytes** (`c184`): `x / y`, reverting (`Panic(0x12)`) on `y = 0`. -/
theorem c184_spec {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {P : Frame.Run.Node → Prop}
    {ctx : CallContext} {x y retA : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_4922_c184 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: y :: retA :: rest) (hm : nd.start.state.memory.ByteEq mem) :
    SpineSeg P
      (fun mid => ∃ r : U256, Blanc.CL.solDiv x.toNat y.toNat = some r.toNat ∧
        mid.start.state.stack = r :: rest ∧ mid.start.state.memory.ByteEq mem)
      nd endN := by
  dsimp only [t_4922_c184] at hs
  step_cps_all
  apply cps_branch hs hc hst hm
  · intro nx hz hs hc hst hm
    dsimp only [t_4929_c184] at hs
    step_cps_all
    norm_stack hst
    apply cps_ret hs hst hm
    intro mid _ _ hst' hm'
    refine ⟨_, ?_, hst', hm'⟩
    have hy : y ≠ 0 := U256.eqCheck_eq_zero_iff.mp hz
    have hy' : y.toNat ≠ 0 := fun h => hy (U256.toNat_inj _ _ (by rw [h]; rfl))
    unfold Blanc.CL.solDiv
    rw [if_neg hy', U256.toNat_div hy]
  · intro nx _ hs _ _ _
    exact spineSeg_noSStore_alwaysHalts (by decide +kernel) (by decide) hs

/-- **`SafeCast.toUint160` on the bytes** (`c185`). -/
theorem c185_spec {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {P : Frame.Run.Node → Prop}
    {ctx : CallContext} {x retA : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_5d9b_c185 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: retA :: rest) (hm : nd.start.state.memory.ByteEq mem) :
    SpineSeg P
      (fun mid => ∃ r : U256, Blanc.CL.toUint160 x.toNat = some r.toNat ∧
        mid.start.state.stack = r :: rest ∧ mid.start.state.memory.ByteEq mem)
      nd endN := by
  dsimp only [t_5d9b_c185] at hs
  step_cps_all
  apply cps_branch hs hc hst hm
  · intro nx hz hs hc hst hm
    dsimp only [t_5dbb_c185] at hs
    norm_stack hst
    apply cps_ret hs hst hm
    intro mid _ _ hst' hm'
    refine ⟨_, ?_, hst', hm'⟩
    have he : x.and mask160W = x := by
      have h1 : encode (x.and mask160W) - encode x = 0 := by
        rw [← encode_sub, hz]; rfl
      have h2 : encode (x.and mask160W) = encode x := by
        have := congrArg (· + encode x) h1
        rw [BitVec.sub_add_cancel] at this
        rw [this]; exact BitVec.zero_add _
      apply U256.toNat_inj
      rw [← encode_toNat, h2, encode_toNat]
    unfold Blanc.CL.toUint160
    have hlt : x.toNat < 2 ^ 160 := by
      have h := toNat_and_mask160 x
      rw [he] at h
      rw [h]; exact Nat.mod_lt _ (by decide)
    rw [if_pos hlt, he]
  · intro nx _ hs _ _ _
    exact spineSeg_noSStore_alwaysHalts (by decide +kernel) (by decide) hs

theorem sgtCheck_eq (x y : U256) : U256.sgtCheck x y = if y.toInt < x.toInt then 1 else 0 := by
  by_cases h : y.toInt < x.toInt
  · rw [if_pos h]
    unfold U256.sgtCheck
    rw [if_pos (U256.signedGt_iff_toInt_lt.mpr h)]
  · rw [if_neg h]
    exact U256.sgtCheck_eq_zero_iff.mpr h

/-- `bmod 2^256` of a sum of two `int256` values, by the side it wraps. -/
theorem bmod256_add {X Y : Int} (hx1 : -2 ^ 255 ≤ X) (hx2 : X < 2 ^ 255) (hy1 : -2 ^ 255 ≤ Y)
    (hy2 : Y < 2 ^ 255) :
    (X + Y).bmod (2 ^ 256) =
      if 2 ^ 255 ≤ X + Y then X + Y - 2 ^ 256 else if X + Y < -2 ^ 255 then X + Y + 2 ^ 256 else X + Y := by
  rw [Int.bmod_def]
  norm_num only at hx1 hx2 hy1 hy2 ⊢
  split_ifs <;> omega

/-- **Checked `int256` addition on the bytes** (`c173`): `x + y`, reverting (`Panic(0x11)`) on a
signed overflow. -/
theorem c173_spec {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {P : Frame.Run.Node → Prop}
    {ctx : CallContext} {x y retA : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_3b29_c173 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: y :: retA :: rest) (hm : nd.start.state.memory.ByteEq mem) :
    SpineSeg P
      (fun mid => ∃ r : U256, Blanc.CL.checkedI 256 (x.toInt + y.toInt) = some r.toInt ∧
        mid.start.state.stack = r :: rest ∧ mid.start.state.memory.ByteEq mem)
      nd endN := by
  dsimp only [t_3b29_c173] at hs
  step_cps_all
  apply cps_branch hs hc hst hm
  · intro nx hz hs hc hst hm
    dsimp only [t_3b43_c173] at hs
    norm_stack hst
    apply cps_ret hs hst hm
    intro mid _ _ hst' hm'
    refine ⟨_, ?_, hst', hm'⟩
    have hx1 := U256.le_toInt x
    have hx2 := U256.toInt_lt x
    have hy1 := U256.le_toInt y
    have hy2 := U256.toInt_lt y
    have hS := bmod256_add hx1 hx2 hy1 hy2
    rw [← U256.toInt_add] at hS
    rw [sltCheck_eq, sltCheck_eq, toInt_zero] at hz
    unfold Blanc.CL.checkedI Blanc.CL.InI
    rw [U256.toInt_add, bmod256_add hx1 hx2 hy1 hy2]
    rw [hS] at hz
    norm_num only at hx1 hx2 hy1 hy2 hz ⊢
    split_ifs at hz ⊢ <;> first | rfl | (exfalso; omega) | (revert hz; decide)
  · intro nx _ hs _ _ _
    exact spineSeg_noSStore_alwaysHalts (by decide +kernel) (by decide) hs

end Blanc.Lift.UniswapV4.PoolManager

import Blanc.Lift.UniswapV4.PoolManager.HookBoundarySlice
import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityHelpers

/-!
# The words of the after-liquidity hook packet

`c198` (`encodeAfterAddLiquidity`, shared by the add and the remove encoders) writes the masked
caller at `dst`, the key at `dst + 0x20 .. dst + 0xc0`, the parameters (`c204`) at
`dst + 0xc0 .. dst + 0x140` and the caller's delta (`c206`) at `dst + 0x140`, then the fees and
the hook data above it (`c44`). The specifications here sit beside `c198_encode_afterAdd_spec`,
`c204_spec` and `c206_spec` and add what those leave out: the words a later reader of the packet
needs.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

/-- A returning outcome's postcondition weakens along an implication. -/
theorem ReturnsPred.mono {P Q : Frame.State → Prop} {o : Outcome}
    (h : ReturnsPred P o) (f : ∀ s, P s → Q s) : ReturnsPred Q o := by
  cases o with
  | returned s => exact f s h
  | halted e => cases e <;> exact h

/-- `c44` (`copyCalldataBytesAndPad`) as `c44_calldatacopy_abi_spec` states it, for any encoding
that ends below `2 ^ 128`: the pointer sums only must not wrap. -/
theorem c44_calldatacopy_abi_spec_wide {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {off len dPtr retAddr : U256} {rest : List U256} {mem : Memory} {w0 : World} {o : Outcome}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_306c_c44 o)
    (hst : s.stack = off :: len :: dPtr :: retAddr :: rest) (hm : s.memory.ByteEq mem)
    (hw : s.world = w0) (hd_lt : dPtr.toNat + 0x40 + len.toNat < 2 ^ 128) :
    ReturnsPred (fun s' =>
      ∃ endPtr : U256,
        s'.stack = endPtr :: rest ∧
        dPtr.toNat + 0x20 ≤ endPtr.toNat ∧
        endPtr.toNat ≤ dPtr.toNat + 0x40 + len.toNat ∧
        (∀ j, j < dPtr.toNat → s'.memory.byteAt j = mem.byteAt j) ∧
        s'.world = w0) o := by
  dsimp only [t_306c_c44] at hs
  step_hook_all
  norm_stack_runp hst
  apply runp_ret hs hst hm hw
  intro sf hstf hmf hwf
  have h1f : Bytes.toU256 [0x1f] = Nat.toU256 0x1f := by decide
  have h20 : Bytes.toU256 [0x20] = Nat.toU256 0x20 := by decide
  have halign : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0] = Nat.toU256 (2 ^ 256 - 32) := by
    decide
  have hpow : (2 : Nat) ^ 128 < 2 ^ 256 := by decide
  have hr : ((len + Nat.toU256 0x1f) &&& Nat.toU256 (2 ^ 256 - 32)).toNat ≤ len.toNat + 0x1f :=
    toNat_round32_lt (by omega)
  have hlt_add1 : ((len + Nat.toU256 0x1f) &&& Nat.toU256 (2 ^ 256 - 32)).toNat + dPtr.toNat < 2 ^ 256 := by
    omega
  have hend :
      ((((len + Nat.toU256 0x1f) &&& Nat.toU256 (2 ^ 256 - 32)) + dPtr) + Nat.toU256 0x20).toNat =
        ((len + Nat.toU256 0x1f) &&& Nat.toU256 (2 ^ 256 - 32)).toNat + dPtr.toNat + 0x20 := by
    have h1 : (((len + Nat.toU256 0x1f) &&& Nat.toU256 (2 ^ 256 - 32)) + dPtr).toNat =
        ((len + Nat.toU256 0x1f) &&& Nat.toU256 (2 ^ 256 - 32)).toNat + dPtr.toNat := by
      rw [U256.toNat_add, Nat.lowBits_eq_of_lt hlt_add1]
    rw [U256.toNat_add_toU256_of_lt (by rw [h1]; omega), h1]
  have hd20 : (dPtr + Bytes.toU256 [0x20]).toNat = dPtr.toNat + 0x20 := by
    rw [h20, U256.toNat_add_toU256_of_lt (by omega)]
  have hd20len : ((dPtr + len) + Bytes.toU256 [0x20]).toNat = dPtr.toNat + len.toNat + 0x20 := by
    have hdl : (dPtr + len).toNat = dPtr.toNat + len.toNat := by
      rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by omega)]
    rw [h20, U256.toNat_add_toU256_of_lt (by rw [hdl]; omega), hdl]
  rw [h1f, h20, halign, show ∀ a b : U256, a.and b = a &&& b from fun _ _ => rfl] at hstf
  refine ⟨_, hstf, ?_, ?_, fun j hj => ?_, hwf⟩
  · rw [hend]; omega
  · rw [hend]; omega
  · rw [hmf j]
    exact (Memory.byteAt_write_of_lt (by rw [hd20len]; omega)).trans
      ((Memory.byteAt_write_of_lt (by rw [hd20]; omega)).trans
        (Memory.byteAt_write_of_lt hj))

/-- `c206` keeps every byte below `dst + 0x140` and leaves `totalDelta` at `dst + 0x140`. -/
theorem c206_words_spec {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {totalDelta feesAccrued dst offset hdLen hdOff retAddr : U256} {rest : List U256}
    {mem : Memory} {w0 : World} {o : Outcome}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_3841_c206 o)
    (hst : s.stack = totalDelta :: feesAccrued :: dst :: offset :: hdLen :: hdOff :: retAddr :: rest)
    (hm : s.memory.ByteEq mem) (hw : s.world = w0)
    (hoff : offset = Bytes.toU256 [0x01, 0xa0])
    (hd_lt : dst.toNat + 0x1e0 + hdLen.toNat < 2 ^ 128) :
    ReturnsPred (fun s' =>
      ∃ endPtr : U256,
        s'.stack = endPtr :: rest ∧
        dst.toNat + 0x1c0 ≤ endPtr.toNat ∧
        endPtr.toNat ≤ dst.toNat + 0x1e0 + hdLen.toNat ∧
        (∀ j, j < dst.toNat + 0x140 → s'.memory.byteAt j = mem.byteAt j) ∧
        s'.memory.wordAt (dst.toNat + 0x140) = totalDelta ∧
        s'.world = w0) o := by
  dsimp only [t_3841_c206] at hs
  step_hook_all
  norm_stack_runp hst
  have hpow : (2 : Nat) ^ 128 < 2 ^ 256 := by decide
  have h140 : (Bytes.toU256 [0x01, 0x40]).toNat = 0x140 := by decide
  have h160 : (Bytes.toU256 [0x01, 0x60]).toNat = 0x160 := by decide
  have h180 : (Bytes.toU256 [0x01, 0x80]).toNat = 0x180 := by decide
  have h1a0 : (Bytes.toU256 [0x01, 0xa0]).toNat = 0x1a0 := by decide
  have hadd1a0 : (dst + offset).toNat = dst.toNat + 0x1a0 := by
    rw [hoff, U256.toNat_add, Nat.lowBits_eq_of_lt (by rw [h1a0]; omega), h1a0]
  have hle1 : (dst + Bytes.toU256 [0x01, 0x80]).toNat = dst.toNat + 0x180 := by
    rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by rw [h180]; omega), h180]
  have hle2 : (dst + Bytes.toU256 [0x01, 0x60]).toNat = dst.toNat + 0x160 := by
    rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by rw [h160]; omega), h160]
  have hle3 : (dst + Bytes.toU256 [0x01, 0x40]).toNat = dst.toNat + 0x140 := by
    rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by rw [h140]; omega), h140]
  rw [hle1, hle2, hle3] at hm
  apply runp_jump hs hst hm hw
  intro s g hg hs hst hm hw
  have hcert44 : cert.prog[44]? = some t_306c_c44 := rfl
  rw [hcert44] at hg
  obtain ⟨rfl⟩ := Option.some.inj hg
  have h44 := c44_calldatacopy_abi_spec_wide hs hst (Memory.ByteEq.refl _) hw (by rw [hadd1a0]; omega)
  exact h44.mono fun sf ⟨endPtr, hstf, hlo, hhi, hmem, hwf⟩ => by
    have hm_pre : ∀ j, j < dst.toNat + 0x140 → s.memory.byteAt j = mem.byteAt j := by
      intro j hj
      rw [hm j]
      exact (Memory.byteAt_write_of_lt (by omega)).trans
        ((Memory.byteAt_write_of_lt (by omega)).trans (Memory.byteAt_write_of_lt (by omega)))
    have word : s.memory.wordAt (dst.toNat + 0x140) = totalDelta := by
      rw [Memory.wordAt_eq_of_byteEq hm, Memory.wordAt_write_disjoint _ _ _ _ (.inr (by omega)),
        Memory.wordAt_write_disjoint _ _ _ _ (.inr (by omega)), Memory.wordAt_write_self]
    refine ⟨endPtr, hstf, by rw [hadd1a0] at hlo; omega, by rw [hadd1a0] at hhi; omega,
      fun j hj => (hmem j (by rw [hadd1a0]; omega)).trans (hm_pre j hj), ?_, hwf⟩
    rw [← word]
    exact Memory.wordAt_eq_of_agreeOn fun j _ hj => hmem j (by rw [hadd1a0]; omega)

/-- `c204` keeps every byte below `dst + 0xc0` and leaves `totalDelta` at `dst + 0x140`. -/
theorem c204_words_spec {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {paramsPtr totalDelta feesAccrued dst hdLen hdOff ret198 : U256} {rest : List U256}
    {mem : Memory} {w0 : World} {o : Outcome}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_3812_c204 o)
    (hst : s.stack = paramsPtr :: Bytes.toU256 [0x38, 0x41] :: totalDelta :: feesAccrued ::
      dst :: Bytes.toU256 [0x01, 0xa0] :: hdLen :: hdOff :: Bytes.toU256 [0x36, 0x4f] ::
      ret198 :: rest)
    (hm : s.memory.ByteEq mem) (hw : s.world = w0)
    (hd_lt : dst.toNat + 0x1e0 + hdLen.toNat < 2 ^ 128) :
    ReturnsPred (fun s' =>
      ∃ endPtr : U256,
        s'.stack = endPtr :: rest ∧
        dst.toNat + 0x1c0 ≤ endPtr.toNat ∧
        endPtr.toNat ≤ dst.toNat + 0x1e0 + hdLen.toNat ∧
        (∀ j, j < dst.toNat + 0xc0 → s'.memory.byteAt j = mem.byteAt j) ∧
        s'.memory.wordAt (dst.toNat + 0x140) = totalDelta ∧
        s'.world = w0) o := by
  dsimp only [t_3812_c204] at hs
  step_hook_all
  have hcert206 : cert.prog[206]? = some t_3841_c206 := rfl
  apply runp_callNext_ret hs hst hm hw
  · intro s₁ g o_k hg hst₁ hm₁ hw₁ hs₁
    rw [hcert206] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    have h206 := c206_words_spec hs₁ hst₁ (Memory.ByteEq.refl _) hw₁ rfl hd_lt
    exact h206.mono (Q := fun sf =>
      ∃ endPtr : U256,
        sf.stack = endPtr :: ret198 :: rest ∧
        dst.toNat + 0x1c0 ≤ endPtr.toNat ∧
        endPtr.toNat ≤ dst.toNat + 0x1e0 + hdLen.toNat ∧
        (∀ j, j < dst.toNat + 0xc0 → sf.memory.byteAt j = mem.byteAt j) ∧
        sf.memory.wordAt (dst.toNat + 0x140) = totalDelta ∧
        sf.world = w0) fun sf ⟨endPtr, hstf, hlo, hhi, hmem, hword, hwf⟩ => by
      have hpow : (2 : Nat) ^ 128 < 2 ^ 256 := by decide
      have hc0 : (Bytes.toU256 [0xc0]).toNat = 0xc0 := by decide
      have he0 : (Bytes.toU256 [0xe0]).toNat = 0xe0 := by decide
      have h100 : (Bytes.toU256 [0x01, 0x00]).toNat = 0x100 := by decide
      have h120 : (Bytes.toU256 [0x01, 0x20]).toNat = 0x120 := by decide
      have hle1 : (dst + Bytes.toU256 [0x01, 0x20]).toNat = dst.toNat + 0x120 := by
        rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by rw [h120]; omega), h120]
      have hle2 : (dst + Bytes.toU256 [0x01, 0x00]).toNat = dst.toNat + 0x100 := by
        rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by rw [h100]; omega), h100]
      have hle3 : (dst + Bytes.toU256 [0xe0]).toNat = dst.toNat + 0xe0 := by
        rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by rw [he0]; omega), he0]
      have hle4 : (dst + Bytes.toU256 [0xc0]).toNat = dst.toNat + 0xc0 := by
        rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by rw [hc0]; omega), hc0]
      refine ⟨endPtr, hstf, hlo, hhi, fun j hj => ?_, hword, hwf⟩
      rw [hmem j (by omega), hm₁ j]
      exact (Memory.byteAt_write_of_lt (by rw [hle1]; omega)).trans
        ((Memory.byteAt_write_of_lt (by rw [hle2]; omega)).trans
          ((Memory.byteAt_write_of_lt (by rw [hle3]; omega)).trans
            (Memory.byteAt_write_of_lt (by rw [hle4]; omega))))
  · intro s₁ s₂ _ _ _ ⟨endPtr, hst, hlo, hhi, hmem, hword, hw⟩ hs
    have hm : s₂.memory.ByteEq s₂.memory := Memory.ByteEq.refl _
    dsimp only [t_364f_c204] at hs
    step_hook_all
    norm_stack_runp hst
    apply runp_ret hs hst hm hw
    intro sf hstf hmf hwf
    exact ⟨endPtr, hstf, hlo, hhi, fun j hj => (hmf j).trans (hmem j hj),
      (Memory.wordAt_eq_of_byteEq hmf _).trans hword, hwf⟩

private theorem wordAt_write_lo {m : Memory} {i k : Nat} {x : U256} (h : i + 32 ≤ k) :
    (m.write k x.toBytes).wordAt i = m.wordAt i :=
  Memory.wordAt_write_disjoint _ _ _ _ (.inr h)

private theorem toNat_add_small {a : U256} {b : Nat} (k : U256) (hk : k.toNat = b)
    (h : a.toNat + b < 2 ^ 128) : (a + k).toNat = a.toNat + b := by
  have hpow : (2 : Nat) ^ 128 < 2 ^ 256 := by decide
  rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by omega), hk]

/-- **The words `c198` writes.** Beside `c198_encode_afterAdd_spec`: with the key record below
`dst`, the encoder leaves the masked caller at `dst`, the key's five words (the currencies and
the hook masked to 160 bits, the fee to 24 bits, the tick spacing sign-extended from 24 bits) at
`dst + 0x20 .. dst + 0xc0`, and `totalDelta` at `dst + 0x140`. -/
theorem c198_words_spec {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {dst caller keyPtr paramsPtr totalDelta feesAccrued hdOff hdLen retAddr : U256}
    {rest : List U256} {mem : Memory} {w0 : World} {o : Outcome}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_3793_c198 o)
    (hst : s.stack = dst :: caller :: keyPtr :: paramsPtr :: totalDelta :: feesAccrued ::
      hdOff :: hdLen :: retAddr :: rest)
    (hm : s.memory.ByteEq mem) (hw : s.world = w0)
    (hd_lt : dst.toNat + 0x1e0 + hdLen.toNat < 2 ^ 128) (hkey : keyPtr.toNat + 0xa0 ≤ dst.toNat) :
    ReturnsPred (fun s' =>
      ∃ endPtr : U256,
        s'.stack = endPtr :: rest ∧
        dst.toNat + 0x1c0 ≤ endPtr.toNat ∧
        endPtr.toNat ≤ dst.toNat + 0x1e0 + hdLen.toNat ∧
        (∀ j, j < dst.toNat → s'.memory.byteAt j = mem.byteAt j) ∧
        s'.memory.wordAt dst.toNat = caller.and (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]) ∧
        s'.memory.wordAt (dst.toNat + 0x20) = (mem.wordAt keyPtr.toNat).and (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]) ∧
        s'.memory.wordAt (dst.toNat + 0x40) = (mem.wordAt (keyPtr.toNat + 0x20)).and (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]) ∧
        s'.memory.wordAt (dst.toNat + 0x60) =
          (mem.wordAt (keyPtr.toNat + 0x40)).and (Bytes.toU256 [0xff, 0xff, 0xff]) ∧
        s'.memory.wordAt (dst.toNat + 0x80) = (Bytes.toU256 [2]).signextend (mem.wordAt (keyPtr.toNat + 0x60)) ∧
        s'.memory.wordAt (dst.toNat + 0xa0) = (mem.wordAt (keyPtr.toNat + 0x80)).and (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]) ∧
        s'.memory.wordAt (dst.toNat + 0x140) = totalDelta ∧
        s'.world = w0) o := by
  dsimp only [t_3793_c198] at hs
  step_hook_all
  norm_stack_runp hst
  apply runp_jump hs hst hm hw
  intro s g hg hs hst hm hw
  have hcert204 : cert.prog[204]? = some t_3812_c204 := rfl
  rw [hcert204] at hg
  obtain ⟨rfl⟩ := Option.some.inj hg
  have d20 : (dst + Bytes.toU256 [32]).toNat = dst.toNat + 0x20 :=
    toNat_add_small (b := 0x20) _ (by decide) (by omega)
  have d40 : (dst + Bytes.toU256 [32] + Bytes.toU256 [32]).toNat = dst.toNat + 0x40 := by
    rw [toNat_add_small (b := 0x20) _ (by decide) (by rw [d20]; omega), d20]
  have d60 : (dst + Bytes.toU256 [32] + Bytes.toU256 [64]).toNat = dst.toNat + 0x60 := by
    rw [toNat_add_small (b := 0x40) _ (by decide) (by rw [d20]; omega), d20]
  have d80 : (dst + Bytes.toU256 [32] + Bytes.toU256 [96]).toNat = dst.toNat + 0x80 := by
    rw [toNat_add_small (b := 0x60) _ (by decide) (by rw [d20]; omega), d20]
  have da0 : (dst + Bytes.toU256 [32] + Bytes.toU256 [128]).toNat = dst.toNat + 0xa0 := by
    rw [toNat_add_small (b := 0x80) _ (by decide) (by rw [d20]; omega), d20]
  have k20 : (keyPtr + Bytes.toU256 [32]).toNat = keyPtr.toNat + 0x20 :=
    toNat_add_small (b := 0x20) _ (by decide) (by omega)
  have k40 : (keyPtr + Bytes.toU256 [64]).toNat = keyPtr.toNat + 0x40 :=
    toNat_add_small (b := 0x40) _ (by decide) (by omega)
  have k60 : (keyPtr + Bytes.toU256 [96]).toNat = keyPtr.toNat + 0x60 :=
    toNat_add_small (b := 0x60) _ (by decide) (by omega)
  have k80 : (keyPtr + Bytes.toU256 [128]).toNat = keyPtr.toNat + 0x80 :=
    toNat_add_small (b := 0x80) _ (by decide) (by omega)
  rw [d20, d40, d60, d80, da0, k20, k40, k60, k80] at hm
  have kept : ∀ j, j < dst.toNat → s.memory.byteAt j = mem.byteAt j := by
    intro j hj
    rw [hm j]
    simp (disch := omega) only [Memory.byteAt_write_of_lt]
  have h204 := c204_words_spec hs hst (Memory.ByteEq.refl _) hw hd_lt
  exact h204.mono fun sf ⟨endPtr, hstf, hlo, hhi, hmem, hword, hwf⟩ => by
    have at_ (k : Nat) (hk : k + 32 ≤ dst.toNat + 0xc0) : sf.memory.wordAt k = s.memory.wordAt k :=
      Memory.wordAt_eq_of_agreeOn fun j _ hj => hmem j (by omega)
    refine ⟨endPtr, hstf, hlo, hhi, fun j hj => (hmem j (by omega)).trans (kept j hj), ?_, ?_, ?_, ?_, ?_, ?_,
      hword, hwf⟩
    · rw [at_ _ (by omega)]
      have w := Memory.wordAt_eq_of_byteEq hm dst.toNat
      simp (disch := omega) only [wordAt_write_lo, Memory.wordAt_write_self] at w
      exact w
    · rw [at_ _ (by omega)]
      have w := Memory.wordAt_eq_of_byteEq hm (dst.toNat + 0x20)
      simp (disch := omega) only [wordAt_write_lo, Memory.wordAt_write_self] at w
      exact w
    · rw [at_ _ (by omega)]
      have w := Memory.wordAt_eq_of_byteEq hm (dst.toNat + 0x40)
      simp (disch := omega) only [wordAt_write_lo, Memory.wordAt_write_self] at w
      exact w
    · rw [at_ _ (by omega)]
      have w := Memory.wordAt_eq_of_byteEq hm (dst.toNat + 0x60)
      simp (disch := omega) only [wordAt_write_lo, Memory.wordAt_write_self] at w
      exact w
    · rw [at_ _ (by omega)]
      have w := Memory.wordAt_eq_of_byteEq hm (dst.toNat + 0x80)
      simp (disch := omega) only [wordAt_write_lo, Memory.wordAt_write_self] at w
      exact w
    · rw [at_ _ (by omega)]
      have w := Memory.wordAt_eq_of_byteEq hm (dst.toNat + 0xa0)
      simp (disch := omega) only [wordAt_write_lo, Memory.wordAt_write_self] at w
      exact w

end Blanc.Lift.UniswapV4.PoolManager

import Blanc.Lift.UniswapV4.PoolManager.SwapEntry

/-!
# Pool.swap entry guards

The exact-output guard and the zero-amount return precede the direction-specific
price-limit checks on a returning execution of the deployed PoolManager.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits Blanc.CL

/-- Executions that continue past the fee guard satisfy the model's exact-output
condition, with the amount read as a signed word. -/
theorem swapExactOutGuard_spec [origin : SpineOrigin] {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {fee price ret params remaining calculated ptr : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_4a07_c85 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = fee :: price :: ret :: params :: remaining :: calculated :: ptr :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunSpine cert nx t_4a1a_c86 endN → nx.start.context = ctx →
      nx.start.state.stack = ptr :: fee :: price :: ret :: params :: remaining :: calculated :: fee :: rest →
      nx.start.state.memory.ByteEq M → nx.start.state.world = W →
      ¬ (SwapMath.maxSwapFee ≤ (fee.and (Bytes.toU256 [255,255,255])).toNat ∧
        0 < (M.wordAt params.toNat).toInt) → SpineSegAt P Q nx endN) :
    SpineSegAt P Q nd endN := by
  dsimp only [t_4a07_c85] at hs
  step_w_all
  norm_stack hst
  apply cpsW_branch hs hc hst hm hw
  · intro nx hz hs hc hst hm hw
    have hl := U256.ltCheck_ne_zero_iff.mp (U256.eqCheck_eq_zero_iff.mp hz)
    rw [U256.lt_iff_toNat_lt_toNat, show (Bytes.toU256 [15,66,64]).toNat = SwapMath.maxSwapFee by decide] at hl
    exact k nx hs hc hst hm hw (fun h => (Nat.not_le_of_gt hl) h.1)
  · intro nx _ hs hc hst hm hw
    dsimp only [t_569a_c85] at hs
    step_w_all
    apply cpsW_branchTo hs hc hst hm hw
    · intro nx _ hs _ _ _ _
      exact SpineSegAt.of_at fun _ => spineSeg_noSStore_alwaysHalts (by decide +kernel) (by decide) hs
    · intro nx g hn hg hs hc hst hm hw
      rw [show cert.prog[86]? = some t_4a1a_c86 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      have ha := U256.sgtCheck_eq_zero_iff.mp (U256.eqCheck_ne_zero_iff.mp hn)
      exact k nx hs hc hst hm hw (fun h => ha h.2)

/-- Zero input returns the allocated result and fee, and zero protocol amount and
balance delta. Nonzero input proceeds to the direction-specific price guard. -/
theorem swapAmountGuard_spec [origin : SpineOrigin] {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {ptr fee price ret params remaining calculated pf protocol dir slot base : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_4a1a_c86 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = ptr :: fee :: price :: ret :: params :: remaining :: calculated :: fee ::
      pf :: protocol :: dir :: slot :: base :: ptr :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (kZero : ∀ nx, endN = some nx → nx.start.context = ctx →
      nx.start.state.stack = ptr :: fee :: 0 :: 0 :: rest →
      nx.start.state.memory.ByteEq M → nx.start.state.world = W → M.wordAt params.toNat = 0 → Q nx)
    (kNonzero : ∀ nx, SFunc.RunSpine cert nx t_4a22_c86 endN → nx.start.context = ctx →
      nx.start.state.stack = ptr :: fee :: price :: ret :: params :: remaining :: calculated :: fee ::
        pf :: protocol :: dir :: slot :: base :: ptr :: rest →
      nx.start.state.memory.ByteEq M → nx.start.state.world = W →
      M.wordAt params.toNat ≠ 0 → SpineSegAt P Q nx endN) :
    SpineSegAt P Q nd endN := by
  dsimp only [t_4a1a_c86] at hs
  step_w_all
  apply cpsW_branch hs hc hst hm hw
  · intro nx hz hs hc hst hm hw
    exact kNonzero nx hs hc hst hm hw (U256.eqCheck_eq_zero_iff.mp hz)
  · intro nx hn hs hc hst hm hw
    have hz := U256.eqCheck_ne_zero_iff.mp hn
    dsimp only [t_5684_c86] at hs
    step_w_all
    norm_stack hst
    apply SpineSegAt.of_at
    intro _
    apply cps_ret hs hst hm
    intro nx he hctx hstk hmem
    subst endN
    exact kZero nx rfl (hctx.trans hc) hstk hmem
      ((hs.world_eq_of_tree entriesNoWorldWrite_ok rfl).trans hw) hz


/-- Both price-limit comparisons are strict on a swap reaching the step allocator. -/
theorem swapPriceGuard_spec [origin : SpineOrigin] {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {ptr fee price ret params remaining calculated pf protocol dir slot base : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_4a22_c86 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = ptr :: fee :: price :: ret :: params :: remaining :: calculated :: fee ::
      pf :: protocol :: dir :: slot :: base :: ptr :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunSpine cert nx t_4a75_c87 endN → nx.start.context = ctx →
      nx.start.state.stack = ret :: params :: remaining :: calculated :: fee :: pf :: protocol :: dir ::
        slot :: base :: ptr :: rest → nx.start.state.memory.ByteEq M → nx.start.state.world = W →
      let limit := ((M.wordAt (params + Bytes.toU256 [96]).toNat).and mask160W).toNat
      (if dir = 0 then TickMath.minSqrtPrice < limit ∧ limit < price.toNat
        else price.toNat < limit ∧ limit < TickMath.maxSqrtPrice) → SpineSegAt P Q nx endN) :
    SpineSegAt P Q nd endN := by
  dsimp only [t_4a22_c86] at hs
  step_w_all
  apply cpsW_branch hs hc hst hm hw
  · intro nx hd hs hc hst hm hw
    dsimp only [t_4a29_c86] at hs
    step_w_all
    norm_stack hst
    apply cpsW_branchTo hs hc hst hm hw
    · intro nx hz hs hc hst hm hw
      have hp := U256.lt_iff_toNat_lt_toNat.mp (U256.ltCheck_ne_zero_iff.mp (U256.eqCheck_eq_zero_iff.mp hz))
      dsimp only [t_4a4e_c86] at hs
      step_w_all
      apply cpsW_branchTo hs hc hst hm hw
      · intro nx hz hs hc hst hm hw
        have hb := U256.lt_iff_toNat_lt_toNat.mp (U256.gtCheck_ne_zero_iff.mp (U256.eqCheck_eq_zero_iff.mp hz))
        dsimp only [t_4a74_c86] at hs
        step_w
        refine k nx hs hc hst hm hw ?_
        rw [ite_eq_left hd]
        rw [show mask160W.and (M.wordAt (params + Bytes.toU256 [96]).toNat) =
          (M.wordAt (params + Bytes.toU256 [96]).toNat).and mask160W from U256.and_comm _ _] at hb
        exact ⟨hb, hp⟩
      · intro nx g _ hg hs _ _ _ _
        rw [show cert.prog[116]? = some t_55c2_c116 from rfl] at hg
        obtain ⟨rfl⟩ := Option.some.inj hg
        exact SpineSegAt.of_at fun _ => spineSeg_noSStore_alwaysHalts (by decide +kernel) (by decide) hs
    · intro nx g _ hg hs _ _ _ _
      rw [show cert.prog[117]? = some t_55ed_c117 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      exact SpineSegAt.of_at fun _ => spineSeg_noSStore_alwaysHalts (by decide +kernel) (by decide) hs
  · intro nx hd hs hc hst hm hw
    dsimp only [t_5624_c86] at hs
    step_w_all
    norm_stack hst
    apply cpsW_branchTo hs hc hst hm hw
    · intro nx hz hs hc hst hm hw
      have hp := U256.lt_iff_toNat_lt_toNat.mp (U256.gtCheck_ne_zero_iff.mp (U256.eqCheck_eq_zero_iff.mp hz))
      dsimp only [t_564a_c86] at hs
      step_w_all
      apply cpsW_branchTo hs hc hst hm hw
      · intro nx hz hs hc hst hm hw
        have hb := U256.lt_iff_toNat_lt_toNat.mp (U256.ltCheck_ne_zero_iff.mp (U256.eqCheck_eq_zero_iff.mp hz))
        dsimp only [t_567f_c86] at hs
        step_w_all
        apply cpsW_jump hs hc hst hm hw
        intro nx g hg hs hc hst hm hw
        rw [show cert.prog[87]? = some t_4a75_c87 from rfl] at hg
        obtain ⟨rfl⟩ := Option.some.inj hg
        refine k nx hs hc hst hm hw ?_
        rw [ite_eq_right hd]
        rw [show mask160W.and (M.wordAt (params + Bytes.toU256 [96]).toNat) =
          (M.wordAt (params + Bytes.toU256 [96]).toNat).and mask160W from U256.and_comm _ _] at hb
        exact ⟨hp, hb⟩
      · intro nx g _ hg hs _ _ _ _
        rw [show cert.prog[116]? = some t_55c2_c116 from rfl] at hg
        obtain ⟨rfl⟩ := Option.some.inj hg
        exact SpineSegAt.of_at fun _ => spineSeg_noSStore_alwaysHalts (by decide +kernel) (by decide) hs
    · intro nx g _ hg hs _ _ _ _
      rw [show cert.prog[117]? = some t_55ed_c117 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      exact SpineSegAt.of_at fun _ => spineSeg_noSStore_alwaysHalts (by decide +kernel) (by decide) hs


/-- The step allocator advances the free pointer by eight words and clears its
first seven words. The last word receives the directional global fee growth. -/
def swapStepClear (M : Memory) (stepPtr : U256) : Memory :=
  let z := (0 : U256).toBytes
  let m := M.write 64 (stepPtr + Bytes.toU256 [1,0]).toBytes
  let m := m.write stepPtr.toNat z
  let m := m.write (stepPtr + Bytes.toU256 [32]).toNat z
  let m := m.write (stepPtr + Bytes.toU256 [64]).toNat z
  let m := m.write (stepPtr + Bytes.toU256 [96]).toNat z
  let m := m.write (stepPtr + Bytes.toU256 [128]).toNat z
  let m := m.write (stepPtr + Bytes.toU256 [160]).toNat z
  m.write (stepPtr + Bytes.toU256 [192]).toNat z

/-- Successful step allocation reaches the loop header with the exact frame
and all eight memory words initialized, in either direction. -/
theorem swapStepAlloc_spec [origin : SpineOrigin] {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {ret params remaining calculated fee pf protocol dir slot base ptr stepPtr : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_4a75_c87 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = ret :: params :: remaining :: calculated :: fee :: pf :: protocol ::
      dir :: slot :: base :: ptr :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (hf : M.wordAt 64 = stepPtr)
    (k : ∀ nx, SFunc.RunSpine cert nx t_4ad3_c190 endN → nx.start.context = ctx →
      nx.start.state.stack = remaining :: ret :: params :: calculated :: slot :: fee :: pf ::
        protocol :: dir :: stepPtr :: base :: ptr :: rest →
      let growth := sget W ctx.recipient (if dir = 0 then base + 1 else base + 2)
      nx.start.state.memory.ByteEq ((swapStepClear M stepPtr).write
        (stepPtr + Bytes.toU256 [224]).toNat growth.toBytes) →
      nx.start.state.world = W → stepPtr.toNat + 256 < 2^64 → SpineSegAt P Q nx endN) :
    SpineSegAt P Q nd endN := by
  dsimp only [t_4a75_c87] at hs
  step_w_all
  norm_stack hst
  rw [show (Bytes.toU256 [64]).toNat = 64 by decide, hf] at hst
  apply cpsW_branch hs hc hst hm hw
  · intro nx hz hs hc hst hm hw
    obtain ⟨hgt,hlt⟩ := u256_or_eq_zero_iff.mp hz
    have hlo := toNat_le_of_ltCheck_eq_zero hlt
    have hhi := toNat_lt_64_of_gtCheck_max64_eq_zero hgt
    have hb : stepPtr.toNat + 256 < 2^64 := by
      change stepPtr.toNat ≤ (stepPtr + Nat.toU256 256).toNat at hlo
      change (stepPtr + Nat.toU256 256).toNat < 2^64 at hhi
      rw [toNat_add_toU256 _ (by decide)] at hlo hhi
      have := U256.toNat_lt stepPtr
      omega
    dsimp only [t_4a92_c87] at hs
    step_w_all
    change Memory.ByteEq _ (swapStepClear M stepPtr) at hm
    apply cpsW_branch hs hc hst hm hw
    · intro nx hz hs hc hst hm hw
      have hd : dir = 0 := by
        have he := U256.eqCheck_eq_zero_iff.mp hz
        exact U256.eqCheck_ne_zero_iff.mp (Ne.symm he)
      dsimp only [t_4ac4_c87] at hs
      iterate 8 step_w
      norm_stack hst
      dsimp only [t_4acd_c88] at hs
      iterate 5 step_w
      refine k nx hs hc hst ?_ hw hb
      rw [ite_eq_left hd]
      exact hm
    · intro nx hn hs hc hst hm hw
      have hd : dir ≠ 0 := by
        intro h
        apply hn
        rw [h]
        decide
      dsimp only [t_55b4_c87] at hs
      step_w_all
      norm_stack hst
      apply cpsW_jump hs hc hst hm hw
      intro nx g hg hs hc hst hm hw
      rw [show cert.prog[88]? = some t_4acd_c88 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      dsimp only [t_4acd_c88] at hs
      iterate 5 step_w
      refine k nx hs hc hst ?_ hw hb
      rw [ite_eq_right hd]
      exact hm
  · intro nx _ hs _ _ _ _
    exact SpineSegAt.of_at fun _ => spineSeg_noSStore_alwaysHalts (by decide +kernel) (by decide) hs

end Blanc.Lift.UniswapV4.PoolManager

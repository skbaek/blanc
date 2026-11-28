import Blanc.Lift.UniswapV4.PoolManager.SwapLoopRun

/-!
# Pool.swap exit fields and balance delta

The packed slot0 word carries the loop's price and tick and preserves both fee fields.
At the end of the swap, the sign and direction choose the order of two signed casts.
On a returning path both casts succeed, the caller gets their packed delta, and
memory and world are preserved.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits Jaune.WordRepresentation Blanc.CL

/-! ### `c160` (`SafeCast.toInt128(int256)`) in `EntryRule1` form -/

theorem c160_spec {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {P : Frame.Run.Node → Prop}
    {ctx : CallContext} {x retA : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_3785_c160 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: retA :: rest) (hm : nd.start.state.memory.ByteEq mem) :
    SpineSeg P
      (fun mid => ∃ r : U256,
        (r = x ∧ Blanc.CL.toInt128 x.toInt = some x.toInt) ∧
        mid.start.state.stack = r :: rest ∧ mid.start.state.memory.ByteEq mem)
      nd endN := by
  dsimp only [t_3785_c160] at hs
  step_cps_all
  apply cps_branch hs hc hst hm
  · intro nx hz hs hc hst hm
    have hse : U256.signextend (Bytes.toU256 [15]) x = x := U256.sub_eq_zero_iff'.mp hz
    dsimp only [t_3792_c160] at hs
    norm_stack hst
    apply cps_ret hs hst hm
    intro mid _ _ hst' hm'
    rw [hse] at hst'
    have hbd := bmod128_bounds x.toInt
    have hxi : x.toInt = (x.toInt).bmod (2 ^ 128) := by
      conv_lhs => rw [← hse]
      exact toInt_sx15 x
    have hini : InI 128 x.toInt := by
      unfold InI
      rw [hxi]
      norm_num only at hbd ⊢
      exact hbd
    refine ⟨x, ⟨rfl, ?_⟩, hst', hm'⟩
    unfold Blanc.CL.toInt128
    rw [ite_eq_left hini]
  · intro nx _ hs _ _ _
    exact spineSeg_noSStore_alwaysHalts (by decide +kernel) (by decide) hs

theorem c160_rule :
    EntryRule1 t_3785_c160 (fun _ => True)
      (fun x r => r = x ∧ Blanc.CL.toInt128 x.toInt = some x.toInt) :=
  fun _ _ _ _ _ _ _ _ hs hst hm => c160_spec hs rfl hst hm

/-! ### The fields written to slot0 -/

private abbrev tickMaskW : U256 :=
  Bytes.toU256 [0xff, 0xff, 0xff, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private abbrev slot0HiMaskW : U256 :=
  Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private theorem encode_tickMaskW :
    encode tickMaskW = BitVec.ofNat 256 (2 ^ 184 - 2 ^ 160) := by
  decide +kernel

private theorem encode_slot0HiMaskW :
    encode slot0HiMaskW = BitVec.ofNat 256 (2 ^ 256 - 2 ^ 184) := by
  decide +kernel

private theorem encode_mask160W :
    encode mask160W = BitVec.ofNat 256 (2 ^ 160 - 1) := by
  decide +kernel

private theorem getLsbD_mask160 (i : Nat) :
    (encode mask160W).getLsbD i = decide (i < 160) := by
  have hi : ∀ k < 256, ((BitVec.ofNat 256 (2 ^ 160 - 1)).getLsbD k = decide (k < 160)) := by
    decide +kernel
  by_cases h : i < 256
  · rw [encode_mask160W, hi i h]
  · rw [BitVec.getLsbD_of_ge _ _ (by omega), decide_eq_false (by omega)]

private theorem getLsbD_tickMask (i : Nat) :
    (encode tickMaskW).getLsbD i = (decide (160 ≤ i) && decide (i < 184)) := by
  have hi : ∀ k < 256,
      ((BitVec.ofNat 256 (2 ^ 184 - 2 ^ 160)).getLsbD k = (decide (160 ≤ k) && decide (k < 184))) := by
    decide +kernel
  by_cases h : i < 256
  · rw [encode_tickMaskW, hi i h]
  · rw [BitVec.getLsbD_of_ge _ _ (by omega), decide_eq_false (show ¬ i < 184 by omega), Bool.and_false]

private theorem getLsbD_slot0HiMask (i : Nat) :
    (encode slot0HiMaskW).getLsbD i = (decide (184 ≤ i) && decide (i < 256)) := by
  have hi : ∀ k < 256,
      ((BitVec.ofNat 256 (2 ^ 256 - 2 ^ 184)).getLsbD k = (decide (184 ≤ k) && decide (k < 256))) := by
    decide +kernel
  by_cases h : i < 256
  · rw [encode_slot0HiMaskW, hi i h]
  · rw [BitVec.getLsbD_of_ge _ _ (by omega), decide_eq_false h, Bool.and_false]

def packSlot0 (tickW priceW s4 : U256) : U256 :=
  U256.or (U256.or (U256.and s4 slot0HiMaskW) (U256.and (tickW <<< (Bytes.toU256 [160]).toNat) tickMaskW))
    (U256.and priceW mask160W)

theorem packSlot0_fields (tickW priceW s4 : U256) :
    (packSlot0 tickW priceW s4 &&& lowMask 160).toNat = priceW.toNat % 2 ^ 160 ∧
    (U256.signextend 2 (packSlot0 tickW priceW s4 >>> 160)).toInt = wrapI 24 tickW.toNat ∧
    ((packSlot0 tickW priceW s4 >>> 184) &&& lowMask 24).toNat = ((s4 >>> 184) &&& lowMask 24).toNat ∧
    ((packSlot0 tickW priceW s4 >>> 208) &&& lowMask 24).toNat = ((s4 >>> 208) &&& lowMask 24).toNat := by
  have shift (x : U256) (n : Nat) : encode (x <<< n) = encode x <<< n := by
    apply BitVec.eq_of_toNat_eq
    rw [encode_toNat, U256.toNat_shiftLeft, BitVec.toNat_shiftLeft, encode_toNat]
  have bitEq (i : Nat) (hi : i < 256) :
      (encode (packSlot0 tickW priceW s4)).getLsbD i =
        if i < 160 then (encode priceW).getLsbD i
        else if i < 184 then (encode tickW).getLsbD (i - 160)
        else (encode s4).getLsbD i := by
    unfold packSlot0
    rw [encode_or, encode_or, encode_and, encode_and, encode_and, shift,
      show (Bytes.toU256 [160]).toNat = 160 by decide]
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
      getLsbD_slot0HiMask, getLsbD_tickMask, getLsbD_mask160, hi, decide_true]
    by_cases hp : i < 160
    · simp only [hp, show ¬ 184 ≤ i by omega, show ¬ 160 ≤ i by omega, decide_false,
        decide_true, ite_true, Bool.false_and, Bool.and_false, Bool.and_true, Bool.false_or]
    · by_cases ht : i < 184
      · simp only [hp, ht, show ¬ 184 ≤ i by omega, show 160 ≤ i by omega, decide_false,
          decide_true, ite_false, ite_true, Bool.and_false, Bool.and_true,
          Bool.true_and, Bool.not_false, Bool.false_or, Bool.or_false]
      · simp only [hp, ht, show 184 ≤ i by omega, decide_false, decide_true, ite_false,
          Bool.and_false, Bool.and_true, Bool.or_false]
  have field (x y : U256) (a b n : Nat)
      (h : ∀ i < n, (encode x).getLsbD (a + i) = (encode y).getLsbD (b + i)) :
      (x.toNat >>> a) % 2 ^ n = (y.toNat >>> b) % 2 ^ n := by
    have he : ((encode x >>> a).setWidth n) = ((encode y >>> b).setWidth n) := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, h i hi]
    simpa only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, encode_toNat] using
      congrArg BitVec.toNat he
  have price := field (packSlot0 tickW priceW s4) priceW 0 0 160 fun i hi => by
    simp only [Nat.zero_add, bitEq i (by omega), ite_eq_left hi]
  have tick := field (packSlot0 tickW priceW s4) tickW 160 0 24 fun i hi => by
    rw [bitEq (160 + i) (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      Nat.add_sub_cancel_left, Nat.zero_add]
  have fees (lo : Nat) (hl : 184 ≤ lo) (hu : lo + 24 ≤ 256) :=
    field (packSlot0 tickW priceW s4) s4 lo lo 24 fun i hi => by
      rw [bitEq (lo + i) (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [toNat_and_lowMask _ (by decide)]
    exact price
  · rw [toInt_signextend_two, wrapI_eq_bmod (by decide), U256.toNat_shiftRight]
    rw [← Int.emod_bmod, ← Int.emod_bmod (↑tickW.toNat)]
    exact congrArg (fun k : Nat => (k : Int).bmod (2 ^ 24)) tick
  · simpa only [toNat_and_lowMask _ (by decide : 24 ≤ 256), U256.toNat_shiftRight] using
      fees 184 (by decide) (by decide)
  · simpa only [toNat_and_lowMask _ (by decide : 24 ≤ 256), U256.toNat_shiftRight] using
      fees 208 (by decide) (by decide)

/-- The two words after the signed casts, packed as the high and low halves of BalanceDelta. -/
def packDelta (hi lo : U256) : U256 :=
  U256.or (hi <<< 128) (U256.and mask128W lo)

private theorem packDelta_ret {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {lo hi result fee protocol ret : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_54f6_c115 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = lo :: hi :: result :: fee :: protocol :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ nx, endN = some nx → nx.start.context = ctx →
      nx.start.state.stack = result :: fee :: protocol :: packDelta hi lo :: rest →
      nx.start.state.memory.ByteEq M → nx.start.state.world = W → Q nx) :
    SpineSeg P Q nd endN := by
  dsimp only [t_54f6_c115] at hs
  step_w_all
  norm_stack hst
  apply cps_ret hs hst hm
  intro nx hend hctx hstk hmem
  subst endN
  exact k nx rfl (hctx.trans hc) hstk hmem ((hs.world_eq_of_tree entriesNoWorldWrite_ok rfl).trans hw)

private theorem swapSigns (amount dir : U256) :
    amount.sltCheck (Bytes.toU256 []) = dir.eqCheck 0 ↔ (dir = 0 ↔ amount.toInt < 0) := by
  rw [sltCheck_eq, toInt_zero]
  unfold U256.eqCheck
  by_cases h : dir = 0 <;> by_cases h' : amount.toInt < 0 <;>
    simp only [h, h', ite_true, ite_false, iff_self, iff_true, not_true_eq_false,
      iff_false, eq_self, show (1 : U256) ≠ 0 by decide, show (0 : U256) ≠ 1 by decide]

/-- Both signed casts succeed on a returning path. Their order is the direction/sign
comparison used by the swap specification. The casts and packing preserve the world. -/
theorem swapExitDelta_spec {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {dir remaining params calculated result fee protocol ret : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_54d4_c115 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      dir :: remaining :: params :: calculated :: result :: fee :: protocol :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ nx, endN = some nx → nx.start.context = ctx →
      let amount := M.wordAt params.toNat
      let specified := amount - remaining
      Blanc.CL.toInt128 calculated.toInt = some calculated.toInt →
      Blanc.CL.toInt128 specified.toInt = some specified.toInt →
      nx.start.state.stack = result :: fee :: protocol ::
        (if (dir = 0) ↔ amount.toInt < 0 then packDelta specified calculated
         else packDelta calculated specified) :: rest →
      nx.start.state.memory.ByteEq M → nx.start.state.world = W → Q nx) :
    SpineSeg P Q nd endN := by
  dsimp only [t_54d4_c115] at hs
  step_w_all
  norm_stack hst
  apply cpsW_branch hs hc hst hm hw
  · intro nx hz hs hc hst hm hw
    dsimp only [t_54e1_c115] at hs
    step_w_all
    norm_stack hst
    refine cpsW_call1 c160_rule trivial nw_ok rfl hs hc hst hm hw ?_
    rintro nx _ ⟨rfl, hcalc⟩ hs hc hst hm hw
    dsimp only [t_54ee_c115] at hs
    step_w_all
    norm_stack hst
    refine cpsW_call1 c160_rule trivial nw_ok rfl hs hc hst hm hw ?_
    rintro nx _ ⟨rfl, hspec⟩ hs hc hst hm hw
    refine packDelta_ret hs hc hst hm hw fun nx hend hctx hstk hmem hworld =>
      k nx hend hctx hcalc hspec ?_ hmem hworld
    rw [ite_eq_right ?_]
    · exact hstk
    · intro heq
      apply U256.eqCheck_eq_zero_iff.mp hz
      exact (swapSigns _ _).mpr heq
  · intro nx hnz hs hc hst hm hw
    dsimp only [t_5510_c115] at hs
    step_w_all
    norm_stack hst
    refine cpsW_call1 c160_rule trivial nw_ok rfl hs hc hst hm hw ?_
    rintro nx _ ⟨rfl, hspec⟩ hs hc hst hm hw
    dsimp only [t_5520_c115] at hs
    step_w_all
    norm_stack hst
    refine cpsW_call1 c160_rule trivial nw_ok rfl hs hc hst hm hw ?_
    rintro nx _ ⟨rfl, hcalc⟩ hs hc hst hm hw
    refine packDelta_ret hs hc hst hm hw fun nx hend hctx hstk hmem hworld =>
      k nx hend hctx hcalc hspec ?_ hmem hworld
    rw [ite_eq_left ?_]
    · exact hstk
    · exact (swapSigns _ _).mp (U256.eqCheck_ne_zero_iff.mp hnz)

end Blanc.Lift.UniswapV4.PoolManager

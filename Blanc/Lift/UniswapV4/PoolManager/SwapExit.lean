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

/-- The selected fee-growth word in slot1 or slot2 is the only word changed between
the liquidity writeback and the balance-delta epilogue. -/
theorem swapExitGrowth_spec {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {drop stepPtr base dir remaining params calculated result fee protocol ret : U256}
    {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_54c2_c114 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = drop :: stepPtr :: base :: dir :: remaining :: params ::
      calculated :: result :: fee :: protocol :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (hP : ∀ w, IsSStoreNode w → SStoreKey w = base + (if dir = 0 then 1 else 2) → P w)
    (k : ∀ nx W', SFunc.RunSpine cert nx t_54d4_c115 endN → nx.start.context = ctx →
      nx.start.state.stack = dir :: remaining :: params :: calculated :: result :: fee :: protocol :: ret :: rest →
      nx.start.state.memory.ByteEq M → nx.start.state.world = W' →
      let key := base + (if dir = 0 then 1 else 2)
      sget W' ctx.recipient key = M.wordAt (stepPtr + Bytes.toU256 [224]).toNat →
      WorldKeeps ctx.recipient [key] W W' → SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  dsimp only [t_54c2_c114] at hs
  step_w_all
  apply cpsW_branch hs hc hst hm hw
  · intro nx hz hs hc hst hm hw
    have hdir : dir ≠ 0 := U256.eqCheck_eq_zero_iff.mp hz
    dsimp only [t_54ca_c114] at hs
    step_w_all
    norm_stack hst
    refine cpsW_sstore hs hc hst hm hw (fun h => hP _ h ?_) ?_
    · unfold SStoreKey
      rw [hst, ite_eq_right hdir]
      rfl
    · intro nx W' hs hc hst hm hw hval hoth htr hacc
      refine k nx W' hs hc hst hm hw ?_ ?_
      · rw [ite_eq_right hdir]
        exact hval
      · rw [ite_eq_right hdir]
        exact ⟨htr, hacc, fun j hj => hoth _ (fun e => hj (List.mem_singleton.mpr e))⟩
  · intro nx hnz hs hc hst hm hw
    have hdir : dir = 0 := U256.eqCheck_ne_zero_iff.mp hnz
    dsimp only [t_5526_c114] at hs
    step_w_all
    norm_stack hst
    refine cpsW_sstore hs hc hst hm hw (fun h => hP _ h ?_) ?_
    · unfold SStoreKey
      rw [hst, ite_eq_left hdir]
      rfl
    · intro nx W' hs hc hst hm hw hval hoth htr hacc
      step_w_all
      apply cpsW_jump hs hc hst hm hw
      intro nx g hg hs hc hst hm hw
      rw [show cert.prog[115]? = some t_54d4_c115 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      refine k nx W' hs hc hst hm hw ?_ ?_
      · rw [ite_eq_left hdir]
        exact hval
      · rw [ite_eq_left hdir]
        exact ⟨htr, hacc, fun j hj => hoth _ (fun e => hj (List.mem_singleton.mpr e))⟩

private abbrev highLiquidityMask : U256 :=
  Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private theorem liquidity_low (old liq : U256) :
    ((old.and highLiquidityMask).or (mask128W.and (liq.and mask128W))).and mask128W =
      liq.and mask128W := by
  apply U256.eq_of_encode
  simp only [encode_and, encode_or, BitVec.and_or_distrib_right, BitVec.and_assoc,
    show encode highLiquidityMask &&& encode mask128W = 0#256 by decide +kernel,
    BitVec.and_zero, BitVec.zero_or, BitVec.and_self]
  rw [BitVec.and_comm, BitVec.and_assoc, BitVec.and_self]

/-- The first two exit stores write the final price, tick and liquidity and preserve
every other storage word, transient storage and the other accounts. -/
theorem swapExitHead_spec {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_5420_c89 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: s8 :: s9 :: s10 :: s11 :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (hP : ∀ w, IsSStoreNode w → SStoreKey w = s10 ∨ SStoreKey w = s10 + 3 → P w)
    (k : ∀ nx W' (drop : U256), SFunc.RunSpine cert nx t_54c2_c114 endN →
      nx.start.context = ctx → nx.start.state.stack =
        drop :: s9 :: s10 :: s8 :: s0 :: s2 :: s3 :: s11 :: s5 :: s7 :: s1 :: rest →
      nx.start.state.memory.ByteEq M → nx.start.state.world = W' →
      sget W' ctx.recipient s10 = packSlot0 (M.wordAt (s11 + Bytes.toU256 [32]).toNat)
        (M.wordAt s11.toNat) s4 →
      (sget W' ctx.recipient (s10 + 3)).and mask128W =
        (M.wordAt (s11 + Bytes.toU256 [64]).toNat).and mask128W →
      WorldKeeps ctx.recipient [s10, s10 + 3] W W' → SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  dsimp only [t_5420_c89] at hs
  step_w_all
  norm_stack hst
  refine cpsW_sstore hs hc hst hm hw (fun h => hP _ h (Or.inl ?_)) ?_
  · unfold SStoreKey
    rw [hst]
    rfl
  intro nx W1 hs hc hst hm hw hval1 hoth1 htr1 hacc1
  have hslot : sget W1 ctx.recipient s10 =
      packSlot0 (M.wordAt (s11 + Bytes.toU256 [32]).toNat) (M.wordAt s11.toNat) s4 := by
    unfold packSlot0
    rw [show U256.and ((M.wordAt (s11 + Bytes.toU256 [32]).toNat) <<< (Bytes.toU256 [160]).toNat) tickMaskW =
      U256.and tickMaskW ((M.wordAt (s11 + Bytes.toU256 [32]).toNat) <<< (Bytes.toU256 [160]).toNat)
      from U256.and_comm _ _]
    exact hval1
  step_w_all
  norm_stack hst
  apply cpsW_branch hs hc hst hm hw
  · intro nx hz hs hc hst hm hw
    refine k nx W1 _ hs hc hst hm hw hslot (U256.sub_eq_zero_iff'.mp hz) ?_
    refine ⟨htr1, hacc1, fun j hj => hoth1 _ (fun h => hj ?_)⟩
    exact List.mem_cons.mpr (.inl h)
  · intro nx _ hs hc hst hm hw
    dsimp only [t_5535_c89] at hs
    step_w_all
    refine cpsW_sstore hs hc hst hm hw (fun h => hP _ h (Or.inr ?_)) ?_
    · unfold SStoreKey
      rw [hst]
      rfl
    intro nx W2 hs hc hst hm hw hval2 hoth2 htr2 hacc2
    step_w_all
    apply cpsW_jump hs hc hst hm hw
    intro nx g hg hs hc hst hm hw
    rw [show cert.prog[114]? = some t_54c2_c114 from rfl] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    refine k nx W2 _ hs hc hst hm hw ?_ ?_ ?_
    · refine (hoth2 _ ?_).trans hslot
      intro he
      have he' := congrArg U256.toNat he
      rw [U256.toNat_add, show (Bytes.toU256 [3]).toNat = 3 by decide, Nat.lowBits_eq] at he'
      have := U256.toNat_lt s10
      omega
    · unfold sget
      rw [show (3 : U256) = Bytes.toU256 [3] by decide, hval2]
      exact liquidity_low _ _
    · refine ⟨htr2.trans htr1, fun a ha => (hacc2 a ha).trans (hacc1 a ha), fun j hj => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
      exact (hoth2 _ hj.2).trans (hoth1 _ hj.1)

/-- The pool words visible after the loop has written back its final state. Exactly
one growth word is on the write path. The fee fields in slot0 come from the original
packed word (the stack value carried across the loop). -/
structure SwapExitStorage (W W' : Jaune.World) (a : Address) (base initial : U256)
    (q : SwapParams) (s : SwapState) : Prop where
  price : (sget W' a base &&& lowMask 160).toNat = s.sqrtPrice
  tick : (U256.signextend 2 (sget W' a base >>> 160)).toInt = s.tick
  protocolFee : ((sget W' a base >>> 184) &&& lowMask 24).toNat = ((initial >>> 184) &&& lowMask 24).toNat
  lpFee : ((sget W' a base >>> 208) &&& lowMask 24).toNat = ((initial >>> 208) &&& lowMask 24).toNat
  liquidity : ((sget W' a (base + 3)).and mask128W).toNat = s.liquidity
  growth : (sget W' a (base + (if q.zeroForOne then 1 else 2))).toNat = s.feeGrowth
  frame : WorldKeeps a [base, base + 3, base + (if q.zeroForOne then 1 else 2)] W W'

private theorem feeSlot_apart (base off : U256) (ho : off = 1 ∨ off = 2) :
    base ≠ base + off ∧ base + 3 ≠ base + off := by
  have h : off.toNat = 1 ∨ off.toNat = 2 := ho.elim
    (fun h => Or.inl (by rw [h]; decide)) (fun h => Or.inr (by rw [h]; decide))
  have hb := U256.toNat_lt base
  constructor <;> intro e <;> have hn := congrArg U256.toNat e <;>
    simp only [U256.toNat_add, Nat.lowBits_eq, show (3 : U256).toNat = 3 by decide] at hn <;> omega

/-- From the loop exit to the caller, bind the concrete return stack and every
changed pool field to the same loop state. -/
theorem swapExit_spec {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : U256} {rest : List U256}
    {v : PoolView} {q : SwapParams} {pf sf : Nat} {s : SwapState} {S : List Bytes}
    (hs : SFunc.RunSpine cert nd t_5420_c89 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: s8 :: s9 :: s10 :: s11 :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (rel : LoopRel S ctx.recipient W M s0 s2 s3 s5 s6 s7 s8 s9 s10 s11 v q pf sf s)
    (hP : ∀ w, IsSStoreNode w →
      SStoreKey w ∈ [s10, s10 + 3, s10 + (if q.zeroForOne then 1 else 2)] → P w)
    (k : ∀ nx W', endN = some nx → nx.start.context = ctx →
      nx.start.state.memory.ByteEq M → nx.start.state.world = W' →
      let specW := M.wordAt s2.toNat - s0
      specW.toInt = wrapI 256 (q.amountSpecified - s.remaining) →
      toInt128 s.calculated = some s.calculated →
      toInt128 specW.toInt = some specW.toInt →
      nx.start.state.stack = s11 :: s5 :: s7 ::
        (if q.zeroForOne = decide (q.amountSpecified < 0) then packDelta specW s3
         else packDelta s3 specW) :: rest →
      SwapExitStorage W W' ctx.recipient s10 s4 q s → Q nx) :
    SpineSeg P Q nd endN := by
  have hoff : (if s8 = 0 then (1 : U256) else 2) = (if q.zeroForOne then 1 else 2) := by
    simp only [rel.zf]
  refine swapExitHead_spec hs hc hst hm hw
    (fun w h hw => hP w h (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto)) ?_
  intro nh Wh drop hs hc hst hm hw hslot hliq headFrame
  refine swapExitGrowth_spec hs hc hst hm hw
    (fun w h hk => hP w h (by rw [hoff] at hk; exact List.mem_cons.mpr (.inr
      (List.mem_cons.mpr (.inr (List.mem_singleton.mpr hk)))))) ?_
  intro ng Wg hs hc hst hm hw
  dsimp only
  intro hgrowth growthFrame
  rw [hoff] at hgrowth growthFrame
  have apart := feeSlot_apart s10 (if q.zeroForOne then 1 else 2)
    (by cases q.zeroForOne <;> decide)
  have ea := growthFrame.storage s10 (fun h => apart.1 (List.mem_singleton.mp h))
  have el := growthFrame.storage (s10 + 3) (fun h => apart.2 (List.mem_singleton.mp h))
  have hi11 := rel.layout.hi11
  have hi9 := rel.layout.hi9
  rw [addrB (by decide : (Bytes.toU256 [32]).toNat = 32) (by omega)] at hslot
  rw [addrB (by decide : (Bytes.toU256 [64]).toNat = 64) (by omega)] at hliq
  rw [addrB (by decide : (Bytes.toU256 [224]).toNat = 224) (by omega)] at hgrowth
  have fields := packSlot0_fields (M.wordAt (s11.toNat + 32)) (M.wordAt s11.toNat) s4
  rw [← hslot, ← ea] at fields
  have store : SwapExitStorage W Wg ctx.recipient s10 s4 q s := by
    refine ⟨fields.1.trans ?_, fields.2.1.trans rel.tick, fields.2.2.1, fields.2.2.2,
      ?_, (congrArg U256.toNat hgrowth).trans rel.fg, ?_⟩
    · rw [rel.price, Nat.mod_eq_of_lt rel.priceLt]
    · rw [el, hliq, toNat_and_mask128, rel.liq, Nat.mod_eq_of_lt rel.liqLt]
    · refine ⟨growthFrame.transient.trans headFrame.transient,
        fun a ha => (growthFrame.others a ha).trans (headFrame.others a ha), fun j hj => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
      exact (growthFrame.storage j (fun h => hj.2.2 (List.mem_singleton.mp h))).trans
        (headFrame.storage j (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hj.1, hj.2.1⟩))
  refine swapExitDelta_spec hs hc hst hm hw ?_
  intro nx hend hc
  dsimp only
  intro hcalc hspec hstk hm hw
  refine k nx Wg hend hc hm hw ?_ (rel.calculated ▸ hcalc) hspec ?_ store
  · rw [U256.toInt_sub, rel.amt, rel.remaining, wrapI_eq_bmod (by decide)]
  · have branch : (s8 = 0 ↔ (M.wordAt s2.toNat).toInt < 0) ↔
        q.zeroForOne = decide (q.amountSpecified < 0) := by
      rw [rel.zf, rel.amt]
      cases q.zeroForOne <;> by_cases hn : q.amountSpecified < 0 <;>
        simp only [hn, decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false,
          iff_self, iff_true, iff_false, not_true_eq_false]
    simpa only [branch] using hstk

end Blanc.Lift.UniswapV4.PoolManager

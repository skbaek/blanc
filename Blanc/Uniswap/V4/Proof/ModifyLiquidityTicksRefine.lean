import Blanc.Uniswap.V4.Proof.ModifyLiquidityTickWrites

/-!
# The masked store after `modifyLiquidity`'s tick updates refines the model's `updateTicks`

`TicksWrittenAtB.refinesOn`: a model pool that the masked store refines before a nonzero liquidity
change's tick updates returns from the model's `updateTicks`, the masked store after both tick
writes and both conditional flips refines the result, and the walk's two flip flags are the
model's. The flipped bitmap words must be listed (`bitmapL`, `bitmapU`: the walk hashes their
preimages when it flips them).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.Lift Blanc.Lift.UniswapV4.PoolManager

section

variable {T : List Bytes} (apart : PreApart (T ++ constantPres)) {F nU ne : Frame.Run.Node} {key : PoolKey} {r : Nat}
  {p : ModifyLiquidityParams} {gross net grossU netU off len : U256} {Wi W2 W3 : World}

include apart in
/-- A listed word outside the tick update's writes is kept. -/
theorem _root_.Blanc.Lift.UniswapV4.PoolManager.TicksWrittenAtB.kept
    (tw : TicksWrittenAtB F nU ne key p r gross net grossU netU off len Wi W2 W3)
    (lowSeen : tickPre key p.tickLower.toInt ∈ T) (upSeen : tickPre key p.tickUpper.toInt ∈ T)
    (bmL : lowerFlag F key p gross ≠ 0 → bitmapPre key (flipWordPos p.tickLower
      ((Bytes.toU256 [2]).signextend (nU.start.state.memory.wordAt (r + 0x80)))).toInt ∈ T)
    (bmU : upperFlag nU key p grossU ≠ 0 → bitmapPre key (flipWordPos p.tickUpper
      ((Bytes.toU256 [2]).signextend (nU.start.state.memory.wordAt (r + 0x80)))).toInt ∈ T)
    {y : Bytes} (hy : y ∈ T) {i : Nat} (hi : i < 8) (sep : ∀ x j, AllQ key p x j → x ≠ y ∨ j ≠ i) :
    sload manager ne.start.state.world (hashSlot y i) = sload manager F.start.state.world (hashSlot y i) :=
  sload_kept_of_keeps apart tw.keeps (ticksWrittenKeys_hashed key p bmL bmU lowSeen upSeen) hy
    (mem_slotOffsets hi) sep

include apart in
/-- The upper tick's record before its update is the original one. -/
theorem _root_.Blanc.Lift.UniswapV4.PoolManager.TicksWrittenAtB.upperBefore
    (tw : TicksWrittenAtB F nU ne key p r gross net grossU netU off len Wi W2 W3)
    (lowSeen : tickPre key p.tickLower.toInt ∈ T) (upSeen : tickPre key p.tickUpper.toInt ∈ T)
    (distinct : p.tickLower.toInt ≠ p.tickUpper.toInt)
    (widthL : Blanc.CL.InI 24 p.tickLower.toInt) (widthU : Blanc.CL.InI 24 p.tickUpper.toInt) :
    tickInfo nU.start.state.world key p.tickUpper.toInt = tickInfo F.start.state.world key p.tickUpper.toInt := by
  have keptU : ∀ j < 8, sload manager nU.start.state.world (hashSlot (tickPre key p.tickUpper.toInt) j) =
      sload manager F.start.state.world (hashSlot (tickPre key p.tickUpper.toInt) j) := fun j hj =>
    sload_kept_of_keeps apart tw.upper.lower.keeps (tickKeys_hashed key p.tickLower lowSeen) upSeen
      (mem_slotOffsets hj) fun x j' q => by
        obtain ⟨rfl, -⟩ := q; exact Or.inl (tickPre_ne_of_ne widthL widthU distinct)
  unfold tickInfo
  rw [keptU 0 (by decide), keptU 1 (by decide), keptU 2 (by decide)]

include apart in
/-- The bitmap words before the flips are the original ones. -/
theorem _root_.Blanc.Lift.UniswapV4.PoolManager.TicksWrittenAtB.bitmapBefore
    (tw : TicksWrittenAtB F nU ne key p r gross net grossU netU off len Wi W2 W3)
    (lowSeen : tickPre key p.tickLower.toInt ∈ T) (upSeen : tickPre key p.tickUpper.toInt ∈ T)
    {w : Int} (seen : bitmapPre key w ∈ T) :
    bitmapWord W2 key w = bitmapWord F.start.state.world key w := by
  have keeps := tw.upper.lower.keeps.append (tw.outside.keeps.append tw.storeKeeps)
  have hks : ∀ k ∈ [keccakBytes (tickPre key p.tickLower.toInt), keccakBytes (tickPre key p.tickLower.toInt) + 1,
      keccakBytes (tickPre key p.tickLower.toInt) + 2] ++
      ([keccakBytes (tickPre key p.tickUpper.toInt) + 1, keccakBytes (tickPre key p.tickUpper.toInt) + 2] ++
      [keccakBytes (tickPre key p.tickUpper.toInt)]),
      HashedBy T (fun x j => (x = tickPre key p.tickLower.toInt ∨ x = tickPre key p.tickUpper.toInt) ∧ j < 3) k := by
    intro k hk
    rcases List.mem_append.mp hk with hk | hk
    · exact (tickKeys_hashed key p.tickLower lowSeen k hk).mono fun _ _ q => ⟨Or.inl q.1, q.2⟩
    rcases List.mem_append.mp hk with hk | hk
    · rcases List.mem_cons.mp hk with rfl | hk
      · exact ⟨_, upSeen, 1, mem_slotOffsets (by decide), ⟨Or.inr rfl, by decide⟩, tickKey_toNat key p.tickUpper 1 rfl⟩
      · rw [List.mem_singleton.mp hk]
        exact ⟨_, upSeen, 2, mem_slotOffsets (by decide), ⟨Or.inr rfl, by decide⟩, tickKey_toNat key p.tickUpper 2 rfl⟩
    · rw [List.mem_singleton.mp hk]
      exact ⟨_, upSeen, 0, mem_slotOffsets (by decide), ⟨Or.inr rfl, by decide⟩, tickKey0_toNat key p.tickUpper⟩
  unfold bitmapWord
  exact sload_kept_of_keeps apart keeps hks seen (mem_slotOffsets (by decide)) fun x j q => by
    rcases q with ⟨rfl | rfl, -⟩ <;> exact Or.inl (tickPre_ne_bitmapPre _ _ _)


include apart in
/-- **The tick updates refine the model's `updateTicks`.** -/
theorem _root_.Blanc.Lift.UniswapV4.PoolManager.TicksWrittenAtB.refinesOn
    (tw : TicksWrittenAtB F nU ne key p r gross net grossU netU off len Wi W2 W3)
    (clean : (Bytes.toU256 [2]).signextend (nU.start.state.memory.wordAt (r + 0x80)) = nU.start.state.memory.wordAt (r + 0x80))
    (spacingWord : (nU.start.state.memory.wordAt (r + 0x80)).toInt = key.tickSpacing.val)
    (base : poolPre key ∈ T) (lowSeen : tickPre key p.tickLower.toInt ∈ T)
    (upSeen : tickPre key p.tickUpper.toInt ∈ T) (ticks : Blanc.CL.checkTicks p.tickLower.toInt p.tickUpper.toInt)
    (bitmapL : lowerFlag F key p gross ≠ 0 → bitmapPre key (p.tickLower.toInt / key.tickSpacing.val / 256) ∈ T)
    (bitmapU : upperFlag nU key p grossU ≠ 0 → bitmapPre key (p.tickUpper.toInt / key.tickSpacing.val / 256) ∈ T)
    {s : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW} (wf : Blanc.CL.Model.WellFormed s)
    (R : Blanc.CL.Model.Refines (poolStoreOn T F.start.state.world key) s) :
    ∃ (s1 : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW) (flL flU : Bool),
      Blanc.CL.Model.updateTicks s p.tickLower.toInt p.tickUpper.toInt p.liquidityDelta.toInt = some (s1, flL, flU) ∧
      Blanc.CL.Model.Refines (poolStoreOn T ne.start.state.world key) s1 ∧
      (lowerFlag F key p gross ≠ 0 ↔ flL = true) ∧ (upperFlag nU key p grossU ≠ 0 ↔ flU = true) := by
  obtain ⟨order, lowT, highT⟩ := ticks
  have widthL : Blanc.CL.InI 24 p.tickLower.toInt := by unfold Blanc.CL.InI; norm_num only; omega
  have widthU : Blanc.CL.InI 24 p.tickUpper.toInt := by unfold Blanc.CL.InI; norm_num only; omega
  have distinct : p.tickLower.toInt ≠ p.tickUpper.toInt := by omega
  have spEq : key.tickSpacing.val = s.tickSpacing := R.spacingOn
  obtain ⟨⟨spOne, spMost⟩, -⟩ := wf.spacing, trivial
  have sx : ((Bytes.toU256 [2]).signextend ((Bytes.toU256 [2]).signextend (nU.start.state.memory.wordAt (r + 0x80)))).toInt =
      key.tickSpacing.val := by rw [clean, clean]; exact spacingWord
  have trL := R.tickOn widthL lowSeen
  have trU := R.tickOn widthU upSeen
  have upBefore := tw.upperBefore apart lowSeen upSeen distinct widthL widthU
  obtain ⟨sumL, smallL⟩ := Blanc.CL.LiquidityMath.addDelta_eq tw.upper.lower.grossAdd
  obtain ⟨sumU, smallU⟩ := Blanc.CL.LiquidityMath.addDelta_eq tw.upper.add
  -- the model's pools
  generalize hA : Blanc.CL.Model.updatedTick s p.tickLower.toInt p.liquidityDelta.toInt false gross.toNat = A
  generalize hB : Blanc.CL.Model.updatedTick s p.tickUpper.toInt p.liquidityDelta.toInt true grossU.toNat = B
  have Agross : A.gross = gross.toNat := by rw [← hA]; rfl
  have Bgross : B.gross = grossU.toNat := by rw [← hB]; rfl
  let a : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW := { s with ticks := Function.update s.ticks p.tickLower.toInt A }
  let s1 : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW := { a with ticks := Function.update a.ticks p.tickUpper.toInt B }
  -- the flags
  have gL : (sget F.start.state.world manager (keccakBytes (tickPre key p.tickLower.toInt))).toNat % 2 ^ 128 =
      (s.ticks p.tickLower.toInt).gross := by rw [← tickInfo_gross_sget, trL.gross]
  have gU : (sget nU.start.state.world manager (keccakBytes (tickPre key p.tickUpper.toInt))).toNat % 2 ^ 128 =
      (s.ticks p.tickUpper.toInt).gross := by rw [← tickInfo_gross_sget, upBefore, trU.gross]
  have flagL := flag_iff gL smallL
  have flagU := flag_iff gU smallU
  have aLo : a.ticks p.tickLower.toInt = A :=
    show Function.update s.ticks p.tickLower.toInt A p.tickLower.toInt = A from Function.update_self _ _ _
  have aHi : a.ticks p.tickUpper.toInt = s.ticks p.tickUpper.toInt :=
    show Function.update s.ticks p.tickLower.toInt A p.tickUpper.toInt = s.ticks p.tickUpper.toInt from
      Function.update_of_ne (Ne.symm distinct) _ _
  have s1Hi : s1.ticks p.tickUpper.toInt = B :=
    show Function.update a.ticks p.tickUpper.toInt B p.tickUpper.toInt = B from Function.update_self _ _ _
  have s1Lo : s1.ticks p.tickLower.toInt = A :=
    (show Function.update a.ticks p.tickUpper.toInt B p.tickLower.toInt = a.ticks p.tickLower.toInt from
      Function.update_of_ne distinct _ _).trans aLo
  -- the two flips
  have relW2 : ∀ w, Blanc.CL.InI 16 w → bitmapPre key w ∈ T → bitmapWord W2 key w = s.bitmapWord w :=
    fun w width seen => (tw.bitmapBefore apart lowSeen upSeen seen).trans (R.bitmapOn width seen)
  obtain ⟨alignL, posL, relW3, offW3⟩ := tw.lowerFlip.bitmap apart sx (by unfold Blanc.CL.InI at widthL; norm_num only at widthL; omega)
    (by unfold Blanc.CL.InI at widthL; norm_num only at widthL; omega) (x := s) (x' := a) spEq.symm rfl
    (by omega) (by omega) (fun t ht => Function.update_of_ne ht _ _)
    (by rw [aLo, Agross, ← bne_iff_pos]; exact flagL) bitmapL relW2
  obtain ⟨alignU, posU, relNe, offNe⟩ := tw.upperFlip.bitmap apart sx (by unfold Blanc.CL.InI at widthU; norm_num only at widthU; omega)
    (by unfold Blanc.CL.InI at widthU; norm_num only at widthU; omega) (x := a) (x' := s1) spEq.symm rfl
    (by omega) (by omega) (fun t ht => Function.update_of_ne ht _ _)
    (by rw [s1Hi, aHi, Bgross, ← bne_iff_pos]; exact flagU) bitmapU relW3
  have bmL : lowerFlag F key p gross ≠ 0 → bitmapPre key (flipWordPos p.tickLower
      ((Bytes.toU256 [2]).signextend (nU.start.state.memory.wordAt (r + 0x80)))).toInt ∈ T := fun f => by
    rw [posL f]; exact bitmapL f
  have bmU : upperFlag nU key p grossU ≠ 0 → bitmapPre key (flipWordPos p.tickUpper
      ((Bytes.toU256 [2]).signextend (nU.start.state.memory.wordAt (r + 0x80)))).toInt ∈ T := fun f => by
    rw [posU f]; exact bitmapU f
  -- the model returns
  have capNat := liquidityCapWord_toNat (spacing := nU.start.state.memory.wordAt (r + 0x80))
    (by rw [clean, spacingWord, spEq]; exact spOne) (by rw [clean, spacingWord, spEq]; exact spMost)
  rw [clean, spacingWord, spEq] at capNat
  have hgL : Blanc.CL.LiquidityMath.addDelta (s.ticks p.tickLower.toInt).gross p.liquidityDelta.toInt =
      some gross.toNat := by rw [← trL.gross]; exact tw.upper.lower.grossAdd
  have hnL : Blanc.CL.InI 128 ((s.ticks p.tickLower.toInt).net + p.liquidityDelta.toInt) := by
    rw [← trL.net, ← tw.upper.lower.netAdd]; exact tw.upper.lower.netFits
  have hgU : Blanc.CL.LiquidityMath.addDelta (s.ticks p.tickUpper.toInt).gross p.liquidityDelta.toInt =
      some grossU.toNat := by rw [← trU.gross, ← upBefore]; exact tw.upper.add
  have hnU : Blanc.CL.InI 128 ((s.ticks p.tickUpper.toInt).net - p.liquidityDelta.toInt) := by
    rw [← trU.net, ← upBefore, ← tw.netSub]; exact tw.netFits
  have hcap : ¬ (0 ≤ p.liquidityDelta.toInt ∧ (Blanc.CL.Model.maxLiquidityPerTick s.tickSpacing < gross.toNat ∨
      Blanc.CL.Model.maxLiquidityPerTick s.tickSpacing < grossU.toNat)) := fun h => by
    obtain ⟨c1, c2⟩ := tw.cap h.1
    rw [toNat_and_mask128, Nat.mod_eq_of_lt smallL, capNat] at c1
    rw [toNat_and_mask128, Nat.mod_eq_of_lt smallU, capNat] at c2
    omega
  have hal : ¬ (((decide (gross.toNat = 0) != decide ((s.ticks p.tickLower.toInt).gross = 0)) = true ∧
        p.tickLower.toInt % s.tickSpacing ≠ 0) ∨
      ((decide (grossU.toNat = 0) != decide ((s.ticks p.tickUpper.toInt).gross = 0)) = true ∧
        p.tickUpper.toInt % s.tickSpacing ≠ 0)) := by
    rintro (⟨f, m⟩ | ⟨f, m⟩)
    · exact m (alignL (flagL.mpr f))
    · exact m (alignU (flagU.mpr f))
  have model := Blanc.CL.Model.updateTicks_of distinct hgL hnL hgU hnU hcap hal
  rw [hA, hB] at model
  refine ⟨_, _, _, model, ?_, flagL, flagU⟩
  have sepPool : ∀ i x j, AllQ key p x j → x ≠ poolPre key ∨ j ≠ i := fun i x j q => by
    rcases q with ⟨rfl | rfl, -⟩ | ⟨⟨w, rfl⟩, -⟩
    · exact Or.inl (tickPre_ne_poolPre apart base _)
    · exact Or.inl (tickPre_ne_poolPre apart base _)
    · exact Or.inl (bitmapPre_ne_poolPre apart base _)
  have keptPool (i : Nat) (hi : i < 8) := tw.kept apart lowSeen upSeen bmL bmU base hi (sepPool i)
  have lowRec := tw.lowerTick apart base lowSeen upSeen distinct widthL widthU bmL bmU R
  have upRec := (tw.upperTick apart base lowSeen upSeen distinct widthL widthU bmL bmU R).1
  rw [hA] at lowRec
  rw [hB] at upRec
  refine refinesOn_update R ?_ (fun i => ?_) rfl rfl rfl rfl rfl rfl rfl (fun _ => ?_) (fun _ => rfl)
    (fun t width seen => ?_) (fun t width unseen => ?_) (fun w width seen => relNe w width seen)
    (fun w width unseen => (offNe w width unseen).trans (offW3 w width unseen)) (fun k seen => ?_) (fun _ _ => rfl)
  · unfold slot0 poolBase
    exact keptPool 0 (by decide)
  · unfold feeGrowthGlobal
    rw [Nat.add_assoc, Blanc.V4.Proof.poolBase_add]
    exact keptPool _ (by omega)
  · unfold liquidity
    rw [Blanc.V4.Proof.poolBase_add, keptPool 3 (by decide), ← Blanc.V4.Proof.poolBase_add]
    exact R.liquidityOn base
  · dsimp only
    by_cases hiT : t = p.tickUpper.toInt
    · subst hiT
      rw [show Function.update (Function.update s.ticks p.tickLower.toInt A) p.tickUpper.toInt B p.tickUpper.toInt = B
        from Function.update_self _ _ _]
      exact upRec
    by_cases loT : t = p.tickLower.toInt
    · subst loT
      rw [show Function.update (Function.update s.ticks p.tickLower.toInt A) p.tickUpper.toInt B p.tickLower.toInt = A
        from (Function.update_of_ne distinct _ _).trans (Function.update_self _ _ _)]
      exact lowRec
    rw [show Function.update (Function.update s.ticks p.tickLower.toInt A) p.tickUpper.toInt B t = s.ticks t
      from (Function.update_of_ne hiT _ _).trans (Function.update_of_ne loT _ _)]
    have sep : ∀ i x j, AllQ key p x j → x ≠ tickPre key t ∨ j ≠ i := fun i x j q => by
      rcases q with ⟨rfl | rfl, -⟩ | ⟨⟨w, rfl⟩, -⟩
      · exact Or.inl (tickPre_ne_of_ne widthL width (Ne.symm loT))
      · exact Or.inl (tickPre_ne_of_ne widthU width (Ne.symm hiT))
      · exact Or.inl (tickPre_ne_bitmapPre _ _ _).symm
    have same : tickInfo ne.start.state.world key t = tickInfo F.start.state.world key t := by
      unfold tickInfo
      rw [tw.kept apart lowSeen upSeen bmL bmU seen (i := 0) (by decide) (sep 0), tw.kept apart lowSeen upSeen bmL bmU seen (i := 1) (by decide) (sep 1),
        tw.kept apart lowSeen upSeen bmL bmU seen (i := 2) (by decide) (sep 2)]
    rw [same]
    exact R.tickOn width seen
  · have loT : t ≠ p.tickLower.toInt := fun e => unseen (e ▸ lowSeen)
    have hiT : t ≠ p.tickUpper.toInt := fun e => unseen (e ▸ upSeen)
    exact (Function.update_of_ne hiT _ _).trans (Function.update_of_ne loT _ _)
  · have sep : ∀ i x j, AllQ key p x j → x ≠ positionPre (posOf key k) ∨ j ≠ i := fun i x j q => by
      rcases q with ⟨rfl | rfl, -⟩ | ⟨⟨w, rfl⟩, -⟩
      · exact Or.inl (tickPre_ne_positionPre key _ rfl)
      · exact Or.inl (tickPre_ne_positionPre key _ rfl)
      · exact Or.inl (bitmapPre_ne_positionPre key _ rfl)
    have old := R.positionOn k seen
    refine ⟨?_, fun i => ?_⟩
    · unfold positionLiquidity
      rw [tw.kept apart lowSeen upSeen bmL bmU seen.1 (i := 0) (by decide) (sep 0)]
      exact old.liquidity
    · unfold positionLast
      rw [tw.kept apart lowSeen upSeen bmL bmU seen.1 (i := 1 + i.val) (by omega) (sep _)]
      exact old.last i

end

end Blanc.V4.Proof

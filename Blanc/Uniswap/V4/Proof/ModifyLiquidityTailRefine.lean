import Blanc.Uniswap.V4.Proof.ModifyLiquidityPositionRefine

/-!
# The masked store at `modifyLiquidity`'s delta join refines the model's result

`positionTail_refinesOn`: from the shared fee-growth-inside entry to the delta join, the walk's
position step, fees owed, conditional clears and principal amounts give every value
`Blanc.CL.Model.modifyLiquidity_of` asks of the pool `s1` after the ticks update, the model's
charge is the pair of checked sums the body posts, and the masked store at the join refines the
model's result.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.Lift Blanc.Lift.UniswapV4.PoolManager

/-- Clearing ticks without gross liquidity leaves the bitmap the model implies. -/
theorem clearedTicks_bitmap {K : Type} [Blanc.CL.Model.PositionKey K] {s : Blanc.CL.Model.Pool K} {d : Int}
    {flL flU : Bool} {lo hi : Int} (emptyL : d < 0 → flL = true → (s.ticks lo).gross = 0)
    (emptyU : d < 0 → flU = true → (s.ticks hi).gross = 0) :
    ({ s with ticks := Blanc.CL.Model.clearedTicks d flL flU lo hi s.ticks } : Blanc.CL.Model.Pool K).bitmapWord =
      s.bitmapWord := by
  refine Blanc.CL.Model.bitmapWord_of_iff rfl fun t => ?_
  show 0 < (Blanc.CL.Model.clearedTicks d flL flU lo hi s.ticks t).gross ↔ 0 < (s.ticks t).gross
  unfold Blanc.CL.Model.clearedTicks
  by_cases c : d < 0 ∧ ((flL = true ∧ t = lo) ∨ (flU = true ∧ t = hi))
  · rw [ite_eq_left c]
    obtain ⟨neg, ⟨f, rfl⟩ | ⟨f, rfl⟩⟩ := c
    · rw [emptyL neg f]; exact Iff.rfl
    · rw [emptyU neg f]; exact Iff.rfl
  · rw [ite_eq_right c]

section

variable {T : List Bytes} (apart : PreApart (T ++ constantPres)) {key : PoolKey} {caller : Address}
  {p : ModifyLiquidityParams}

include apart in
/-- The tail writes no word of the pool's base record. -/
theorem tail_sepBase {i : Nat} (base : poolPre key ∈ T) :
    ∀ x j, TailWrites key caller p x j → x ≠ poolPre key ∨ j ≠ i := by
  intro x j q
  rcases q with ⟨rfl, -⟩ | ⟨rfl | rfl, -⟩
  · exact Or.inl (positionPre_ne_poolPre apart base)
  · exact Or.inl (tickPre_ne_poolPre apart base _)
  · exact Or.inl (tickPre_ne_poolPre apart base _)

include apart in
/-- **The tail refines the rest of the model's `modifyLiquidity`.** -/
theorem positionTail_refinesOn {Wne Wnf Wf Wc Wj : World} {s1 : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW}
    {k : Blanc.CL.Model.V4KeyW} {liq c0 c1 pd flagL flagU : U256} {flL flU : Bool}
    (R1 : Blanc.CL.Model.Refines (poolStoreOn T Wne key) s1) (base : poolPre key ∈ T)
    (lowSeen : tickPre key p.tickLower.toInt ∈ T) (upSeen : tickPre key p.tickUpper.toInt ∈ T)
    (ck : Blanc.CL.checkTicks p.tickLower.toInt p.tickUpper.toInt) (fits : Blanc.CL.InI 128 p.liquidityDelta.toInt)
    (posSeen : positionPre (toPos key caller p.tickLower p.tickUpper p.salt) ∈ T)
    (keySeen : (toPos key caller p.tickLower p.tickUpper p.salt).keyPre ∈ T)
    (hk : posOf key k = toPos key caller p.tickLower p.tickUpper p.salt)
    (step : PositionLiquidityAt manager (positionSlot (liftBase key) caller p.tickLower p.tickUpper p.salt)
      p.liquidityDelta liq Wne Wnf)
    (fees : FeesOwedAt manager (positionSlot (liftBase key) caller p.tickLower p.tickUpper p.salt)
      ((sget Wne manager (positionSlot (liftBase key) caller p.tickLower p.tickUpper p.salt)).and mask128W)
      (insideWord Wne manager (liftBase key) p.tickLower p.tickUpper (Bytes.toU256 [1]))
      (insideWord Wne manager (liftBase key) p.tickLower p.tickUpper (Bytes.toU256 [2])) c0 c1 Wnf Wf)
    (hL : flagL ≠ 0 ↔ flL = true) (hU : flagU ≠ 0 ↔ flU = true)
    (emptyL : p.liquidityDelta.toInt < 0 → flL = true → (s1.ticks p.tickLower.toInt).gross = 0)
    (emptyU : p.liquidityDelta.toInt < 0 → flU = true → (s1.ticks p.tickUpper.toInt).gross = 0)
    (clears : p.liquidityDelta.toInt < 0 → ∃ Wl, ClearAt manager key flagL p.tickLower Wf Wl ∧
      ClearAt manager key flagU p.tickUpper Wl Wc)
    (kept : ¬ p.liquidityDelta.toInt < 0 → Wc = Wf)
    (amounts : AmountsAt manager (liftBase key) p.tickLower p.tickUpper p.liquidityDelta pd Wc Wj)
    (cast0 : Blanc.CL.toInt128 (pd.arithmeticShiftRight (Bytes.toU256 [128]).toNat +
        (feesDeltaWord c0 c1).arithmeticShiftRight (Bytes.toU256 [128]).toNat).toInt =
      some (pd.arithmeticShiftRight (Bytes.toU256 [128]).toNat +
        (feesDeltaWord c0 c1).arithmeticShiftRight (Bytes.toU256 [128]).toNat).toInt)
    (cast1 : Blanc.CL.toInt128 ((Bytes.toU256 [15]).signextend pd +
        (Bytes.toU256 [15]).signextend (feesDeltaWord c0 c1)).toInt =
      some ((Bytes.toU256 [15]).signextend pd + (Bytes.toU256 [15]).signextend (feesDeltaWord c0 c1)).toInt) :
    ∃ (L' : Nat) (δ : Int × Int) (act : Nat),
      Blanc.CL.positionUpdate (s1.pos k).liquidity p.liquidityDelta.toInt
          (Blanc.CL.wrapU 256 (s1.insideU 0 p.tickLower.toInt p.tickUpper.toInt))
          (Blanc.CL.wrapU 256 (s1.insideU 1 p.tickLower.toInt p.tickUpper.toInt))
          (Blanc.CL.wrapU 256 (s1.pos k).last0) (Blanc.CL.wrapU 256 (s1.pos k).last1) = some (L', c0.toNat, c1.toNat) ∧
      Blanc.CL.feeDelta c0.toNat c1.toNat = some ((c0.toNat : Int), (c1.toNat : Int)) ∧
      (p.liquidityDelta.toInt = 0 → δ = (0, 0) ∧ act = s1.liquidity) ∧
      (p.liquidityDelta.toInt ≠ 0 →
        Blanc.CL.modifyLiquidityDelta s1.tick p.tickLower.toInt p.tickUpper.toInt s1.sqrtPrice p.liquidityDelta.toInt =
          some δ ∧
        Blanc.CL.modifyLiquidityActive s1.tick p.tickLower.toInt p.tickUpper.toInt s1.liquidity p.liquidityDelta.toInt =
          some act) ∧
      Blanc.CL.Model.addDelta128 δ ((c0.toNat : Int), (c1.toNat : Int)) =
        some ((pd.arithmeticShiftRight (Bytes.toU256 [128]).toNat +
            (feesDeltaWord c0 c1).arithmeticShiftRight (Bytes.toU256 [128]).toNat).toInt,
          ((Bytes.toU256 [15]).signextend pd + (Bytes.toU256 [15]).signextend (feesDeltaWord c0 c1)).toInt) ∧
      Blanc.CL.Model.Refines (poolStoreOn T Wj key) { s1 with
        pos := Function.update s1.pos k
          ⟨L', s1.insideU 0 p.tickLower.toInt p.tickUpper.toInt, s1.insideU 1 p.tickLower.toInt p.tickUpper.toInt⟩,
        live := if 0 < L' then insert k s1.live else s1.live.erase k,
        ticks := Blanc.CL.Model.clearedTicks p.liquidityDelta.toInt flL flU p.tickLower.toInt p.tickUpper.toInt
          s1.ticks,
        liquidity := act } := by
  obtain ⟨order, lowT, highT⟩ := ck
  have widthL : Blanc.CL.InI 24 p.tickLower.toInt := by unfold Blanc.CL.InI; norm_num only; omega
  have widthU : Blanc.CL.InI 24 p.tickUpper.toInt := by unfold Blanc.CL.InI; norm_num only; omega
  have distinct : p.tickLower.toInt ≠ p.tickUpper.toInt := by omega
  obtain ⟨pu, fd, f0, f1⟩ := positionStep_model R1 base lowSeen upSeen widthL widthU posSeen keySeen hk step fees
  -- the frames
  have clearKeeps : WorldKeeps manager
      ([keccakBytes (tickPre key p.tickLower.toInt), keccakBytes (tickPre key p.tickLower.toInt) + 1,
        keccakBytes (tickPre key p.tickLower.toInt) + 2] ++
      [keccakBytes (tickPre key p.tickUpper.toInt), keccakBytes (tickPre key p.tickUpper.toInt) + 1,
        keccakBytes (tickPre key p.tickUpper.toInt) + 2]) Wf Wc := by
    by_cases neg : p.liquidityDelta.toInt < 0
    · obtain ⟨Wl, cl, cu⟩ := clears neg
      refine (cl.keeps.widen fun x hx => ?_).append (cu.keeps.widen fun x hx => ?_)
      · by_cases f : flagL = 0
        · rw [ite_eq_left f] at hx; exact absurd hx List.not_mem_nil
        · rw [ite_eq_right f] at hx; exact hx
      · by_cases f : flagU = 0
        · rw [ite_eq_left f] at hx; exact absurd hx List.not_mem_nil
        · rw [ite_eq_right f] at hx; exact hx
    · rw [kept neg]; exact WorldKeeps.refl _ _ _
  have feesKeeps := fees.2.2.2.2.1
  obtain ⟨a0, a1, act, hδ, hact, hpd, liqJ, amKeeps⟩ :=
    AmountsAt.model amounts fits ⟨order, lowT, highT⟩
  have toWc : WorldKeeps manager (tailKeys key caller p) Wne Wc := step.keeps.append (feesKeeps.append clearKeeps)
  have fromNf : WorldKeeps manager ([positionSlot (liftBase key) caller p.tickLower p.tickUpper p.salt + 1,
      positionSlot (liftBase key) caller p.tickLower p.tickUpper p.salt + 2] ++
      ([keccakBytes (tickPre key p.tickLower.toInt), keccakBytes (tickPre key p.tickLower.toInt) + 1,
        keccakBytes (tickPre key p.tickLower.toInt) + 2] ++
      [keccakBytes (tickPre key p.tickUpper.toInt), keccakBytes (tickPre key p.tickUpper.toInt) + 1,
        keccakBytes (tickPre key p.tickUpper.toInt) + 2])) Wnf Wc := feesKeeps.append clearKeeps
  have hks := tailKeys_hashed key caller p posSeen lowSeen upSeen
  have hksAm := liquidityKey_hashed key base
  -- reads kept by the tail, then by the liquidity store
  have keptC {y : Bytes} (hy : y ∈ T) {i : Nat} (hi : i < 8) (sep : ∀ x j, TailWrites key caller p x j → x ≠ y ∨ j ≠ i) :
      sload manager Wc (hashSlot y i) = sload manager Wne (hashSlot y i) :=
    sload_kept_of_keeps apart toWc hks hy (mem_slotOffsets hi) sep
  have keptJ {y : Bytes} (hy : y ∈ T) {i : Nat} (hi : i < 8) (sep : y ≠ poolPre key ∨ i ≠ 3) :
      sload manager Wj (hashSlot y i) = sload manager Wc (hashSlot y i) :=
    sload_kept_of_keeps apart amKeeps hksAm hy (mem_slotOffsets hi) fun x j q => by
      obtain ⟨rfl, rfl⟩ := q
      rcases sep with s | s
      · exact Or.inl (Ne.symm s)
      · exact Or.inr (Ne.symm s)
  have slotC : slot0 Wc key = slot0 Wne key := keptC base (i := 0) (by decide) (tail_sepBase apart base)
  have tickC : tick Wc key = s1.tick := by
    rw [← R1.tickOfOn base]; unfold tick; rw [slotC]
  have priceC : sqrtPrice Wc key = s1.sqrtPrice := by
    rw [← R1.sqrtPriceOn base]; unfold sqrtPrice; rw [slotC]
  have liqC : liquidity Wc key = s1.liquidity := by
    rw [← R1.liquidityOn base]; unfold liquidity
    rw [Blanc.V4.Proof.poolBase_add, keptC base (i := 3) (by decide) (tail_sepBase apart base)]
  rw [tickC, priceC] at hδ
  rw [tickC, liqC] at hact
  have inI := Blanc.CL.Model.modifyLiquidityDelta_inI hδ
  rw [hpd] at cast0 cast1
  have charge := deltaSums_model inI.1 inI.2 f0 f1 cast0 cast1
  rw [← hpd] at charge
  refine ⟨_, (a0.toInt, a1.toInt), act, pu, fd, fun z => ?_, fun _ => ⟨hδ, hact⟩, charge, ?_⟩
  · unfold Blanc.CL.modifyLiquidityDelta at hδ
    unfold Blanc.CL.modifyLiquidityActive at hact
    rw [ite_eq_right (fun c => c ⟨order, lowT, highT⟩), ite_eq_left z, Option.some.injEq] at hδ
    rw [ite_eq_right (fun c => c.1 z), Option.some.injEq] at hact
    exact ⟨hδ.symm, hact.symm⟩
  -- worlds before the clears
  have toWf : WorldKeeps manager ([positionSlot (liftBase key) caller p.tickLower p.tickUpper p.salt] ++
      [positionSlot (liftBase key) caller p.tickLower p.tickUpper p.salt + 1,
        positionSlot (liftBase key) caller p.tickLower p.tickUpper p.salt + 2]) Wne Wf := step.keeps.append feesKeeps
  have hksF : ∀ x ∈ [positionSlot (liftBase key) caller p.tickLower p.tickUpper p.salt] ++
      [positionSlot (liftBase key) caller p.tickLower p.tickUpper p.salt + 1,
        positionSlot (liftBase key) caller p.tickLower p.tickUpper p.salt + 2],
      HashedBy T (fun y j => y = positionPre (toPos key caller p.tickLower p.tickUpper p.salt) ∧ j < 3) x := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rw [List.mem_singleton.mp hx]
      exact ⟨_, posSeen, 0, mem_slotOffsets (by decide), ⟨rfl, by decide⟩, positionKey0_toNat _ _ _ _ _⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨_, posSeen, 1, mem_slotOffsets (by decide), ⟨rfl, by decide⟩,
          positionKey_toNat _ _ _ _ _ 1 (by decide) rfl⟩
      · rw [List.mem_singleton.mp hx]
        exact ⟨_, posSeen, 2, mem_slotOffsets (by decide), ⟨rfl, by decide⟩,
          positionKey_toNat _ _ _ _ _ 2 (by decide) rfl⟩
  have tF (t : Int) (seen : tickPre key t ∈ T) : tickInfo Wf key t = tickInfo Wne key t := by
    have kept : ∀ j < 8, sload manager Wf (hashSlot (tickPre key t) j) = sload manager Wne (hashSlot (tickPre key t) j) :=
      fun j hj => sload_kept_of_keeps apart toWf hksF seen (mem_slotOffsets hj) fun x j' q => by
        obtain ⟨rfl, -⟩ := q
        exact Or.inl (tickPre_ne_positionPre key t rfl).symm
    unfold tickInfo
    rw [kept 0 (by decide), kept 1 (by decide), kept 2 (by decide)]
  have tJ (t : Int) (seen : tickPre key t ∈ T) : tickInfo Wj key t = tickInfo Wc key t := by
    unfold tickInfo
    rw [keptJ seen (i := 0) (by decide) (Or.inl (tickPre_ne_poolPre apart base t)),
      keptJ seen (i := 1) (by decide) (Or.inl (tickPre_ne_poolPre apart base t)),
      keptJ seen (i := 2) (by decide) (Or.inl (tickPre_ne_poolPre apart base t))]
  have tC (t : Int) (tw : Blanc.CL.InI 24 t) (seen : tickPre key t ∈ T) :
      tickInfo Wc key t = if p.liquidityDelta.toInt < 0 ∧
        ((flL = true ∧ t = p.tickLower.toInt) ∨ (flU = true ∧ t = p.tickUpper.toInt)) then default
        else tickInfo Wne key t := by
    by_cases neg : p.liquidityDelta.toInt < 0
    · obtain ⟨Wl, cl, cu⟩ := clears neg
      rw [cu.tickInfo_of apart upSeen widthU tw seen, cl.tickInfo_of apart lowSeen widthL tw seen, tF t seen]
      by_cases h1 : flagU ≠ 0 ∧ t = p.tickUpper.toInt
      · have c : (p.liquidityDelta.toInt < 0 ∧
            ((flL = true ∧ t = p.tickLower.toInt) ∨ (flU = true ∧ t = p.tickUpper.toInt))) := ⟨neg, Or.inr ⟨hU.mp h1.1, h1.2⟩⟩
        rw [ite_eq_left h1, ite_eq_left c]
      · rw [ite_eq_right h1]
        by_cases h2 : flagL ≠ 0 ∧ t = p.tickLower.toInt
        · have c : (p.liquidityDelta.toInt < 0 ∧
            ((flL = true ∧ t = p.tickLower.toInt) ∨ (flU = true ∧ t = p.tickUpper.toInt))) := ⟨neg, Or.inl ⟨hL.mp h2.1, h2.2⟩⟩
          rw [ite_eq_left h2, ite_eq_left c]
        · have c : ¬ (p.liquidityDelta.toInt < 0 ∧
            ((flL = true ∧ t = p.tickLower.toInt) ∨ (flU = true ∧ t = p.tickUpper.toInt))) :=
            fun c => c.2.elim (fun d => h2 ⟨hL.mpr d.1, d.2⟩) (fun d => h1 ⟨hU.mpr d.1, d.2⟩)
          rw [ite_eq_right h2, ite_eq_right c]
    · have c : ¬ (p.liquidityDelta.toInt < 0 ∧
          ((flL = true ∧ t = p.tickLower.toInt) ∨ (flU = true ∧ t = p.tickUpper.toInt))) := fun c => neg c.1
      rw [kept neg, tF t seen, ite_eq_right c]
  -- the bitmap and the base record
  have bmEq : ({ s1 with
        pos := Function.update s1.pos k
          ⟨if p.liquidityDelta = 0 then (s1.pos k).liquidity else liq.toNat,
            s1.insideU 0 p.tickLower.toInt p.tickUpper.toInt, s1.insideU 1 p.tickLower.toInt p.tickUpper.toInt⟩,
        live := if 0 < (if p.liquidityDelta = 0 then (s1.pos k).liquidity else liq.toNat) then insert k s1.live
          else s1.live.erase k,
        ticks := Blanc.CL.Model.clearedTicks p.liquidityDelta.toInt flL flU p.tickLower.toInt p.tickUpper.toInt
          s1.ticks,
        liquidity := act } : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW).bitmapWord = s1.bitmapWord :=
    clearedTicks_bitmap emptyL emptyU
  have baseJ {i : Nat} (hi : i < 8) (h3 : i ≠ 3) :
      sload manager Wj (hashSlot (poolPre key) i) = sload manager Wne (hashSlot (poolPre key) i) := by
    rw [keptJ base hi (Or.inr h3), keptC base hi (tail_sepBase apart base)]
  have posKey : poolPre (toPos key caller p.tickLower p.tickUpper p.salt).key ∈ T := base
  refine refinesOn_update R1 ?_ (fun i => ?_) rfl rfl rfl rfl rfl rfl rfl (fun _ => liqJ) (fun nb => absurd base nb)
    (fun t width seen => ?_) (fun t width unseen => ?_) (fun w width seen => ?_) (fun w width _ => congrFun bmEq w)
    (fun k' seen => ?_) (fun k' unseen => ?_)
  · unfold slot0 poolBase
    exact baseJ (by decide) (by decide)
  · unfold feeGrowthGlobal
    rw [Nat.add_assoc, Blanc.V4.Proof.poolBase_add]
    exact baseJ (by omega) (by omega)
  · show TickRefines _ (Blanc.CL.Model.clearedTicks _ flL flU _ _ s1.ticks t)
    rw [tJ t seen, tC t width seen]
    unfold Blanc.CL.Model.clearedTicks
    by_cases c : p.liquidityDelta.toInt < 0 ∧
        ((flL = true ∧ t = p.tickLower.toInt) ∨ (flU = true ∧ t = p.tickUpper.toInt))
    · rw [ite_eq_left c, ite_eq_left c]
      refine ⟨rfl, rfl, fun i => ?_⟩
      unfold Blanc.CL.TickInfo.outside Blanc.CL.Model.Tick.out
      split <;> rfl
    · rw [ite_eq_right c, ite_eq_right c]
      exact R1.tickOn width seen
  · have a : t ≠ p.tickLower.toInt := fun e => unseen (e ▸ lowSeen)
    have b : t ≠ p.tickUpper.toInt := fun e => unseen (e ▸ upSeen)
    show Blanc.CL.Model.clearedTicks _ flL flU _ _ s1.ticks t = s1.ticks t
    unfold Blanc.CL.Model.clearedTicks
    exact ite_eq_right fun c => c.2.elim (fun d => a d.2) (fun d => b d.2)
  · rw [congrFun bmEq w, ← R1.bitmapOn width seen]
    unfold bitmapWord
    rw [keptJ seen (i := 0) (by decide) (Or.inl (bitmapPre_ne_poolPre apart base w))]
    refine keptC seen (by decide) fun x j q => ?_
    rcases q with ⟨rfl, -⟩ | ⟨rfl | rfl, -⟩
    · exact Or.inl (bitmapPre_ne_positionPre key w rfl).symm
    · exact Or.inl (tickPre_ne_bitmapPre _ _ _)
    · exact Or.inl (tickPre_ne_bitmapPre _ _ _)
  · by_cases same : k' = k
    · subst same
      have hksClear : ∀ x ∈ [keccakBytes (tickPre key p.tickLower.toInt), keccakBytes (tickPre key p.tickLower.toInt) + 1,
          keccakBytes (tickPre key p.tickLower.toInt) + 2] ++
          [keccakBytes (tickPre key p.tickUpper.toInt), keccakBytes (tickPre key p.tickUpper.toInt) + 1,
          keccakBytes (tickPre key p.tickUpper.toInt) + 2],
          HashedBy T (fun y j => (y = tickPre key p.tickLower.toInt ∨ y = tickPre key p.tickUpper.toInt) ∧ j < 3) x :=
        hashedBy_append (fun x hx => (tickKeys_hashed key p.tickLower lowSeen x hx).mono fun _ _ q => ⟨Or.inl q.1, q.2⟩)
          (fun x hx => (tickKeys_hashed key p.tickUpper upSeen x hx).mono fun _ _ q => ⟨Or.inr q.1, q.2⟩)
      have keptClear {i : Nat} (hi : i < 8) :
          sload manager Wc (hashSlot (positionPre (toPos key caller p.tickLower p.tickUpper p.salt)) i) =
            sload manager Wf (hashSlot (positionPre (toPos key caller p.tickLower p.tickUpper p.salt)) i) :=
        sload_kept_of_keeps apart clearKeeps hksClear posSeen (mem_slotOffsets hi) fun x j q => by
          rcases q with ⟨rfl | rfl, -⟩ <;> exact Or.inl (tickPre_ne_positionPre key _ rfl)
      have toC {i : Nat} (hi : i < 8) :
          sload manager Wj (hashSlot (positionPre (toPos key caller p.tickLower p.tickUpper p.salt)) i) =
            sload manager Wf (hashSlot (positionPre (toPos key caller p.tickLower p.tickUpper p.salt)) i) := by
        rw [keptJ posSeen hi (Or.inl (positionPre_ne_poolPre apart posKey)), keptClear hi]
      show PositionRefines Wj (posOf key k') (Function.update s1.pos k' _ k')
      rw [Function.update_self, hk]
      have posR := R1.positionOn k' seen
      rw [hk] at posR
      refine ⟨?_, fun j => ?_⟩
      · rw [posLiq_sget]
        have e0 := positionKey0_toNat key caller p.tickLower p.tickUpper p.salt
        rw [sget_of_sload e0 (toC (by decide))]
        obtain ⟨ne01, ne02, -⟩ := liquidity_slot_ne (positionSlot (liftBase key) caller p.tickLower p.tickUpper p.salt)
        rw [feesKeeps.storage _ (fun m => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at m
          rcases m with m | m
          · exact ne01 m
          · exact ne02 m)]
        show _ = (if p.liquidityDelta = 0 then (s1.pos k').liquidity else liq.toNat)
        by_cases zero : p.liquidityDelta = 0
        · rw [ite_eq_left zero, (step.1 zero).2.2, ← posLiq_sget]
          exact posR.liquidity
        · obtain ⟨add, stored, -⟩ := step.2 zero
          rw [ite_eq_right zero, stored, packedLow128_toNat,
            Nat.mod_eq_of_lt (Blanc.CL.LiquidityMath.addDelta_eq add).2]
      · rw [posLast_sget]
        have ej := positionKey_toNat key caller p.tickLower p.tickUpper p.salt (outKey j) (by omega) (outKey_toNat j)
        rw [sget_of_sload ej (toC (by omega))]
        obtain ⟨-, -, -, -, -, w1, w2⟩ := fees
        have word : sget Wf manager (positionSlot (liftBase key) caller p.tickLower p.tickUpper p.salt + outKey j) =
            insideWord Wne manager (liftBase key) p.tickLower p.tickUpper (Nat.toU256 (1 + j.val)) := by
          unfold outKey
          by_cases h : j = 0
          · rw [ite_eq_left h, w1, h]; rfl
          · rw [ite_eq_right h, w2, show j = 1 by omega]; rfl
        rw [word, inside_model R1 base lowSeen upSeen widthL widthU j, Blanc.CL.wrapU_emod]
        unfold Blanc.CL.Model.Position.last
        by_cases h : j = 0
        · rw [ite_eq_left h, h]
        · rw [ite_eq_right h, show j = 1 by omega]
    · have posR := R1.positionOn k' seen
      have sep : ∀ i x j, TailWrites key caller p x j → x ≠ positionPre (posOf key k') ∨ j ≠ i := fun i x j q => by
        rcases q with ⟨rfl, -⟩ | ⟨rfl | rfl, -⟩
        · exact Or.inl fun e => same (posKey_eq_of_positionPre apart (by rw [hk]; exact keySeen) seen.2
            (by rw [← e, hk]))
        · exact Or.inl (tickPre_ne_positionPre key _ rfl)
        · exact Or.inl (tickPre_ne_positionPre key _ rfl)
      have keep {i : Nat} (hi : i < 8) :
          sload manager Wj (hashSlot (positionPre (posOf key k')) i) =
            sload manager Wne (hashSlot (positionPre (posOf key k')) i) := by
        rw [keptJ seen.1 hi (Or.inl (positionPre_ne_poolPre apart base)), keptC seen.1 hi (sep i)]
      show PositionRefines Wj (posOf key k') (Function.update s1.pos k _ k')
      rw [Function.update_of_ne same]
      refine ⟨?_, fun i => ?_⟩
      · unfold positionLiquidity
        rw [keep (by decide)]
        exact posR.liquidity
      · unfold positionLast
        rw [keep (by omega)]
        exact posR.last i
  · have ne : k' ≠ k := fun e => unseen (by rw [e, hk]; exact ⟨posSeen, keySeen⟩)
    exact Function.update_of_ne ne _ _

end

end Blanc.V4.Proof

import Blanc.Uniswap.V4.Proof.ModifyLiquidityRefines

/-!
# `modifyLiquidity`'s tick updates against the model

`ticksWritten_refinesOn`: from the walk of both tick updates and both conditional bitmap flips
(`TicksWrittenAtB`), a model pool the masked store refines before them returns from the model's
`updateTicks`, and the masked store after them refines its result. The two flip flags of the walk
are the model's.

`FlipAt.bitmap` reads one conditional `flipTick` against the bitmap the model's tick records
imply; `TicksWrittenAtB.keeps` is the update's world frame.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.Lift Blanc.Lift.UniswapV4.PoolManager

/-- **One conditional `flipTick` against the model's bitmap.** When the flag is set exactly as the
tick changes between empty and nonempty in the model, the flipped word is the model's word for the
tick, and every listed `int16` bitmap word stays the model's. -/
theorem _root_.Blanc.Lift.UniswapV4.PoolManager.FlipAt.bitmap {T : List Bytes} (apart : PreApart (T ++ constantPres)) {key : PoolKey}
    {flag tickW spW : U256} {X X' : World} (h : FlipAt manager flag (liftBase key) tickW spW X X')
    (hsp : ((Bytes.toU256 [2]).signextend spW).toInt = key.tickSpacing.val)
    (low : -(2 : Int) ^ 23 ≤ tickW.toInt) (high : tickW.toInt < 2 ^ 23)
    {x x' : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW} (spacing : x.tickSpacing = key.tickSpacing.val)
    (sp' : x'.tickSpacing = x.tickSpacing) (one : 1 ≤ x.tickSpacing) (most : x.tickSpacing ≤ 32767)
    (ticks' : ∀ t, t ≠ tickW.toInt → x'.ticks t = x.ticks t)
    (flagIff : flag ≠ 0 ↔ ¬ (0 < (x'.ticks tickW.toInt).gross ↔ 0 < (x.ticks tickW.toInt).gross))
    (listed : flag ≠ 0 → bitmapPre key (tickW.toInt / key.tickSpacing.val / 256) ∈ T)
    (rel : ∀ w, Blanc.CL.InI 16 w → bitmapPre key w ∈ T → bitmapWord X key w = x.bitmapWord w) :
    (flag ≠ 0 → tickW.toInt % x.tickSpacing = 0) ∧
      (flag ≠ 0 → (flipWordPos tickW spW).toInt = tickW.toInt / key.tickSpacing.val / 256) ∧
      (∀ w, Blanc.CL.InI 16 w → bitmapPre key w ∈ T → bitmapWord X' key w = x'.bitmapWord w) ∧
      (∀ w, Blanc.CL.InI 16 w → bitmapPre key w ∉ T → x'.bitmapWord w = x.bitmapWord w) := by
  by_cases zero : flag = 0
  · have same : x'.bitmapWord = x.bitmapWord := by
      refine Blanc.CL.Model.bitmapWord_of_iff sp' fun t => ?_
      by_cases ht : t = tickW.toInt
      · subst ht
        exact not_not.mp ((not_congr flagIff).mp (not_not.mpr zero))
      · rw [ticks' t ht]
    rw [h.1 zero, same]
    exact ⟨fun n => absurd zero n, fun n => absurd zero n, rel, fun _ _ _ => rfl⟩
  obtain ⟨aligned, stored, keeps⟩ := h.2 zero
  rw [← spacing] at hsp
  obtain ⟨w0, b0, hb, width0, split, wordPos, mask⟩ := flip_word hsp one most low high aligned
  have flipped := flagIff.mp zero
  have w0Eq : tickW.toInt / key.tickSpacing.val / 256 = w0 := by
    rw [← spacing, split, Int.mul_ediv_cancel _ (by omega)]
    omega
  have listed0 := listed zero
  rw [w0Eq] at listed0
  have model := Blanc.CL.Model.bitmapWord_flip (s := x) (s' := x') sp' (by omega) hb
    (fun t ht => by rw [ticks' t (by rw [split]; exact ht)])
    (by rw [← split]; constructor
        · intro a b; exact flipped ⟨fun _ => b, fun _ => a⟩
        · intro a; by_contra b; exact flipped ⟨fun c => absurd c b, fun c => absurd c a⟩)
  have slotNat : (tickBitmapSlot (liftBase key) (flipWordPos tickW spW)).toNat = hashSlot (bitmapPre key w0) 0 := by
    rw [tickBitmapSlot_eq, wordPos]
  refine ⟨fun _ => by rw [split]; exact Int.mul_emod_left _ _, fun _ => wordPos.trans w0Eq.symm,
    fun w width seen => ?_, fun w width unseen => ?_⟩
  · rw [model w]
    by_cases same : w = w0
    · subst same
      rw [ite_eq_left rfl, ← rel w width seen]
      unfold bitmapWord
      rw [sload_eq_sget, sload_eq_sget, ← slotNat, toU256_toNat, stored, U256.toNat_xor, mask]
    · rw [ite_eq_right same, ← rel w width seen]
      exact sload_kept_of_keeps apart keeps (Q := fun y j => y = bitmapPre key w0 ∧ j = 0)
        (fun k hk => ⟨bitmapPre key w0, listed0, 0, mem_slotOffsets (by decide), ⟨rfl, rfl⟩,
          by rw [List.mem_singleton.mp hk, slotNat]⟩) seen (mem_slotOffsets (by decide))
        (fun y j q => Or.inl (by rw [q.1]; exact bitmapPre_ne_of_ne width0 width (Ne.symm same)))
  · rw [model w]
    by_cases same : w = w0
    · subst same; exact absurd listed0 unseen
    · exact ite_eq_right same

/-! ## Reading tick and pool words through the lift keys -/

/-- The lift offset of side `i`'s growth word in a tick record and in the pool record. -/
def outKey (i : Fin 2) : U256 := if i = 0 then 1 else 2

theorem outKey_toNat (i : Fin 2) : (outKey i).toNat = 1 + i.val := by
  unfold outKey
  by_cases h : i = 0
  · rw [ite_eq_left h, h]; rfl
  · rw [ite_eq_right h, show i = 1 by omega]; rfl

theorem sload_of_key {W : World} {x : Bytes} {j : Nat} {k : U256} (h : k.toNat = hashSlot x j) :
    sload manager W (hashSlot x j) = (sget W manager k).toNat := by
  rw [sload_eq_sget, ← h, toU256_toNat]


theorem sget_of_sload {X Y : World} {x : Bytes} {j : Nat} {k : U256} (h : k.toNat = hashSlot x j)
    (e : sload manager X (hashSlot x j) = sload manager Y (hashSlot x j)) : sget X manager k = sget Y manager k :=
  U256.toNat_inj _ _ (by rw [← sload_of_key h, ← sload_of_key h]; exact e)

theorem tickInfo_gross_sget (W : World) (key : PoolKey) (tickW : U256) :
    (tickInfo W key tickW.toInt).liquidityGross = (sget W manager (keccakBytes (tickPre key tickW.toInt))).toNat % 2 ^ 128 :=
  (liquidityTick_gross W key tickW).symm

theorem tickInfo_net_sget (W : World) (key : PoolKey) (tickW : U256) :
    (tickInfo W key tickW.toInt).liquidityNet =
      ((sget W manager (keccakBytes (tickPre key tickW.toInt))).arithmeticShiftRight 128).toInt :=
  (liquidityTick_net W key tickW).symm

theorem tickInfo_out_sget (W : World) (key : PoolKey) (tickW : U256) (i : Fin 2) :
    (tickInfo W key tickW.toInt).outside i = (sget W manager (keccakBytes (tickPre key tickW.toInt) + outKey i)).toNat := by
  have e := tickKey_toNat key tickW (outKey i) (outKey_toNat i)
  rw [← sload_of_key e]
  unfold tickInfo Blanc.CL.TickInfo.outside
  by_cases h : i = 0
  · rw [ite_eq_left h, h]; rfl
  · rw [ite_eq_right h, show i = 1 by omega]; rfl

theorem global_sget (W : World) (key : PoolKey) (i : Fin 2) :
    feeGrowthGlobal W key i = (sget W manager (liftBase key + outKey i)).toNat := by
  have e := baseKey_toNat key (outKey i) (j := 1 + i.val) (by omega) (outKey_toNat i)
  rw [← sload_of_key e]
  unfold feeGrowthGlobal
  rw [Nat.add_assoc, Blanc.V4.Proof.poolBase_add]

/-! ## The update's frame -/

/-- The keys the two tick updates and the two flips write. -/
def ticksWrittenKeys (key : PoolKey) (p : ModifyLiquidityParams) (flagL flagU spW : U256) : List U256 :=
  [keccakBytes (tickPre key p.tickLower.toInt), keccakBytes (tickPre key p.tickLower.toInt) + 1,
    keccakBytes (tickPre key p.tickLower.toInt) + 2] ++
  ([keccakBytes (tickPre key p.tickUpper.toInt) + 1, keccakBytes (tickPre key p.tickUpper.toInt) + 2] ++
  ([keccakBytes (tickPre key p.tickUpper.toInt)] ++
  ((if flagL = 0 then [] else [tickBitmapSlot (liftBase key) (flipWordPos p.tickLower spW)]) ++
  (if flagU = 0 then [] else [tickBitmapSlot (liftBase key) (flipWordPos p.tickUpper spW)]))))

/-- The flags of the two flips. -/
abbrev lowerFlag (F : Frame.Run.Node) (key : PoolKey) (p : ModifyLiquidityParams) (gross : U256) : U256 :=
  liquidityFlipWord (sget F.start.state.world manager (keccakBytes (tickPre key p.tickLower.toInt))) gross

abbrev upperFlag (nU : Frame.Run.Node) (key : PoolKey) (p : ModifyLiquidityParams) (grossU : U256) : U256 :=
  liquidityFlipWord (sget nU.start.state.world manager (keccakBytes (tickPre key p.tickUpper.toInt))) grossU

/-- **The tick updates' world frame.** -/
theorem _root_.Blanc.Lift.UniswapV4.PoolManager.TicksWrittenAtB.keeps {F nU ne : Frame.Run.Node} {key : PoolKey} {p : ModifyLiquidityParams} {r : Nat}
    {gross net grossU netU off len : U256} {Wi W2 W3 : World}
    (tw : TicksWrittenAtB F nU ne key p r gross net grossU netU off len Wi W2 W3) :
    WorldKeeps manager (ticksWrittenKeys key p (lowerFlag F key p gross) (upperFlag nU key p grossU)
      ((Bytes.toU256 [2]).signextend (nU.start.state.memory.wordAt (r + 0x80)))) F.start.state.world ne.start.state.world :=
  tw.upper.lower.keeps.append (tw.outside.keeps.append (tw.storeKeeps.append
    (tw.lowerFlip.keeps.append tw.upperFlip.keeps)))

/-! ## The written tick records -/

section Records

variable {T : List Bytes} (apart : PreApart (T ++ constantPres)) {F nU ne : Frame.Run.Node} {key : PoolKey} {r : Nat}
  {p : ModifyLiquidityParams} {gross net grossU netU off len : U256} {Wi W2 W3 : World}

/-- The record `updatedTick` writes, side by side. -/
theorem updatedTick_out {K : Type} [Blanc.CL.Model.PositionKey K] (s : Blanc.CL.Model.Pool K) (t d : Int)
    (u : Bool) (g : Nat) (i : Fin 2) :
    (Blanc.CL.Model.updatedTick s t d u g).out i =
      if (s.ticks t).gross = 0 ∧ t ≤ s.tick then s.global i else (s.ticks t).out i := by
  unfold Blanc.CL.Model.updatedTick Blanc.CL.Model.Tick.out Blanc.CL.Model.Pool.global
  by_cases h : i = 0
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]

/-- An outside word initialised from the global growth when the tick was empty and at or below the
stored tick, and kept otherwise, is the model's `updatedTick` outside growth. -/
theorem outside_init {W W' : World} {s : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW}
    (R : Blanc.CL.Model.Refines (poolStoreOn T W key) s) (base : poolPre key ∈ T) {tickW : U256}
    (width : Blanc.CL.InI 24 tickW.toInt) (seen : tickPre key tickW.toInt ∈ T)
    (init : (sget W manager (keccakBytes (tickPre key tickW.toInt))).and mask128W = 0 ∧ tickW.toInt ≤ tick W key →
      ∀ i, sget W' manager (keccakBytes (tickPre key tickW.toInt) + outKey i) = sget W manager (liftBase key + outKey i))
    (keep : ¬ ((sget W manager (keccakBytes (tickPre key tickW.toInt))).and mask128W = 0 ∧ tickW.toInt ≤ tick W key) →
      ∀ i, sget W' manager (keccakBytes (tickPre key tickW.toInt) + outKey i) =
        sget W manager (keccakBytes (tickPre key tickW.toInt) + outKey i)) (i : Fin 2) :
    ((sget W' manager (keccakBytes (tickPre key tickW.toInt) + outKey i)).toNat : Int) =
      (if (s.ticks tickW.toInt).gross = 0 ∧ tickW.toInt ≤ s.tick then s.global i else (s.ticks tickW.toInt).out i)
        % 2 ^ 256 := by
  have tr := R.tickOn width seen
  have cond : ((sget W manager (keccakBytes (tickPre key tickW.toInt))).and mask128W = 0 ∧ tickW.toInt ≤ tick W key) ↔
      ((s.ticks tickW.toInt).gross = 0 ∧ tickW.toInt ≤ s.tick) := by
    rw [and_mask128_eq_zero_iff, ← tickInfo_gross_sget, tr.gross, R.tickOfOn base]
  by_cases c : (sget W manager (keccakBytes (tickPre key tickW.toInt))).and mask128W = 0 ∧ tickW.toInt ≤ tick W key
  · rw [init c i, ite_eq_left (cond.mp c), ← global_sget]
    exact R.globalOn base i
  · rw [keep c i, ite_eq_right ((not_congr cond).mp c), ← tickInfo_out_sget]
    exact tr.outside i


/-- What the tick updates write after the lower tick: the upper tick's record and the flipped
bitmap words. -/
def TailQ (key : PoolKey) (p : ModifyLiquidityParams) (x : Bytes) (j : Nat) : Prop :=
  (x = tickPre key p.tickUpper.toInt ∧ j < 3) ∨ ((∃ w, x = bitmapPre key w) ∧ j = 0)

theorem upperTail_hashed {T : List Bytes} (key : PoolKey) (p : ModifyLiquidityParams) {flagL flagU spW : U256}
    (bmL : flagL ≠ 0 → bitmapPre key (flipWordPos p.tickLower spW).toInt ∈ T)
    (bmU : flagU ≠ 0 → bitmapPre key (flipWordPos p.tickUpper spW).toInt ∈ T)
    (upSeen : tickPre key p.tickUpper.toInt ∈ T) :
    ∀ k ∈ [keccakBytes (tickPre key p.tickUpper.toInt) + 1, keccakBytes (tickPre key p.tickUpper.toInt) + 2] ++
      ([keccakBytes (tickPre key p.tickUpper.toInt)] ++
      ((if flagL = 0 then [] else [tickBitmapSlot (liftBase key) (flipWordPos p.tickLower spW)]) ++
      (if flagU = 0 then [] else [tickBitmapSlot (liftBase key) (flipWordPos p.tickUpper spW)]))),
      HashedBy T (TailQ key p) k := by
  intro k hk
  rcases List.mem_append.mp hk with hk | hk
  · rcases List.mem_cons.mp hk with rfl | hk
    · exact ⟨_, upSeen, 1, mem_slotOffsets (by decide), Or.inl ⟨rfl, by decide⟩, tickKey_toNat key p.tickUpper 1 rfl⟩
    · rw [List.mem_singleton.mp hk]
      exact ⟨_, upSeen, 2, mem_slotOffsets (by decide), Or.inl ⟨rfl, by decide⟩, tickKey_toNat key p.tickUpper 2 rfl⟩
  rcases List.mem_append.mp hk with hk | hk
  · rw [List.mem_singleton.mp hk]
    exact ⟨_, upSeen, 0, mem_slotOffsets (by decide), Or.inl ⟨rfl, by decide⟩, tickKey0_toNat key p.tickUpper⟩
  rcases List.mem_append.mp hk with hk | hk
  · exact (flipKey_hashed key bmL k hk).mono fun _ _ q => Or.inr q
  · exact (flipKey_hashed key bmU k hk).mono fun _ _ q => Or.inr q

include apart in
/-- **The lower tick's record after the update** is the model's `updatedTick`. -/
theorem _root_.Blanc.Lift.UniswapV4.PoolManager.TicksWrittenAtB.lowerTick
    (tw : TicksWrittenAtB F nU ne key p r gross net grossU netU off len Wi W2 W3)
    (base : poolPre key ∈ T) (lowSeen : tickPre key p.tickLower.toInt ∈ T)
    (upSeen : tickPre key p.tickUpper.toInt ∈ T) (distinct : p.tickLower.toInt ≠ p.tickUpper.toInt)
    (widthL : Blanc.CL.InI 24 p.tickLower.toInt) (widthU : Blanc.CL.InI 24 p.tickUpper.toInt)
    (bmL : lowerFlag F key p gross ≠ 0 → bitmapPre key (flipWordPos p.tickLower
      ((Bytes.toU256 [2]).signextend (nU.start.state.memory.wordAt (r + 0x80)))).toInt ∈ T)
    (bmU : upperFlag nU key p grossU ≠ 0 → bitmapPre key (flipWordPos p.tickUpper
      ((Bytes.toU256 [2]).signextend (nU.start.state.memory.wordAt (r + 0x80)))).toInt ∈ T)
    {s : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW} (R : Blanc.CL.Model.Refines (poolStoreOn T F.start.state.world key) s) :
    TickRefines (tickInfo ne.start.state.world key p.tickLower.toInt)
      (Blanc.CL.Model.updatedTick s p.tickLower.toInt p.liquidityDelta.toInt false gross.toNat) := by
  have tail := tw.outside.keeps.append (tw.storeKeeps.append (tw.lowerFlip.keeps.append tw.upperFlip.keeps))
  have hks := upperTail_hashed key p bmL bmU upSeen
  have kept : ∀ j < 8, sload manager ne.start.state.world (hashSlot (tickPre key p.tickLower.toInt) j) =
      sload manager nU.start.state.world (hashSlot (tickPre key p.tickLower.toInt) j) := fun j hj =>
    sload_kept_of_keeps (Q := TailQ key p) apart tail hks lowSeen (mem_slotOffsets hj) fun x j' q => by
      rcases q with ⟨rfl, -⟩ | ⟨⟨w, rfl⟩, -⟩
      · exact Or.inl (tickPre_ne_of_ne widthU widthL (Ne.symm distinct))
      · exact Or.inl (tickPre_ne_bitmapPre _ _ _).symm
  have same : tickInfo ne.start.state.world key p.tickLower.toInt = tickInfo nU.start.state.world key p.tickLower.toInt := by
    unfold tickInfo
    rw [kept 0 (by decide), kept 1 (by decide), kept 2 (by decide)]
  have tr := R.tickOn widthL lowSeen
  obtain ⟨vG, vN⟩ := tw.upper.lower.values
  have add := (Blanc.CL.LiquidityMath.addDelta_eq tw.upper.lower.grossAdd).1
  have out := tw.upper.lower.outside
  unfold LowerOutsideAt at out
  dsimp only at out
  rw [same]
  refine ⟨?_, ?_, fun i => ?_⟩
  · unfold Blanc.CL.Model.updatedTick
    dsimp only at vG ⊢
    omega
  · unfold Blanc.CL.Model.updatedTick
    dsimp only at vN ⊢
    rw [vN, tr.net]
    rfl
  · rw [tickInfo_out_sget, updatedTick_out]
    refine outside_init R base widthL lowSeen (fun c i => ?_) (fun c i => ?_) i
    · obtain ⟨one, two⟩ := out.1 c
      unfold outKey
      by_cases h : i = 0
      · (try rw [ite_eq_left h]); exact one
      · (try rw [ite_eq_right h])
        refine two fun e => ?_
        have := congrArg U256.toNat e
        rw [tickKey_toNat key p.tickLower 1 (j := 1) rfl, baseKey_toNat key 2 (j := 2) (by decide) rfl] at this
        exact hashSlot_ne_of_preApart apart (List.mem_append_left _ lowSeen) (List.mem_append_left _ base)
          (mem_slotOffsets (by decide)) (mem_slotOffsets (by decide))
          (Or.inl (tickPre_ne_poolPre apart base _)) this
    · obtain ⟨one, two⟩ := out.2 c
      unfold outKey
      by_cases h : i = 0
      · (try rw [ite_eq_left h]); exact one
      · (try rw [ite_eq_right h]); exact two

include apart in
/-- **The upper tick's record after the update** is the model's `updatedTick` (on the pool after the
lower tick's, whose upper record is the original). -/
theorem _root_.Blanc.Lift.UniswapV4.PoolManager.TicksWrittenAtB.upperTick
    (tw : TicksWrittenAtB F nU ne key p r gross net grossU netU off len Wi W2 W3)
    (base : poolPre key ∈ T) (lowSeen : tickPre key p.tickLower.toInt ∈ T)
    (upSeen : tickPre key p.tickUpper.toInt ∈ T) (distinct : p.tickLower.toInt ≠ p.tickUpper.toInt)
    (widthL : Blanc.CL.InI 24 p.tickLower.toInt) (widthU : Blanc.CL.InI 24 p.tickUpper.toInt)
    (bmL : lowerFlag F key p gross ≠ 0 → bitmapPre key (flipWordPos p.tickLower
      ((Bytes.toU256 [2]).signextend (nU.start.state.memory.wordAt (r + 0x80)))).toInt ∈ T)
    (bmU : upperFlag nU key p grossU ≠ 0 → bitmapPre key (flipWordPos p.tickUpper
      ((Bytes.toU256 [2]).signextend (nU.start.state.memory.wordAt (r + 0x80)))).toInt ∈ T)
    {s : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW} (R : Blanc.CL.Model.Refines (poolStoreOn T F.start.state.world key) s) :
    TickRefines (tickInfo ne.start.state.world key p.tickUpper.toInt)
      (Blanc.CL.Model.updatedTick s p.tickUpper.toInt p.liquidityDelta.toInt true grossU.toNat) ∧
      tickInfo nU.start.state.world key p.tickUpper.toInt = tickInfo F.start.state.world key p.tickUpper.toInt := by
  have lowQ := tickKeys_hashed key p.tickLower lowSeen
  have keptU : ∀ j < 8, sload manager nU.start.state.world (hashSlot (tickPre key p.tickUpper.toInt) j) =
      sload manager F.start.state.world (hashSlot (tickPre key p.tickUpper.toInt) j) := fun j hj =>
    sload_kept_of_keeps apart tw.upper.lower.keeps lowQ upSeen (mem_slotOffsets hj) fun x j' q => by
      obtain ⟨rfl, -⟩ := q; exact Or.inl (tickPre_ne_of_ne widthL widthU distinct)
  have keptB : ∀ j < 8, sload manager nU.start.state.world (hashSlot (poolPre key) j) =
      sload manager F.start.state.world (hashSlot (poolPre key) j) := fun j hj =>
    sload_kept_of_keeps apart tw.upper.lower.keeps lowQ base (mem_slotOffsets hj) fun x j' q => by
      obtain ⟨rfl, -⟩ := q; exact Or.inl (tickPre_ne_poolPre apart base _)
  have flipQ := hashedBy_append (flipKey_hashed key bmL) (flipKey_hashed key bmU)
  have kept0 : ∀ j < 8, sload manager ne.start.state.world (hashSlot (tickPre key p.tickUpper.toInt) j) =
      sload manager W2 (hashSlot (tickPre key p.tickUpper.toInt) j) := fun j hj =>
    sload_kept_of_keeps apart (tw.lowerFlip.keeps.append tw.upperFlip.keeps) flipQ upSeen (mem_slotOffsets hj)
      fun x j' q => by obtain ⟨⟨w, rfl⟩, -⟩ := q; exact Or.inl (tickPre_ne_bitmapPre _ _ _).symm
  have storeQ : ∀ k ∈ [keccakBytes (tickPre key p.tickUpper.toInt)],
      HashedBy T (fun x j => x = tickPre key p.tickUpper.toInt ∧ j = 0) k := fun k hk => by
    rw [List.mem_singleton.mp hk]
    exact ⟨_, upSeen, 0, mem_slotOffsets (by decide), ⟨rfl, rfl⟩, tickKey0_toNat key p.tickUpper⟩
  have kept12 : ∀ j < 8, j ≠ 0 → sload manager W2 (hashSlot (tickPre key p.tickUpper.toInt) j) =
      sload manager Wi (hashSlot (tickPre key p.tickUpper.toInt) j) := fun j hj nz =>
    sload_kept_of_keeps apart tw.storeKeeps storeQ upSeen (mem_slotOffsets hj) fun x j' q => by
      obtain ⟨-, rfl⟩ := q; exact Or.inr (Ne.symm nz)
  have same : tickInfo nU.start.state.world key p.tickUpper.toInt = tickInfo F.start.state.world key p.tickUpper.toInt := by
    unfold tickInfo
    rw [keptU 0 (by decide), keptU 1 (by decide), keptU 2 (by decide)]
  have tickSame : tick nU.start.state.world key = tick F.start.state.world key := by
    unfold tick slot0 poolBase
    rw [keptB 0 (by decide)]
  have tr := R.tickOn widthU upSeen
  obtain ⟨sum, small⟩ := Blanc.CL.LiquidityMath.addDelta_eq tw.upper.add
  have decode := packed_decode small tw.netFits
  have w0 : sget ne.start.state.world manager (keccakBytes (tickPre key p.tickUpper.toInt)) =
      sget W2 manager (keccakBytes (tickPre key p.tickUpper.toInt)) :=
    sget_of_sload (tickKey0_toNat key p.tickUpper) (kept0 0 (by decide))
  have wout (i : Fin 2) : sget ne.start.state.world manager (keccakBytes (tickPre key p.tickUpper.toInt) + outKey i) =
      sget Wi manager (keccakBytes (tickPre key p.tickUpper.toInt) + outKey i) := by
    have e := tickKey_toNat key p.tickUpper (outKey i) (outKey_toNat i)
    exact (sget_of_sload e (kept0 _ (by omega))).trans (sget_of_sload e (kept12 _ (by omega) (by omega)))
  have woutU (i : Fin 2) : sget nU.start.state.world manager (keccakBytes (tickPre key p.tickUpper.toInt) + outKey i) =
      sget F.start.state.world manager (keccakBytes (tickPre key p.tickUpper.toInt) + outKey i) :=
    sget_of_sload (tickKey_toNat key p.tickUpper (outKey i) (outKey_toNat i)) (keptU _ (by omega))
  have woutB (i : Fin 2) : sget nU.start.state.world manager (liftBase key + outKey i) =
      sget F.start.state.world manager (liftBase key + outKey i) :=
    sget_of_sload (baseKey_toNat key (outKey i) (j := 1 + i.val) (by omega) (outKey_toNat i)) (keptB _ (by omega))
  have w0U : sget nU.start.state.world manager (keccakBytes (tickPre key p.tickUpper.toInt)) =
      sget F.start.state.world manager (keccakBytes (tickPre key p.tickUpper.toInt)) :=
    sget_of_sload (tickKey0_toNat key p.tickUpper) (keptU 0 (by decide))
  have out := tw.outside
  unfold UpperOutsideAt at out
  dsimp only at out
  rw [w0U, tickSame] at out
  refine ⟨⟨?_, ?_, fun i => ?_⟩, same⟩
  · rw [tickInfo_gross_sget, w0, tw.stored, decode.1]
    rfl
  · rw [tickInfo_net_sget, w0, tw.stored, decode.2, tw.netSub, same, tr.net]
    rfl
  · rw [tickInfo_out_sget, updatedTick_out]
    refine outside_init R base widthU upSeen (fun c i => ?_) (fun c i => ?_) i
    · obtain ⟨-, one, two⟩ := out.1 c
      rw [wout, ← woutB]
      unfold outKey
      by_cases h : i = 0
      · (try rw [ite_eq_left h]); exact one
      · (try rw [ite_eq_right h])
        refine two fun e => ?_
        have := congrArg U256.toNat e
        rw [tickKey_toNat key p.tickUpper 1 (j := 1) rfl, baseKey_toNat key 2 (j := 2) (by decide) rfl] at this
        exact hashSlot_ne_of_preApart apart (List.mem_append_left _ upSeen) (List.mem_append_left _ base)
          (mem_slotOffsets (by decide)) (mem_slotOffsets (by decide))
          (Or.inl (tickPre_ne_poolPre apart base _)) this
    · rw [wout, out.2 c, woutU]

end Records

/-! ## The whole update -/

/-- What the whole tick update writes: both tick records and the flipped bitmap words. -/
def AllQ (key : PoolKey) (p : ModifyLiquidityParams) (x : Bytes) (j : Nat) : Prop :=
  ((x = tickPre key p.tickLower.toInt ∨ x = tickPre key p.tickUpper.toInt) ∧ j < 3) ∨
    ((∃ w, x = bitmapPre key w) ∧ j = 0)

theorem ticksWrittenKeys_hashed {T : List Bytes} (key : PoolKey) (p : ModifyLiquidityParams) {flagL flagU spW : U256}
    (bmL : flagL ≠ 0 → bitmapPre key (flipWordPos p.tickLower spW).toInt ∈ T)
    (bmU : flagU ≠ 0 → bitmapPre key (flipWordPos p.tickUpper spW).toInt ∈ T)
    (lowSeen : tickPre key p.tickLower.toInt ∈ T) (upSeen : tickPre key p.tickUpper.toInt ∈ T) :
    ∀ k ∈ ticksWrittenKeys key p flagL flagU spW, HashedBy T (AllQ key p) k := by
  unfold ticksWrittenKeys
  refine hashedBy_append (fun k hk => (tickKeys_hashed key p.tickLower lowSeen k hk).mono fun _ _ q =>
    Or.inl ⟨Or.inl q.1, q.2⟩) (fun k hk => (upperTail_hashed key p bmL bmU upSeen k hk).mono fun _ _ q => ?_)
  rcases q with ⟨e, j⟩ | b
  · exact Or.inl ⟨Or.inr e, j⟩
  · exact Or.inr b

/-- The flag of a tick whose gross liquidity moves from the stored `before` to `after`. -/
theorem flag_iff {before after : U256} {g : Nat} (hg : before.toNat % 2 ^ 128 = g) (small : after.toNat < 2 ^ 128) :
    liquidityFlipWord before after ≠ 0 ↔ (decide (after.toNat = 0) != decide (g = 0)) = true := by
  rw [liquidityFlipWord_ne_zero_iff, hg, Nat.mod_eq_of_lt small, bne_iff_ne, ne_eq, decide_eq_decide]

theorem bne_iff_pos {a b : Nat} : (decide (a = 0) != decide (b = 0)) = true ↔ ¬ (0 < a ↔ 0 < b) := by
  rw [bne_iff_ne, ne_eq, decide_eq_decide]
  omega

end Blanc.V4.Proof

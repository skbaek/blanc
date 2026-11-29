import Blanc.Lift.UniswapV4.PoolManager.SwapEntryGuards
import Blanc.CL.FeeLaws

/-!
# Relating the Pool.swap entry to its initial loop state

The pool key fixes the storage readers. The allocated result and step areas lie
above the caller's parameters, so the first loop iteration reads the same
parameters and all three initialized result fields.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits Blanc.CL

/-- The loop's initial storage relation holds for the statement's actual pool
view on every finite set of preimages. -/
theorem swapEntryStorage (W : Jaune.World) (key : V4.PoolKey) (S : List Bytes) :
    StorageRelOn S W V4.manager (liftBase key) (V4.poolView W key) (V4.poolView W key).ticks := by
  refine ⟨?_, (feeGrowthGlobal_eq W key 0).symm, (feeGrowthGlobal_eq W key 1).symm, ?_⟩
  · intro pos _
    change bitmapAt W V4.manager (liftBase key) pos = V4.bitmapWord W key pos
    rw [bitmapWord_eq, bitmapAt, wordOfInt_eq_intW]
    rfl
  · intro t h1 h2 _
    let ti : V4.TickIndex := ⟨t, h1, h2⟩
    have ht : (tickOf (wordOfInt t)).val = t := by
      rw [wordOfInt_eq_intW]
      exact congrArg Subtype.val (tickOf_intW ti)
    change TickRel W V4.manager (liftBase key) t (V4.tickInfo W key t)
    rw [← ht, tickInfo_eq]
    rw [ht]
    refine ⟨?_, rfl, rfl, rfl⟩
    exact (toNat_and_lowMask _ (by decide : 128 ≤ 256)).symm

/-- The memory layout supplied by consecutive result and step allocations. -/
theorem swapEntryLayout {params ptr stepPtr : U256}
    (hlo : 96 ≤ params.toNat) (hap : params.toNat + 160 ≤ ptr.toNat)
    (hi : ptr.toNat + 96 < 2^64) (hstep : stepPtr = ptr + Nat.toU256 96) :
    IterLayout params stepPtr ptr := by
  have e : stepPtr.toNat = ptr.toNat + 96 := by
    rw [hstep, toNat_add_toU256 _ (by decide), Nat.mod_eq_of_lt (by omega)]
  constructor <;> omega

private theorem initReads {M : Memory} {ptr : U256} {i : Nat}
    (hi : ptr.toNat + 96 < 2^64) (hlo : 96 ≤ i) (hend : i + 32 ≤ ptr.toNat) :
    (swapResultInit M ptr).wordAt i = M.wordAt i := by
  unfold swapResultInit
  rw [addrB (by decide : (Bytes.toU256 [64]).toNat = 64) (by omega),
    addrB (by decide : (Bytes.toU256 [32]).toNat = 32) (by omega)]
  repeat rw [wordAt_write_ne _ _ (by omega)]

private theorem loadReads {M : Memory} {ptr slot liq : U256} {i : Nat}
    (hi : ptr.toNat + 96 < 2^64) (hend : i + 32 ≤ ptr.toNat) :
    (swapResultLoad M ptr slot liq).wordAt i = M.wordAt i := by
  unfold swapResultLoad
  rw [addrB (by decide : (Bytes.toU256 [64]).toNat = 64) (by omega),
    addrB (by decide : (Bytes.toU256 [32]).toNat = 32) (by omega)]
  repeat rw [wordAt_write_ne _ _ (by omega)]

/-- The three allocated pool values can be read back, and the free pointer
still points to the byte immediately after them. -/
theorem swapResultReads (M : Memory) (ptr slot liq : U256)
    (hlo : 96 ≤ ptr.toNat) (hi : ptr.toNat + 96 < 2^64) :
    let N := swapResultLoad (swapResultInit M ptr) ptr slot liq
    N.wordAt ptr.toNat = mask160W.and slot ∧
      N.wordAt (ptr.toNat + 32) = U256.signextend 2 (slot >>> 160) ∧
      N.wordAt (ptr.toNat + 64) = liq.and mask128W ∧
      N.wordAt 64 = ptr + Nat.toU256 96 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals unfold swapResultLoad swapResultInit
  all_goals rw [addrB (by decide : (Bytes.toU256 [64]).toNat = 64) (by omega),
    addrB (by decide : (Bytes.toU256 [32]).toNat = 32) (by omega)]
  all_goals repeat rw [wordAt_write_ne _ _ (by omega)]
  all_goals exact Memory.wordAt_write_self _ _ _

/-- Every word between the free-pointer slot and the result allocation keeps its
entry value across the initialization of the three result words. -/
theorem swapParamsRead {M : Memory} {ptr slot liq : U256} {i : Nat}
    (hi : ptr.toNat + 96 < 2^64) (hlo : 96 ≤ i) (hend : i + 32 ≤ ptr.toNat) :
    (swapResultInit M ptr).wordAt i = M.wordAt i ∧
    (swapResultLoad (swapResultInit M ptr) ptr slot liq).wordAt i = M.wordAt i :=
  ⟨initReads hi hlo hend, (loadReads hi hend).trans (initReads hi hlo hend)⟩


/-- Effective parameters as passed in the five memory words of Pool.SwapParams. -/
def swapEntryParams (M : Memory) (params : U256) : SwapParams where
  amountSpecified := (M.wordAt params.toNat).toInt
  zeroForOne := decide (M.wordAt (params.toNat + 64) ≠ 0)
  sqrtPriceLimit := (M.wordAt (params.toNat + 96)).toNat % 2^160
  lpFeeOverride := (M.wordAt (params.toNat + 128)).toNat

/-- The initial state in the nonzero branch of the swap model. -/
def swapInitialState (v : PoolView) (q : SwapParams) : SwapState where
  remaining := q.amountSpecified
  calculated := 0
  sqrtPrice := v.sqrtPrice
  tick := v.tick
  liquidity := v.liquidity
  feeGrowth := if q.zeroForOne then v.feeGrowthGlobal0 else v.feeGrowthGlobal1
  amountToProtocol := 0
  ticks := v.ticks
  credits := []

theorem swapInitialFuel (v : PoolView) (M : Memory) (params : U256)
    (ht1 : -887273 ≤ v.tick) (ht2 : v.tick ≤ 887272) :
    FuelInv (swapEntryParams M params) (swapInitialState v (swapEntryParams M params)) :=
  ⟨ht1, ht2, U256.le_toInt _, U256.toInt_lt _, fun h => le_of_lt h, fun h => le_of_not_gt h⟩

/-- The final step word is the initial growth accumulator. -/
def swapStepLoad (M : Memory) (stepPtr growth : U256) : Memory :=
  (swapStepClear M stepPtr).write (stepPtr + Bytes.toU256 [224]).toNat growth.toBytes

theorem swapStepReadGrowth {M : Memory} {stepPtr growth : U256}
    (hi : stepPtr.toNat + 256 < 2^256) :
    (swapStepLoad M stepPtr growth).wordAt (stepPtr.toNat + 224) = growth := by
  rw [swapStepLoad, addrB (by decide : (Bytes.toU256 [224]).toNat = 224) (by omega),
    Memory.wordAt_write_self]

theorem swapStepReadAllocated {M : Memory} {stepPtr growth : U256} {i : Nat}
    (hi : stepPtr.toNat + 256 < 2^256) (hend : i + 32 ≤ stepPtr.toNat) :
    (swapStepLoad M stepPtr growth).wordAt i = (M.write 64 (stepPtr + Bytes.toU256 [1,0]).toBytes).wordAt i := by
  unfold swapStepLoad swapStepClear
  rw [addrB (by decide : (Bytes.toU256 [224]).toNat = 224) (by omega),
    addrB (by decide : (Bytes.toU256 [192]).toNat = 192) (by omega),
    addrB (by decide : (Bytes.toU256 [160]).toNat = 160) (by omega),
    addrB (by decide : (Bytes.toU256 [128]).toNat = 128) (by omega),
    addrB (by decide : (Bytes.toU256 [96]).toNat = 96) (by omega),
    addrB (by decide : (Bytes.toU256 [64]).toNat = 64) (by omega),
    addrB (by decide : (Bytes.toU256 [32]).toNat = 32) (by omega)]
  repeat rw [wordAt_write_ne _ _ (by omega)]

theorem swapStepReadBefore {M : Memory} {stepPtr growth : U256} {i : Nat}
    (hi : stepPtr.toNat + 256 < 2^256) (hlo : 96 ≤ i) (hend : i + 32 ≤ stepPtr.toNat) :
    (swapStepLoad M stepPtr growth).wordAt i = M.wordAt i :=
  (swapStepReadAllocated hi hend).trans (wordAt_write_ne _ _ (Or.inl hlo))

/-- The result memory after the pool's slot0 and liquidity have been read. -/
def swapPoolResultMem (M : Memory) (W : Jaune.World) (key : V4.PoolKey) (ptr : U256) : Memory :=
  swapResultLoad (swapResultInit M ptr) ptr (liftWord W (liftBase key))
    (liftWord W (liftBase key + 3))

/-- Entry constructs the full loop relation for the pool named by the key.
The initial tick and bitmap readers come from that same world, for every preimage set. -/
theorem swapInitialRel {S : List Bytes} {W : Jaune.World} {key : V4.PoolKey}
    {M : Memory} {params ptr stepPtr fee pf : U256}
    (hlo : 96 ≤ params.toNat) (hap : params.toNat + 160 ≤ ptr.toNat)
    (hi : ptr.toNat + 96 < 2^64) (hstep : stepPtr = ptr + Nat.toU256 96)
    (hsp : wrapI 24 (M.wordAt (params.toNat + 32)).toNat = key.tickSpacing)
    (hpf : pf.toNat < 4096) :
    let q := swapEntryParams M params
    let v := V4.poolView W key
    let dir := (M.wordAt (params.toNat + 64)).eqCheck 0
    let growth := liftWord W (if dir = 0 then liftBase key + 1 else liftBase key + 2)
    let N := swapStepLoad (swapPoolResultMem M W key ptr) stepPtr growth
    LoopRel S V4.manager W N (M.wordAt params.toNat) params 0 fee pf 0 dir stepPtr (liftBase key) ptr
      v q pf.toNat (fee.and (Bytes.toU256 [255,255,255])).toNat (swapInitialState v q) := by
  intro q v dir growth N
  have L := swapEntryLayout hlo hap hi hstep
  have h9 := L.hi9
  have h9e : stepPtr.toNat = ptr.toNat + 96 := by
    rw [hstep, toNat_add_toU256 _ (by decide), Nat.mod_eq_of_lt (by omega)]
  let slot := liftWord W (liftBase key)
  let liq := liftWord W (liftBase key + 3)
  obtain ⟨hp,ht,hl,_⟩ := swapResultReads M ptr slot liq (by omega) hi
  change (swapPoolResultMem M W key ptr).wordAt ptr.toNat = _ at hp
  change (swapPoolResultMem M W key ptr).wordAt (ptr.toNat + 32) = _ at ht
  change (swapPoolResultMem M W key ptr).wordAt (ptr.toNat + 64) = _ at hl
  have hbefore (i : Nat) (h1 : 96 ≤ i) (h2 : i + 32 ≤ stepPtr.toNat) :
      N.wordAt i = (swapPoolResultMem M W key ptr).wordAt i := swapStepReadBefore h9 h1 h2
  have hm (i : Nat) (h1 : 96 ≤ i) (h2 : i + 32 ≤ ptr.toNat) : N.wordAt i = M.wordAt i :=
    (hbefore i h1 (by omega)).trans (swapParamsRead hi h1 h2).2
  have hd : dir = 0 ↔ q.zeroForOne = true := by
    change (M.wordAt (params.toNat + 64)).eqCheck 0 = 0 ↔ decide (_ ≠ 0) = true
    rw [U256.eqCheck_eq_zero_iff, decide_eq_true_iff]
  have hpv : (mask160W.and slot).toNat = v.sqrtPrice := by
    rw [toNat_mask160_and, show v.sqrtPrice = V4.sqrtPrice W key from rfl, sqrtPrice_eq,
      toNat_and_lowMask _ (by decide)]
  have hlv : (liq.and mask128W).toNat = v.liquidity := by
    rw [toNat_and_mask128, show v.liquidity = V4.liquidity W key from rfl, liquidity_eq,
      toNat_and_lowMask _ (by decide)]
    rfl
  refine ⟨L, rfl, rfl, rfl, ?_, rfl, hd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, swapEntryStorage W key S⟩
  · rw [U256.toNat_and, show (Bytes.toU256 [255,255]).toNat = 2^16-1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  · rw [hbefore _ (by omega) (by omega), hp]
    exact hpv
  · change v.sqrtPrice < 2^160
    rw [← hpv, toNat_mask160_and]
    exact Nat.mod_lt _ (by decide)
  · rw [hbefore _ (by omega) (by omega), ht, show (2 : U256) = Bytes.toU256 [2] by decide, wrapI24_sx2]
    dsimp only [swapInitialState, v, V4.poolView, slot]
    rw [tick_eq, show (2 : U256) = Bytes.toU256 [2] by decide, toInt_sx2]
  · rw [hbefore _ (by omega) (by omega), hl]
    exact hlv
  · change v.liquidity < 2^128
    rw [← hlv, toNat_and_mask128]
    exact Nat.mod_lt _ (by decide)
  · rw [show N.wordAt (stepPtr.toNat + 224) = growth from swapStepReadGrowth h9]
    change (liftWord W (if dir = 0 then _ else _)).toNat = if q.zeroForOne then _ else _
    simp only [hd]
    split
    · exact (feeGrowthGlobal_eq W key 0).symm
    · exact (feeGrowthGlobal_eq W key 1).symm
  · rw [hm _ hlo (by omega)]
    rfl
  · rw [hm _ (by omega) (by omega)]
    exact hsp
  · rw [hm _ (by omega) (by omega)]
    rfl


/-- The concrete entry either returns the model's zero swap or establishes the
model's first iteration at the deployed loop header, with all its price guards. -/
theorem swapEntryRun_spec [origin : SpineOrigin] {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {params ret ptr : U256} {rest : List U256} {key : V4.PoolKey} (S : List Bytes)
    (hs : SFunc.RunSpine cert nd t_4959_c154 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = liftBase key :: params :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (ha : ctx.recipient = V4.manager) (hf : M.wordAt 64 = ptr)
    (hlo : 96 ≤ params.toNat) (hap : params.toNat + 160 ≤ ptr.toNat)
    (hsp : wrapI 24 (M.wordAt (params.toNat + 32)).toNat = key.tickSpacing)
    (hp0 : (V4.protocolFee W key) % 4096 ≤ 1000) (hp1 : V4.protocolFee W key / 4096 ≤ 1000)
    (hlp : V4.lpFee W key ≤ LPFeeLibrary.maxLPFee)
    (kZero : ∀ nx fee, endN = some nx → nx.start.context = ctx →
      nx.start.state.stack = ptr :: fee :: 0 :: 0 :: rest →
      nx.start.state.memory.ByteEq (swapPoolResultMem M W key ptr) → nx.start.state.world = W →
      ptr.toNat + 96 < 2 ^ 64 →
      let sf := (fee.and (Bytes.toU256 [255,255,255])).toNat
      (swapEntryParams M params).amountSpecified = 0 →
      swap (V4.poolView W key) (swapEntryParams M params) =
        .ok ⟨V4.poolView W key, (0,0), 0, sf, []⟩ → Q nx)
    (kLoop : ∀ nx fee pf lp, SFunc.RunSpine cert nx t_4ad3_c190 endN → nx.start.context = ctx →
      let v := V4.poolView W key
      let q := swapEntryParams M params
      let sf := (fee.and (Bytes.toU256 [255,255,255])).toNat
      let dir := (M.wordAt (params.toNat + 64)).eqCheck 0
      let stepPtr := ptr + Nat.toU256 96
      let growth := liftWord W (if dir = 0 then liftBase key + 1 else liftBase key + 2)
      let N := swapStepLoad (swapPoolResultMem M W key ptr) stepPtr growth
      nx.start.state.stack = M.wordAt params.toNat :: ret :: params :: 0 :: liftWord W (liftBase key) ::
        fee :: pf :: 0 :: dir :: stepPtr :: liftBase key :: ptr :: rest →
      nx.start.state.memory.ByteEq N → nx.start.state.world = W → ptr.toNat + 96 < 2 ^ 64 →
      stepPtr.toNat + 256 < 2 ^ 64 →
      LoopRel S ctx.recipient W N (M.wordAt params.toNat) params 0 fee pf 0 dir stepPtr (liftBase key)
        ptr v q pf.toNat sf (swapInitialState v q) →
      swapFees v.protocolFee q.zeroForOne v.lpFee q.lpFeeOverride = some (pf.toNat, lp, sf) →
      sf ≤ SwapMath.maxSwapFee → ¬ (SwapMath.maxSwapFee ≤ sf ∧ 0 < q.amountSpecified) →
      q.amountSpecified ≠ 0 →
      (if q.zeroForOne then TickMath.minSqrtPrice < q.sqrtPriceLimit ∧ q.sqrtPriceLimit < v.sqrtPrice
        else v.sqrtPrice < q.sqrtPriceLimit ∧ q.sqrtPriceLimit < TickMath.maxSqrtPrice) →
      SpineSegAt P Q nx endN) : SpineSegAt P Q nd endN := by
  apply swapEntryFees_spec hs hc hst hm hw hf
  intro nx fee pf lp hs hc init raw slot N hst hm hw hi fees
  let v := V4.poolView W key
  let q := swapEntryParams M params
  let sf := (fee.and (Bytes.toU256 [255,255,255])).toNat
  have slotEq : slot = liftWord W (liftBase key) := by dsimp only [slot]; rw [ha]; rfl
  have ne : N = swapPoolResultMem M W key ptr := by
    dsimp only [N, init, swapPoolResultMem]
    rw [slotEq, ha]
    rfl
  have p64 := addrB (p := params) (by decide : (Bytes.toU256 [64]).toNat = 64) (by omega)
  have p96 := addrB (p := params) (by decide : (Bytes.toU256 [96]).toNat = 96) (by omega)
  have p128 := addrB (p := params) (by decide : (Bytes.toU256 [128]).toNat = 128) (by omega)
  have rawEq : raw = M.wordAt (params.toNat + 64) := by
    dsimp only [raw]
    rw [p64]
    exact initReads hi (by omega) (by omega)
  have initAmount : init.wordAt params.toNat = M.wordAt params.toNat := initReads hi hlo (by omega)
  have readN (i : Nat) (h1 : 96 ≤ i) (h2 : i + 32 ≤ ptr.toNat) : N.wordAt i = M.wordAt i :=
    (swapParamsRead hi h1 h2).2
  have amount := readN params.toNat hlo (by omega)
  have oEq := readN (params.toNat + 128) (by omega) (by omega)
  have qfees : swapFees v.protocolFee q.zeroForOne v.lpFee q.lpFeeOverride = some (pf.toNat, lp, sf) := by
    rw [p128, oEq, rawEq, slotEq] at fees
    change swapFees (V4.protocolFee W key) _ (V4.lpFee W key) _ = _
    simpa only [V4.protocolFee, V4.lpFee, slot0_eq, q, swapEntryParams, sf] using fees
  obtain ⟨_,hpf,hsf⟩ := swapFees_bounds hp0 hp1 hlp qfees
  apply swapExactOutGuard_spec hs hc hst hm hw
  intro nx hs hc hst hm hw guard
  rw [amount] at guard
  apply swapAmountGuard_spec hs hc hst hm hw
  · intro nx he hc hst hm hw hz
    rw [amount] at hz
    have hzero : q.amountSpecified = 0 := by
      change (M.wordAt params.toNat).toInt = 0
      rw [hz]; rfl
    refine kZero nx fee he hc hst (ne ▸ hm) hw hi hzero ?_
    change swap v q = .ok _
    change ¬ (SwapMath.maxSwapFee ≤ sf ∧ 0 < q.amountSpecified) at guard
    simp only [swap, swapWith, qfees, ite_eq_right guard, ite_eq_left hzero]
    rfl
  · intro nx hs hc hst hm hw hn
    rw [amount] at hn
    have hnonzero : q.amountSpecified ≠ 0 := fun e => hn (U256.toInt_inj e)
    apply swapPriceGuard_spec hs hc hst hm hw
    intro nx hs hc hst hm hw limit bounds
    have hlim : limit = q.sqrtPriceLimit := by
      dsimp only [limit]
      rw [p96, readN _ (by omega) (by omega), toNat_and_mask160]
      rfl
    have hd : raw.eqCheck 0 = 0 ↔ q.zeroForOne = true := by
      rw [rawEq, U256.eqCheck_eq_zero_iff]
      exact (decide_eq_true_iff).symm
    have hprice : (mask160W.and slot).toNat = v.sqrtPrice := by
      rw [slotEq, toNat_mask160_and]
      exact ((sqrtPrice_eq W key).trans (toNat_and_lowMask _ (by decide))).symm
    simp only [hd, hlim, hprice] at bounds
    have hfree : N.wordAt 64 = ptr + Nat.toU256 96 :=
      (swapResultReads M ptr slot (sget W ctx.recipient (liftBase key + 3)) (by omega) hi).2.2.2
    apply swapStepAlloc_spec hs hc hst hm hw hfree
    intro nx hs hc hst growth hm hw stepHi
    rw [initAmount, rawEq, slotEq] at hst
    refine kLoop nx fee pf lp hs hc hst ?_ hw hi stepHi ?_ qfees hsf guard hnonzero bounds
    · dsimp only [growth] at hm
      rw [rawEq, ha, ne] at hm
      exact hm
    · rw [ha]
      exact swapInitialRel hlo hap hi rfl hsp (by omega)

end Blanc.Lift.UniswapV4.PoolManager

import Blanc.Lift.UniswapV4.PoolManager.SwapIterRules
import Blanc.Lift.UniswapV4.PoolManager.LayoutBridge
import Blanc.Chain.HashPremise

/-!
# Slice 3 (`swap`), the iteration: the loop state read from the frame, memory and storage

`LoopRel` relates the swap loop's 12-word frame at the header `c190`, the three structs in memory
and the pool's storage to `Blanc/CL`'s loop state `SwapState` and the view `PoolView`, on the storage words whose preimages
lie in a finite list `S` (`StorageRelOn`, the Interface's masked design). `PoolHashes` is the hash
premise over `S` (the Interface's `PreApart`, verbatim), and `stepWordPos` / `stepTickNext` name the
preimages one iteration hashes, by value (with `StepCrosses`, `stepWrites`, and `WorldStep`).
A history supplies all three over its own finite list.

`swapStep_split` cuts `Blanc/CL`'s `swapStep` into the pieces the bytecode computes in turn.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits Jaune.WordRepresentation Blanc.Chain
open Blanc.CL Blanc.CL.SwapMath Blanc.CL.TickMath Blanc.CL.SqrtPriceMath

/-- The word stored at key `k` of account `a`. -/
def sget (W : Jaune.World) (a : Address) (k : U256) : U256 :=
  (Jaune.State.get W.state a).storage.get k

/-- The tick record of tick `t` in the pool at `pSlot`, read as `Blanc/CL`'s `TickInfo`. -/
structure TickRel (W : Jaune.World) (a : Address) (pSlot : U256) (t : Int) (info : TickInfo) :
    Prop where
  gross : (sget W a (tickWord pSlot (wordOfInt t) 0)).toNat % 2 ^ 128 = info.liquidityGross
  net : ((sget W a (tickWord pSlot (wordOfInt t) 0)).arithmeticShiftRight
    (Bytes.toU256 [128]).toNat).toInt = info.liquidityNet
  out0 : (sget W a (tickWord pSlot (wordOfInt t) 1)).toNat = info.feeGrowthOutside0
  out1 : (sget W a (tickWord pSlot (wordOfInt t) 2)).toNat = info.feeGrowthOutside1

/-! ### The pool's hashed words, named by their preimages (value identity) -/

/-- The preimage `int24(t) ‖ pSlot + 4` of the record of tick `t` (`Blanc.V4.tickPre` at the
pool's base, `tickPreAt_liftBase`). -/
def tickPreAt (pSlot : U256) (t : Int) : Bytes := mapPre (wordOfInt t).toBytes (pSlot + 4).toNat

/-- The preimage `int16(pos) ‖ pSlot + 5` of bitmap word `pos` (`Blanc.V4.bitmapPre` at the pool's
base, `bitmapPreAt_liftBase`). -/
def bitmapPreAt (pSlot : U256) (pos : Int) : Bytes := mapPre (wordOfInt pos).toBytes (pSlot + 5).toNat

/-- The preimage `id ‖ 6` of the pool's base slot `poolSlot id` (`Blanc.V4.poolPre`). -/
def poolPreAt (pid : U256) : Bytes := mapPre pid.toBytes 6

theorem wordOfInt_eq_intW (z : Int) : wordOfInt z = intW z := by
  apply U256.toNat_inj
  rw [← encode_toNat, wordOfInt, encode_decode, BitVec.toNat_ofInt, intW_toNat]
  rfl

theorem wordOfInt_toBytes (z : Int) : (wordOfInt z).toBytes = intWord z := by
  rw [wordOfInt_eq_intW, intW_toBytes]

theorem poolPreAt_ofV4 (k : V4.PoolKey) : poolPreAt (poolId (ofV4 k)) = V4.poolPre k := by
  unfold poolPreAt V4.poolPre
  rw [← wordOf_toNat, poolId_ofV4]

theorem tickPreAt_liftBase (k : V4.PoolKey) (t : Int) : tickPreAt (liftBase k) t = V4.tickPre k t := by
  unfold tickPreAt V4.tickPre
  rw [wordOfInt_toBytes, show (liftBase k + 4).toNat = (liftBase k + Nat.toU256 4).toNat from rfl,
    ← poolBase_add k (by decide)]

theorem bitmapPreAt_liftBase (k : V4.PoolKey) (pos : Int) :
    bitmapPreAt (liftBase k) pos = V4.bitmapPre k pos := by
  unfold bitmapPreAt V4.bitmapPre
  rw [wordOfInt_toBytes, show (liftBase k + 5).toNat = (liftBase k + Nat.toU256 5).toNat from rfl,
    ← poolBase_add k (by decide)]

/-- **Hash separation over a finite list of preimages**: the body of the Interface's `PreApart`
(and of `Blanc.Chain.SlotsApart`), stated here so that the lift need not import the Interface: the
history passes its `PreApart P` for it unchanged. -/
def PreimagesApart (P : List Bytes) : Prop :=
  (∀ x ∈ P, ∀ y ∈ P, ∀ i ∈ slotOffsets, ∀ j ∈ slotOffsets, hashSlot x i = hashSlot y j → x = y ∧ i = j) ∧
    ∀ x ∈ P, ∀ i ∈ slotOffsets, ∀ n < V4.plainSlots, hashSlot x i ≠ n

/-- **The pool's hash premise over `S`** (replaces the lift's universal `SlotsApart`): the
preimages in `S` are apart (`PreimagesApart`), and the pool's base is the slot of a preimage in
`S`. Nothing quantifies over a hash domain: every clause ranges over the finite list `S`. -/
structure PoolHashes (S : List Bytes) (pSlot : U256) : Prop where
  apart : PreimagesApart S
  pool : ∃ pid, pSlot = poolSlot pid ∧ poolPreAt pid ∈ S

/-- **The pool's storage at `pSlot`, read as the view `v` on the words whose preimages are in `S`**
(the masked design of the Interface's `RelOn`/`viewOn`): the bitmap words and tick records with a
preimage in `S`, and the two global growths (words 1 and 2 of the pool's own preimage). -/
structure StorageRelOn (S : List Bytes) (W : Jaune.World) (a : Address) (pSlot : U256)
    (v : PoolView) (ticks : Int → TickInfo) : Prop where
  bitmap : ∀ w : Int, bitmapPreAt pSlot w ∈ S → bitmapAt W a pSlot w = v.bitmap w
  fg0 : (sget W a (pSlot + Bytes.toU256 [1])).toNat = v.feeGrowthGlobal0
  fg1 : (sget W a (pSlot + Bytes.toU256 [2])).toNat = v.feeGrowthGlobal1
  ticks : ∀ t : Int, -2 ^ 23 ≤ t → t < 2 ^ 23 → tickPreAt pSlot t ∈ S → TickRel W a pSlot t (ticks t)

/-! ### The hash premise, word by word -/

theorem signextend_two_wordOfInt {t : Int} (h1 : -2 ^ 23 ≤ t) (h2 : t < 2 ^ 23) :
    U256.signextend 2 (wordOfInt t) = wordOfInt t := by
  apply U256.toInt_inj
  rw [show (2 : U256) = Bytes.toU256 [2] by decide, toInt_sx2, toInt_wordOfInt,
    bmod_eq_self (x := t) (k := 256) (by decide) (by norm_num only; omega) (by norm_num only; omega),
    bmod_eq_self (x := t) (k := 24) (by decide) (by norm_num only; omega) (by norm_num only; omega)]

theorem hashSlot_tickPreAt (pSlot : U256) {t : Int} (h1 : -2 ^ 23 ≤ t) (h2 : t < 2 ^ 23)
    (j : Fin 3) : hashSlot (tickPreAt pSlot t) j.val = (tickWord pSlot (wordOfInt t) j).toNat := by
  rw [tickPreAt, hashSlot_mapPre _ _ _ (Nat.lt_trans j.isLt (by decide)), tickWord, tickSlot,
    signextend_two_wordOfInt h1 h2]

theorem hashSlot_bitmapPreAt (pSlot : U256) (w : Int) :
    hashSlot (bitmapPreAt pSlot w) 0 = (tickBitmapSlot pSlot (wordOfInt w)).toNat :=
  hashSlot_mapPre_zero _ _

theorem hashSlot_poolPreAt (pid : U256) {j : Nat} (hj : j < 2 ^ 256) :
    hashSlot (poolPreAt pid) j = (poolSlot pid + Nat.toU256 j).toNat := by
  rw [poolPreAt, show (6 : Nat) = (6 : U256).toNat from rfl, hashSlot_mapPre _ _ _ hj]; rfl

theorem mem_slotOffsets_of_lt {j : Nat} (h : j < 8) : j ∈ slotOffsets :=
  List.mem_append_left _ (List.mem_range.mpr h)

theorem wordOfInt_toBytes_length (t : Int) : (wordOfInt t).toBytes.length = 32 :=
  U256.length_toBytes _

/-- The tick record preimages of two `int24` ticks are equal only for equal ticks. -/
theorem tickPreAt_inj {pSlot : U256} {t t' : Int} (h1 : -2 ^ 23 ≤ t) (h2 : t < 2 ^ 23)
    (h1' : -2 ^ 23 ≤ t') (h2' : t' < 2 ^ 23) (h : tickPreAt pSlot t = tickPreAt pSlot t') :
    t = t' := by
  unfold tickPreAt mapPre at h
  have e := (List.append_inj h (by rw [wordOfInt_toBytes_length, wordOfInt_toBytes_length])).1
  have e' := congrArg (fun b => (Bytes.toU256 b).toInt) e
  simp only [U256.toU256_toBytes, toInt_wordOfInt] at e'
  rwa [bmod_eq_self (x := t) (k := 256) (by decide) (by norm_num only; omega) (by norm_num only; omega),
    bmod_eq_self (x := t') (k := 256) (by decide) (by norm_num only; omega)
      (by norm_num only; omega)] at e'

/-- A tick record's preimage is not the pool's: the pool's base is no plain slot. -/
theorem PoolHashes.tickPre_ne_pool {S : List Bytes} {pSlot pid : U256} (hH : PoolHashes S pSlot)
    (hp : pSlot = poolSlot pid) (hpp : poolPreAt pid ∈ S) (t : Int) :
    tickPreAt pSlot t ≠ poolPreAt pid := by
  intro h
  unfold tickPreAt poolPreAt mapPre at h
  have e := (List.append_inj h (by rw [wordOfInt_toBytes_length, U256.length_toBytes])).2
  have e' := congrArg (fun b => (Bytes.toU256 b).toNat) e
  simp only [wordOf, U256.toU256_toBytes, toU256_toNat] at e'
  rw [toNat_add_lt] at e'
  have hlt := U256.toNat_lt pSlot
  have h6 : (Nat.toU256 6).toNat = 6 := by decide
  have h4 : (4 : U256).toNat = 4 := by decide
  rw [h6, h4] at e'
  have hp2 : pSlot.toNat = 2 := by omega
  refine hH.apart.2 _ hpp 0 (mem_slotOffsets_of_lt (by decide)) 2 (by decide) ?_
  rw [hashSlot_poolPreAt pid (by decide), ← hp, show Nat.toU256 0 = (0 : U256) from rfl,
    U256.add_zero, hp2]

/-- **What the crossing's two stores keep**: words 1 and 2 of the record of a tick `tn` whose
preimage is in `S` are no bitmap word, global growth word or other tick word with a preimage in
`S`, under `PoolHashes S`. -/
structure CrossApart (S : List Bytes) (pSlot : U256) (tn : Int) : Prop where
  bitmap : ∀ (j : Fin 3) (w : Int), j ≠ 0 → bitmapPreAt pSlot w ∈ S →
    tickWord pSlot (wordOfInt tn) j ≠ tickBitmapSlot pSlot (wordOfInt w)
  fg : ∀ (j : Fin 3) (i : Nat), j ≠ 0 → 0 < i → i < 3 →
    tickWord pSlot (wordOfInt tn) j ≠ pSlot + Nat.toU256 i
  ticks : ∀ (j j' : Fin 3) (t : Int), -2 ^ 23 ≤ t → t < 2 ^ 23 → tickPreAt pSlot t ∈ S → t ≠ tn →
    tickWord pSlot (wordOfInt tn) j ≠ tickWord pSlot (wordOfInt t) j'

theorem PoolHashes.cross {S : List Bytes} {pSlot : U256} {tn : Int} (hH : PoolHashes S pSlot)
    (hT : tickPreAt pSlot tn ∈ S) (h1 : -2 ^ 23 ≤ tn) (h2 : tn < 2 ^ 23) : CrossApart S pSlot tn where
  bitmap j w hj hb he := by
    have := hH.apart.1 _ hT _ hb j.val (mem_slotOffsets_of_lt (by omega)) 0
      (mem_slotOffsets_of_lt (by decide))
      (by rw [hashSlot_tickPreAt pSlot h1 h2, hashSlot_bitmapPreAt, he])
    exact hj (Fin.ext this.2)
  fg j i hj hi0 hi3 he := by
    obtain ⟨pid, hp, hpp⟩ := hH.pool
    have := hH.apart.1 _ hT _ hpp j.val (mem_slotOffsets_of_lt (by omega)) i
      (mem_slotOffsets_of_lt (by omega))
      (by rw [hashSlot_tickPreAt pSlot h1 h2, hashSlot_poolPreAt pid (by omega), he, hp])
    exact hH.tickPre_ne_pool hp hpp tn this.1
  ticks j j' t ht1 ht2 ht hne he := by
    have := hH.apart.1 _ hT _ ht j.val (mem_slotOffsets_of_lt (by omega)) j'.val
      (mem_slotOffsets_of_lt (by omega))
      (by rw [hashSlot_tickPreAt pSlot h1 h2, hashSlot_tickPreAt pSlot ht1 ht2, he])
    exact hne (tickPreAt_inj ht1 ht2 h1 h2 this.1.symm)

/-- Under `PoolHashes S`, every word of a crossed tick record in `S` is distinct from all four
base pool slots (`slot0`, `feeGrowthGlobal0`, `feeGrowthGlobal1`, `liquidity`). -/
theorem PoolHashes.tickWord_ne_poolWord {S : List Bytes} {pSlot : U256} {tn : Int}
    (hH : PoolHashes S pSlot) (hT : tickPreAt pSlot tn ∈ S) (h1 : -2 ^ 23 ≤ tn)
    (h2 : tn < 2 ^ 23) (j : Fin 3) {i : Nat} (hi : i < 4) :
    tickWord pSlot (wordOfInt tn) j ≠ pSlot + Nat.toU256 i := by
  intro he
  obtain ⟨pid, hp, hpp⟩ := hH.pool
  have := hH.apart.1 _ hT _ hpp j.val (mem_slotOffsets_of_lt (by omega)) i
    (mem_slotOffsets_of_lt (by omega))
    (by rw [hashSlot_tickPreAt pSlot h1 h2, hashSlot_poolPreAt pid (by omega), he, hp])
  exact hH.tickPre_ne_pool hp hpp tn this.1

/-- The words of one tick record are distinct (no premise). -/
theorem tickWord_ne {pSlot x : U256} {j j' : Fin 3} (h : j ≠ j') :
    tickWord pSlot x j ≠ tickWord pSlot x j' := by
  intro he
  have e := congrArg U256.toNat he
  unfold tickWord at e
  rw [toNat_add_lt, toNat_add_lt] at e
  have hj := j.isLt; have hj' := j'.isLt
  have hl := U256.toNat_lt (tickSlot pSlot x)
  have a : (Nat.toU256 j.val).toNat = j.val := U256.toNat_toU256_of_lt (by omega)
  have b : (Nat.toU256 j'.val).toNat = j'.val := U256.toNat_toU256_of_lt (by omega)
  rw [a, b] at e
  apply h; apply Fin.ext
  omega

/-- **The loop state at the header `c190`.** The frame `[s0, s1, …, s11]` (`s1` the return address
and `s4` a word the loop does not touch), the memory `M` and the world `W` (account `a`) hold the
`Blanc/CL` state `s` of a swap with parameters `q`, protocol fee `pf` and total fee `sf` over the
view `v` of the pool at slot `s10`. -/
structure LoopRel (S : List Bytes) (a : Address) (W : Jaune.World) (M : Memory)
    (s0 s2 s3 s5 s6 s7 s8 s9 s10 s11 : U256) (v : PoolView) (q : SwapParams) (pf sf : Nat)
    (s : SwapState) : Prop where
  layout : IterLayout s2 s9 s11
  remaining : s0.toInt = s.remaining
  calculated : s3.toInt = s.calculated
  swapFee : (s5.and (Bytes.toU256 [255, 255, 255])).toNat = sf
  protocolFee : (s6.and (Bytes.toU256 [255, 255])).toNat = pf
  atp : s7.toNat = s.amountToProtocol
  zf : s8 = 0 ↔ q.zeroForOne = true
  price : (M.wordAt s11.toNat).toNat = s.sqrtPrice
  priceLt : s.sqrtPrice < 2 ^ 160
  tick : wrapI 24 (M.wordAt (s11.toNat + 32)).toNat = s.tick
  liq : (M.wordAt (s11.toNat + 64)).toNat = s.liquidity
  liqLt : s.liquidity < 2 ^ 128
  fg : (M.wordAt (s9.toNat + 224)).toNat = s.feeGrowth
  amt : (M.wordAt s2.toNat).toInt = q.amountSpecified
  spacing : wrapI 24 (M.wordAt (s2.toNat + 32)).toNat = v.tickSpacing
  limit : (M.wordAt (s2.toNat + 96)).toNat % 2 ^ 160 = q.sqrtPriceLimit
  storage : StorageRelOn S W a s10 v s.ticks

/-! ### `swapStep` in pieces -/

/-- The next initialised tick of the step, clamped to `[MIN_TICK, MAX_TICK]`. -/
def stepTickNext (v : PoolView) (q : SwapParams) (s : SwapState) : Int :=
  let t0 := (TickBitmap.nextInitializedTickWithinOneWord v.bitmap s.tick v.tickSpacing
    q.zeroForOne).1
  if t0 ≤ -887272 then -887272 else if 887272 ≤ t0 then 887272 else t0

/-- Whether the step's next tick is initialised. -/
def stepInit (v : PoolView) (q : SwapParams) (s : SwapState) : Bool :=
  (TickBitmap.nextInitializedTickWithinOneWord v.bitmap s.tick v.tickSpacing q.zeroForOne).2

/-- The bitmap word position `nextInitializedTickWithinOneWord` reads: `compress(tick) >> 8` at or
below, `int24(compress(tick) + 1) >> 8` above. -/
def searchPos (tick spacing : Int) (lte : Bool) : Int :=
  if lte then TickBitmap.compress tick spacing >>> 8
  else wrapI 24 (TickBitmap.compress tick spacing + 1) >>> 8

/-- The search reads only the word at `searchPos`. -/
theorem nextInit_congr {bm bm' : Int → Nat} {t sp : Int} {lte : Bool}
    (h : bm (searchPos t sp lte) = bm' (searchPos t sp lte)) :
    TickBitmap.nextInitializedTickWithinOneWord bm t sp lte =
      TickBitmap.nextInitializedTickWithinOneWord bm' t sp lte := by
  unfold searchPos at h
  unfold TickBitmap.nextInitializedTickWithinOneWord TickBitmap.position
  cases lte
  · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    rw [h]
  · simp only [↓reduceIte] at h ⊢
    rw [h]

/-- The bitmap word position the step's search reads. -/
def stepWordPos (v : PoolView) (q : SwapParams) (s : SwapState) : Int :=
  searchPos s.tick v.tickSpacing q.zeroForOne

/-- **The step crosses its next tick**: it is initialised, and `computeSwapStep` lands on its price.
Exactly then `crossTick` hashes and writes the tick's record. -/
def StepCrosses (v : PoolView) (q : SwapParams) (sf : Nat) (s : SwapState) : Prop :=
  stepInit v q s = true ∧ ∃ pN r, getSqrtPriceAtTick (stepTickNext v q s) = some pN ∧
    computeSwapStep s.sqrtPrice (getSqrtPriceTarget q.zeroForOne pN q.sqrtPriceLimit) s.liquidity
      s.remaining sf = some r ∧ r.sqrtPriceNext = pN

/-- The two words a step writes: words 1 and 2 of the record of its next tick. -/
def stepWrites (pSlot : U256) (v : PoolView) (q : SwapParams) (s : SwapState) : List U256 :=
  [tickWord pSlot (wordOfInt (stepTickNext v q s)) 1, tickWord pSlot (wordOfInt (stepTickNext v q s)) 2]

/-- **The world keeps `W` off the recipient `a`'s storage keys `ks`**: transient storage and every
other account unchanged, and `a`'s storage unchanged at every other key. -/
structure WorldKeeps (a : Address) (ks : List U256) (W W' : Jaune.World) : Prop where
  transient : W'.transientStorage = W.transientStorage
  others : ∀ a', a' ≠ a → Jaune.State.get W'.state a' = Jaune.State.get W.state a'
  storage : ∀ k, k ∉ ks → sget W' a k = sget W a k

theorem WorldKeeps.refl (a : Address) (ks : List U256) (W : Jaune.World) : WorldKeeps a ks W W :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- **The world frame of a crossing/non-crossing step**: off `ks` the world stays `W`
(`WorldKeeps`), and when `crossed` does not hold, the world is completely unchanged (`W' = W`). -/
def WorldStep (crossed : Prop) (a : Address) (ks : List U256) (W W' : Jaune.World) : Prop :=
  WorldKeeps a ks W W' ∧ (¬ crossed → W' = W)

/-- **The memory keeps `M`** above the scratch words and outside the step and result structs
(`IterKept`). -/
def MemKeeps (s9 s11 : U256) (M M' : Memory) : Prop :=
  ∀ j, IterKept s9 s11 j → M'.byteAt j = M.byteAt j

/-- The step's remaining and calculated amounts. -/
def stepAmounts (q : SwapParams) (r : StepResult) (s : SwapState) : Option (Int × Int) :=
  if 0 < q.amountSpecified then do
    let amtOut ← toInt256 r.amountOut
    let paid ← checkedAddW r.amountIn r.feeAmount
    let paid ← toInt256 paid
    let calcd ← checkedI 256 (s.calculated - paid)
    pure (wrapI 256 (s.remaining - amtOut), calcd)
  else do
    let paid ← toInt256 (addW r.amountIn r.feeAmount)
    let amtOut ← toInt256 r.amountOut
    let calcd ← checkedI 256 (s.calculated + amtOut)
    pure (wrapI 256 (s.remaining + paid), calcd)

/-- The state after the step's amounts, the protocol's part and the positions' credit. -/
def stepBase (pf sf : Nat) (s : SwapState) (r : StepResult) (rc : Int × Int) : SwapState :=
  let delta := protocolPart pf sf r.amountIn r.feeAmount
  let fee := lpPart pf sf r.amountIn r.feeAmount
  let growth := if 0 < s.liquidity then growthCredit fee s.liquidity else 0
  let feeGrowth := if 0 < s.liquidity then addW s.feeGrowth growth else s.feeGrowth
  { s with remaining := rc.1, calculated := rc.2, sqrtPrice := r.sqrtPriceNext,
           feeGrowth := feeGrowth,
           amountToProtocol := addW s.amountToProtocol delta,
           credits := ⟨s.tick, Nat.toU256 growth⟩ :: s.credits }

/-- The end of the step: the crossing of an initialised tick and the stored tick. -/
def stepTail (v : PoolView) (zf : Bool) (tickNext : Int) (initialized : Bool) (pNext start : Nat)
    (base : SwapState) : Option SwapState :=
  if base.sqrtPrice = pNext then do
    let crossed ← if initialized then do
        let g0 := if zf then base.feeGrowth else v.feeGrowthGlobal0
        let g1 := if zf then v.feeGrowthGlobal1 else base.feeGrowth
        let info := base.ticks tickNext
        let info' : TickInfo := { info with
          feeGrowthOutside0 := crossOutside g0 info.feeGrowthOutside0,
          feeGrowthOutside1 := crossOutside g1 info.feeGrowthOutside1 }
        let net := if zf then wrapI 128 (-info.liquidityNet) else info.liquidityNet
        let liq ← LiquidityMath.addDelta base.liquidity net
        pure { base with liquidity := liq,
                         ticks := fun t => if t = tickNext then info' else base.ticks t }
      else pure base
    pure { crossed with tick := if zf then wrapI 24 (tickNext - 1) else tickNext }
  else if base.sqrtPrice ≠ start then do
    let t ← getTickAtSqrtPrice base.sqrtPrice
    pure { base with tick := t }
  else pure base

/-- `swapStep` is its pieces in turn. -/
theorem swapStep_split (v : PoolView) (q : SwapParams) (pf sf : Nat) (s : SwapState) :
    swapStep v q pf sf s =
      (getSqrtPriceAtTick (stepTickNext v q s)).bind fun pNext =>
      (computeSwapStep s.sqrtPrice (getSqrtPriceTarget q.zeroForOne pNext q.sqrtPriceLimit)
          s.liquidity s.remaining sf).bind fun r =>
      (stepAmounts q r s).bind fun rc =>
      stepTail v q.zeroForOne (stepTickNext v q s) (stepInit v q s) pNext s.sqrtPrice
        (stepBase pf sf s r rc) := by
  unfold swapStep
  show (getSqrtPriceAtTick (stepTickNext v q s)).bind _ = (getSqrtPriceAtTick (stepTickNext v q s)).bind _
  congr 1
  funext pNext
  show (computeSwapStep _ _ _ _ _).bind _ = (computeSwapStep _ _ _ _ _).bind _
  congr 1
  funext r
  unfold stepAmounts
  by_cases hc : 0 < q.amountSpecified
  · rw [ite_eq_left hc, ite_eq_left hc]
    rcases toInt256 r.amountOut with _ | a1
    · rfl
    rcases checkedAddW r.amountIn r.feeAmount with _ | a2
    · rfl
    dsimp only [bind, Option.bind]
    rcases toInt256 a2 with _ | a3
    · rfl
    dsimp only
    rcases checkedI 256 (s.calculated - a3) with _ | a4
    · rfl
    rfl
  · rw [ite_eq_right hc, ite_eq_right hc]
    rcases toInt256 (addW r.amountIn r.feeAmount) with _ | a1
    · rfl
    dsimp only [bind, Option.bind]
    rcases toInt256 r.amountOut with _ | a2
    · rfl
    dsimp only
    rcases checkedI 256 (s.calculated + a2) with _ | a4
    · rfl
    rfl

end Blanc.Lift.UniswapV4.PoolManager

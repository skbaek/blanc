import Blanc.Lift.UniswapV4.PoolManager.SwapEntryState

/-!
# Pool.swap result on the deployed bytecode

Connects the loop's final state and the exit stores to the pool readers named
by the key and the result returned by the integer swap model.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits Blanc.CL

/-- The final view assembled by swapWith after the loop. -/
def swapFinalView (v : PoolView) (q : SwapParams) (s : SwapState) : PoolView :=
  { v with sqrtPrice := s.sqrtPrice, tick := s.tick, liquidity := s.liquidity,
           ticks := s.ticks, feeGrowthGlobal0 := if q.zeroForOne then s.feeGrowth else v.feeGrowthGlobal0,
           feeGrowthGlobal1 := if q.zeroForOne then v.feeGrowthGlobal1 else s.feeGrowth }

/-- The manager's concrete pool words and hashed int24 tick records agree
with the view returned by Pool.swap. -/
structure SwapCoreReads (S : List Bytes) (W : Jaune.World) (key : V4.PoolKey) (v : PoolView) : Prop where
  price : V4.sqrtPrice W key = v.sqrtPrice
  tick : V4.tick W key = v.tick
  liquidity : V4.liquidity W key = v.liquidity
  growth0 : V4.feeGrowthGlobal W key 0 = v.feeGrowthGlobal0
  growth1 : V4.feeGrowthGlobal W key 1 = v.feeGrowthGlobal1
  ticks : ∀ t : V4.TickIndex, V4.tickPre key t ∈ S → V4.tickInfo W key t = v.ticks t

theorem SwapCoreReads.initial (S : List Bytes) (W : Jaune.World) (key : V4.PoolKey) :
    SwapCoreReads S W key (V4.poolView W key) := by
  constructor <;> intros <;> simp only [V4.poolView]

private theorem otherGrowthOff (base : U256) (zf : Bool) :
    base + (if zf then 2 else 1) ∉ [base, base + 3, base + (if zf then 1 else 2)] := by
  have hb := U256.toNat_lt base
  cases zf <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.mem_cons,
    List.not_mem_nil, or_false] <;> rintro (h | h | h) <;>
    have hn := congrArg U256.toNat h <;>
    simp only [U256.toNat_add, Nat.lowBits_eq, show (1 : U256).toNat = 1 by decide,
      show (2 : U256).toNat = 2 by decide, show (3 : U256).toNat = 3 by decide] at hn <;> omega

private theorem tickRel_congr_reads {W W' : Jaune.World} {a : Address} {base : U256} {t : Int}
    {i i' : TickInfo} (h : TickRel W a base t i) (h' : TickRel W' a base t i')
    (he : ∀ j, sget W a (tickWord base (wordOfInt t) j) = sget W' a (tickWord base (wordOfInt t) j)) :
    i = i' := by
  obtain ⟨g,n,x,y⟩ := h
  rw [he 0] at g n
  rw [he 1] at x
  rw [he 2] at y
  obtain ⟨g',n',x',y'⟩ := h'
  cases i
  cases i'
  congr 1
  exacts [g.symm.trans g', n.symm.trans n', x.symm.trans x', y.symm.trans y']

/-- The exit's three writes preserve the records that the loop related to the
model. The selected global growth takes its new value and the other retains
the loop's original value. -/
theorem swapFinalReads {S : List Bytes} {key : V4.PoolKey} {W W' : Jaune.World} {v : PoolView}
    {q : SwapParams} {s : SwapState} {slot : U256} (hashes : PoolHashes S (liftBase key))
    (loop : StorageRelOn S W V4.manager (liftBase key) v s.ticks)
    (exit : SwapExitStorage W W' V4.manager (liftBase key) slot q s) :
    SwapCoreReads S W' key (swapFinalView v q s) := by
  refine ⟨(sqrtPrice_eq W' key).trans exit.price, (tick_eq W' key).trans exit.tick,
    (liquidity_eq W' key).trans exit.liquidity, ?_, ?_, ?_⟩
  · rw [feeGrowthGlobal_eq]
    change (sget W' V4.manager (liftBase key + 1)).toNat = if q.zeroForOne then _ else _
    cases hz : q.zeroForOne
    · have keep := exit.frame.storage _ (otherGrowthOff (liftBase key) q.zeroForOne)
      simp only [hz, Bool.false_eq_true, ite_false] at keep ⊢
      rw [keep]; exact loop.fg0
    · simpa only [hz, ite_true] using exit.growth
  · rw [feeGrowthGlobal_eq]
    change (sget W' V4.manager (liftBase key + 2)).toNat = if q.zeroForOne then _ else _
    cases hz : q.zeroForOne
    · simpa only [hz, Bool.false_eq_true, ite_false] using exit.growth
    · have keep := exit.frame.storage _ (otherGrowthOff (liftBase key) q.zeroForOne)
      simp only [hz, ite_true] at keep ⊢
      rw [keep]; exact loop.fg1
  · intro t ht
    have hin : tickPreAt (liftBase key) t.val ∈ S := (tickPreAt_liftBase key t.val) ▸ ht
    have h1 := t.property.1
    have h2 := t.property.2
    refine tickRel_congr_reads ((swapEntryStorage W' key S).ticks t.val h1 h2 hin)
      (loop.ticks t.val h1 h2 hin) ?_
    intro j
    apply exit.frame.storage
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (h | h | h)
    · exact hashes.tickWord_ne_poolWord hin h1 h2 j (i := 0) (by decide) (h.trans (U256.add_zero _).symm)
    · exact hashes.tickWord_ne_poolWord hin h1 h2 j (i := 3) (by decide) h
    · cases hz : q.zeroForOne
      · rw [hz, ite_eq_right Bool.false_ne_true] at h
        exact hashes.tickWord_ne_poolWord hin h1 h2 j (i := 2) (by decide) h
      · rw [hz, ite_eq_left rfl] at h
        exact hashes.tickWord_ne_poolWord hin h1 h2 j (i := 1) (by decide) h


private def swapAmountPair (q : SwapParams) (specified calculated : Int) : Int × Int :=
  if q.zeroForOne = decide (q.amountSpecified < 0) then (specified, calculated)
  else (calculated, specified)

private theorem finishSwapModel {v : PoolView} {q : SwapParams} {s : SwapState} {pf lp sf : Nat}
    (hfees : swapFees v.protocolFee q.zeroForOne v.lpFee q.lpFeeOverride = some (pf,lp,sf))
    (hguard : ¬ (SwapMath.maxSwapFee ≤ sf ∧ 0 < q.amountSpecified)) (hn : q.amountSpecified ≠ 0)
    (bounds : if q.zeroForOne then TickMath.minSqrtPrice < q.sqrtPriceLimit ∧ q.sqrtPriceLimit < v.sqrtPrice
      else v.sqrtPrice < q.sqrtPriceLimit ∧ q.sqrtPriceLimit < TickMath.maxSqrtPrice)
    (hloop : swapLoop v q pf sf swapFuel (swapInitialState v q) = .ok s)
    {specified : Int} (hx : specified = wrapI 256 (q.amountSpecified - s.remaining))
    (hcast : toInt128 specified = some specified) (hcalc : toInt128 s.calculated = some s.calculated) :
    swap v q = .ok ⟨swapFinalView v q s, swapAmountPair q specified s.calculated, s.amountToProtocol,
      sf, s.credits.reverse⟩ := by
  have hfirst : ¬ (q.zeroForOne = true ∧ (v.sqrtPrice ≤ q.sqrtPriceLimit ∨
      q.sqrtPriceLimit ≤ TickMath.minSqrtPrice)) := by
    rintro ⟨hz,h⟩
    rw [ite_eq_left hz] at bounds
    omega
  have hsecond : ¬ ((!q.zeroForOne) = true ∧ (q.sqrtPriceLimit ≤ v.sqrtPrice ∨
      TickMath.maxSqrtPrice ≤ q.sqrtPriceLimit)) := by
    rintro ⟨hz,h⟩
    have hn : q.zeroForOne ≠ true := fun he => by rw [he] at hz; contradiction
    rw [ite_eq_right hn] at bounds
    omega
  unfold swap swapWith
  simp only [hfees, ite_eq_right hguard, ite_eq_right hn, ite_eq_right hfirst, ite_eq_right hsecond]
  change (match swapLoop v q pf sf swapFuel (swapInitialState v q) with
    | .revert => _
    | .outOfFuel => _
    | .ok st => _) = _
  rw [hloop]
  dsimp only
  rw [← hx]
  by_cases hz : q.zeroForOne = decide (q.amountSpecified < 0) <;>
    simp only [bne_iff_ne, hz, ne_eq, not_true_eq_false, not_false_eq_true, ite_true, ite_false,
      hcast, hcalc, swapAmountPair, swapFinalView]

private theorem wordOfSignedRead (x : U256) : wordOfInt x.toInt = x := by
  apply U256.toNat_inj
  rw [wordOfInt_eq_intW, intW_toNat, wrapU256_toInt]

/-- The packed ABI delta obtained from the model's two signed amounts. -/
def swapDeltaWord (d : Int × Int) : U256 := packDelta (wordOfInt d.1) (wordOfInt d.2)

private theorem packAmountPair (q : SwapParams) (specified calculated : U256) :
    swapDeltaWord (swapAmountPair q specified.toInt calculated.toInt) =
      (if q.zeroForOne = decide (q.amountSpecified < 0) then packDelta specified calculated
       else packDelta calculated specified) := by
  unfold swapAmountPair
  split <;> simp only [swapDeltaWord, wordOfSignedRead]



/-- The next tick of a step is clamped to the tick range, so it is an `int24`. -/
theorem stepTickNext_width (v : PoolView) (q : SwapParams) (s : SwapState) : InI 24 (stepTickNext v q s) := by
  unfold stepTickNext InI
  dsimp only
  split
  · decide
  · split
    · decide
    · constructor <;> omega

/-- The write set of an internal swap. The direction selects one global growth
word. Each other potential write is one of two growth words of a hashed `int24` tick. -/
def SwapStoreKey (S : List Bytes) (key : V4.PoolKey) (q : SwapParams) (k : U256) : Prop :=
  k ∈ [liftBase key, liftBase key + 3, liftBase key + (if q.zeroForOne then 1 else 2)] ∨
    ∃ t, InI 24 t ∧ V4.tickPre key t ∈ S ∧
      (k = tickWord (liftBase key) (wordOfInt t) 1 ∨ k = tickWord (liftBase key) (wordOfInt t) 2)

/-- The caller's world outside the swap's writes, and the two fee fields of the pool's first
word, which the swap writes back as it read them. -/
structure SwapCoreFrame (S : List Bytes) (key : V4.PoolKey) (q : SwapParams) (W W' : Jaune.World) : Prop where
  transient : W'.transientStorage = W.transientStorage
  others : ∀ a, a ≠ V4.manager → Jaune.State.get W'.state a = Jaune.State.get W.state a
  storage : ∀ j, ¬ SwapStoreKey S key q j → sget W' V4.manager j = sget W V4.manager j
  protocolFee : V4.protocolFee W' key = V4.protocolFee W key
  lpFee : V4.lpFee W' key = V4.lpFee W key

private theorem swapCoreFrameOfLoop {S : List Bytes} {key : V4.PoolKey} {q : SwapParams} {v : PoolView}
    {W W1 W2 : Jaune.World} {pf sf : Nat} {s s' : SwapState} {slot : U256}
    (loop : LoopWorldFrame V4.manager (liftBase key) v q pf sf s W W1)
    (exit : SwapExitStorage W1 W2 V4.manager (liftBase key) slot q s')
    (initial : slot = liftWord W (liftBase key))
    (touched : ∀ st, LoopReach v q pf sf s st → CrossingIteration v q sf st →
      V4.tickPre key (stepTickNext v q st) ∈ S) : SwapCoreFrame S key q W W2 := by
  refine ⟨exit.frame.transient.trans loop.transient,
    fun a ha => (exit.frame.others a ha).trans (loop.others a ha), fun j hj => ?_,
    (protocolFee_eq W2 key).trans (exit.protocolFee.trans (initial ▸ (protocolFee_eq W key).symm)),
    (lpFee_eq W2 key).trans (exit.lpFee.trans (initial ▸ (lpFee_eq W key).symm))⟩
  refine (exit.frame.storage j (fun h => hj (Or.inl h))).trans (loop.storage j ?_)
  intro st hr hcr hk
  apply hj
  refine Or.inr ⟨_, stepTickNext_width v q st, touched st hr hcr, ?_⟩
  simpa only [stepWrites, List.mem_cons, List.not_mem_nil, or_false] using hk

/-- Memory after an internal swap. A zero return has the initialized result
image. A loop return keeps the callers' bytes outside scratch and the two
allocated records, starting from the exact image at the first loop iteration. -/
def SwapCoreMemory (M M' : Memory) (W : Jaune.World) (key : V4.PoolKey) (params ptr : U256) : Prop :=
  let N := swapPoolResultMem M W key ptr
  let stepPtr := ptr + Nat.toU256 96
  let dir := (M.wordAt (params.toNat + 64)).eqCheck 0
  let growth := liftWord W (if dir = 0 then liftBase key + 1 else liftBase key + 2)
  ptr.toNat + 96 < 2 ^ 64 ∧
    (M'.ByteEq N ∨ (stepPtr.toNat + 256 < 2 ^ 64 ∧ MemKeeps stepPtr ptr (swapStepLoad N stepPtr growth) M'))

/-- The result and the optional step record are the only allocations in Pool.swap.
The caller can read its original key and parameter words below the result record. -/
theorem SwapCoreMemory.callerWords {M M' : Memory} {W : Jaune.World} {key : V4.PoolKey} {params ptr : U256}
    (mem : SwapCoreMemory M M' W key params ptr) (lo : 96 ≤ ptr.toNat) :
    let stepPtr := ptr + Nat.toU256 96
    (M'.wordAt 64 = stepPtr ∨ M'.wordAt 64 = stepPtr + Bytes.toU256 [1,0]) ∧
      ∀ i, 96 ≤ i → i + 32 ≤ ptr.toNat → M'.wordAt i = M.wordAt i := by
  intro stepPtr
  obtain ⟨hi, mem⟩ := mem
  let N := swapPoolResultMem M W key ptr
  have addr : stepPtr.toNat = ptr.toNat + 96 := by
    rw [show stepPtr = ptr + Nat.toU256 96 from rfl, toNat_add_toU256 _ (by decide), Nat.mod_eq_of_lt (by omega)]
  have oldFree : N.wordAt 64 = stepPtr := (swapResultReads M ptr _ _ lo hi).2.2.2
  have oldWord (i : Nat) (lower : 96 ≤ i) (upper : i + 32 ≤ ptr.toNat) : N.wordAt i = M.wordAt i :=
    (swapParamsRead hi lower upper).2
  rcases mem with zero | ⟨_, loop⟩
  · exact ⟨Or.inl ((Memory.wordAt_eq_of_byteEq zero 64).trans oldFree),
      fun i lower upper => (Memory.wordAt_eq_of_byteEq zero i).trans (oldWord i lower upper)⟩
  · let dir := (M.wordAt (params.toNat + 64)).eqCheck 0
    let growth := liftWord W (if dir = 0 then liftBase key + 1 else liftBase key + 2)
    have unchanged (i : Nat) (low : 64 ≤ i) (upper : i + 32 ≤ ptr.toNat) :
        M'.wordAt i = (swapStepLoad N stepPtr growth).wordAt i :=
      Memory.wordAt_eq_of_agreeOn (fun j hj hj' => loop j ⟨by omega, Or.inl (show j < stepPtr.toNat by omega), Or.inl (by omega)⟩)
    have stepBound : stepPtr.toNat + 256 < 2^256 := by omega
    refine ⟨Or.inr ((unchanged 64 (by decide) lo).trans ((swapStepReadAllocated stepBound (by omega)).trans
      (Memory.wordAt_write_self _ _ _))), ?_⟩
    intro i lower upper
    exact (unchanged i (by omega) upper).trans ((swapStepReadBefore stepBound lower (by omega)).trans (oldWord i lower upper))

/-- The free pointer Pool.swap leaves stays below `2^64`. -/
theorem SwapCoreMemory.freeBound {M M' : Memory} {W : Jaune.World} {key : V4.PoolKey} {params ptr : U256}
    (mem : SwapCoreMemory M M' W key params ptr) (lo : 96 ≤ ptr.toNat) : (M'.wordAt 64).toNat < 2 ^ 64 := by
  have words := mem.callerWords lo
  obtain ⟨hi, branch⟩ := mem
  have addr : (ptr + Nat.toU256 96).toNat = ptr.toNat + 96 := by
    rw [toNat_add_toU256 _ (by decide), Nat.mod_eq_of_lt (by omega)]
  rcases branch with zero | ⟨step, _⟩
  · rw [(Memory.wordAt_eq_of_byteEq zero 64).trans (swapResultReads M ptr _ _ lo hi).2.2.2, addr]
    omega
  · rcases words.1 with e | e
    · rw [e, addr]
      omega
    · rw [e, Blanc.Lift.WordBits.toNat_add_lt, show (Bytes.toU256 [1,0]).toNat = 256 by decide]
      omega

/-- **The swap's reads are listed**: every bitmap word a step of the swap's run searches and every
tick it crosses has its preimage in `S`. The ghost's step needs it to carry the result from the
raw stored view to the view masked to `S` (`swapWith_congr_reads`). -/
def SwapCoreListed (S : List Bytes) (key : V4.PoolKey) (v : PoolView) (q : SwapParams) : Prop :=
  ∀ pf lp sf, swapFees v.protocolFee q.zeroForOne v.lpFee q.lpFeeOverride = some (pf, lp, sf) →
    ∀ x, LoopReach v q pf sf (swapInitialState v q) x →
      (¬ (x.remaining = 0 ∨ x.sqrtPrice = q.sqrtPriceLimit) → V4.bitmapPre key (stepWordPos v q x) ∈ S) ∧
      (CrossingIteration v q sf x → V4.tickPre key (stepTickNext v q x) ∈ S)

/-- A zero swap runs no step. -/
theorem SwapCoreListed.zero {S : List Bytes} {key : V4.PoolKey} {v : PoolView} {q : SwapParams}
    (zero : q.amountSpecified = 0) : SwapCoreListed S key v q := by
  intro pf lp sf _ x reach
  have stop : (swapInitialState v q).remaining = 0 ∨ (swapInitialState v q).sqrtPrice = q.sqrtPriceLimit :=
    Or.inl zero
  cases reach with
  | refl => exact ⟨fun go => (go stop).elim, fun cross => (cross.1 stop).elim⟩
  | step go _ _ => exact (go stop).elim

/-- The values and frame conditions available to the caller when the pool's internal swap returns. -/
def SwapCoreReturn (S : List Bytes) (W : Jaune.World) (key : V4.PoolKey) (M : Memory)
    (params ptr : U256) (rest : List U256) (ctx : CallContext) (endN : Option Frame.Run.Node)
    (Q : Frame.Run.Node → Prop) : Prop :=
  ∀ nx W' (res : SwapResult) fee protocol, endN = some nx → nx.start.context = ctx →
      nx.start.state.stack = ptr :: fee :: protocol :: swapDeltaWord res.delta :: rest →
      nx.start.state.world = W' → SwapCoreMemory M nx.start.state.memory W key params ptr →
      (fee.and (Bytes.toU256 [255,255,255])).toNat = res.swapFee → protocol.toNat = res.amountToProtocol →
      swap (V4.poolView W key) (swapEntryParams M params) = .ok res → SwapCoreReads S W' key res.view →
      (∀ t, res.view.ticks t ≠ (V4.poolView W key).ticks t → V4.tickPre key t ∈ S) →
      SwapCoreFrame S key (swapEntryParams M params) W W' →
      SwapCoreListed S key (V4.poolView W key) (swapEntryParams M params) → Q nx

/-- Pool.swap from entry to return for the pool named by the key. The finite
preimage premises identify each executed bitmap search and initialized crossing.
The output includes the model's delta, protocol amount, swap fee, final pool
reads, all changed tick preimages and the memory and world frames. -/
private theorem poolSwap_walk [origin : SpineOrigin] {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {params ret ptr : U256} {rest : List U256} {key : V4.PoolKey} (S : List Bytes)
    (hs : SFunc.RunSpine cert nd t_4959_c154 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = liftBase key :: params :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (ha : ctx.recipient = V4.manager) (hf : M.wordAt 64 = ptr)
    (hlo : 96 ≤ params.toNat) (hap : params.toNat + 160 ≤ ptr.toNat)
    (hsp : wrapI 24 (M.wordAt (params.toNat + 32)).toNat = key.tickSpacing)
    (hs1 : 1 ≤ (key.tickSpacing : Int)) (hs2 : (key.tickSpacing : Int) ≤ 32767)
    (ht1 : -887273 ≤ V4.tick W key) (ht2 : V4.tick W key ≤ 887272)
    (hp0 : (V4.protocolFee W key) % 4096 ≤ 1000) (hp1 : V4.protocolFee W key / 4096 ≤ 1000)
    (hlp : V4.lpFee W key ≤ LPFeeLibrary.maxLPFee) (hashes : PoolHashes S (liftBase key))
    (reads : let v := V4.poolView W key
      let q := swapEntryParams M params
      ∀ pf lp sf, swapFees v.protocolFee q.zeroForOne v.lpFee q.lpFeeOverride = some (pf,lp,sf) →
      ∀ st, LoopReach v q pf sf (swapInitialState v q) st →
        (¬ (st.remaining = 0 ∨ st.sqrtPrice = q.sqrtPriceLimit) →
          SwapReadWitness endN (V4.bitmapPre key (stepWordPos v q st)) → V4.bitmapPre key (stepWordPos v q st) ∈ S) ∧
        (CrossingIteration v q sf st → SwapReadWitness endN (V4.tickPre key (stepTickNext v q st)) →
          V4.tickPre key (stepTickNext v q st) ∈ S))
    (store : ∀ w, IsSStoreNode w → SwapStoreKey S key (swapEntryParams M params) (SStoreKey w) → P w)
    (k : SwapCoreReturn S W key M params ptr rest ctx endN Q) :
    SpineSegAt P Q nd endN := by
  refine swapEntryRun_spec S hs hc hst hm hw ha hf hlo hap hsp hp0 hp1 hlp ?_ ?_
  · intro nx fee he hc hst hm hw hi sf zero model
    let res : SwapResult := ⟨V4.poolView W key,(0,0),0,sf,[]⟩
    refine k nx W res fee 0 he hc ?_ hw ⟨hi, Or.inl hm⟩ rfl rfl model (SwapCoreReads.initial _ _ _)
      (fun _ h => absurd rfl h) ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩ (.zero zero)
    have hz : swapDeltaWord (0,0) = 0 := by decide +kernel
    simpa only [res,hz] using hst
  · intro nx fee pf lp hs hc v q sf dir stepPtr growth N hst hm hw hi stepHi rel fees hsf guard hn bounds
    have hb := reads pf.toNat lp sf fees
    have hlim : if q.zeroForOne then TickMath.minSqrtPrice < q.sqrtPriceLimit
        else q.sqrtPriceLimit < TickMath.maxSqrtPrice := by
      by_cases hz : q.zeroForOne = true
      · rw [ite_eq_left hz] at bounds ⊢
        exact bounds.1
      · rw [ite_eq_right hz] at bounds ⊢
        exact bounds.2
    have vt1 : -887273 ≤ v.tick := by simpa only [v, V4.poolView] using ht1
    have vt2 : v.tick ≤ 887272 := by simpa only [v, V4.poolView] using ht2
    refine swapLoop_spec_fuel (v := v) (q := q) (pf := pf.toNat) (sf := sf) (s := swapInitialState v q)
      (S := S) (s10 := liftBase key) (s9 := stepPtr) (s11 := ptr) (M := N) (W := W)
      hs hc hst hm hw rel hs1 hs2 hsf hlim (swapInitialFuel v M params vt1 vt2) hashes
      (fun st hr hgo => by rw [bitmapPreAt_liftBase]; exact (hb st hr).1 hgo)
      (fun st hr hcr => by rw [tickPreAt_liftBase]; exact (hb st hr).2 hcr)
      (fun st _ _ hin w h hk => store w h (Or.inr ⟨_, stepTickNext_width v q st, tickPreAt_liftBase key _ ▸ hin, hk⟩)) ?_
    intro nx M' W' s rem calculated protocol hs hc hst hm hw loop hR kept frame changed readSet _
    have tickMem (st : SwapState) (hr : LoopReach v q pf.toNat sf (swapInitialState v q) st)
        (hcr : CrossingIteration v q sf st) : V4.tickPre key (stepTickNext v q st) ∈ S :=
      tickPreAt_liftBase key _ ▸ (readSet st hr).2 hcr
    apply SpineSegAt.of_at
    intro _
    refine swapExit_spec hs hc hst hm hw hR (fun w h hk => store w h (Or.inl hk)) ?_
    intro nx W'' he hc hm hw specified hx hcalc hcast hst exit
    let d := swapAmountPair q specified.toInt calculated.toInt
    let res : SwapResult := ⟨swapFinalView v q s, d, s.amountToProtocol, sf, s.credits.reverse⟩
    have hmodel := finishSwapModel fees guard hn bounds loop hx hcast hcalc
    rw [← hR.calculated] at hmodel
    rw [ha] at frame exit hR
    refine k nx W'' res fee protocol he hc ?_ hw ⟨hi, Or.inr ⟨stepHi, ?_⟩⟩ rfl hR.atp hmodel
      (swapFinalReads hashes hR.storage exit) ?_ (swapCoreFrameOfLoop frame exit rfl tickMem) ?_
    · change _ = ptr :: fee :: protocol :: swapDeltaWord (swapAmountPair q specified.toInt calculated.toInt) :: rest
      rw [packAmountPair]; exact hst
    · exact fun j hj => (hm j).trans (kept j hj)
    · intro t ht
      obtain ⟨st,hr,hcr,htn⟩ := changed t ht
      rw [← htn]
      exact tickMem st hr hcr
    · intro pf' lp' sf' fees' x reach
      have same : some (pf.toNat, lp, sf) = some (pf', lp', sf') := fees.symm.trans fees'
      cases same
      exact ⟨fun go => bitmapPreAt_liftBase key _ ▸ (readSet x reach).1 go, tickMem x reach⟩

/-- The internal swap under a supplied list of model reads. -/
theorem poolSwap_spec {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {params ret ptr : U256} {rest : List U256} {key : V4.PoolKey} (S : List Bytes)
    (hs : SFunc.RunSpine cert nd t_4959_c154 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = liftBase key :: params :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (ha : ctx.recipient = V4.manager) (hf : M.wordAt 64 = ptr)
    (hlo : 96 ≤ params.toNat) (hap : params.toNat + 160 ≤ ptr.toNat)
    (hsp : wrapI 24 (M.wordAt (params.toNat + 32)).toNat = key.tickSpacing)
    (hs1 : 1 ≤ (key.tickSpacing : Int)) (hs2 : (key.tickSpacing : Int) ≤ 32767)
    (ht1 : -887273 ≤ V4.tick W key) (ht2 : V4.tick W key ≤ 887272)
    (hp0 : (V4.protocolFee W key) % 4096 ≤ 1000) (hp1 : V4.protocolFee W key / 4096 ≤ 1000)
    (hlp : V4.lpFee W key ≤ LPFeeLibrary.maxLPFee) (hashes : PoolHashes S (liftBase key))
    (reads : let v := V4.poolView W key
      let q := swapEntryParams M params
      ∀ pf lp sf, swapFees v.protocolFee q.zeroForOne v.lpFee q.lpFeeOverride = some (pf,lp,sf) →
      ∀ st, LoopReach v q pf sf (swapInitialState v q) st →
        (¬ (st.remaining = 0 ∨ st.sqrtPrice = q.sqrtPriceLimit) → V4.bitmapPre key (stepWordPos v q st) ∈ S) ∧
        (CrossingIteration v q sf st → V4.tickPre key (stepTickNext v q st) ∈ S))
    (store : ∀ w, IsSStoreNode w → SwapStoreKey S key (swapEntryParams M params) (SStoreKey w) → P w)
    (k : SwapCoreReturn S W key M params ptr rest ctx endN Q) :
    SpineSeg P Q nd endN := by
  refine poolSwap_walk S hs hc hst hm hw ha hf hlo hap hsp hs1 hs2 ht1 ht2 hp0 hp1 hlp hashes ?_ store k
  intro v q pf lp sf fees st hr
  exact ⟨fun go _ => ((reads pf lp sf fees) st hr).1 go, fun cr _ => ((reads pf lp sf fees) st hr).2 cr⟩

/-- An internal swap on the enclosing concrete segment. Every bitmap and crossed-tick key
comes from bytes actually hashed before its boundary. -/
theorem poolSwap_segment_spec {nd n mid m : Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {params ret ptr : U256} {rest : List U256} {key : V4.PoolKey} (S : List Bytes)
    (hs : SFunc.RunSpine cert nd t_4959_c154 (some mid)) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = liftBase key :: params :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (ha : ctx.recipient = V4.manager) (hf : M.wordAt 64 = ptr)
    (hlo : 96 ≤ params.toNat) (hap : params.toNat + 160 ≤ ptr.toNat)
    (hsp : wrapI 24 (M.wordAt (params.toNat + 32)).toNat = key.tickSpacing)
    (hs1 : 1 ≤ (key.tickSpacing : Int)) (hs2 : (key.tickSpacing : Int) ≤ 32767)
    (ht1 : -887273 ≤ V4.tick W key) (ht2 : V4.tick W key ≤ 887272)
    (hp0 : (V4.protocolFee W key) % 4096 ≤ 1000) (hp1 : V4.protocolFee W key / 4096 ≤ 1000)
    (hlp : V4.lpFee W key ≤ LPFeeLibrary.maxLPFee) (hashes : PoolHashes S (liftBase key))
    (start : nd ∈ Frame.Run.spine n.run) (finish : m ∈ Frame.Run.spine mid.run)
    (boundary : (Blanc.Chain.IsCallNode m || Blanc.Chain.IsFinishNode m) = true)
    (listed : ∀ p ∈ V4.Proof.segPreN n m, p ∈ S)
    (store : ∀ w, IsSStoreNode w → SwapStoreKey S key (swapEntryParams M params) (SStoreKey w) → P w)
    (k : SwapCoreReturn S W key M params ptr rest ctx (some mid) Q) :
    SpineSeg P Q nd (some mid) := by
  let _ : SpineOrigin := ⟨some n⟩
  apply SpineSegAt.run (o := (⟨some n⟩ : SpineOrigin))
  · refine poolSwap_walk S hs hc hst hm hw ha hf hlo hap hsp hs1 hs2 ht1 ht2 hp0 hp1 hlp hashes ?_ store k
    intro v q pf lp sf fees st hr
    exact ⟨fun _ witness => listed _ (swapReadWitness_mem_segment witness finish boundary),
      fun _ witness => listed _ (swapReadWitness_mem_segment witness finish boundary)⟩
  · intro root he
    change some n = some root at he
    cases he
    obtain ⟨pre, h⟩ := Keys.spine_split_of_mem start
    exact ⟨pre, h.symm⟩

end Blanc.Lift.UniswapV4.PoolManager

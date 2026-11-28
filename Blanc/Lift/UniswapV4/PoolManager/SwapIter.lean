import Blanc.Lift.UniswapV4.PoolManager.SwapIterStepOut
import Blanc.Lift.UniswapV4.PoolManager.SwapCrossTrace

/-!
# Slice 3 (`swap`): one iteration of the swap loop on the bytes

**`swapIter_spec`**: from the loop's header `c190` (pc `0x4ad3`), with the frame, memory and storage
in `LoopRel` for `Blanc/CL`'s loop state `s`, the run either leaves the loop (pc `0x5420`) exactly
when `Blanc/CL`'s `swapLoop` stops (`remaining = 0` or the price at the limit), or runs one body
and comes back to the header through the back edge `c103`, where `swapStep` returns `s'` and
`LoopRel` holds of `s'` again, with the memory and world frame of the step: the segment repeats.
The only stores of the iteration are words 1 and 2 of the record of the step's `tickNext`
(`crossTick`), each located on the spine.

The callees `getSqrtPriceAtTick` (`c164`), `addDelta` (`c161`), the checked arithmetic
(`c124`, `c173`, `c184`, `c185`) and the bitmap search are proved on the bytes; the rest are carried
as the entry rules `IterRules`.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits Jaune.WordRepresentation
open Blanc.CL Blanc.CL.SwapMath Blanc.CL.TickMath

variable [origin : SpineOrigin]

theorem nextInit_fst_bounds (bm : Int → Nat) (t sp : Int) (lte : Bool) :
    -2 ^ 23 ≤ (TickBitmap.nextInitializedTickWithinOneWord bm t sp lte).1 ∧
      (TickBitmap.nextInitializedTickWithinOneWord bm t sp lte).1 < 2 ^ 23 := by
  have key : ∀ (x : Int) (b : Bool), -2 ^ 23 ≤ (wrapI 24 x, b).1 ∧ (wrapI 24 x, b).1 < 2 ^ 23 := by
    intro x b
    have := wrapI_inI (n := 24) (by decide) x
    unfold InI at this
    norm_num only at this ⊢
    exact this
  unfold TickBitmap.nextInitializedTickWithinOneWord
  split <;> (dsimp only; split <;> exact key _ true)

/-- `stepTail` changes only the tick, the liquidity and the tick records. -/
theorem stepTail_fields {v : PoolView} {zf : Bool} {tn : Int} {init : Bool} {pNext start : Nat}
    {base s' : SwapState} (h : stepTail v zf tn init pNext start base = some s') :
    s'.remaining = base.remaining ∧ s'.calculated = base.calculated ∧
      s'.sqrtPrice = base.sqrtPrice ∧ s'.feeGrowth = base.feeGrowth ∧
      s'.amountToProtocol = base.amountToProtocol := by
  unfold stepTail at h
  split at h
  · cases init
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨rfl⟩ := Option.some.inj h
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · simp only [↓reduceIte] at h
      rcases hl : LiquidityMath.addDelta base.liquidity
          (if zf = true then wrapI 128 (-(base.ticks tn).liquidityNet) else (base.ticks tn).liquidityNet)
        with _ | l
      · rw [hl] at h; cases h
      · rw [hl] at h
        obtain ⟨rfl⟩ := Option.some.inj h
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · split at h
    · rcases ht : getTickAtSqrtPrice base.sqrtPrice with _ | t
      · rw [ht] at h; cases h
      · rw [ht] at h
        obtain ⟨rfl⟩ := Option.some.inj h
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨rfl⟩ := Option.some.inj h
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **The step after `computeSwapStep`** (`c97` to the header): the amounts, the protocol's part,
the credit and the end of the step, with `LoopRel` re-established at `c190`. -/
theorem segTail97 {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {fee ain aout nxt s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : U256} {rest : List U256}
    {mv : MemView} {v : PoolView} {q : SwapParams} {pf sf : Nat} {s : SwapState} {tn : Int}
    {init : Bool} {pN : Nat} {S : List Bytes}
    (hRules : IterRules)
    (hs : SFunc.RunSpine cert nd t_4d02_c97 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = fee :: s9 :: Bytes.toU256 [160] :: aout :: ain :: nxt :: mask160W ::
        s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: s8 :: s9 :: s10 :: s11 :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (L : IterLayout s2 s9 s11) (hM : MemHas M s2 s9 s11 mv) (hnxt : nxt.toNat < 2 ^ 160)
    (hamt : mv.amt.toInt = q.amountSpecified) (hstart : mv.start.toNat = s.sqrtPrice)
    (hpriceLt : s.sqrtPrice < 2 ^ 160)
    (hpN : mv.pNext.toNat = pN) (hpNLt : pN < 2 ^ 160) (hinit : mv.init ≠ 0 ↔ init = true)
    (htn : mv.tn.toInt = tn) (htn1 : -887272 ≤ tn) (htn2 : tn ≤ 887272)
    (hfg : mv.fg.toNat = s.feeGrowth) (htick : wrapI 24 mv.tick.toNat = s.tick)
    (hliq : mv.liq.toNat = s.liquidity) (hliqLt : s.liquidity < 2 ^ 128)
    (hspacing : wrapI 24 mv.spacing.toNat = v.tickSpacing)
    (hlimit : mv.limit.toNat % 2 ^ 160 = q.sqrtPriceLimit)
    (hrem : s0.toInt = s.remaining) (hcal : s3.toInt = s.calculated)
    (hsf : (s5.and (Bytes.toU256 [255, 255, 255])).toNat = sf)
    (hpf : (s6.and (Bytes.toU256 [255, 255])).toNat = pf) (hatp : s7.toNat = s.amountToProtocol)
    (hzf : s8 = 0 ↔ q.zeroForOne = true)
    (hS : StorageRelOn S W ctx.recipient s10 v s.ticks) (hAp : PoolHashes S s10)
    (hInT : nxt.toNat = pN → init = true → SwapReadWitness endN (tickPreAt s10 tn) → tickPreAt s10 tn ∈ S)
    (hP : nxt.toNat = pN → init = true → tickPreAt s10 tn ∈ S → ∀ w, IsSStoreNode w →
      (SStoreKey w = tickWord s10 (wordOfInt tn) 1 ∨
        SStoreKey w = tickWord s10 (wordOfInt tn) 2) → P w)
    (k : ∀ nx (M' : Memory) (W' : Jaune.World) (s' : SwapState) (s0' s3' s7' : U256),
      SFunc.RunSpine cert nx t_4ad3_c190 endN → nx.start.context = ctx →
      nx.start.state.stack = s0' :: s1 :: s2 :: s3' :: s4 :: s5 :: s6 :: s7' :: s8 :: s9 :: s10 ::
        s11 :: rest →
      nx.start.state.memory.ByteEq M' → nx.start.state.world = W' →
      (nxt.toNat = pN → init = true → tickPreAt s10 tn ∈ S) →
      (∃ rc, stepAmounts q ⟨nxt.toNat, ain.toNat, aout.toNat, fee.toNat⟩ s = some rc ∧
        stepTail v q.zeroForOne tn init pN s.sqrtPrice
          (stepBase pf sf s ⟨nxt.toNat, ain.toNat, aout.toNat, fee.toNat⟩ rc) = some s') →
      LoopRel S ctx.recipient W' M' s0' s2 s3' s5 s6 s7' s8 s9 s10 s11 v q pf sf s' →
      (∀ j, IterKept s9 s11 j → M'.byteAt j = mv.out j) →
      WorldStep (nxt.toNat = pN ∧ init = true) ctx.recipient
        [tickWord s10 (wordOfInt tn) 1, tickWord s10 (wordOfInt tn) 2] W W' →
      SpineSegAt P Q nx endN) :
    SpineSegAt P Q nd endN := by
  refine seg97 hs hc hst hm hw L hM rfl rfl rfl fun nx M1 rem' cal' hs hc hst hm hw hM1 hamts => ?_
  have hAm := hamts q ⟨nxt.toNat, ain.toNat, aout.toNat, fee.toNat⟩ s hamt.symm rfl rfl rfl hrem.symm
    hcal.symm
  refine seg98 hs hc hst hm hw L hM1 hpf hsf rfl rfl hatp
    fun nx M2 f7' fee' hs hc hst hm hw hM2 hf7 hfee' => ?_
  refine seg99 hs hc hst hm hw L hM2 hliq hliqLt hfee' hfg
    fun nx M3 lq fg' hs hc hst hm hw hM3 hfg' => ?_
  let base := stepBase pf sf s ⟨nxt.toNat, ain.toNat, aout.toNat, fee.toNat⟩ (rem'.toInt, cal'.toInt)
  have hbfg : fg'.toNat = base.feeGrowth := by
    rw [hfg']
    show _ = (if 0 < s.liquidity then addW s.feeGrowth
      (if 0 < s.liquidity then growthCredit (lpPart pf sf ain.toNat fee.toNat) s.liquidity else 0)
      else s.feeGrowth)
    by_cases h : 0 < s.liquidity
    · rw [if_pos h, if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
  have hpm : (nxt.and mask160W).toNat = base.sqrtPrice := by
    rw [toNat_and_mask160, Nat.mod_eq_of_lt hnxt]; rfl
  have hpmLt : base.sqrtPrice < 2 ^ 160 := by
    rw [← hpm, toNat_and_mask160]; exact Nat.mod_lt _ (by decide)
  apply SpineSegAt.of_at
  intro hloc
  have actualTick : nxt.toNat = pN → init = true → tickPreAt s10 tn ∈ S := by
    intro he hi
    have hp : nxt.and mask160W = mv.pNext := U256.toNat_inj _ _ (by
      rw [toNat_and_mask160, Nat.mod_eq_of_lt hnxt, he, hpN])
    exact hInT he hi ⟨_, _, hloc, hs, crossTick_hashedBefore hs hc hst hm L hM3 hp
      (hinit.mpr hi) htn (by omega) (by omega)⟩
  apply SpineSegAt.run (ha := hloc)
  refine seg100 (base := base) (zf := q.zeroForOne) hs hc hst hm hw L hM3 hpm hpmLt hpN hpNLt
    hstart hpriceLt hinit htn htn1 htn2
    hbfg htick hliq hliqLt hzf hS hAp actualTick hRules.c158 (fun he hi => hP he hi (actualTick he hi))
    fun nx M' W' s' T' Lq hs hc hst hm hw htl hM' hT' hLq hLqlt hS' hWK => ?_
  obtain ⟨e1, e2, e3, e4, e5⟩ := stepTail_fields htl
  refine k nx M' W' s' rem' cal' f7' hs hc hst hm hw actualTick ⟨_, hAm, htl⟩ ?_ hM'.out hWK
  exact {
    layout := L
    remaining := by rw [e1]; rfl
    calculated := by rw [e2]; rfl
    swapFee := hsf
    protocolFee := hpf
    atp := by rw [e5, hf7]; rfl
    zf := hzf
    price := by rw [hM'.price, e3]; exact hpm
    priceLt := by rw [e3]; exact hpmLt
    tick := by rw [hM'.tick]; exact hT'
    liq := by rw [hM'.liq]; exact hLq
    liqLt := hLqlt
    fg := by rw [hM'.fg, e4]; exact hbfg
    amt := by rw [hM'.amt]; exact hamt
    spacing := by rw [hM'.spacing]; exact hspacing
    limit := by rw [hM'.limit]; exact hlimit
    storage := hS' }

/-- An iteration enters the body and crosses the next initialized tick. -/
def CrossingIteration (v : PoolView) (q : SwapParams) (sf : Nat) (s : SwapState) : Prop :=
  ¬ (s.remaining = 0 ∨ s.sqrtPrice = q.sqrtPriceLimit) ∧ StepCrosses v q sf s

/-- **One iteration of the swap loop on the bytes, against `Blanc/CL`'s `swapLoop`.**

From the header `c190` with `LoopRel S` for the loop state `s` (the storage related to the view on
the words whose preimages are in the finite list `S`): either the run leaves the loop (pc `0x5420`,
frame, memory and world unchanged) and `Blanc/CL`'s loop stops there (`remaining = 0` or the price
at the limit), or it runs one body and returns to the header with `swapStep v q pf sf s = some s'`,
`LoopRel S` for `s'` (the frame's remaining, calculated and protocol words updated), the memory kept
outside the step and result structs and the scratch (`MemKeeps`), and the world kept off
`stepWrites` when crossing and unchanged (`W' = W`) when not crossing (`WorldStep (StepCrosses …)`).
Every `SSTORE` on the way (only when `StepCrosses`) is to word 1 or 2 of the record of the step's
`tickNext` (`stepTickNext`), keyed `keccak(int24(tickNext), pool + 4)`. A run where `Blanc/CL` reverts
never reaches the header.

Callee rules: `IterRules`. Premises, all over finite data: the spacing is positive; the hash
premise `PoolHashes S s10` (the Interface's `PreApart S` and the pool's own preimage in `S`); and
the iteration's own preimages, by value, in `S`: the bitmap word the search reads
(`bitmapPreAt s10 (stepWordPos v q s)`) and, when the step crosses (`StepCrosses`), the crossed
tick's record (`tickPreAt s10 (stepTickNext v q s)`). `S` is fixed across iterations. -/
theorem swapIter_spec {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : U256} {rest : List U256}
    {v : PoolView} {q : SwapParams} {pf sf : Nat} {s : SwapState} {S : List Bytes}
    (hRules : IterRules)
    (hs : SFunc.RunSpine cert nd t_4ad3_c190 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: s8 :: s9 :: s10 :: s11 :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (hR : LoopRel S ctx.recipient W M s0 s2 s3 s5 s6 s7 s8 s9 s10 s11 v q pf sf s)
    (hsp : 1 ≤ v.tickSpacing) (hAp : PoolHashes S s10)
    (hInB : ¬ (s.remaining = 0 ∨ s.sqrtPrice = q.sqrtPriceLimit) →
      SwapReadWitness endN (bitmapPreAt s10 (stepWordPos v q s)) → bitmapPreAt s10 (stepWordPos v q s) ∈ S)
    (hInT : CrossingIteration v q sf s → SwapReadWitness endN (tickPreAt s10 (stepTickNext v q s)) →
      tickPreAt s10 (stepTickNext v q s) ∈ S)
    (hP : CrossingIteration v q sf s → tickPreAt s10 (stepTickNext v q s) ∈ S → ∀ w, IsSStoreNode w →
      (SStoreKey w = tickWord s10 (wordOfInt (stepTickNext v q s)) 1 ∨
        SStoreKey w = tickWord s10 (wordOfInt (stepTickNext v q s)) 2) → P w)
    (kExit : ∀ nx, SFunc.RunSpine cert nx t_5420_c89 endN → nx.start.context = ctx →
      nx.start.state.stack =
        s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: s8 :: s9 :: s10 :: s11 :: rest →
      nx.start.state.memory.ByteEq M → nx.start.state.world = W →
      (s.remaining = 0 ∨ s.sqrtPrice = q.sqrtPriceLimit) → SpineSegAt P Q nx endN)
    (kNext : ∀ nx (M' : Memory) (W' : Jaune.World) (s' : SwapState) (s0' s3' s7' : U256),
      SFunc.RunSpine cert nx t_4ad3_c190 endN → nx.start.context = ctx →
      nx.start.state.stack = s0' :: s1 :: s2 :: s3' :: s4 :: s5 :: s6 :: s7' :: s8 :: s9 :: s10 ::
        s11 :: rest →
      nx.start.state.memory.ByteEq M' → nx.start.state.world = W' →
      ¬ (s.remaining = 0 ∨ s.sqrtPrice = q.sqrtPriceLimit) →
      bitmapPreAt s10 (stepWordPos v q s) ∈ S →
      (StepCrosses v q sf s → tickPreAt s10 (stepTickNext v q s) ∈ S) →
      swapStep v q pf sf s = some s' →
      LoopRel S ctx.recipient W' M' s0' s2 s3' s5 s6 s7' s8 s9 s10 s11 v q pf sf s' →
      MemKeeps s9 s11 M M' → WorldStep (StepCrosses v q sf s) ctx.recipient (stepWrites s10 v q s) W W' →
      SpineSegAt P Q nx endN) :
    SpineSegAt P Q nd endN := by
  have L := hR.layout
  have hA := L.addrs
  have hpL : (M.wordAt s11.toNat).toNat < 2 ^ 160 := by rw [hR.price]; exact hR.priceLt
  have hpw : ((M.wordAt s11.toNat).and mask160W).toNat = s.sqrtPrice := by
    rw [toNat_and_mask160, Nat.mod_eq_of_lt hpL, hR.price]
  have hlw : ((M.wordAt (s2 + Bytes.toU256 [96]).toNat).and mask160W).toNat = q.sqrtPriceLimit := by
    rw [toNat_and_mask160, hA.a2_96, hR.limit]
  refine loopHeader_spec hs hc hst hm hw (fun nx hs hc hst hm hw hx => kExit nx hs hc hst hm hw ?_)
    (fun nx hs hc hst hm hw h0 hpl => ?_)
  · rcases hx with h | h
    · left; rw [← hR.remaining, h]; rfl
    · right; rw [← hpw, ← hlw, h]
  have hgo : ¬ (s.remaining = 0 ∨ s.sqrtPrice = q.sqrtPriceLimit) := by
    rintro (h | h)
    · exact h0 (U256.toInt_eq_zero_iff.mp (hR.remaining.trans h))
    · exact hpl (U256.toNat_inj _ _ (by rw [hpw, hlw]; exact h))
  apply SpineSegAt.of_at
  intro hloc
  have bitmap := hInB hgo ⟨_, _, hloc, hs, bitmapBody_trace hs hc hst hm hR hsp⟩
  apply SpineSegAt.run (ha := hloc)
  have hsp : 0 < wrapI 24 (M.wordAt (s2.toNat + 32)).toNat := by
    rw [hR.spacing]; omega
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9⟩ := hR.layout
  refine bitmapSearch_spec hs hc hst hm hw (by omega) (by omega) (by omega) (by omega) rfl rfl hsp
    fun nx initW tickW mem' hs hc hst hm hw hag htick hinit => ?_
  -- the bitmap search, read through the view
  have hdz : decide (s8 = 0) = q.zeroForOne := by
    by_cases h : s8 = 0
    · rw [decide_eq_true h, hR.zf.mp h]
    · rw [decide_eq_false h]
      cases hq : q.zeroForOne
      · rfl
      · exact absurd (hR.zf.mpr hq) h
  rw [hR.tick, hR.spacing, hdz,
    nextInit_congr (bm' := v.bitmap) (hR.storage.bitmap (stepWordPos v q s) bitmap)] at htick hinit
  have hb := nextInit_fst_bounds v.bitmap s.tick v.tickSpacing q.zeroForOne
  rw [← htick] at hb
  let mv0 : MemView := ⟨M.wordAt s11.toNat, M.wordAt (s11.toNat + 32), M.wordAt (s11.toNat + 64),
    M.wordAt s9.toNat, M.wordAt (s9.toNat + 32), M.wordAt (s9.toNat + 64), M.wordAt (s9.toNat + 96),
    M.wordAt (s9.toNat + 128), M.wordAt (s9.toNat + 160), M.wordAt (s9.toNat + 192),
    M.wordAt (s9.toNat + 224), M.wordAt s2.toNat, M.wordAt (s2.toNat + 32), M.wordAt (s2.toNat + 96),
    fun j => M.byteAt j⟩
  have hM0 : MemHas M s2 s9 s11 mv0 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  have hM1 := (hM0.write_start L ((M.wordAt s11.toNat).and mask160W)).of_agree L hag
  refine segHead hs hc hst hm hw L hM1 hb.1 hb.2 fun nx M2 TN hs hc hst hm hw hM2 hTN => ?_
  have hTN' : TN.toInt = stepTickNext v q s := by rw [hTN, htick]; rfl
  have htn1 : -887272 ≤ TN.toInt := by rw [hTN]; split <;> [omega; split <;> omega]
  have htn2 : TN.toInt ≤ 887272 := by rw [hTN]; split <;> [omega; split <;> omega]
  refine seg93 hs hc hst hm hw L hM2 rfl htn1 htn2 hR.zf hR.limit hR.price hR.priceLt hR.liq hR.liqLt
    fun nx M3 pN T hor hs hc hst hm hw hM3 hpN hpNlt hT hTlt => ?_
  -- `computeSwapStep`, then the rest of the step
  have tail : ∀ nx (fee ain aout nxt : U256), SFunc.RunSpine cert nx t_4d02_c97 endN →
      nx.start.context = ctx →
      nx.start.state.stack = fee :: s9 :: Bytes.toU256 [160] :: aout :: ain :: nxt :: mask160W ::
        s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: s8 :: s9 :: s10 :: s11 :: rest →
      nx.start.state.memory.ByteEq M3 → nx.start.state.world = W → nxt.toNat < 2 ^ 160 →
      computeSwapStep (M.wordAt s11.toNat).toNat T.toNat (M.wordAt (s11.toNat + 64)).toNat s0.toInt sf =
        some ⟨nxt.toNat, ain.toNat, aout.toNat, fee.toNat⟩ →
      SpineSegAt P Q nx endN := by
    intro nx fee ain aout nxt hs hc hst hm hw hnxt hcss
    have hinit' : ((initW.eqCheck 0).eqCheck 0 ≠ 0) ↔ stepInit v q s = true := by
      rw [iszero_iszero]
      by_cases h : initW = 0
      · rw [if_pos h]; exact ⟨fun h' => absurd rfl h', fun h' => absurd h (hinit.mpr h')⟩
      · rw [if_neg h]; exact ⟨fun _ => hinit.mp h, fun _ => by decide⟩
    rw [hR.price, hR.liq, hR.remaining, hT] at hcss
    have hCross : nxt.toNat = pN.toNat → stepInit v q s = true → StepCrosses v q sf s :=
      fun he hi => ⟨hi, pN.toNat, _, by rw [← hTN']; exact hpN, hcss, he⟩
    have hIn' : nxt.toNat = pN.toNat → stepInit v q s = true →
        SwapReadWitness endN (tickPreAt s10 TN.toInt) → tickPreAt s10 TN.toInt ∈ S := by
      rw [hTN']
      exact fun he hi => hInT ⟨hgo, hCross he hi⟩
    refine segTail97 (pN := pN.toNat) (tn := TN.toInt) hRules hs hc hst hm hw L hM3 hnxt hR.amt hpw hR.priceLt rfl hpNlt hinit' rfl
      htn1 htn2 hR.fg hR.tick hR.liq hR.liqLt hR.spacing hR.limit hR.remaining hR.calculated
      hR.swapFee hR.protocolFee hR.atp hR.zf hR.storage hAp hIn' (fun he hi => by rw [hTN']; exact hP ⟨hgo, hCross he hi⟩)
      fun nx M' W' s' s0' s3' s7' hs hc hst hm hw actualTick hstep hR' hMo hWK => ?_
    have crossed (cr : StepCrosses v q sf s) : tickPreAt s10 (stepTickNext v q s) ∈ S := by
      obtain ⟨hi, p, r, hp, hr, he⟩ := cr
      rw [← hTN', hpN] at hp
      cases Option.some.inj hp
      rw [hcss] at hr
      cases Option.some.inj hr
      rw [← hTN']
      exact actualTick he hi
    refine kNext nx M' W' s' s0' s3' s7' hs hc hst hm hw hgo bitmap crossed ?_ hR' (fun j hj => hMo j hj)
      ⟨by unfold stepWrites; rw [← hTN']; exact hWK.1, fun hnc => hWK.2 (fun h => hnc (hCross h.1 h.2))⟩
    obtain ⟨rc, hrc, htl⟩ := hstep
    rw [swapStep_split, ← hTN', hpN]
    show (computeSwapStep s.sqrtPrice (getSqrtPriceTarget q.zeroForOne pN.toNat q.sqrtPriceLimit)
      s.liquidity s.remaining sf).bind _ = _
    rw [hcss]
    show (stepAmounts q _ s).bind _ = _
    rw [hrc]
    exact htl
  rcases hor with hneg | hpos
  · rw [if_pos hneg] at hs
    exact cssIn hRules hs hc hst hm hw (by rw [hR.price]; exact hR.priceLt) hTlt
      (by rw [hR.liq]; exact hR.liqLt) hneg hR.swapFee tail
  · rw [if_neg hpos] at hs
    exact cssOut hRules hs hc hst hm hw (by rw [hR.price]; exact hR.priceLt) hTlt
      (by rw [hR.liq]; exact hR.liqLt) hpos hR.swapFee tail

end Blanc.Lift.UniswapV4.PoolManager

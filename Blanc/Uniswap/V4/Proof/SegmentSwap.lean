import Blanc.Uniswap.V4.Proof.SwapFrame
import Blanc.Uniswap.V4.Proof.PostingChain
import Blanc.Uniswap.V4.Proof.FeeAccrualFacts

/-!
# Segment accounting for `swap`: the update segment from the walk's facts

A swap frame's update segment runs the pool's swap, credits the protocol's share, and then either
stops at the `afterSwap` call with the swap's delta computed and not posted, or posts the delta
(to the hook and to the caller) and finishes. `swap_update_segment_effect` is the segment rule for
both, from what the walk proves of the worlds:

* `W`, the world at the pool's swap, has the words of the segment's start;
* `Wu`, the world after the protocol credit, holds the swap's result (`swapUpdate_book`'s
  premises) and `W`'s transient words;
* a chain of listed postings leads from `Wu` to the segment's end (empty when the segment ends at
  the `afterSwap` call);
* for every currency the amounts posted, what the call at the end suspends and what it opens are
  covered by the swap's delta, what the resumed call left unposted, and the credit.

The pool's price at the end lies in `[MIN_SQRT_PRICE, MAX_SQRT_PRICE)`. The initialized pool
(`initialized`) and its two different currencies (`distinct`) are premises: the first is the
history's walk fact for the frame key at the segment's start, the second holds of every
initialized pool and is not yet part of the interface.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.Lift.UniswapV4.PoolManager

/-! ## What the interface's initialized branch gives the walk -/

/-- **The raw stored view of an initialized touched pool is sane**: the masked store refines a
model pool keeping C2's invariant, and the view's scalar words are the pool's first word, whose
preimage is listed. This is the walk's `ViewSane` premise at the pool's swap. -/
theorem refinesOn_viewSane {T : List Bytes} {W : World} {key : PoolKey}
    {s : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW} (base : poolPre key ∈ T) (I : Blanc.CL.Model.Inv s)
    (R : Blanc.CL.Model.Refines (poolStoreOn T W key) s) : ViewSane (poolView W key) := by
  have tick : Blanc.V4.tick W key = s.tick := by
    have h := R.tick
    unfold poolStoreOn viewOn at h
    dsimp only at h
    rwa [ite_eq_left base] at h
  have protocol : Blanc.V4.protocolFee W key = s.protocolFee := by
    have h := R.protocolFee
    unfold poolStoreOn viewOn at h
    dsimp only at h
    rwa [ite_eq_left base] at h
  have lp : Blanc.V4.lpFee W key = s.lpFee := by
    have h := R.lpFee
    unfold poolStoreOn viewOn at h
    dsimp only at h
    rwa [ite_eq_left base] at h
  have spacing : key.tickSpacing = s.tickSpacing := R.tickSpacing
  have sane := viewSane_toView I
  unfold ViewSane at sane ⊢
  unfold poolView
  dsimp only
  rw [spacing, tick, protocol, lp]
  exact sane

/-- An initialized touched pool's stored price is nonzero. -/
theorem refinesOn_price_ne_zero {T : List Bytes} {W : World} {key : PoolKey}
    {s : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW} (base : poolPre key ∈ T) (I : Blanc.CL.Model.Inv s)
    (R : Blanc.CL.Model.Refines (poolStoreOn T W key) s) : (poolView W key).sqrtPrice ≠ 0 := by
  intro zero
  have low := (refinesOn_price_range base I R).1
  rw [show sqrtPrice W key = 0 from zero] at low
  exact absurd low (by decide)

/-- **The update segment of a swap.** -/
theorem swap_update_segment_effect {F n m : Frame.Run.Node} {S : List Bytes} {prev : Option Frame.Run.Node}
    {G : Ghost} {W Wu : World} {key : PoolKey} {q : Blanc.CL.SwapParams} {res : Blanc.CL.SwapResult}
    {cur : Address} {L : List Posting}
    (words : WordsEq (nodeWorldN n) W)
    (listed : key ∈ poolKeysOf (S ++ segPreN n m)) (distinct : key.currency0 ≠ key.currency1)
    (initialized : (poolView W key).sqrtPrice ≠ 0)
    (lo : -2 ^ 255 ≤ q.amountSpecified) (hi : q.amountSpecified < 2 ^ 255)
    (reads : SwapCoreListed (S ++ segPreN n m) key (poolView W key) q)
    (swapped : Blanc.CL.swap (poolView W key) q = .ok res)
    (agrees : ViewAgreesOn (S ++ segPreN n m) key (poolView Wu key) res.view)
    (protocol : Blanc.V4.protocolFee Wu key = Blanc.V4.protocolFee W key)
    (lp : Blanc.V4.lpFee Wu key = Blanc.V4.lpFee W key)
    (kept : SwapKept (S ++ segPreN n m) key cur W Wu)
    (input : cur = if q.zeroForOne then key.currency0 else key.currency1)
    (accrued : feesPre cur ∈ S ++ segPreN n m →
      protocolFeesAccrued Wu cur ≤ protocolFeesAccrued W cur + res.amountToProtocol)
    (transient : ∀ k, tload manager Wu k = tload manager W k)
    (posted : Postings Wu L (nodeWorldN m)) (postedListed : PostingsListed (S ++ segPreN n m) L)
    (countBound : L.length ≤ 4)
    (unlocked : Unlocked (nodeWorldN n))
    (amounts : ∀ c, postedSum L c + (pendingOf c F.start.context (nodeSpawn m) : ℚ) +
        (openedAllow c F.start.context (nodeSpawn m) : ℚ) ≤
      (swapPending key res c : ℚ) + (pendingOf c F.start.context (startSpawnN prev) : ℚ) +
        creditStatic F prev n (nodeWorldN n) (nodeWorldN m) c)
    (persistent : ∀ k < 2 ^ 256, ¬ StoreOrigin (S ++ segPreN n m) k →
      sload manager (nodeWorldN m) k = sload manager (nodeWorldN n) k)
    (priceKept : ∀ key', poolPre key' ∈ S → sqrtPrice (nodeWorldN n) key' ≠ 0 →
      sqrtPrice (nodeWorldN m) key' ≠ 0)
    (apart : PreApart (S ++ segPreN n m ++ constantPres))
    (fresh : FreshZero S (segPreN n m) (nodeWorldN n))
    (parse : ParseZero S (S ++ segPreN n m) (nodeWorldN n))
    (related : RelOn S (nodeWorldN n) G) :
    ∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧ SessionEffect F S prev n m G G' ∧
      Blanc.CL.TickMath.minSqrtPrice ≤ sqrtPrice (nodeWorldN m) key ∧
      sqrtPrice (nodeWorldN m) key < Blanc.CL.TickMath.maxSqrtPrice := by
  obtain ⟨rel0, book0⟩ := extend_segment_book_of_words fresh parse related words
  obtain ⟨G1, rel1, -, price, bookU⟩ := swapUpdate_book apart listed distinct rel0 initialized lo hi reads swapped
    agrees protocol lp kept input accrued transient
  have result := posting_tail_effect (F := F) (prev := prev) (G := G) (extra := fun c => (swapPending key res c : ℚ))
    rel1 (fun c => by rw [← book0 c]; exact bookU c) (fun k => (transient k).trans (words.2 k)) posted
    postedListed countBound unlocked amounts persistent priceKept apart fresh
  have stored : sqrtPrice (nodeWorldN m) key = sqrtPrice Wu key := by
    unfold sqrtPrice slot0
    rw [posted.sload]
  rw [stored]
  exact ⟨G1, result.1, result.2, price⟩

/-- **The update segment of a swap, with the stored result read at its end**, where the walk
states it (`swapAfterBeforeHook_updateEnd`): a chain of postings keeps the persistent words, so
the swap's stored facts at the segment's end are those of the world the postings start from. -/
theorem swap_update_segment_effect_end {F n m : Frame.Run.Node} {S : List Bytes} {prev : Option Frame.Run.Node}
    {G : Ghost} {W Wu : World} {key : PoolKey} {q : Blanc.CL.SwapParams} {res : Blanc.CL.SwapResult}
    {cur : Address} {L : List Posting}
    (words : WordsEq (nodeWorldN n) W)
    (listed : key ∈ poolKeysOf (S ++ segPreN n m)) (distinct : key.currency0 ≠ key.currency1)
    (initialized : (poolView W key).sqrtPrice ≠ 0)
    (lo : -2 ^ 255 ≤ q.amountSpecified) (hi : q.amountSpecified < 2 ^ 255)
    (reads : SwapCoreListed (S ++ segPreN n m) key (poolView W key) q)
    (swapped : Blanc.CL.swap (poolView W key) q = .ok res)
    (agrees : ViewAgreesOn (S ++ segPreN n m) key (poolView (nodeWorldN m) key) res.view)
    (protocol : Blanc.V4.protocolFee (nodeWorldN m) key = Blanc.V4.protocolFee W key)
    (lp : Blanc.V4.lpFee (nodeWorldN m) key = Blanc.V4.lpFee W key)
    (kept : SwapKept (S ++ segPreN n m) key cur W (nodeWorldN m))
    (input : cur = if q.zeroForOne then key.currency0 else key.currency1)
    (accrued : feesPre cur ∈ S ++ segPreN n m →
      protocolFeesAccrued (nodeWorldN m) cur ≤ protocolFeesAccrued W cur + res.amountToProtocol)
    (transient : ∀ k, tload manager Wu k = tload manager W k)
    (posted : Postings Wu L (nodeWorldN m)) (postedListed : PostingsListed (S ++ segPreN n m) L)
    (countBound : L.length ≤ 4)
    (unlocked : Unlocked (nodeWorldN n))
    (amounts : ∀ c, postedSum L c + (pendingOf c F.start.context (nodeSpawn m) : ℚ) +
        (openedAllow c F.start.context (nodeSpawn m) : ℚ) ≤
      (swapPending key res c : ℚ) + (pendingOf c F.start.context (startSpawnN prev) : ℚ) +
        creditStatic F prev n (nodeWorldN n) (nodeWorldN m) c)
    (persistent : ∀ k < 2 ^ 256, ¬ StoreOrigin (S ++ segPreN n m) k →
      sload manager (nodeWorldN m) k = sload manager (nodeWorldN n) k)
    (priceKept : ∀ key', poolPre key' ∈ S → sqrtPrice (nodeWorldN n) key' ≠ 0 →
      sqrtPrice (nodeWorldN m) key' ≠ 0)
    (apart : PreApart (S ++ segPreN n m ++ constantPres))
    (fresh : FreshZero S (segPreN n m) (nodeWorldN n))
    (parse : ParseZero S (S ++ segPreN n m) (nodeWorldN n))
    (related : RelOn S (nodeWorldN n) G) :
    ∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧ SessionEffect F S prev n m G G' ∧
      Blanc.CL.TickMath.minSqrtPrice ≤ sqrtPrice (nodeWorldN m) key ∧
      sqrtPrice (nodeWorldN m) key < Blanc.CL.TickMath.maxSqrtPrice := by
  have back (k : Nat) : sload manager Wu k = sload manager (nodeWorldN m) k := (posted.sload k).symm
  have view : poolView Wu key = poolView (nodeWorldN m) key := poolView_congr back key
  have first : slot0 Wu key = slot0 (nodeWorldN m) key := back _
  have agreesU : ViewAgreesOn (S ++ segPreN n m) key (poolView Wu key) res.view := by
    rw [view]
    exact agrees
  have protocolU : Blanc.V4.protocolFee Wu key = Blanc.V4.protocolFee W key := by
    unfold Blanc.V4.protocolFee
    rw [first]
    exact protocol
  have lpU : Blanc.V4.lpFee Wu key = Blanc.V4.lpFee W key := by
    unfold Blanc.V4.lpFee
    rw [first]
    exact lp
  refine swap_update_segment_effect words listed distinct initialized lo hi reads swapped agreesU protocolU lpU
    (fun k lt un => (back k).trans (kept k lt un)) input (fun seen => ?_) transient posted postedListed countBound unlocked
    amounts persistent priceKept apart fresh parse related
  have stored : protocolFeesAccrued Wu cur = protocolFeesAccrued (nodeWorldN m) cur := back _
  rw [stored]
  exact accrued seen

/-! ## The postings of a swap's tail -/

/-- **The four postings a swap's tail makes**: the hook's delta and the caller's, each in the
pool's two currencies (`_accountPoolBalanceDelta` twice; a zero hook delta posts nothing). -/
def swapPostings (key : PoolKey) (hook caller : Address) (h0 h1 c0 c1 : U256) : List Posting :=
  [⟨hook, key.currency0, h0⟩, ⟨hook, key.currency1, h1⟩, ⟨caller, key.currency0, c0⟩, ⟨caller, key.currency1, c1⟩]

/-- When the hook's and the caller's amounts add up to the swap's delta on each side, the tail
posts in each currency exactly the side of the delta that the currency is. -/
theorem postedSum_swapPostings {key : PoolKey} {hook caller : Address} {h0 h1 c0 c1 : U256}
    {res : Blanc.CL.SwapResult} (distinct : key.currency0 ≠ key.currency1)
    (side0 : h0.toInt + c0.toInt = res.delta.1) (side1 : h1.toInt + c1.toInt = res.delta.2) (c : Address) :
    postedSum (swapPostings key hook caller h0 h1 c0 c1) c = (swapPending key res c : ℚ) := by
  have q0 : (h0.toInt : ℚ) + (c0.toInt : ℚ) = (res.delta.1 : ℚ) := by exact_mod_cast side0
  have q1 : (h1.toInt : ℚ) + (c1.toInt : ℚ) = (res.delta.2 : ℚ) := by exact_mod_cast side1
  unfold postedSum swapPostings swapPending PoolKey.side
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  by_cases zero : c = key.currency0
  · have one : key.currency1 ≠ c := fun same => distinct (zero.symm.trans same.symm)
    simp only [zero, ↓reduceIte, ite_eq_right (zero ▸ one)]
    linarith
  · by_cases one : c = key.currency1
    · have other : key.currency0 ≠ key.currency1 := distinct
      simp only [one, ↓reduceIte, ite_eq_right other, ite_eq_right other.symm, show (1 : Fin 2) ≠ 0 by decide]
      linarith
    · simp only [ite_eq_right (Ne.symm zero), ite_eq_right (Ne.symm one), ite_eq_right zero, ite_eq_right one,
        Int.cast_zero, add_zero]

end Blanc.V4.Proof

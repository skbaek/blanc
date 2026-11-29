import Blanc.Lift.UniswapV4.PoolManager.SwapReadsCongr
import Blanc.Uniswap.V4.Proof.OwedEncoding

/-!
# The ghost across a swap's pool update

The segment rule for `swap` re-establishes `RelOn` after the pool's stored record moves. This module
does it for the record itself, from what the walk proves of the internal swap:

* `swap_refinesOn`: the pool's masked store after the update refines the model's pool after the
  model's swap, given the specification's swap on the raw stored view, the listed preimages of
  every searched bitmap word and crossed tick, the agreement of the stored words at the end with
  the result's view, and the words the swap leaves alone (fees, hashed bitmap words, hashed
  positions);
* `swap_relOn`: the ghost with the swapped pool replaced is related to the world at the end, when
  every other touched pool's masked store is unchanged, with the model's law for the swapped pool.

The swap is computed on the raw view and the ghost refines the masked one;
`Blanc.Lift.UniswapV4.PoolManager.swap_refines_step` joins them.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.Lift.UniswapV4.PoolManager

/-- **The swapped pool's masked store refines the model's swapped pool.** -/
theorem swap_refinesOn {T : List Bytes} {W W' : World} {key : PoolKey}
    {s : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW} {q : Blanc.CL.SwapParams}
    {res : Blanc.CL.SwapResult}
    (base : poolPre key ∈ T) (I : Blanc.CL.Model.Inv s)
    (R : Blanc.CL.Model.Refines (poolStoreOn T W key) s)
    (lo : -2 ^ 255 ≤ q.amountSpecified) (hi : q.amountSpecified < 2 ^ 255)
    (reads : ∀ pf lpFee sf,
      Blanc.CL.swapFees (poolView W key).protocolFee q.zeroForOne (poolView W key).lpFee q.lpFeeOverride = some (pf, lpFee, sf) →
      ∀ x, LoopReach (poolView W key) q pf sf (swapInitialState (poolView W key) q) x →
        (¬ (x.remaining = 0 ∨ x.sqrtPrice = q.sqrtPriceLimit) →
          bitmapPre key (stepWordPos (poolView W key) q x) ∈ T) ∧
        (CrossingIteration (poolView W key) q sf x →
          Blanc.V4.tickPre key (stepTickNext (poolView W key) q x) ∈ T))
    (swapped : Blanc.CL.swap (poolView W key) q = .ok res)
    (agrees : ViewAgreesOn T key (poolView W' key) res.view)
    (protocol : Blanc.V4.protocolFee W' key = Blanc.V4.protocolFee W key)
    (lp : Blanc.V4.lpFee W' key = Blanc.V4.lpFee W key)
    (bitmap : ∀ pos, bitmapPre key pos ∈ T → bitmapWord W' key pos = bitmapWord W key pos)
    (positions : ∀ k, positionPre (posOf key k) ∈ T →
      positionLiquidity W' (posOf key k) = positionLiquidity W (posOf key k) ∧
      positionLast W' (posOf key k) 0 = positionLast W (posOf key k) 0 ∧
      positionLast W' (posOf key k) 1 = positionLast W (posOf key k) 1) :
    ∃ o : Blanc.CL.Model.SwapOut Blanc.CL.Model.V4KeyW, Blanc.CL.Model.swap s q = .ok o ∧
      Blanc.CL.Model.Inv o.pool ∧ Blanc.CL.Model.Refines (poolStoreOn T W' key) o.pool ∧
      o.charge = swapCharge q res ∧
      ∀ i, o.pool.potential i + o.charge.protocol i ≤ s.potential i + o.charge.amount i := by
  unfold ViewAgreesOn poolView at agrees
  dsimp only at agrees
  obtain ⟨price', tick', liquidity', g0', g1', ticks'⟩ := agrees
  refine swap_refines_step (D := fun t => Blanc.V4.tickPre key t ∈ T) (v := poolView W key)
    (st := poolStoreOn T W key) (st' := poolStoreOn T W' key) I R lo hi
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ swapped ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · unfold poolStoreOn viewOn poolView
    dsimp only
    exact ite_eq_left base
  · unfold poolStoreOn viewOn poolView
    dsimp only
    exact ite_eq_left base
  · unfold poolStoreOn viewOn poolView
    dsimp only
    exact ite_eq_left base
  · unfold poolStoreOn viewOn poolView
    dsimp only
    exact ite_eq_left base
  · unfold poolStoreOn viewOn poolView
    dsimp only
    exact ite_eq_left base
  · unfold poolStoreOn viewOn poolView
    dsimp only
    exact ite_eq_left base
  · unfold poolStoreOn viewOn poolView
    dsimp only
    exact ite_eq_left base
  · unfold poolStoreOn viewOn poolView
    rfl
  · intro t listed
    unfold poolStoreOn viewOn poolView
    dsimp only
    exact ite_eq_left listed
  · intro pf lpFee sf fees x reach
    obtain ⟨word, cross⟩ := reads pf lpFee sf fees x reach
    refine ⟨fun go => ?_, cross⟩
    have listed := word go
    generalize stepWordPos (poolView W key) q x = pos at listed ⊢
    unfold poolStoreOn viewOn poolView
    dsimp only
    exact ite_eq_left listed
  · unfold poolStoreOn viewOn
    dsimp only
    exact (ite_eq_left base).trans price'
  · unfold poolStoreOn viewOn
    dsimp only
    exact (ite_eq_left base).trans tick'
  · unfold poolStoreOn viewOn
    dsimp only
    exact (ite_eq_left base).trans liquidity'
  · unfold poolStoreOn viewOn
    dsimp only
    exact (ite_eq_left base).trans g0'
  · unfold poolStoreOn viewOn
    dsimp only
    exact (ite_eq_left base).trans g1'
  · unfold poolStoreOn viewOn
    dsimp only
    rw [ite_eq_left base, ite_eq_left base]
    exact protocol
  · unfold poolStoreOn viewOn
    dsimp only
    rw [ite_eq_left base, ite_eq_left base]
    exact lp
  · unfold poolStoreOn viewOn
    rfl
  · intro w _
    unfold poolStoreOn viewOn
    dsimp only
    by_cases listed : bitmapPre key w ∈ T
    · rw [ite_eq_left listed, ite_eq_left listed]
      exact bitmap w listed
    · rw [ite_eq_right listed, ite_eq_right listed]
  · intro t width listed
    unfold poolStoreOn viewOn
    dsimp only
    exact (ite_eq_left listed).trans (ticks' t width listed)
  · intro t _ unlisted
    unfold poolStoreOn viewOn
    dsimp only
    rw [ite_eq_right unlisted, ite_eq_right unlisted]
  · funext k
    unfold poolStoreOn
    dsimp only
    by_cases listed : positionPre (posOf key k) ∈ T
    · obtain ⟨l, a, b⟩ := positions k listed
      rw [ite_eq_left listed, ite_eq_left listed, l, a, b]
    · rw [ite_eq_right listed, ite_eq_right listed]

/-- **The ghost across the swap's pool update.** A ghost related to the world before the internal
swap of an initialised pool, with the pool's swapped record as `swap_refinesOn` asks and every
other touched pool's masked store unchanged, gives a ghost related to the world after it: the
swapped pool's model pool is the model's swap of the old one, with the model's law for the
charge, and every other pool keeps its model pool. -/
theorem swap_relOn {T : List Bytes} {W W' : World} {G : Ghost} {key : PoolKey} {q : Blanc.CL.SwapParams}
    {res : Blanc.CL.SwapResult} (rel : RelOn T W G) (listed : key ∈ poolKeysOf T)
    (initialized : (poolView W key).sqrtPrice ≠ 0)
    (lo : -2 ^ 255 ≤ q.amountSpecified) (hi : q.amountSpecified < 2 ^ 255)
    (reads : ∀ pf lpFee sf,
      Blanc.CL.swapFees (poolView W key).protocolFee q.zeroForOne (poolView W key).lpFee q.lpFeeOverride = some (pf, lpFee, sf) →
      ∀ x, LoopReach (poolView W key) q pf sf (swapInitialState (poolView W key) q) x →
        (¬ (x.remaining = 0 ∨ x.sqrtPrice = q.sqrtPriceLimit) →
          bitmapPre key (stepWordPos (poolView W key) q x) ∈ T) ∧
        (CrossingIteration (poolView W key) q sf x →
          Blanc.V4.tickPre key (stepTickNext (poolView W key) q x) ∈ T))
    (swapped : Blanc.CL.swap (poolView W key) q = .ok res)
    (agrees : ViewAgreesOn T key (poolView W' key) res.view)
    (protocol : Blanc.V4.protocolFee W' key = Blanc.V4.protocolFee W key)
    (lp : Blanc.V4.lpFee W' key = Blanc.V4.lpFee W key)
    (bitmap : ∀ pos, bitmapPre key pos ∈ T → bitmapWord W' key pos = bitmapWord W key pos)
    (positions : ∀ k, positionPre (posOf key k) ∈ T →
      positionLiquidity W' (posOf key k) = positionLiquidity W (posOf key k) ∧
      positionLast W' (posOf key k) 0 = positionLast W (posOf key k) 0 ∧
      positionLast W' (posOf key k) 1 = positionLast W (posOf key k) 1)
    (others : ∀ k ∈ poolKeysOf T, k ≠ key → poolStoreOn T W' k = poolStoreOn T W k) :
    ∃ G' : Ghost, RelOn T W' G' ∧ (∀ k, k ≠ key → G' k = G k) ∧
      ∀ i, (G' key).potential i + ((swapCharge q res).protocol i : ℚ) ≤
        (G key).potential i + ((swapCharge q res).amount i : ℚ) := by
  classical
  have base : poolPre key ∈ T := (mem_poolKeysOf_iff.mp listed).2
  rcases rel key listed with ⟨I, R⟩ | ⟨blank, -⟩
  swap
  · have zero := blank.sqrtPrice
    unfold viewOn at zero
    dsimp only at zero
    rw [ite_eq_left base] at zero
    unfold poolView at initialized
    exact absurd zero initialized
  obtain ⟨o, -, inv, refines, charge, law⟩ :=
    swap_refinesOn base I R lo hi reads swapped agrees protocol lp bitmap positions
  rw [charge] at law
  refine ⟨fun k => if k = key then o.pool else G k, fun k hk => ?_, fun k ne => ite_eq_right ne, fun i => ?_⟩
  · by_cases same : k = key
    · subst same
      dsimp only
      rw [ite_eq_left rfl]
      exact Or.inl ⟨inv, refines⟩
    · dsimp only
      rw [ite_eq_right same]
      have store := others k hk same
      have view : viewOn T W' k = viewOn T W k := congrArg Blanc.CL.Model.Store.view store
      rw [store, view]
      exact rel k hk
  · dsimp only
    rw [ite_eq_left rfl]
    exact law i

end Blanc.V4.Proof

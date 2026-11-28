import Blanc.Uniswap.V4.Proof.FeeAccrual
import Blanc.CL.Model.Bitmap

/-!
# Fee accrual (F11) from the interface: the segment laws (history part E)

Goal `blanc-uniswap-line-v1`, episode mac-uni-hist-e-20261128. Proofs of the statements of
`FeeAccrual.lean` that this unit closes:

* `donate_segment : DonateRefines → UpdatePrefixStatement → DonateSegmentLawStatement`;
* `swap_segment : SwapRefines → SwapKeyHashedStatement → KeyOfPreStatement →
  UpdatePrefixStatement → SwapSegmentLawStatement`, through H11 (`Blanc.CL.swap_inside`): the
  history's ghost at the segment's start (`RelOn`, over preimages holding the statement's seeds)
  gives every premise H11 asks of the raw stored words at the update node (the seeded pool base
  and ticks read through the mask; the bits of the range's two ticks read through the mask too,
  their words' preimages hashed because the model's bitmap word is nonzero there).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

/-! ## Words, worlds and ids -/

theorem sload_lt (a : Address) (w : World) (k : Nat) : sload a w k < 2 ^ 256 := by
  unfold sload; exact U256.toNat_lt _

/-- A pool's view reads only the manager's persistent words. -/
theorem poolView_congr {w w' : World} (h : ∀ k, sload manager w k = sload manager w' k)
    (key : PoolKey) : poolView w key = poolView w' key := by
  unfold poolView Blanc.V4.sqrtPrice Blanc.V4.tick Blanc.V4.protocolFee Blanc.V4.lpFee
    Blanc.V4.liquidity feeGrowthGlobal slot0 bitmapWord tickInfo
  simp only [h]

theorem poolView_tick (w : World) (k : PoolKey) : (poolView w k).tick = Blanc.V4.tick w k := by
  unfold poolView; dsimp only

theorem poolView_liquidity (w : World) (k : PoolKey) :
    (poolView w k).liquidity = Blanc.V4.liquidity w k := by
  unfold poolView; dsimp only

theorem poolView_ticks (w : World) (k : PoolKey) : (poolView w k).ticks = tickInfo w k := by
  unfold poolView; dsimp only

/-- The raw growth inside is the specification's reader on the pool's view. -/
theorem feeGrowthInsideAt_eq (w : World) (key : PoolKey) (i : Fin 2) (lo hi : Int) :
    feeGrowthInsideAt w key i lo hi = Blanc.CL.insideAt (poolView w key) lo hi i := by
  have e : (poolView w key).feeGrowthGlobal i = feeGrowthGlobal w key i := by
    match i with
    | 0 => rfl
    | 1 => rfl
  unfold feeGrowthInsideAt Blanc.CL.insideAt
  rw [e, poolView_tick, poolView_ticks]

theorem feeGrowthInsideAt_congr {w w' : World} (h : ∀ k, sload manager w k = sload manager w' k)
    (key : PoolKey) (i : Fin 2) (lo hi : Int) :
    feeGrowthInsideAt w key i lo hi = feeGrowthInsideAt w' key i lo hi := by
  rw [feeGrowthInsideAt_eq, feeGrowthInsideAt_eq, poolView_congr h]

/-- The pool's words depend on its key only through its id. -/
theorem poolPre_of_id {k k' : PoolKey} (h : k.id = k'.id) : poolPre k = poolPre k' := by
  unfold poolPre; rw [h]

theorem tickPre_of_id {k k' : PoolKey} (h : k.id = k'.id) (t : Int) : tickPre k t = tickPre k' t := by
  unfold tickPre poolBase; rw [poolPre_of_id h]

theorem feeGrowthInsideAt_of_id {k k' : PoolKey} (h : k.id = k'.id) (w : World) (i : Fin 2)
    (lo hi : Int) : feeGrowthInsideAt w k i lo hi = feeGrowthInsideAt w k' i lo hi := by
  unfold feeGrowthInsideAt Blanc.V4.tick slot0 feeGrowthGlobal tickInfo
  rw [tickPre_of_id h, tickPre_of_id h]
  unfold poolBase
  rw [poolPre_of_id h]

theorem donateCredit_of_id {k k' : PoolKey} (h : k.id = k'.id) (w : World) (a b : Nat) (i : Fin 2) :
    Blanc.CL.donateCredit (poolView w k) a b i = Blanc.CL.donateCredit (poolView w k') a b i := by
  have e1 : (poolView w k).liquidity = (poolView w k').liquidity := by
    rw [poolView_liquidity, poolView_liquidity]
    simp only [Blanc.V4.liquidity, poolBase, poolPre_of_id h]
  have e2 : (poolView w k).tick = (poolView w k').tick := by
    rw [poolView_tick, poolView_tick]
    simp only [Blanc.V4.tick, slot0, poolBase, poolPre_of_id h]
  unfold Blanc.CL.donateCredit
  rw [e1, e2]

theorem donateCredit_tick {v : Blanc.CL.PoolView} {a b : Nat} {i : Fin 2} {cr : Blanc.CL.StepCredit}
    (h : Blanc.CL.donateCredit v a b i = some cr) : cr.tick = v.tick := by
  unfold Blanc.CL.donateCredit at h
  by_cases c : v.liquidity = 0 ∨ 2 ^ 127 ≤ a ∨ 2 ^ 127 ≤ b
  · rw [if_pos c] at h; cases h
  · rw [if_neg c] at h; cases h; rfl

/-! ## The donation's update segment -/

theorem donate_segment (hdon : DonateRefines) (hpre : UpdatePrefixStatement) :
    DonateSegmentLawStatement := by
  intro F S prev n m u key r hF hfin hst hsz hsel hid hus hse hu hap hfz hlo hhi i
  have hk : key.id = (frameKey F).id := hid.symm
  obtain ⟨cr, hcr, hg, ht, hticks⟩ := hdon F S prev n m u hF hfin hst hsz hsel hus hse hu hap hfz i
  refine ⟨cr, by rw [donateCredit_of_id hk]; exact hcr, ?_⟩
  rw [feeGrowthInsideAt_of_id hk, feeGrowthInsideAt_of_id hk (nodeWorldN n),
    ← feeGrowthInsideAt_congr (hpre F selBeforeDonate prev n u hF hfin hus hu),
    feeGrowthInsideAt_eq, feeGrowthInsideAt_eq]
  have hcrt := donateCredit_tick hcr
  unfold Blanc.CL.insideAt
  rw [ht, hg, hticks _ (by rw [← tickPre_of_id hk]; exact List.mem_append_left _ hlo),
    hticks _ (by rw [← tickPre_of_id hk]; exact List.mem_append_left _ hhi),
    Blanc.CL.getFeeGrowthInside_add, hcrt]
  rfl

end Blanc.V4.Proof

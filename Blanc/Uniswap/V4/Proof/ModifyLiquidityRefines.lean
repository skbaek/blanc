import Blanc.Uniswap.V4.Proof.ModifyLiquiditySlots

/-!
# A pool's masked store across a change of some of its records

`refinesOn_update`: a model pool that the masked store of a world refines, changed in some of its
tick records, bitmap words, position records and its active liquidity, is refined by the masked
store of another world, when the new world's listed words are the changed pool's and every
unlisted record is unchanged in the model. The price, tick, fees, spacing and global growths stay.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.Lift Blanc.Lift.UniswapV4.PoolManager

/-- A stored tick record is a model tick's: gross and net as they are, outside growths modulo
`2^256`. -/
structure TickRefines (v : Blanc.CL.TickInfo) (x : Blanc.CL.Model.Tick) : Prop where
  gross : v.liquidityGross = x.gross
  net : v.liquidityNet = x.net
  outside : ∀ i, (v.outside i : Int) = x.out i % 2 ^ 256

/-- A stored position record is a model position's: liquidity as it is, snapshots modulo
`2^256`. -/
structure PositionRefines (W : World) (p : Pos) (x : Blanc.CL.Model.Position) : Prop where
  liquidity : positionLiquidity W p = x.liquidity
  last : ∀ i, (positionLast W p i : Int) = x.last i % 2 ^ 256

section

variable {T : List Bytes} {W : World} {key : PoolKey} {s : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW}

theorem _root_.Blanc.CL.Model.Refines.tickOn (R : Blanc.CL.Model.Refines (poolStoreOn T W key) s) {t : Int} (width : Blanc.CL.InI 24 t)
    (listed : tickPre key t ∈ T) : TickRefines (tickInfo W key t) (s.ticks t) := by
  have e : (poolStoreOn T W key).view.ticks t = tickInfo W key t := by
    unfold poolStoreOn viewOn
    exact ite_eq_left listed
  refine ⟨?_, ?_, fun i => ?_⟩
  · rw [← e]; exact R.gross t width
  · rw [← e]; exact R.net t width
  · rw [← e]; exact R.outside t width i

theorem _root_.Blanc.CL.Model.Refines.positionOn (R : Blanc.CL.Model.Refines (poolStoreOn T W key) s) (k : Blanc.CL.Model.V4KeyW)
    (listed : positionPre (posOf key k) ∈ T ∧ (posOf key k).keyPre ∈ T) : PositionRefines W (posOf key k) (s.pos k) := by
  have l := R.posLiquidity k
  have a := R.posLast k
  unfold poolStoreOn at l a
  dsimp only at l a
  rw [ite_eq_left listed] at l a
  refine ⟨l, fun i => ?_⟩
  have := a i
  rcases i with ⟨_ | _ | _, hi⟩
  · exact this
  · exact this
  · omega

theorem _root_.Blanc.CL.Model.Refines.bitmapOn (R : Blanc.CL.Model.Refines (poolStoreOn T W key) s) {w : Int} (width : Blanc.CL.InI 16 w)
    (listed : bitmapPre key w ∈ T) : bitmapWord W key w = s.bitmapWord w := by
  have := R.bitmap w width
  unfold poolStoreOn viewOn at this
  dsimp only at this
  rwa [ite_eq_left listed] at this

theorem _root_.Blanc.CL.Model.Refines.liquidityOn (R : Blanc.CL.Model.Refines (poolStoreOn T W key) s) (base : poolPre key ∈ T) :
    liquidity W key = s.liquidity := by
  have := R.liquidity
  unfold poolStoreOn viewOn at this
  dsimp only at this
  rwa [ite_eq_left base] at this

theorem _root_.Blanc.CL.Model.Refines.tickOfOn (R : Blanc.CL.Model.Refines (poolStoreOn T W key) s) (base : poolPre key ∈ T) :
    tick W key = s.tick := by
  have := R.tick
  unfold poolStoreOn viewOn at this
  dsimp only at this
  rwa [ite_eq_left base] at this

theorem _root_.Blanc.CL.Model.Refines.sqrtPriceOn (R : Blanc.CL.Model.Refines (poolStoreOn T W key) s) (base : poolPre key ∈ T) :
    sqrtPrice W key = s.sqrtPrice := by
  have := R.sqrtPrice
  unfold poolStoreOn viewOn at this
  dsimp only at this
  rwa [ite_eq_left base] at this

theorem _root_.Blanc.CL.Model.Refines.globalOn (R : Blanc.CL.Model.Refines (poolStoreOn T W key) s) (base : poolPre key ∈ T) (i : Fin 2) :
    (feeGrowthGlobal W key i : Int) = s.global i % 2 ^ 256 := by
  have e : (poolStoreOn T W key).view.feeGrowthGlobal i = feeGrowthGlobal W key i := by
    unfold poolStoreOn viewOn Blanc.CL.PoolView.feeGrowthGlobal
    dsimp only
    by_cases h : i = 0
    · rw [ite_eq_left h, ite_eq_left base, h]
    · have one : i = 1 := by omega
      rw [ite_eq_right h, ite_eq_left base, one]
  rw [← e]; exact R.global i

theorem _root_.Blanc.CL.Model.Refines.spacingOn (R : Blanc.CL.Model.Refines (poolStoreOn T W key) s) :
    key.tickSpacing.val = s.tickSpacing := R.tickSpacing

end

/-- **The masked store across a change of some records.** -/
theorem refinesOn_update {T : List Bytes} {W W' : World} {key : PoolKey}
    {s s' : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW} (R : Blanc.CL.Model.Refines (poolStoreOn T W key) s)
    (slot : slot0 W' key = slot0 W key) (global : ∀ i, feeGrowthGlobal W' key i = feeGrowthGlobal W key i)
    (price : s'.sqrtPrice = s.sqrtPrice) (tickEq : s'.tick = s.tick) (protocol : s'.protocolFee = s.protocolFee)
    (lp : s'.lpFee = s.lpFee) (spacing : s'.tickSpacing = s.tickSpacing) (g0 : s'.global0 = s.global0)
    (g1 : s'.global1 = s.global1)
    (liq : poolPre key ∈ T → liquidity W' key = s'.liquidity)
    (liqOff : poolPre key ∉ T → s'.liquidity = s.liquidity)
    (ticks : ∀ t, Blanc.CL.InI 24 t → tickPre key t ∈ T → TickRefines (tickInfo W' key t) (s'.ticks t))
    (ticksOff : ∀ t, Blanc.CL.InI 24 t → tickPre key t ∉ T → s'.ticks t = s.ticks t)
    (bitmap : ∀ w, Blanc.CL.InI 16 w → bitmapPre key w ∈ T → bitmapWord W' key w = s'.bitmapWord w)
    (bitmapOff : ∀ w, Blanc.CL.InI 16 w → bitmapPre key w ∉ T → s'.bitmapWord w = s.bitmapWord w)
    (positions : ∀ k, positionPre (posOf key k) ∈ T ∧ (posOf key k).keyPre ∈ T → PositionRefines W' (posOf key k) (s'.pos k))
    (positionsOff : ∀ k, ¬(positionPre (posOf key k) ∈ T ∧ (posOf key k).keyPre ∈ T) → s'.pos k = s.pos k) :
    Blanc.CL.Model.Refines (poolStoreOn T W' key) s' := by
  have view0 : ∀ (f : Nat → Nat), (if poolPre key ∈ T then f (slot0 W' key) else 0) =
      if poolPre key ∈ T then f (slot0 W key) else 0 := fun f => by rw [slot]
  have gl : ∀ i, (viewOn T W' key).feeGrowthGlobal i = (viewOn T W key).feeGrowthGlobal i := by
    intro i
    unfold viewOn Blanc.CL.PoolView.feeGrowthGlobal
    dsimp only
    rw [global 0, global 1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun i => ?_, fun t width => ?_, fun t width => ?_, fun t width i => ?_,
    fun w width => ?_, fun k => ?_, fun k i => ?_⟩
  · rw [price, ← R.sqrtPrice]
    exact view0 (fun x => bits x 0 160)
  · rw [tickEq, ← R.tick]
    unfold poolStoreOn viewOn Blanc.V4.tick
    dsimp only
    rw [slot]
  · rw [protocol, ← R.protocolFee]
    exact view0 (fun x => bits x 184 24)
  · rw [lp, ← R.lpFee]
    exact view0 (fun x => bits x 208 24)
  · rw [spacing, ← R.tickSpacing]; rfl
  · unfold poolStoreOn viewOn
    dsimp only
    by_cases b : poolPre key ∈ T
    · rw [ite_eq_left b]; exact liq b
    · rw [ite_eq_right b, liqOff b]
      have := R.liquidity
      unfold poolStoreOn viewOn at this
      dsimp only at this
      rwa [ite_eq_right b] at this
  · have : s'.global i = s.global i := by
      unfold Blanc.CL.Model.Pool.global; rw [g0, g1]
    rw [this, ← R.global i]
    exact congrArg (fun n : Nat => (n : Int)) (gl i)
  · by_cases listed : tickPre key t ∈ T
    · have e : (poolStoreOn T W' key).view.ticks t = tickInfo W' key t := ite_eq_left listed
      rw [e]
      exact (ticks t width listed).gross
    · have e : (poolStoreOn T W' key).view.ticks t = (poolStoreOn T W key).view.ticks t :=
        (ite_eq_right listed).trans (ite_eq_right listed).symm
      rw [e, ticksOff t width listed]
      exact R.gross t width
  · by_cases listed : tickPre key t ∈ T
    · have e : (poolStoreOn T W' key).view.ticks t = tickInfo W' key t := ite_eq_left listed
      rw [e]
      exact (ticks t width listed).net
    · have e : (poolStoreOn T W' key).view.ticks t = (poolStoreOn T W key).view.ticks t :=
        (ite_eq_right listed).trans (ite_eq_right listed).symm
      rw [e, ticksOff t width listed]
      exact R.net t width
  · by_cases listed : tickPre key t ∈ T
    · have e : (poolStoreOn T W' key).view.ticks t = tickInfo W' key t := ite_eq_left listed
      rw [e]
      exact (ticks t width listed).outside i
    · have e : (poolStoreOn T W' key).view.ticks t = (poolStoreOn T W key).view.ticks t :=
        (ite_eq_right listed).trans (ite_eq_right listed).symm
      rw [e, ticksOff t width listed]
      exact R.outside t width i
  · by_cases listed : bitmapPre key w ∈ T
    · have e : (poolStoreOn T W' key).view.bitmap w = bitmapWord W' key w := ite_eq_left listed
      rw [e]
      exact bitmap w width listed
    · have e : (poolStoreOn T W' key).view.bitmap w = (poolStoreOn T W key).view.bitmap w :=
        (ite_eq_right listed).trans (ite_eq_right listed).symm
      rw [e, bitmapOff w width listed]
      exact R.bitmap w width
  · by_cases listed : positionPre (posOf key k) ∈ T ∧ (posOf key k).keyPre ∈ T
    · have e : (poolStoreOn T W' key).positions k = ⟨positionLiquidity W' (posOf key k),
          positionLast W' (posOf key k) 0, positionLast W' (posOf key k) 1⟩ := ite_eq_left listed
      rw [e]
      exact (positions k listed).liquidity
    · have e : (poolStoreOn T W' key).positions k = (poolStoreOn T W key).positions k :=
        (ite_eq_right listed).trans (ite_eq_right listed).symm
      rw [e, positionsOff k listed]
      exact R.posLiquidity k
  · by_cases listed : positionPre (posOf key k) ∈ T ∧ (posOf key k).keyPre ∈ T
    · have e : (poolStoreOn T W' key).positions k = ⟨positionLiquidity W' (posOf key k),
          positionLast W' (posOf key k) 0, positionLast W' (posOf key k) 1⟩ := ite_eq_left listed
      rw [e]
      have := (positions k listed).last i
      unfold Blanc.CL.Model.PositionStore.last
      unfold Blanc.CL.Model.Position.last at this ⊢
      by_cases h : i = 0
      · subst h; exact this
      · have one : i = 1 := by omega
        subst one; exact this
    · have e : (poolStoreOn T W' key).positions k = (poolStoreOn T W key).positions k :=
        (ite_eq_right listed).trans (ite_eq_right listed).symm
      rw [e, positionsOff k listed]
      exact R.posLast k i

end Blanc.V4.Proof

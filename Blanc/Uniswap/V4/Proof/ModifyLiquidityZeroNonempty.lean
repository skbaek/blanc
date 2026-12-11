import Blanc.Uniswap.V4.Proof.F7JoinReaders

/-!
# A zero liquidity change needs a nonempty position

Prep for the additions headline (`v4_adds_as_asked_headline`, `FeesSettled` part 2: the position's
fee snapshot after an addition is the growth inside its range, with no liquidity guard). F7's
conjunct 7 gives the snapshot only for a position that keeps liquidity. The model's
`positionUpdate` (`Blanc/CL/FeeGrowth.lean`) returns `none` on a zero change to an empty position
(`CannotUpdateEmptyPosition`), so a liquidity change the model completes either changes the
liquidity or finds the position nonempty:

* `modifyLiquidity_zero_nonempty_model`: the model's `modifyLiquidity` of a zero change succeeds
  only on a position with liquidity;
* `modifyLiquidity_zero_nonempty`: the same read at the world the masked store refines, in the form
  of the join step's output (`modifyLiquidity_join_step`, `liquidityJoin_readers`);
* `liquidityJoin_snapshot_of_nonneg`: for a change that is not a removal, the position after the
  join has liquidity, so its snapshot is the growth inside its range on both sides.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.Lift Blanc.Lift.UniswapV4.PoolManager

/-- **The model refuses a zero change to an empty position**: a zero `modifyLiquidity` that
returns found the position with liquidity. -/
theorem modifyLiquidity_zero_nonempty_model {K : Type} [DecidableEq K] [Blanc.CL.Model.PositionKey K]
    {s : Blanc.CL.Model.Pool K} {k : K} {r : Blanc.CL.Model.Pool K × Blanc.CL.Model.Charge}
    (h : Blanc.CL.Model.modifyLiquidity s k 0 = some r) : 0 < (s.pos k).liquidity := by
  rcases Nat.eq_zero_or_pos (s.pos k).liquidity with hz | hpos
  · unfold Blanc.CL.Model.modifyLiquidity at h
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, Blanc.CL.positionUpdate, hz] at h
    split at h <;> cases h
  · exact hpos

/-- **A zero liquidity change needs a nonempty position**, at the world: when the model's
`modifyLiquidity` of a zero change to the caller's position returns from a pool the masked store
refines (the join step's output), the position has liquidity in that world. -/
theorem modifyLiquidity_zero_nonempty {T : List Bytes} {W : World} {key : PoolKey} {owner : Address}
    {lo hi salt : U256} {s : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW}
    {r : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW × Blanc.CL.Model.Charge}
    (R : Blanc.CL.Model.Refines (poolStoreOn T W key) s)
    (step : Blanc.CL.Model.modifyLiquidity s (liquidityKeyOf owner lo hi salt) 0 = some r)
    (base : poolPre key ∈ T) (lowSeen : tickPre key lo.toInt ∈ T) (upSeen : tickPre key hi.toInt ∈ T)
    (posSeen : positionPre (toPos key owner lo hi salt) ∈ T) (keySeen : (toPos key owner lo hi salt).keyPre ∈ T)
    (ck : Blanc.CL.checkTicks lo.toInt hi.toInt) :
    0 < positionLiquidity W (toPos key owner lo hi salt) := by
  obtain ⟨k, hkdef⟩ : ∃ k, k = liquidityKeyOf owner lo hi salt := ⟨_, rfl⟩
  rw [← hkdef] at step
  have hk : posOf key k = toPos key owner lo hi salt := by rw [hkdef]; exact posOf_liquidityKeyOf key owner lo hi salt
  have lowEq : Blanc.CL.Model.PositionKey.lower k = lo.toInt := by
    rw [hkdef]
    exact tickOf_val_of_range (by unfold Blanc.CL.checkTicks at ck; omega) (by unfold Blanc.CL.checkTicks at ck; omega)
  have upEq : Blanc.CL.Model.PositionKey.upper k = hi.toInt := by
    rw [hkdef]
    exact tickOf_val_of_range (by unfold Blanc.CL.checkTicks at ck; omega) (by unfold Blanc.CL.checkTicks at ck; omega)
  have hlo : tickPre key (Blanc.CL.Model.PositionKey.lower k) ∈ T := by rw [lowEq]; exact lowSeen
  have hhi : tickPre key (Blanc.CL.Model.PositionKey.upper k) ∈ T := by rw [upEq]; exact upSeen
  replace posSeen : positionPre (posOf key k) ∈ T := by rw [hk]; exact posSeen
  replace keySeen : (posOf key k).keyPre ∈ T := by rw [hk]; exact keySeen
  have range : Blanc.CL.checkTicks (Blanc.CL.Model.PositionKey.lower k) (Blanc.CL.Model.PositionKey.upper k) := by
    rw [lowEq, upEq]; exact ck
  have liq := (refines_position R base hlo hhi posSeen keySeen range 0).1
  rw [← hk, liq]
  exact modifyLiquidity_zero_nonempty_model step

/-- **A change that is not a removal leaves the snapshot at the growth inside the range**: with the
hypotheses of `liquidityJoin_readers` and `0 ≤ d`, the position after the join has liquidity (it
had some before, or it gained some), so F7's snapshot conjunct holds without a liquidity guard. -/
theorem liquidityJoin_snapshot_of_nonneg {T : List Bytes} {W W' : World} {key : PoolKey} {owner : Address}
    {lo hi salt : U256} {d a0 a1 : Int} {s s' : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW}
    (I : Blanc.CL.Model.Inv s) (R : Blanc.CL.Model.Refines (poolStoreOn T W key) s)
    (step : Blanc.CL.Model.modifyLiquidity s (liquidityKeyOf owner lo hi salt) d = some (s', ⟨-a0, -a1, 0, 0⟩))
    (R' : Blanc.CL.Model.Refines (poolStoreOn T W' key) s')
    (base : poolPre key ∈ T) (lowSeen : tickPre key lo.toInt ∈ T) (upSeen : tickPre key hi.toInt ∈ T)
    (posSeen : positionPre (toPos key owner lo hi salt) ∈ T) (keySeen : (toPos key owner lo hi salt).keyPre ∈ T)
    (ck : Blanc.CL.checkTicks lo.toInt hi.toInt) (distinct : key.currency0 ≠ key.currency1) (nonneg : 0 ≤ d) :
    0 < positionLiquidity W' (toPos key owner lo hi salt) ∧
      ∀ i : Fin 2, positionLast W' (toPos key owner lo hi salt) i =
        feeGrowthInsideAt W' key i (toPos key owner lo hi salt).lo.val (toPos key owner lo hi salt).hi.val := by
  obtain ⟨r1, -, -, r7, -⟩ :=
    liquidityJoin_readers I R step R' base lowSeen upSeen posSeen keySeen ck distinct
  have pos : 0 < positionLiquidity W' (toPos key owner lo hi salt) := by
    rcases lt_or_eq_of_le nonneg with hd | hd
    · have := r1
      omega
    · subst hd
      have before := modifyLiquidity_zero_nonempty R step base lowSeen upSeen posSeen keySeen ck
      have := r1
      omega
  exact ⟨pos, r7 pos⟩

end Blanc.V4.Proof

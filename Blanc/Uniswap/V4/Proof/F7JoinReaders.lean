import Blanc.Uniswap.V4.Proof.F7Places
import Blanc.Uniswap.V4.Proof.ModifyLiquidityJoinRel
import Blanc.CL.Model.ModifyLiquidityCharge

/-!
# F7: the model step of a liquidity change, read at the world

`modifyLiquidity_join_step` hands out the model step of a liquidity change: the ghost's pool `s`,
refined by the masked store at the start world `W`, steps by `Blanc.CL.Model.modifyLiquidity` of the
caller's position to the pool `s'` the masked store at the join world `W'` refines, with the charge
the negation of the two checked sums `a0`, `a1`. `liquidityJoin_readers` reads it with the world
readers `F7Statement` uses, for a position whose record, packed key, pool base and both ticks are
listed:

* the recorded liquidity moves by exactly the change (`modifyLiquidity_own`);
* each sum is `principalSigned` at the start world's price and tick plus `fees` at the start world
  (`modifyLiquidity_charge`): the growth inside and the snapshot the masked store holds are the
  model's, wrapped (`Refines.inside`, `Refines.posLast`);
* a removal of everything sums to the start world's `claim`;
* a position that keeps liquidity has its snapshot at the growth inside its range at the join;
* the start world's `fees` are those owed at the model pool before the change.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager Blanc.V4

/-- The masked store's growth inside a range is the world's, when the pool and both ticks are
listed. -/
theorem viewOn_inside {S : List Bytes} {w : World} {key : PoolKey} {lo hi : Int} (i : Fin 2)
    (hb : poolPre key ∈ S) (hlo : tickPre key lo ∈ S) (hhi : tickPre key hi ∈ S) :
    Blanc.CL.getFeeGrowthInside (viewOn S w key).tick lo hi ((viewOn S w key).feeGrowthGlobal i)
        (((viewOn S w key).ticks lo).outside i) (((viewOn S w key).ticks hi).outside i) =
      feeGrowthInsideAt w key i lo hi := by
  have hg : (viewOn S w key).feeGrowthGlobal i = feeGrowthGlobal w key i := by
    unfold Blanc.CL.PoolView.feeGrowthGlobal viewOn
    dsimp only
    rw [ite_eq_left hb, ite_eq_left hb]
    split
    · rename_i h; rw [h]
    · rename_i h
      have : i = 1 := by omega
      rw [this]
  rw [hg]
  unfold feeGrowthInsideAt viewOn
  dsimp only
  rw [ite_eq_left hb, ite_eq_left hlo, ite_eq_left hhi]

/-- The masked store's record of a listed position. -/
theorem poolStoreOn_position {S : List Bytes} {w : World} {key : PoolKey} {k : Blanc.CL.Model.V4KeyW}
    (hp : positionPre (posOf key k) ∈ S) (hkey : (posOf key k).keyPre ∈ S) :
    (poolStoreOn S w key).positions k =
      ⟨positionLiquidity w (posOf key k), positionLast w (posOf key k) 0, positionLast w (posOf key k) 1⟩ := by
  show (if positionPre (posOf key k) ∈ S ∧ (posOf key k).keyPre ∈ S then _ else _) = _
  rw [ite_eq_left ⟨hp, hkey⟩]

/-- A stored snapshot read on a side. -/
theorem positionStore_last (L a b : Nat) (i : Fin 2) :
    Blanc.CL.Model.PositionStore.last ⟨L, a, b⟩ i = if i = 0 then a else b := rfl

/-- **The readers of a refined listed position**: its liquidity, its snapshot (wrapped) and the
growth inside its range (wrapped) are the model's. -/
theorem refines_position {S : List Bytes} {w : World} {key : PoolKey} {k : Blanc.CL.Model.V4KeyW}
    {s : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW} (R : Blanc.CL.Model.Refines (poolStoreOn S w key) s)
    (hb : poolPre key ∈ S) (hlo : tickPre key (Blanc.CL.Model.PositionKey.lower k) ∈ S)
    (hhi : tickPre key (Blanc.CL.Model.PositionKey.upper k) ∈ S)
    (hp : positionPre (posOf key k) ∈ S) (hkey : (posOf key k).keyPre ∈ S)
    (range : Blanc.CL.checkTicks (Blanc.CL.Model.PositionKey.lower k) (Blanc.CL.Model.PositionKey.upper k)) (i : Fin 2) :
    positionLiquidity w (posOf key k) = (s.pos k).liquidity ∧
      positionLast w (posOf key k) i = Blanc.CL.wrapU 256 ((s.pos k).last i) ∧
      feeGrowthInsideAt w key i (Blanc.CL.Model.PositionKey.lower k) (Blanc.CL.Model.PositionKey.upper k) =
        Blanc.CL.wrapU 256 (s.insideU i (Blanc.CL.Model.PositionKey.lower k) (Blanc.CL.Model.PositionKey.upper k)) := by
  have pos := poolStoreOn_position (w := w) hp hkey
  have liq := R.posLiquidity k
  have last := R.posLast k i
  rw [pos] at liq last
  refine ⟨liq, ?_, ?_⟩
  · rw [positionStore_last, ← Blanc.CL.wrapU_emod] at last
    have e : positionLast w (posOf key k) i = if i = 0 then positionLast w (posOf key k) 0 else
        positionLast w (posOf key k) 1 := by
      split
      · rename_i h; rw [h]
      · rename_i h
        have : i = 1 := by omega
        rw [this]
    rw [e]
    exact_mod_cast last
  · have hw := Blanc.CL.Model.checkTicks_inI range
    rw [← viewOn_inside i hb hlo hhi]
    exact R.inside i hw.1 hw.2

/-- The side of a key's currency on side `i`. -/
theorem side_sideCurrency {key : PoolKey} (distinct : key.currency0 ≠ key.currency1) (i : Fin 2) :
    key.side (sideCurrency key i) = some i := by
  unfold PoolKey.side sideCurrency
  by_cases h : i = 0
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl]
  · have h1 : i = 1 := by omega
    subst h1
    rw [ite_eq_right h, ite_eq_right (Ne.symm distinct), ite_eq_left rfl]

/-- A removal of all the liquidity is credited its principal rounded down. -/
theorem principalSigned_neg (i : Fin 2) (L : Nat) (lo hi : Int) (p : Nat) (t : Int) :
    Blanc.CL.principalSigned i (-(L : Int)) lo hi p t = (Blanc.CL.principalDown i L lo hi p t : Int) := by
  rcases Nat.eq_zero_or_pos L with h | h
  · subst h
    rw [Nat.cast_zero, neg_zero, Blanc.CL.principalSigned_zero, Blanc.CL.principalDown_zero_liquidity, Nat.cast_zero]
  · unfold Blanc.CL.principalSigned
    rw [ite_eq_left (by omega), Int.natAbs_neg, Int.natAbs_natCast]

/-- **The model step of a liquidity change, read at the world.** -/
theorem liquidityJoin_readers {T : List Bytes} {W W' : World} {key : PoolKey} {owner : Address}
    {lo hi salt : U256} {d a0 a1 : Int} {s s' : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW}
    (I : Blanc.CL.Model.Inv s) (R : Blanc.CL.Model.Refines (poolStoreOn T W key) s)
    (step : Blanc.CL.Model.modifyLiquidity s (liquidityKeyOf owner lo hi salt) d = some (s', ⟨-a0, -a1, 0, 0⟩))
    (R' : Blanc.CL.Model.Refines (poolStoreOn T W' key) s')
    (base : poolPre key ∈ T) (lowSeen : tickPre key lo.toInt ∈ T) (upSeen : tickPre key hi.toInt ∈ T)
    (posSeen : positionPre (toPos key owner lo hi salt) ∈ T) (keySeen : (toPos key owner lo hi salt).keyPre ∈ T)
    (ck : Blanc.CL.checkTicks lo.toInt hi.toInt) (distinct : key.currency0 ≠ key.currency1) :
    let pos := toPos key owner lo hi salt
    ((positionLiquidity W' pos : Int) = positionLiquidity W pos + d) ∧
    (∀ i : Fin 2, (if i = 0 then a0 else a1) =
      Blanc.CL.principalSigned i d pos.lo.val pos.hi.val (sqrtPrice W key) (tick W key) + (feesOwedToPosition W (sideCurrency key i) pos : Int)) ∧
    (d = -(positionLiquidity W pos : Int) → ∀ i : Fin 2, (if i = 0 then a0 else a1) = (owedToPosition W (sideCurrency key i) pos : Int)) ∧
    (0 < positionLiquidity W' pos → ∀ i : Fin 2,
      positionLast W' pos i = feeGrowthInsideAt W' key i pos.lo.val pos.hi.val) ∧
    (∀ i : Fin 2, feesOwedToPosition W (sideCurrency key i) pos = Blanc.CL.feesOwed
      (Blanc.CL.wrapU 256 (s.insideU i (Blanc.CL.Model.PositionKey.lower (liquidityKeyOf owner lo hi salt))
        (Blanc.CL.Model.PositionKey.upper (liquidityKeyOf owner lo hi salt))))
      (Blanc.CL.wrapU 256 ((s.pos (liquidityKeyOf owner lo hi salt)).last i))
      (s.pos (liquidityKeyOf owner lo hi salt)).liquidity) := by
  intro pos
  obtain ⟨k, hkdef⟩ : ∃ k, k = liquidityKeyOf owner lo hi salt := ⟨_, rfl⟩
  rw [← hkdef] at step
  have hk : posOf key k = pos := by rw [hkdef]; exact posOf_liquidityKeyOf key owner lo hi salt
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
  obtain ⟨range, L', hL', hpk, hsp, -, -, own⟩ := Blanc.CL.Model.modifyLiquidity_own I.1 step
  have at0 := fun i => refines_position R base hlo hhi posSeen keySeen range i
  have at1 := fun i => refines_position R' base hlo hhi posSeen keySeen range i
  have loVal : pos.lo.val = Blanc.CL.Model.PositionKey.lower k := by rw [hkdef]; rfl
  have hiVal : pos.hi.val = Blanc.CL.Model.PositionKey.upper k := by rw [hkdef]; rfl
  have price : sqrtPrice W key = s.sqrtPrice := by
    rw [← R.sqrtPrice]
    show sqrtPrice W key = if poolPre key ∈ T then _ else _
    rw [ite_eq_left base]
  have tk : tick W key = s.tick := by
    rw [← R.tick]
    show tick W key = if poolPre key ∈ T then _ else _
    rw [ite_eq_left base]
  have feesAt (i : Fin 2) : feesOwedToPosition W (sideCurrency key i) pos = Blanc.CL.feesOwed
      (Blanc.CL.wrapU 256 (s.insideU i (Blanc.CL.Model.PositionKey.lower k) (Blanc.CL.Model.PositionKey.upper k)))
      (Blanc.CL.wrapU 256 ((s.pos k).last i)) (s.pos k).liquidity := by
    obtain ⟨liq, last, inside⟩ := at0 i
    unfold feesOwedToPosition
    rw [show pos.key = key from rfl, side_sideCurrency distinct i]
    dsimp only
    rw [loVal, hiVal, ← hk, inside, last, liq]
  have sums (i : Fin 2) : (if i = 0 then a0 else a1) =
      Blanc.CL.principalSigned i d pos.lo.val pos.hi.val (sqrtPrice W key) (tick W key) + (feesOwedToPosition W (sideCurrency key i) pos : Int) := by
    have charge := Blanc.CL.Model.modifyLiquidity_charge I.1 step i
    rw [feesAt i, price, tk, loVal, hiVal]
    unfold Blanc.CL.Model.Charge.amount at charge
    dsimp only at charge
    by_cases h : i = 0
    · rw [ite_eq_left h] at charge ⊢
      omega
    · rw [ite_eq_right h] at charge ⊢
      omega
  refine ⟨?_, sums, fun all i => ?_, fun pos' i => ?_, fun i => by rw [← hkdef]; exact feesAt i⟩
  · rw [← hk, (at1 0).1, (at0 0).1, hpk]
    exact hL'
  · rw [sums i, all, principalSigned_neg]
    unfold owedToPosition
    rw [show pos.key = key from rfl, side_sideCurrency distinct i, Nat.cast_add]
  · obtain ⟨-, last, inside⟩ := at1 i
    rw [loVal, hiVal]
    rw [← hk] at pos' ⊢
    rw [last, inside, (own i).2.1 (by rw [← hpk, ← (at1 0).1]; exact pos')]

end Blanc.V4.Proof

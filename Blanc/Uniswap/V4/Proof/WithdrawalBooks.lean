import Blanc.Uniswap.V4.Proof.TakeFunds
import Blanc.Uniswap.V4.Proof.F7JoinReaders

/-!
# What the manager's books say of a position that holds liquidity

The solvency proofs carry, at every world they reach, the manager's books: a model pool for every
listed pool, which the stored words refine (`Proof.RelOn`), and the count of open deltas
(`Headline.LockFactsOn`). This module reads the two off at one world, in the statements'
vocabulary (`Blanc/Uniswap/V4/Layout.lean`), for the walk of a withdrawal to use
(`Proof/WithdrawalBooksWords.lean`).

* `PositionBooked w p`: what the model's invariant (`Blanc.CL.Model.WellFormed`) says of a
  position that holds liquidity, through the words that refine it: its pool has a price, its range
  is ordered and inside the tick bounds, both its ticks are multiples of the spacing and hold at
  least its liquidity in gross, each tick's net liquidity stays an `int128` when the position's
  liquidity leaves, and the active liquidity covers it when the stored tick is in its range.
  `positionBooked_of_relOn` derives it from `RelOn` over preimages that list the position's
  (`Pos.readPre`).
* `LockFactsOn.count_zero`, `LockFactsOn.delta_word_zero`: under lock no delta is open: the count
  is zero and every tracked delta word is zero.
-/

namespace Blanc.CL.Model

variable {K : Type}

/-- A sum of live positions' liquidity is not negative. -/
theorem Pool.liqSum_nonneg (s : Pool K) (P : K → Prop) [DecidablePred P] : 0 ≤ s.liqSum P :=
  Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _

/-- A live position's liquidity is part of every sum whose condition it meets. -/
theorem Pool.le_liqSum (s : Pool K) {P : K → Prop} [DecidablePred P] {k : K} (live : k ∈ s.live)
    (holds : P k) : ((s.pos k).liquidity : Int) ≤ s.liqSum P :=
  Finset.single_le_sum (f := fun x => ((s.pos x).liquidity : Int))
    (fun _ _ => Int.natCast_nonneg _) (Finset.mem_filter.mpr ⟨live, holds⟩)

end Blanc.CL.Model

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.V4.Proof
open Blanc.Lift.UniswapV4.PoolManager (intW tickOf_intW toPos_intW)

/-! ### A position that holds liquidity -/

/-- **What the manager's books say of a position that holds liquidity**, at a world, in the
statements' readers. -/
structure PositionBooked (w : World) (p : Pos) : Prop where
  /-- The pool is initialized: its stored price is a valid price. -/
  price : Blanc.CL.TickMath.minSqrtPrice ≤ sqrtPrice w p.key ∧
    sqrtPrice w p.key < Blanc.CL.TickMath.maxSqrtPrice
  /-- The pool's stored tick lies from the lowest tick to one below the highest. -/
  tickRange : -887272 ≤ tick w p.key ∧ tick w p.key < 887272
  /-- The position's range is ordered and inside the tick bounds. -/
  range : Blanc.CL.checkTicks p.lo.val p.hi.val
  /-- The pool's tick spacing is positive. -/
  spacing : 1 ≤ p.key.tickSpacing.val
  /-- The range's lower tick is a multiple of the spacing. -/
  lowerAligned : p.lo.val % p.key.tickSpacing.val = 0
  /-- The range's upper tick is a multiple of the spacing. -/
  upperAligned : p.hi.val % p.key.tickSpacing.val = 0
  /-- The lower tick's gross liquidity covers the position's, below `2^127`. -/
  lowerGross : positionLiquidity w p ≤ (tickInfo w p.key p.lo.val).liquidityGross ∧
    (tickInfo w p.key p.lo.val).liquidityGross < 2 ^ 127
  /-- The upper tick's gross liquidity covers the position's, below `2^127`. -/
  upperGross : positionLiquidity w p ≤ (tickInfo w p.key p.hi.val).liquidityGross ∧
    (tickInfo w p.key p.hi.val).liquidityGross < 2 ^ 127
  /-- The lower tick's net liquidity, less the position's, stays within the tick's gross. -/
  lowerNet : -((tickInfo w p.key p.lo.val).liquidityGross : Int) ≤
      (tickInfo w p.key p.lo.val).liquidityNet - (positionLiquidity w p : Int) ∧
    (tickInfo w p.key p.lo.val).liquidityNet ≤ ((tickInfo w p.key p.lo.val).liquidityGross : Int)
  /-- The upper tick's net liquidity, plus the position's, stays within the tick's gross. -/
  upperNet : -((tickInfo w p.key p.hi.val).liquidityGross : Int) ≤
      (tickInfo w p.key p.hi.val).liquidityNet ∧
    (tickInfo w p.key p.hi.val).liquidityNet + (positionLiquidity w p : Int) ≤
      ((tickInfo w p.key p.hi.val).liquidityGross : Int)
  /-- With the stored tick in the range, the pool's active liquidity covers the position's. -/
  active : p.lo.val ≤ tick w p.key → tick w p.key < p.hi.val →
    positionLiquidity w p ≤ liquidity w p.key
  /-- The pool's currencies are in the order `initialize` checks. -/
  currencies : p.key.currency0.toU256.toNat < p.key.currency1.toU256.toNat

/-- **The books say it of every listed position that holds liquidity.** Where some ghost is
related to the world over preimages that list the position's (`Pos.readPre`: its pool's id and
base, its two ticks, its key and its record), a position that holds liquidity is booked: its pool
is a model pool that keeps the model's invariant, and the position is one of its live ones. -/
theorem positionBooked_of_relOn {S : List Bytes} {w : World} {G : Ghost} {p : Pos}
    (related : RelOn S w G) (listed : ∀ x ∈ p.readPre, x ∈ S)
    (holds : 0 < positionLiquidity w p) : PositionBooked w p := by
  have idIn : p.key.idPre ∈ S :=
    listed _ (by simp only [Pos.readPre, List.mem_cons, true_or])
  have baseIn : poolPre p.key ∈ S :=
    listed _ (by simp only [Pos.readPre, List.mem_cons, true_or, or_true])
  have loIn : tickPre p.key p.lo.val ∈ S :=
    listed _ (by simp only [Pos.readPre, List.mem_cons, true_or, or_true])
  have hiIn : tickPre p.key p.hi.val ∈ S :=
    listed _ (by simp only [Pos.readPre, List.mem_cons, true_or, or_true])
  have keyIn : p.keyPre ∈ S :=
    listed _ (by simp only [Pos.readPre, List.mem_cons, true_or, or_true])
  have posIn : positionPre p ∈ S :=
    listed _ (by simp only [Pos.readPre, List.mem_cons, true_or, or_true])
  obtain ⟨k, hkdef⟩ : ∃ k, k = liquidityKeyOf p.owner (intW p.lo.val) (intW p.hi.val) p.salt :=
    ⟨_, rfl⟩
  have hk : posOf p.key k = p := by
    rw [hkdef, posOf_liquidityKeyOf]
    exact toPos_intW p
  have lowK : Blanc.CL.Model.PositionKey.lower k = p.lo.val := by
    rw [hkdef]
    exact congrArg Subtype.val (tickOf_intW p.lo)
  have upK : Blanc.CL.Model.PositionKey.upper k = p.hi.val := by
    rw [hkdef]
    exact congrArg Subtype.val (tickOf_intW p.hi)
  have stored : (poolStoreOn S w p.key).positions k =
      ⟨positionLiquidity w p, positionLast w p 0, positionLast w p 1⟩ := by
    have h := poolStoreOn_position (S := S) (w := w) (key := p.key) (k := k)
      (by rw [hk]; exact posIn) (by rw [hk]; exact keyIn)
    rw [hk] at h
    exact h
  rcases related p.key (mem_poolKeysOf_iff.mpr ⟨idIn, baseIn⟩) with ⟨I, R, cur⟩ | ⟨uninit, -⟩
  swap
  · have h := congrArg Blanc.CL.Model.PositionStore.liquidity (uninit.positions k)
    rw [stored] at h
    exact absurd h (Nat.ne_of_gt holds)
  obtain ⟨wf, -⟩ := I
  have liqEq : ((G p.key).pos k).liquidity = positionLiquidity w p := by
    have h := R.posLiquidity k
    rw [stored] at h
    exact h.symm
  have live : k ∈ (G p.key).live := (wf.live k).mpr (by rw [liqEq]; exact holds)
  have range : Blanc.CL.checkTicks p.lo.val p.hi.val := by
    have h := wf.range k live
    rw [lowK, upK] at h
    exact h
  have priceEq : sqrtPrice w p.key = (G p.key).sqrtPrice := by
    rw [← R.sqrtPrice]
    show sqrtPrice w p.key = if poolPre p.key ∈ S then _ else _
    rw [ite_eq_left baseIn]
  have tickEq : tick w p.key = (G p.key).tick := by
    rw [← R.tick]
    show tick w p.key = if poolPre p.key ∈ S then _ else _
    rw [ite_eq_left baseIn]
  have activeEq : liquidity w p.key = (G p.key).liquidity := by
    rw [← R.liquidity]
    show liquidity w p.key = if poolPre p.key ∈ S then _ else _
    rw [ite_eq_left baseIn]
  have spacingEq : p.key.tickSpacing.val = (G p.key).tickSpacing := R.tickSpacing
  have grossAt : ∀ t : TickIndex, tickPre p.key t.val ∈ S →
      (tickInfo w p.key t.val).liquidityGross = ((G p.key).ticks t.val).gross := by
    intro t hin
    rw [← R.gross t.val t.property]
    show _ = (if tickPre p.key t.val ∈ S then tickInfo w p.key t.val else ⟨0, 0, 0, 0⟩).liquidityGross
    rw [ite_eq_left hin]
  have netAt : ∀ t : TickIndex, tickPre p.key t.val ∈ S →
      (tickInfo w p.key t.val).liquidityNet = ((G p.key).ticks t.val).net := by
    intro t hin
    rw [← R.net t.val t.property]
    show _ = (if tickPre p.key t.val ∈ S then tickInfo w p.key t.val else ⟨0, 0, 0, 0⟩).liquidityNet
    rw [ite_eq_left hin]
  -- The sums the two ticks' records are.
  have lowerAsLower : (((G p.key).pos k).liquidity : Int) ≤
      (G p.key).liqSum (fun x => Blanc.CL.Model.PositionKey.lower x = p.lo.val) :=
    (G p.key).le_liqSum live lowK
  have upperAsUpper : (((G p.key).pos k).liquidity : Int) ≤
      (G p.key).liqSum (fun x => Blanc.CL.Model.PositionKey.upper x = p.hi.val) :=
    (G p.key).le_liqSum live upK
  have lowerOthers := (G p.key).liqSum_nonneg (fun x => Blanc.CL.Model.PositionKey.upper x = p.lo.val)
  have upperOthers := (G p.key).liqSum_nonneg (fun x => Blanc.CL.Model.PositionKey.lower x = p.hi.val)
  have lowGross := wf.gross p.lo.val
  have upGross := wf.gross p.hi.val
  have lowNet := wf.net p.lo.val
  have upNet := wf.net p.hi.val
  have lowLt := wf.grossLt p.lo.val
  have upLt := wf.grossLt p.hi.val
  rw [liqEq] at lowerAsLower upperAsUpper
  have lowPos : 0 < ((G p.key).ticks p.lo.val).gross := by omega
  have upPos : 0 < ((G p.key).ticks p.hi.val).gross := by omega
  refine ⟨?_, ?_, range, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, cur⟩
  · rw [priceEq]
    exact wf.price
  · rw [tickEq]
    exact wf.tickRange
  · rw [spacingEq]
    exact wf.spacing.1
  · rw [spacingEq]
    exact wf.aligned p.lo.val lowPos
  · rw [spacingEq]
    exact wf.aligned p.hi.val upPos
  · rw [grossAt p.lo loIn]
    exact ⟨by omega, lowLt⟩
  · rw [grossAt p.hi hiIn]
    exact ⟨by omega, upLt⟩
  · rw [grossAt p.lo loIn, netAt p.lo loIn]
    exact ⟨by omega, by omega⟩
  · rw [grossAt p.hi hiIn, netAt p.hi hiIn]
    exact ⟨by omega, by omega⟩
  · intro above below
    have inRange : Blanc.CL.Model.PositionKey.lower k ≤ (G p.key).tick ∧
        (G p.key).tick < Blanc.CL.Model.PositionKey.upper k := by
      rw [lowK, upK, ← tickEq]
      exact ⟨above, below⟩
    have part : (((G p.key).pos k).liquidity : Int) ≤
        (G p.key).liqSum (fun x => Blanc.CL.Model.PositionKey.lower x ≤ (G p.key).tick ∧
          (G p.key).tick < Blanc.CL.Model.PositionKey.upper x) :=
      (G p.key).le_liqSum live inRange
    have total := wf.active
    rw [liqEq] at part
    rw [activeEq]
    omega

/-! ### Under lock no delta is open -/

namespace Headline

/-- **Under lock the delta count is zero**: the count is the number of nonzero tracked deltas, and
under lock every tracked delta is zero. -/
theorem LockFactsOn.count_zero {S : List Bytes} {w : World} (facts : LockFactsOn S w)
    (locked : Locked w) : deltaCount w = 0 := by
  rw [facts.count]
  unfold nonzeroDeltas
  rw [List.filter_eq_nil_iff.mpr fun x hx => by
    rw [facts.lockedZero locked x hx]
    exact fun h => (of_decide_eq_true h) rfl]
  rfl

/-- **Under lock a tracked delta's word is zero.** -/
theorem LockFactsOn.delta_word_zero {S : List Bytes} {w : World} (facts : LockFactsOn S w)
    (locked : Locked w) {a c : Address} (tracked : deltaPre a c ∈ S) :
    tload manager w (hashSlot (deltaPre a c) 0) = 0 :=
  facts.lockedZero locked _ (mem_deltaPresOf_of tracked rfl)

end Headline

end Blanc.V4

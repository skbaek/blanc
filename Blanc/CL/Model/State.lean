import Blanc.CL.Swap
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The concentrated-liquidity model: state, potential, claims, and the relation to storage

Goal row C2. A pool of the model is the pool's stored words **and ghost fields** that storage
does not hold:

* the finite set of live positions (`live`, the positions with liquidity);
* the fee-growth counters **unwrapped**: the global growth of each side, each tick's outside
  growth, and each position's snapshot are integers that never wrap; the stored words are these
  reduced modulo `2^256` (`Refines`).

Nothing here imports Jaune's machine, state or execution: the arithmetic is `Blanc.CL`'s.

**The potential** on side `i` (`Pool.potential`) is the unrounded total owed: over every live
position, its exact principal at the current price (`principalAt`, a function of the price
alone, continuous at the range's ends) and its exact uncollected fees over the unwrapped
counters (`feesExact`). It is a rational number, not a function of storage.

**The claim** of a position (`Store.claim`) is what the contract computes from storage:
`principalDown` (rounded down, valued at the stored price and stored tick) plus `feesOwed`
(rounded down, counters wrapped).

**The relation the bytecode will be proved to keep** is `Refines st s`: which stored words equal
which model fields, modulo their widths. **The storage facts it needs** are `WellFormed s`:
active liquidity is the sum over the live positions in range; each tick's gross and net
liquidity agree with the positions that use it and its bitmap bit with its gross liquidity
(through `Pool.bitmapWord` in `Refines`); a tick with no gross liquidity is cleared, so a
snapshot taken after a tick is cleared and initialised again starts from the fresh record;
each live position's snapshot is at most the growth inside its range; the stored tick agrees
with the price, the upper end included (after a leftward crossing that ends exactly on a tick
the stored tick is one below the tick of the price); the stored tick lies from the lowest tick
to one below the highest (appendix H19).

Both are stated here and not proved preserved; the model's operations are in
`Blanc.CL.Model.Ops`.
-/

namespace Blanc.CL.Model

open TickMath

/-! ### Position keys -/

/-- A position key fixes the position's range. v4's key is owner, range and salt; v3's is owner
and range. -/
class PositionKey (K : Type) where
  lower : K → Int
  upper : K → Int

/-- v4's position key (`Position.calculatePositionKey(owner, tickLower, tickUpper, salt)`):
the owner is the caller of `modifyLiquidity`. -/
structure V4Key where
  owner : Nat
  lower : Int
  upper : Int
  salt : Nat
deriving DecidableEq, Repr

instance : PositionKey V4Key := ⟨V4Key.lower, V4Key.upper⟩

/-- A v4 key's fields are in the contract's widths: the owner an address (`uint160`), both ticks
`int24`, the salt a `bytes32`. These are the widths of the typed fields of `Blanc.V4.Pos`
(`Blanc/Uniswap/V4/Layout.lean`: `TickIndex` ticks, a `U256` salt); the pool key's widths (fee a
`uint24`, spacing an `int24`) are the pool's, not the position's. -/
def V4Key.InWidth (k : V4Key) : Prop :=
  k.owner < 2 ^ 160 ∧ InI 24 k.lower ∧ InI 24 k.upper ∧ k.salt < 2 ^ 256

instance (k : V4Key) : Decidable k.InWidth := by unfold V4Key.InWidth; infer_instance

/-- **The key type the bytecode proof instantiates**: v4 keys in the contract's widths. The
layout's encoders reduce each field modulo its width, so an out-of-width key aliases an in-width
one and reads its words; over this type every key is its own reading, and `Refines`' position
fields (which range over every key of the type) are satisfiable (`Blanc.CL.Model.witness` in
`RefinesWitness.lean`). -/
abbrev V4KeyW : Type := {k : V4Key // k.InWidth}

instance : PositionKey V4KeyW := ⟨fun k => k.1.lower, fun k => k.1.upper⟩

open PositionKey

/-! ### State -/

/-- A position: its liquidity (a stored `uint128`) and its two fee snapshots, **unwrapped**
(the stored `feeGrowthInside{0,1}LastX128` are these modulo `2^256`). -/
structure Position where
  liquidity : Nat
  last0 : Int
  last1 : Int
deriving DecidableEq, Repr, Inhabited

/-- A side's snapshot. -/
def Position.last (p : Position) (i : Fin 2) : Int := if i = 0 then p.last0 else p.last1

/-- A tick record: gross and net liquidity (stored as they are) and the two outside growths,
**unwrapped**. The default record is the cleared one. -/
structure Tick where
  gross : Nat
  net : Int
  out0 : Int
  out1 : Int
deriving DecidableEq, Repr, Inhabited

/-- A side's outside growth. -/
def Tick.out (t : Tick) (i : Fin 2) : Int := if i = 0 then t.out0 else t.out1

/-- A pool of the model: `slot0` (price, tick, packed protocol fee, LP fee), the key's tick
spacing, the active liquidity, the global growths (unwrapped), the tick records, and the
positions with the live set. -/
structure Pool (K : Type) where
  sqrtPrice : Nat
  tick : Int
  protocolFee : Nat
  lpFee : Nat
  tickSpacing : Int
  liquidity : Nat
  global0 : Int
  global1 : Int
  ticks : Int → Tick
  live : Finset K
  pos : K → Position

variable {K : Type} [PositionKey K]

/-- A side's global growth (unwrapped). -/
def Pool.global (s : Pool K) (i : Fin 2) : Int := if i = 0 then s.global0 else s.global1

/-- The growth inside `[lo, hi)` on side `i`, over the unwrapped counters, chosen by the stored
tick as `Pool.getFeeGrowthInside` chooses it. -/
def Pool.insideU (s : Pool K) (i : Fin 2) (lo hi : Int) : Int :=
  feeGrowthInsideU s.tick lo hi (s.global i) ((s.ticks lo).out i) ((s.ticks hi).out i)

/-- The bitmap word at position `w` the tick records imply: bit `b` is set when the tick whose
compressed index is `256·w + b` has gross liquidity. -/
def Pool.bitmapWord (s : Pool K) (w : Int) : Nat :=
  (List.range 256).foldl
    (fun (acc b : Nat) =>
      if 0 < (s.ticks ((w * 256 + (b : Int)) * s.tickSpacing)).gross then acc + 2 ^ b else acc)
    0

/-! ### The potential -/

/-- A position's term of the potential on side `i`: exact principal plus exact uncollected fees
over the unwrapped counters. -/
def Pool.value (s : Pool K) (i : Fin 2) (k : K) : ℚ :=
  principalAt i (s.pos k).liquidity (lower k) (upper k) s.sqrtPrice
    + feesExact (s.insideU i (lower k) (upper k)) ((s.pos k).last i) (s.pos k).liquidity

/-- **The potential** on side `i`: the unrounded total owed to the live positions. -/
def Pool.potential (s : Pool K) (i : Fin 2) : ℚ := ∑ k ∈ s.live, s.value i k

/-! ### Storage and the claims the contract computes -/

/-- A position's stored record. -/
structure PositionStore where
  liquidity : Nat
  last0 : Nat
  last1 : Nat
deriving DecidableEq, Repr, Inhabited

/-- A side's stored snapshot. -/
def PositionStore.last (p : PositionStore) (i : Fin 2) : Nat := if i = 0 then p.last0 else p.last1

/-- A pool's stored words: the view a swap reads (`PoolView`, from `Blanc.CL.Swap`) and the
position records by key. -/
structure Store (K : Type) where
  view : PoolView
  positions : K → PositionStore

/-- **The claim the contract computes** for position `k` on side `i`, from storage: the
principal removal would credit (rounded down, at the stored price and tick) plus the fees
`Position.update` would compute (rounded down, counters wrapped). -/
def Store.claim (st : Store K) (i : Fin 2) (k : K) : Nat :=
  let p := st.positions k
  let v := st.view
  principalDown i p.liquidity (lower k) (upper k) v.sqrtPrice v.tick
    + feesOwed
        (getFeeGrowthInside v.tick (lower k) (upper k) (v.feeGrowthGlobal i)
          ((v.ticks (lower k)).outside i) ((v.ticks (upper k)).outside i))
        (p.last i) p.liquidity

/-- The stored words the model state determines: ghosts reduced modulo `2^256`, the bitmap from
the gross liquidity. -/
def Pool.toView (s : Pool K) : PoolView where
  sqrtPrice := s.sqrtPrice
  tick := s.tick
  protocolFee := s.protocolFee
  lpFee := s.lpFee
  liquidity := s.liquidity
  feeGrowthGlobal0 := wrapU 256 s.global0
  feeGrowthGlobal1 := wrapU 256 s.global1
  tickSpacing := s.tickSpacing
  bitmap := s.bitmapWord
  ticks := fun t =>
    ⟨(s.ticks t).gross, (s.ticks t).net, wrapU 256 (s.ticks t).out0, wrapU 256 (s.ticks t).out1⟩

/-- The model state's image in storage. -/
def Pool.store (s : Pool K) : Store K :=
  ⟨s.toView, fun k =>
    ⟨(s.pos k).liquidity, wrapU 256 (s.pos k).last0, wrapU 256 (s.pos k).last1⟩⟩

/-! ### The relation and the storage facts -/

/-- **The view part of the relation**: the words a swap reads (`PoolView`) are the model's fields,
the fee counters modulo `2^256`; the tick records **at every `int24` tick** and the bitmap words
**at every `int16` word position** are the model's. Only the contract's keys are constrained: the
layout's readers reduce a tick or a word position modulo `2^256` (`Blanc.Chain.intWord`), so a
reader at an out-of-width tick reads an in-width tick's record, which the model's record at the
out-of-width tick (cleared, `WellFormed`) need not match. -/
structure ViewRefines (v : PoolView) (s : Pool K) : Prop where
  sqrtPrice : v.sqrtPrice = s.sqrtPrice
  tick : v.tick = s.tick
  protocolFee : v.protocolFee = s.protocolFee
  lpFee : v.lpFee = s.lpFee
  tickSpacing : v.tickSpacing = s.tickSpacing
  liquidity : v.liquidity = s.liquidity
  global : ∀ i, (v.feeGrowthGlobal i : Int) = s.global i % 2 ^ 256
  gross : ∀ t, InI 24 t → (v.ticks t).liquidityGross = (s.ticks t).gross
  net : ∀ t, InI 24 t → (v.ticks t).liquidityNet = (s.ticks t).net
  outside : ∀ t, InI 24 t → ∀ i, ((v.ticks t).outside i : Int) = (s.ticks t).out i % 2 ^ 256
  bitmap : ∀ w : Int, InI 16 w → v.bitmap w = s.bitmapWord w

/-- **The relation the bytecode will be proved to keep**: the pool's stored words are the model's
fields, the fee counters modulo `2^256`, the tick records at every `int24` tick, the bitmap words
at every `int16` word position (`ViewRefines`), and each position's record at every key of `K`.
Stated here; proved preserved by the bytecode proof (W8).

**The key type.** The position fields range over every key of `K`, so `K` must contain only the
contract's keys: the bytecode proof instantiates `K := V4KeyW` (owner, range and salt in their
widths, as the typed fields of `Blanc.V4.Pos` are). Over the unrestricted `V4Key` the relation
is unsatisfiable for the layout's store with any live position, since an out-of-width key reads
the live in-width key's record. `RefinesWitness.lean` proves `WellFormed s ∧ Refines st s` for a
pool with a live position and initialised ticks and the store the layout's readers see. -/
structure Refines (st : Store K) (s : Pool K) : Prop where
  sqrtPrice : st.view.sqrtPrice = s.sqrtPrice
  tick : st.view.tick = s.tick
  protocolFee : st.view.protocolFee = s.protocolFee
  lpFee : st.view.lpFee = s.lpFee
  tickSpacing : st.view.tickSpacing = s.tickSpacing
  liquidity : st.view.liquidity = s.liquidity
  global : ∀ i, (st.view.feeGrowthGlobal i : Int) = s.global i % 2 ^ 256
  gross : ∀ t, InI 24 t → (st.view.ticks t).liquidityGross = (s.ticks t).gross
  net : ∀ t, InI 24 t → (st.view.ticks t).liquidityNet = (s.ticks t).net
  outside : ∀ t, InI 24 t → ∀ i, ((st.view.ticks t).outside i : Int) = (s.ticks t).out i % 2 ^ 256
  bitmap : ∀ w : Int, InI 16 w → st.view.bitmap w = s.bitmapWord w
  posLiquidity : ∀ k, (st.positions k).liquidity = (s.pos k).liquidity
  posLast : ∀ k i, ((st.positions k).last i : Int) = (s.pos k).last i % 2 ^ 256

/-- The view part of `Refines`. -/
theorem Refines.view {st : Store K} {s : Pool K} (R : Refines st s) : ViewRefines st.view s :=
  ⟨R.sqrtPrice, R.tick, R.protocolFee, R.lpFee, R.tickSpacing, R.liquidity, R.global, R.gross,
    R.net, R.outside, R.bitmap⟩

/-- The sum of the live positions' liquidity satisfying `P`. -/
def Pool.liqSum (s : Pool K) (P : K → Prop) [DecidablePred P] : Int :=
  ∑ k ∈ s.live with P k, ((s.pos k).liquidity : Int)

/-- **The storage facts the relation needs** (the model's invariant). -/
structure WellFormed (s : Pool K) : Prop where
  /-- `MIN_TICK_SPACING ≤ spacing ≤ MAX_TICK_SPACING`. -/
  spacing : 1 ≤ s.tickSpacing ∧ s.tickSpacing ≤ 32767
  /-- The price is a valid `getTickAtSqrtPrice` argument. -/
  price : minSqrtPrice ≤ s.sqrtPrice ∧ s.sqrtPrice < maxSqrtPrice
  /-- The stored tick lies from the lowest tick to one below the highest (H19). -/
  tickRange : -887272 ≤ s.tick ∧ s.tick < 887272
  /-- The stored tick and price agree, the upper end included: after a leftward crossing that
  ends exactly on a tick, the stored tick is one below the tick of the price. -/
  tickPrice :
    sqrtPriceAtTick s.tick ≤ s.sqrtPrice ∧ s.sqrtPrice ≤ sqrtPriceAtTick (s.tick + 1)
  /-- The live set is the set of positions with liquidity. -/
  live : ∀ k, k ∈ s.live ↔ 0 < (s.pos k).liquidity
  /-- A live position's range is valid. -/
  range : ∀ k ∈ s.live, checkTicks (lower k) (upper k)
  /-- Every position's liquidity is a `uint128`. -/
  liquidityLt : ∀ k, (s.pos k).liquidity < 2 ^ 128
  /-- The active liquidity is a `uint128`. -/
  activeLt : s.liquidity < 2 ^ 128
  /-- Each tick's gross liquidity is below `2^127` (the per-tick cap is, for every valid spacing;
  so a tick's net liquidity negates without wrapping). -/
  grossLt : ∀ t, (s.ticks t).gross < 2 ^ 127
  /-- **Active liquidity is the sum over the live positions in range** (by the stored tick). -/
  active : (s.liquidity : Int) = s.liqSum (fun k => lower k ≤ s.tick ∧ s.tick < upper k)
  /-- **Each tick's gross liquidity** is the liquidity of the positions that use it. -/
  gross : ∀ t, ((s.ticks t).gross : Int)
    = s.liqSum (fun k => lower k = t) + s.liqSum (fun k => upper k = t)
  /-- **Each tick's net liquidity**: added at a lower end, removed at an upper end. -/
  net : ∀ t, (s.ticks t).net = s.liqSum (fun k => lower k = t) - s.liqSum (fun k => upper k = t)
  /-- A tick with no gross liquidity is the cleared record (so its bitmap bit is clear and a
  re-initialisation starts afresh). -/
  cleared : ∀ t, (s.ticks t).gross = 0 → s.ticks t = default
  /-- A tick with gross liquidity is a multiple of the spacing (`flipTick`'s check). -/
  aligned : ∀ t, 0 < (s.ticks t).gross → t % s.tickSpacing = 0
  /-- The unwrapped global growths are nonnegative. -/
  globalNonneg : ∀ i, 0 ≤ s.global i
  /-- **The snapshots are right**: a live position's snapshot is at most the growth inside its
  range, so its exact uncollected fees are nonnegative. -/
  snapshot : ∀ k ∈ s.live, ∀ i, (s.pos k).last i ≤ s.insideU i (lower k) (upper k)

/-- The model's image refines the model, by construction. -/
theorem Pool.store_refines (s : Pool K) : Refines s.store s := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, fun _ _ => rfl, fun _ _ => rfl, ?_,
    fun _ _ => by simp only [Pool.store, Pool.toView], fun _ => rfl, ?_⟩
  · intro i
    simp only [Pool.store, Pool.toView, PoolView.feeGrowthGlobal, Pool.global]
    split <;> exact wrapU_emod 256 _
  · intro t _ i
    simp only [Pool.store, Pool.toView, TickInfo.outside, Tick.out]
    split <;> exact wrapU_emod 256 _
  · intro k i
    simp only [Pool.store, PositionStore.last, Position.last]
    split <;> exact wrapU_emod 256 _

/-! ### What an operation charges -/

/-- What an operation charges the caller on each side (positive: paid in; negative: paid out),
and what it hands the protocol on each side. -/
structure Charge where
  amount0 : Int
  amount1 : Int
  protocol0 : Nat
  protocol1 : Nat
deriving DecidableEq, Repr

/-- A side's charge. -/
def Charge.amount (c : Charge) (i : Fin 2) : Int := if i = 0 then c.amount0 else c.amount1

/-- A side's protocol share. -/
def Charge.protocol (c : Charge) (i : Fin 2) : Nat := if i = 0 then c.protocol0 else c.protocol1

end Blanc.CL.Model

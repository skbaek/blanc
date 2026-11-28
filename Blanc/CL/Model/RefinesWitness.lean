import Blanc.CL.Model.Export

/-!
# `Refines` is satisfiable on the store the layout's readers see

The review of the model (finding 1) found the earlier `Refines` unsatisfiable together with
`WellFormed` for every pool with an initialised tick: its tick fields ranged over every integer,
while the layout's readers (`Blanc.V4.tickInfo`, `Blanc.V4.bitmapWord`, through
`Blanc.Chain.intWord`) reduce a tick or a word position modulo `2^256`, so the reader at tick
`t + 2^256` sees tick `t`'s record, which `WellFormed` makes the model's cleared record at
`t + 2^256` contradict. The same for position keys with fields out of their widths.

`Refines` now constrains the tick records at `int24` ticks and the bitmap at `int16` word
positions, and the bytecode proof instantiates the key type `V4KeyW` (in-width keys). Here:

* `Pool.layoutStore s`: the store a reader of the layout sees of the model pool `s`: every tick
  and word position reduced modulo `2^256` as `intWord` reduces it, the fee counters modulo
  `2^256`, each in-width key's record;
* `layoutStore_refines`: it refines `s`, for every pool;
* `layoutStore_unguarded`: it fails the earlier, unguarded tick field at the witness;
* `witness`: a pool `wPool` with one live position and two initialised ticks satisfying the
  invariant (`Inv`, so `WellFormed`) and `Refines wPool.layoutStore wPool`.
-/

namespace Blanc.CL.Model

open TickMath PositionKey

variable {K : Type} [PositionKey K]

/-- **The store the layout's readers see** of a model pool: a tick record or bitmap word read at
`t` is the one at `t` reduced modulo `2^256` (the slot preimage is `intWord t =
wordOf (wrapU 256 t)`), the fee counters reduced modulo `2^256`; a key's record is its own (the
key type holds only in-width keys, on which the position encoding is injective). -/
def Pool.layoutStore (s : Pool K) : Store K :=
  ⟨{ s.toView with
      ticks := fun t => s.toView.ticks (wrapI 256 t)
      bitmap := fun w => s.bitmapWord (wrapI 256 w) },
    s.store.positions⟩

theorem wrapI256_of_inI {n : Nat} (hn : n ≤ 256) {x : Int} (h : InI n x) : wrapI 256 x = x := by
  unfold InI at h
  have h1 : (2 : Int) ^ (n - 1) ≤ 2 ^ 255 := pow_le_pow_right₀ (by norm_num only) (by omega)
  exact wrapI256_of (by omega) (by omega)

/-- **The layout's store refines the pool**, whatever the pool. -/
theorem layoutStore_refines (s : Pool K) : Refines s.layoutStore s := by
  have R := s.store_refines
  refine ⟨R.sqrtPrice, R.tick, R.protocolFee, R.lpFee, R.tickSpacing, R.liquidity, R.global,
    fun t ht => ?_, fun t ht => ?_, fun t ht i => ?_, fun w hw => ?_, R.posLiquidity, R.posLast⟩
  · show (s.store.view.ticks (wrapI 256 t)).liquidityGross = _
    rw [wrapI256_of_inI (by norm_num only) ht]; exact R.gross t ht
  · show (s.store.view.ticks (wrapI 256 t)).liquidityNet = _
    rw [wrapI256_of_inI (by norm_num only) ht]; exact R.net t ht
  · show ((s.store.view.ticks (wrapI 256 t)).outside i : Int) = _
    rw [wrapI256_of_inI (by norm_num only) ht]; exact R.outside t ht i
  · unfold Pool.layoutStore; dsimp only; rw [wrapI256_of_inI (by norm_num only) hw]

/-! ### The witness pool -/

/-- The witness key: owner 0, range `[-60, 60)`, salt 0. -/
def wKey : V4KeyW := ⟨⟨0, -60, 60, 0⟩, by decide⟩

/-- The witness ticks: `-60` and `60` initialised by the one position. -/
def wTicks (t : Int) : Tick :=
  if t = -60 then ⟨1, 1, 0, 0⟩ else if t = 60 then ⟨1, -1, 0, 0⟩ else default

/-- **The witness pool**: spacing 60, LP fee 3000, price `2^96` (tick 0), one live position of
liquidity 1 over `[-60, 60)`, no fees accrued. -/
def wPool : Pool V4KeyW where
  sqrtPrice := 2 ^ 96
  tick := 0
  protocolFee := 0
  lpFee := 3000
  tickSpacing := 60
  liquidity := 1
  global0 := 0
  global1 := 0
  ticks := wTicks
  live := {wKey}
  pos := fun k => if k = wKey then ⟨1, 0, 0⟩ else default

theorem wPool_liqSum (P : V4KeyW → Prop) [DecidablePred P] :
    wPool.liqSum P = if P wKey then 1 else 0 := by
  unfold Pool.liqSum
  rw [Finset.sum_filter]
  show (∑ k ∈ ({wKey} : Finset V4KeyW), if P k then (((if k = wKey then (⟨1, 0, 0⟩ : Position)
    else default).liquidity : Nat) : Int) else 0) = _
  rw [Finset.sum_singleton, if_pos rfl]
  rfl

theorem wKey_lower : lower wKey = -60 := rfl
theorem wKey_upper : upper wKey = 60 := rfl

theorem sqrtPriceAtTick_zero : sqrtPriceAtTick 0 = 2 ^ 96 := by decide +kernel
theorem sqrtPriceAtTick_one_ge : 2 ^ 96 ≤ sqrtPriceAtTick 1 := by decide +kernel

theorem wPool_wellFormed : WellFormed wPool := by
  refine
    { spacing := by decide
      price := by unfold minSqrtPrice maxSqrtPrice; decide +kernel
      tickRange := by decide
      tickPrice := ⟨sqrtPriceAtTick_zero.le, sqrtPriceAtTick_one_ge⟩
      live := ?_
      range := ?_
      liquidityLt := ?_
      activeLt := by decide +kernel
      grossLt := ?_
      active := ?_
      gross := ?_
      net := ?_
      cleared := ?_
      aligned := ?_
      globalNonneg := ?_
      snapshot := ?_ }
  · intro k
    show k ∈ ({wKey} : Finset V4KeyW) ↔ 0 < (if k = wKey then (⟨1, 0, 0⟩ : Position)
      else default).liquidity
    rw [Finset.mem_singleton]
    by_cases hk : k = wKey
    · rw [if_pos hk]; exact ⟨fun _ => Nat.one_pos, fun _ => hk⟩
    · rw [if_neg hk]; exact ⟨fun h => absurd h hk, fun h => absurd h (Nat.lt_irrefl 0)⟩
  · intro k hk
    rw [Finset.mem_singleton.mp hk, wKey_lower, wKey_upper]
    decide
  · intro k
    show (if k = wKey then (⟨1, 0, 0⟩ : Position) else default).liquidity < 2 ^ 128
    split
    · decide +kernel
    · decide +kernel
  · intro t
    show (wTicks t).gross < 2 ^ 127
    unfold wTicks
    split
    · decide +kernel
    · split
      · decide +kernel
      · decide +kernel
  · show ((1 : Nat) : Int) = wPool.liqSum _
    rw [wPool_liqSum, wKey_lower, wKey_upper, if_pos (by decide)]
    rfl
  · intro t
    show (((wTicks t).gross : Nat) : Int) = _
    rw [wPool_liqSum, wPool_liqSum, wKey_lower, wKey_upper]
    unfold wTicks
    by_cases h1 : t = -60
    · subst h1; decide
    · by_cases h2 : t = 60
      · subst h2; decide
      · rw [if_neg h1, if_neg h2, if_neg (Ne.symm h1), if_neg (Ne.symm h2)]; rfl
  · intro t
    show (wTicks t).net = _
    rw [wPool_liqSum, wPool_liqSum, wKey_lower, wKey_upper]
    unfold wTicks
    by_cases h1 : t = -60
    · subst h1; decide
    · by_cases h2 : t = 60
      · subst h2; decide
      · rw [if_neg h1, if_neg h2, if_neg (Ne.symm h1), if_neg (Ne.symm h2)]; rfl
  · intro t h
    change (wTicks t).gross = 0 at h
    show wTicks t = default
    unfold wTicks at h ⊢
    by_cases h1 : t = -60
    · rw [if_pos h1] at h; cases h
    · by_cases h2 : t = 60
      · rw [if_neg h1, if_pos h2] at h; cases h
      · rw [if_neg h1, if_neg h2]
  · intro t h
    show t % 60 = 0
    change 0 < (wTicks t).gross at h
    unfold wTicks at h
    by_cases h1 : t = -60
    · subst h1; decide
    · by_cases h2 : t = 60
      · subst h2; decide
      · rw [if_neg h1, if_neg h2] at h; exact absurd h (Nat.lt_irrefl 0)
  · intro i
    unfold Pool.global
    split <;> exact le_refl 0
  · intro k hk i
    rw [Finset.mem_singleton.mp hk]
    show (if wKey = wKey then (⟨1, 0, 0⟩ : Position) else default).last i ≤
      feeGrowthInsideU 0 (lower wKey) (upper wKey) (wPool.global i)
        ((wTicks (lower wKey)).out i) ((wTicks (upper wKey)).out i)
    rw [if_pos rfl, wKey_lower, wKey_upper]
    unfold Position.last Pool.global Tick.out
    split <;> decide

theorem wPool_feesValid : FeesValid wPool := by
  unfold FeesValid LPFeeLibrary.maxLPFee
  decide

/-- The witness pool has a live position, and its two ends are initialised ticks. -/
theorem wPool_live : wKey ∈ wPool.live ∧ 0 < (wPool.ticks (-60)).gross ∧
    0 < (wPool.ticks 60).gross := by
  refine ⟨Finset.mem_singleton_self _, ?_, ?_⟩ <;> decide

/-- **The witness** (finding 1 closed): a pool with one live position and two initialised ticks
satisfies the invariant, and the store the layout's readers see refines it. -/
theorem witness : Inv wPool ∧ Refines wPool.layoutStore wPool ∧ wKey ∈ wPool.live ∧
    0 < (wPool.ticks (-60)).gross :=
  ⟨⟨wPool_wellFormed, wPool_feesValid⟩, layoutStore_refines wPool, wPool_live.1, wPool_live.2.1⟩

/-- The earlier, unguarded tick field fails on the same store: the reader at tick
`-60 + 2^256` sees tick `-60`'s record, gross liquidity 1, where the model's record is cleared. -/
theorem layoutStore_unguarded :
    ¬ ∀ t, (wPool.layoutStore.view.ticks t).liquidityGross = (wPool.ticks t).gross := by
  intro h
  have e := h (-60 + 2 ^ 256)
  have hw : wrapI 256 (-60 + 2 ^ 256) = -60 := by unfold wrapI; decide +kernel
  change (wPool.toView.ticks (wrapI 256 (-60 + 2 ^ 256))).liquidityGross
    = (wTicks (-60 + 2 ^ 256)).gross at e
  rw [hw] at e
  revert e
  decide +kernel

end Blanc.CL.Model

import Blanc.Lift.UniswapV4.PoolManager.SwapIterKit

/-!
# Slice 3 (`swap`), the iteration: the memory the loop carries

The loop keeps three structs in memory: `SwapParams` at `s2` (`amountSpecified`, `tickSpacing`,
`sqrtPriceLimitX96` at `+0x00`, `+0x20`, `+0x60`), the `StepComputations` at `s9` (eight words,
`sqrtPriceStartX96` … `feeGrowthGlobalX128`), and the `SwapResult` at `s11` (`sqrtPriceX96`,
`tick`, `liquidity`). `IterLayout` is the premise that the three lie above the scratch space and
apart; `MemHas` names the fourteen words the iteration reads, and its `write_*` lemmas carry it
across each store the iteration makes.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

/-- The memory layout premise of the swap loop: the params, step and result structs lie above the
scratch words `[0, 0x40)`, do not wrap, and do not overlap. -/
structure IterLayout (s2 s9 s11 : U256) : Prop where
  lo2 : 0x40 ≤ s2.toNat
  lo9 : 0x40 ≤ s9.toNat
  lo11 : 0x40 ≤ s11.toNat
  hi2 : s2.toNat + 0xa0 < 2 ^ 256
  hi9 : s9.toNat + 0x100 < 2 ^ 256
  hi11 : s11.toNat + 0x60 < 2 ^ 256
  d9_11 : s9.toNat + 0x100 ≤ s11.toNat ∨ s11.toNat + 0x60 ≤ s9.toNat
  d9_2 : s9.toNat + 0x100 ≤ s2.toNat ∨ s2.toNat + 0xa0 ≤ s9.toNat
  d11_2 : s11.toNat + 0x60 ≤ s2.toNat ∨ s2.toNat + 0xa0 ≤ s11.toNat

/-- **The bytes the iteration keeps**: above the scratch words, outside the `StepComputations` at
`s9` (eight words) and the `SwapResult` at `s11` (three words). This covers the free pointer at
`0x40`, the whole `SwapParams` at `s2` (`zeroForOne` at `s2 + 0x40` included) and the caller's
memory. -/
def IterKept (s9 s11 : U256) (j : Nat) : Prop :=
  0x40 ≤ j ∧ (j < s9.toNat ∨ s9.toNat + 0x100 ≤ j) ∧ (j < s11.toNat ∨ s11.toNat + 0x60 ≤ j)

/-- The words of the three structs the iteration reads, and the bytes it keeps (`out`). -/
structure MemView where
  price : U256
  tick : U256
  liq : U256
  start : U256
  tn : U256
  init : U256
  pNext : U256
  ain : U256
  aout : U256
  fee : U256
  fg : U256
  amt : U256
  spacing : U256
  limit : U256
  /-- The bytes the iteration keeps (`IterKept`). -/
  out : Nat → UInt8

/-- Memory `M` holds the view `v` of the structs at `s2`, `s9`, `s11`. -/
structure MemHas (M : Memory) (s2 s9 s11 : U256) (v : MemView) : Prop where
  price : M.wordAt s11.toNat = v.price
  tick : M.wordAt (s11.toNat + 32) = v.tick
  liq : M.wordAt (s11.toNat + 64) = v.liq
  start : M.wordAt s9.toNat = v.start
  tn : M.wordAt (s9.toNat + 32) = v.tn
  init : M.wordAt (s9.toNat + 64) = v.init
  pNext : M.wordAt (s9.toNat + 96) = v.pNext
  ain : M.wordAt (s9.toNat + 128) = v.ain
  aout : M.wordAt (s9.toNat + 160) = v.aout
  fee : M.wordAt (s9.toNat + 192) = v.fee
  fg : M.wordAt (s9.toNat + 224) = v.fg
  amt : M.wordAt s2.toNat = v.amt
  spacing : M.wordAt (s2.toNat + 32) = v.spacing
  limit : M.wordAt (s2.toNat + 96) = v.limit
  out : ∀ j, IterKept s9 s11 j → M.byteAt j = v.out j

variable {M M' : Memory} {s2 s9 s11 : U256} {v : MemView}

theorem MemHas.congr (h : MemHas M s2 s9 s11 v) (hb : M'.ByteEq M) : MemHas M' s2 s9 s11 v := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj => (hb j).trans (h.out j hj)⟩ <;>
    rw [Memory.wordAt_eq_of_byteEq hb]
  exacts [h.price, h.tick, h.liq, h.start, h.tn, h.init, h.pNext, h.ain, h.aout, h.fee, h.fg,
    h.amt, h.spacing, h.limit]

/-- A word store the iteration makes leaves the bytes it keeps. -/
theorem keptWrite {o : Nat → UInt8} (h : ∀ j, IterKept s9 s11 j → M.byteAt j = o j) {a : Nat}
    (ha : ∀ j, IterKept s9 s11 j → j < a ∨ a + 32 ≤ j) (x : U256) :
    ∀ j, IterKept s9 s11 j → (M.write a x.toBytes).byteAt j = o j := by
  intro j hj
  rcases ha j hj with h1 | h1
  · rw [Memory.byteAt_write_of_lt h1]; exact h j hj
  · rw [Memory.byteAt_write_of_ge (by rw [U256.length_toBytes]; exact h1)]; exact h j hj

theorem MemHas.write_scratch (h : MemHas M s2 s9 s11 v) (L : IterLayout s2 s9 s11) {i : Nat}
    (hi : i + 32 ≤ 0x40) (x : U256) : MemHas (M.write i x.toBytes) s2 s9 s11 v := by
  have := L.lo2; have := L.lo9; have := L.lo11
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    keptWrite h.out (fun j hj => by unfold IterKept at hj; omega) x⟩ <;>
    rw [Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)]
  exacts [h.price, h.tick, h.liq, h.start, h.tn, h.init, h.pNext, h.ain, h.aout, h.fee, h.fg,
    h.amt, h.spacing, h.limit]

theorem MemHas.write_price (h : MemHas M s2 s9 s11 v) (L : IterLayout s2 s9 s11) (x : U256) :
    MemHas (M.write s11.toNat x.toBytes) s2 s9 s11 { v with price := x } := by
  have := L.lo2; have := L.lo9; have := L.lo11; have := L.hi2; have := L.hi9; have := L.hi11
  have := L.d9_11; have := L.d9_2; have := L.d11_2
  exact ⟨
    Memory.wordAt_write_self _ _ _,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.tick,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.liq,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.start,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.tn,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.init,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.pNext,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.ain,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.aout,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.fee,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.fg,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.amt,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.spacing,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.limit,
    keptWrite h.out (fun j hj => by unfold IterKept at hj; omega) x⟩

theorem MemHas.write_tick (h : MemHas M s2 s9 s11 v) (L : IterLayout s2 s9 s11) (x : U256) :
    MemHas (M.write (s11.toNat + 32) x.toBytes) s2 s9 s11 { v with tick := x } := by
  have := L.lo2; have := L.lo9; have := L.lo11; have := L.hi2; have := L.hi9; have := L.hi11
  have := L.d9_11; have := L.d9_2; have := L.d11_2
  exact ⟨
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.price,
    Memory.wordAt_write_self _ _ _,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.liq,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.start,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.tn,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.init,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.pNext,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.ain,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.aout,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.fee,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.fg,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.amt,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.spacing,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.limit,
    keptWrite h.out (fun j hj => by unfold IterKept at hj; omega) x⟩

theorem MemHas.write_liq (h : MemHas M s2 s9 s11 v) (L : IterLayout s2 s9 s11) (x : U256) :
    MemHas (M.write (s11.toNat + 64) x.toBytes) s2 s9 s11 { v with liq := x } := by
  have := L.lo2; have := L.lo9; have := L.lo11; have := L.hi2; have := L.hi9; have := L.hi11
  have := L.d9_11; have := L.d9_2; have := L.d11_2
  exact ⟨
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.price,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.tick,
    Memory.wordAt_write_self _ _ _,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.start,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.tn,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.init,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.pNext,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.ain,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.aout,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.fee,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.fg,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.amt,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.spacing,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.limit,
    keptWrite h.out (fun j hj => by unfold IterKept at hj; omega) x⟩

theorem MemHas.write_start (h : MemHas M s2 s9 s11 v) (L : IterLayout s2 s9 s11) (x : U256) :
    MemHas (M.write s9.toNat x.toBytes) s2 s9 s11 { v with start := x } := by
  have := L.lo2; have := L.lo9; have := L.lo11; have := L.hi2; have := L.hi9; have := L.hi11
  have := L.d9_11; have := L.d9_2; have := L.d11_2
  exact ⟨
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.price,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.tick,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.liq,
    Memory.wordAt_write_self _ _ _,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.tn,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.init,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.pNext,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.ain,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.aout,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.fee,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.fg,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.amt,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.spacing,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.limit,
    keptWrite h.out (fun j hj => by unfold IterKept at hj; omega) x⟩

theorem MemHas.write_tn (h : MemHas M s2 s9 s11 v) (L : IterLayout s2 s9 s11) (x : U256) :
    MemHas (M.write (s9.toNat + 32) x.toBytes) s2 s9 s11 { v with tn := x } := by
  have := L.lo2; have := L.lo9; have := L.lo11; have := L.hi2; have := L.hi9; have := L.hi11
  have := L.d9_11; have := L.d9_2; have := L.d11_2
  exact ⟨
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.price,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.tick,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.liq,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.start,
    Memory.wordAt_write_self _ _ _,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.init,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.pNext,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.ain,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.aout,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.fee,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.fg,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.amt,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.spacing,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.limit,
    keptWrite h.out (fun j hj => by unfold IterKept at hj; omega) x⟩

theorem MemHas.write_init (h : MemHas M s2 s9 s11 v) (L : IterLayout s2 s9 s11) (x : U256) :
    MemHas (M.write (s9.toNat + 64) x.toBytes) s2 s9 s11 { v with init := x } := by
  have := L.lo2; have := L.lo9; have := L.lo11; have := L.hi2; have := L.hi9; have := L.hi11
  have := L.d9_11; have := L.d9_2; have := L.d11_2
  exact ⟨
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.price,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.tick,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.liq,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.start,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.tn,
    Memory.wordAt_write_self _ _ _,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.pNext,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.ain,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.aout,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.fee,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.fg,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.amt,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.spacing,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.limit,
    keptWrite h.out (fun j hj => by unfold IterKept at hj; omega) x⟩

theorem MemHas.write_pNext (h : MemHas M s2 s9 s11 v) (L : IterLayout s2 s9 s11) (x : U256) :
    MemHas (M.write (s9.toNat + 96) x.toBytes) s2 s9 s11 { v with pNext := x } := by
  have := L.lo2; have := L.lo9; have := L.lo11; have := L.hi2; have := L.hi9; have := L.hi11
  have := L.d9_11; have := L.d9_2; have := L.d11_2
  exact ⟨
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.price,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.tick,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.liq,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.start,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.tn,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.init,
    Memory.wordAt_write_self _ _ _,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.ain,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.aout,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.fee,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.fg,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.amt,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.spacing,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.limit,
    keptWrite h.out (fun j hj => by unfold IterKept at hj; omega) x⟩

theorem MemHas.write_ain (h : MemHas M s2 s9 s11 v) (L : IterLayout s2 s9 s11) (x : U256) :
    MemHas (M.write (s9.toNat + 128) x.toBytes) s2 s9 s11 { v with ain := x } := by
  have := L.lo2; have := L.lo9; have := L.lo11; have := L.hi2; have := L.hi9; have := L.hi11
  have := L.d9_11; have := L.d9_2; have := L.d11_2
  exact ⟨
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.price,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.tick,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.liq,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.start,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.tn,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.init,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.pNext,
    Memory.wordAt_write_self _ _ _,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.aout,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.fee,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.fg,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.amt,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.spacing,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.limit,
    keptWrite h.out (fun j hj => by unfold IterKept at hj; omega) x⟩

theorem MemHas.write_aout (h : MemHas M s2 s9 s11 v) (L : IterLayout s2 s9 s11) (x : U256) :
    MemHas (M.write (s9.toNat + 160) x.toBytes) s2 s9 s11 { v with aout := x } := by
  have := L.lo2; have := L.lo9; have := L.lo11; have := L.hi2; have := L.hi9; have := L.hi11
  have := L.d9_11; have := L.d9_2; have := L.d11_2
  exact ⟨
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.price,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.tick,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.liq,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.start,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.tn,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.init,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.pNext,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.ain,
    Memory.wordAt_write_self _ _ _,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.fee,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.fg,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.amt,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.spacing,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.limit,
    keptWrite h.out (fun j hj => by unfold IterKept at hj; omega) x⟩

theorem MemHas.write_fee (h : MemHas M s2 s9 s11 v) (L : IterLayout s2 s9 s11) (x : U256) :
    MemHas (M.write (s9.toNat + 192) x.toBytes) s2 s9 s11 { v with fee := x } := by
  have := L.lo2; have := L.lo9; have := L.lo11; have := L.hi2; have := L.hi9; have := L.hi11
  have := L.d9_11; have := L.d9_2; have := L.d11_2
  exact ⟨
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.price,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.tick,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.liq,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.start,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.tn,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.init,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.pNext,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.ain,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.aout,
    Memory.wordAt_write_self _ _ _,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.fg,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.amt,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.spacing,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.limit,
    keptWrite h.out (fun j hj => by unfold IterKept at hj; omega) x⟩

theorem MemHas.write_fg (h : MemHas M s2 s9 s11 v) (L : IterLayout s2 s9 s11) (x : U256) :
    MemHas (M.write (s9.toNat + 224) x.toBytes) s2 s9 s11 { v with fg := x } := by
  have := L.lo2; have := L.lo9; have := L.lo11; have := L.hi2; have := L.hi9; have := L.hi11
  have := L.d9_11; have := L.d9_2; have := L.d11_2
  exact ⟨
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.price,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.tick,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.liq,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.start,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.tn,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.init,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.pNext,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.ain,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.aout,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.fee,
    Memory.wordAt_write_self _ _ _,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.amt,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.spacing,
    (Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans h.limit,
    keptWrite h.out (fun j hj => by unfold IterKept at hj; omega) x⟩

/-- A pointer plus a small literal offset, without wrapping. -/
theorem addrB {p : U256} {bs : Bytes} {n : Nat} (hb : (Bytes.toU256 bs).toNat = n)
    (h : p.toNat + n < 2 ^ 256) : (p + Bytes.toU256 bs).toNat = p.toNat + n := by
  rw [U256.toNat_add, hb, Nat.lowBits_eq_of_lt h]

/-- `MemHas` depends only on the bytes from `0x40` up. -/
theorem MemHas.of_agree (h : MemHas M s2 s9 s11 v) (L : IterLayout s2 s9 s11)
    (hag : ∀ j, 0x40 ≤ j → M'.byteAt j = M.byteAt j) : MemHas M' s2 s9 s11 v := by
  have := L.lo2; have := L.lo9; have := L.lo11
  have e : ∀ a, 0x40 ≤ a → M'.wordAt a = M.wordAt a := fun a ha =>
    Memory.wordAt_eq_of_agreeOn (fun j hj1 _ => hag j (by omega))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun j hj => (hag j hj.1).trans (h.out j hj)⟩ <;> rw [e _ (by omega)]
  exacts [h.price, h.tick, h.liq, h.start, h.tn, h.init, h.pNext, h.ain, h.aout, h.fee, h.fg,
    h.amt, h.spacing, h.limit]

/-- A word read back past a disjoint word store. -/
theorem wordAt_write_ne (m : Memory) {i j : Nat} (x : U256) (h : j + 32 ≤ i ∨ i + 32 ≤ j) :
    (m.write j x.toBytes).wordAt i = m.wordAt i :=
  Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; exact h)

/-- The address normalisations of the three struct pointers, for `simp`. -/
structure IterAddrs (s2 s9 s11 : U256) : Prop where
  a2_32 : (s2 + Bytes.toU256 [32]).toNat = s2.toNat + 32
  a2_96 : (s2 + Bytes.toU256 [96]).toNat = s2.toNat + 96
  a9_32 : (s9 + Bytes.toU256 [32]).toNat = s9.toNat + 32
  a9_64 : (s9 + Bytes.toU256 [64]).toNat = s9.toNat + 64
  a9_96 : (s9 + Bytes.toU256 [96]).toNat = s9.toNat + 96
  a9_128 : (s9 + Bytes.toU256 [128]).toNat = s9.toNat + 128
  a9_160 : (s9 + Bytes.toU256 [160]).toNat = s9.toNat + 160
  a9_192 : (s9 + Bytes.toU256 [192]).toNat = s9.toNat + 192
  a9_224 : (s9 + Bytes.toU256 [224]).toNat = s9.toNat + 224
  a11_32 : (s11 + Bytes.toU256 [32]).toNat = s11.toNat + 32
  a11_64 : (s11 + Bytes.toU256 [64]).toNat = s11.toNat + 64
  c11_64 : (Bytes.toU256 [64] + s11).toNat = s11.toNat + 64
  c11_32 : (Bytes.toU256 [32] + s11).toNat = s11.toNat + 32
  c9_64 : (Bytes.toU256 [64] + s9).toNat = s9.toNat + 64
  c9_224 : (Bytes.toU256 [224] + s9).toNat = s9.toNat + 224

theorem IterLayout.addrs (L : IterLayout s2 s9 s11) : IterAddrs s2 s9 s11 := by
  have := L.hi2; have := L.hi9; have := L.hi11
  exact ⟨addrB (by decide) (by omega), addrB (by decide) (by omega), addrB (by decide) (by omega),
    addrB (by decide) (by omega), addrB (by decide) (by omega), addrB (by decide) (by omega),
    addrB (by decide) (by omega), addrB (by decide) (by omega), addrB (by decide) (by omega),
    addrB (by decide) (by omega), addrB (by decide) (by omega),
    by rw [U256.add_comm]; exact addrB (by decide) (by omega),
    by rw [U256.add_comm]; exact addrB (by decide) (by omega),
    by rw [U256.add_comm]; exact addrB (by decide) (by omega),
    by rw [U256.add_comm]; exact addrB (by decide) (by omega)⟩

theorem scratch0 : (Bytes.toU256 []).toNat = 0 := by decide
theorem scratch32 : (Bytes.toU256 [32]).toNat = 32 := by decide

/-- Reads of the struct words on the stack, simplified through the stores made since and the view
`hM` of the memory before them (the layout facts must be in context for `omega`). -/
syntax "rd" : tactic
open Lean in
macro_rules
  | `(tactic| rd) => do
    let hst := mkIdent `hst; let hA := mkIdent `hA; let hM := mkIdent `hM
    `(tactic| simp (disch := omega) only [Memory.wordAt_write_self, wordAt_write_ne,
      ($hA).a2_32, ($hA).a2_96, ($hA).a9_32, ($hA).a9_64, ($hA).a9_96, ($hA).a9_128,
      ($hA).a9_160, ($hA).a9_192, ($hA).a9_224, ($hA).a11_32, ($hA).a11_64, ($hA).c11_64,
      ($hA).c11_32, ($hA).c9_64, ($hA).c9_224, scratch0, scratch32,
      ($hM).price, ($hM).tick, ($hM).liq, ($hM).start, ($hM).tn, ($hM).init, ($hM).pNext,
      ($hM).ain, ($hM).aout, ($hM).fee, ($hM).fg, ($hM).amt, ($hM).spacing, ($hM).limit] at $hst:ident $(mkIdent `hm):ident)

end Blanc.Lift.UniswapV4.PoolManager

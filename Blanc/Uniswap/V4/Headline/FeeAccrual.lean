import Blanc.Uniswap.V4.FeeAccrual
import Blanc.Uniswap.V4.LiquidityCall
import Blanc.Uniswap.V4.Headline.Solvency
import Blanc.Uniswap.V4.Headline.SurfaceCheck

/-!
# Uniswap v4 fee accrual between two block ends: an internal step, not a headline

**Standing (the user, 2026-12-05):** not a headline. The fees-owed headline
(`Headline/FeesOwed.lean`, `v4_fees_owed_headline`) says, for every position, how its accrued
growth moves from moment to moment, with each credit worked out on the pool as its positions make
it; that contains this statement's content for any range a position holds. This statement stays
as the lemma the fees-owed proof is built on. The rule about a headline's surface does not bind
it. The statements in sections 3 and 4 are **proved**: `v4_fees_accrue_by_range_native` is in
`Proof/FeeAccrualCallBooks.lean` and `v4_fee_growth_accrues_native` in
`Proof/FeeAccrualProof.lean`; `Headline/README.md` says what builds.

The main statement is `v4_fee_growth_accrues` (section 4). Its one premise about the pool is that
the position holds liquidity in between, which a liquidity provider makes true by keeping their
liquidity in. `v4_fees_accrue_by_range` (section 3) is its precursor, about any range whose two
ticks stay initialised; the main statement follows from it and two owed facts
(`growth_accrues_of_by_range`, proved in section 5).

Section 1 also defines what a call to the manager credits (`callCredits`) and the pool it reads
(`readsPoolIn`). The fees-owed statements use both.

## What it says

Take a pool, a range of ticks and a side (one of the pool's two currencies). Between the end of
one block and the end of a later one, the fee growth inside the range, which is the counter a
position's fees are computed from, changes by exactly what the swaps and donations of the blocks
in between credited while the pool's tick was in the range, and by nothing else. ("Changes", not
"rises": the counter is a `uint256` and wraps.)

**This is growth per unit of liquidity, not a token amount.** A credit is what one unit of the
pool's active liquidity earns, scaled by `2^128`. What a position is paid is computed from this
counter, the position's liquidity and its snapshot each time the position is updated, rounded
down each time, so it depends on when the position is updated; that is the subject of the
liquidity-call exactness result (`f7`), not of this statement. Nor does this statement say that
the pool's active liquidity is the sum of the positions in range; that is a separate invariant.

What a swap or a donation credits is computed by the arithmetic specification of the pool
(`Blanc.CL.swapCredits`, `Blanc.CL.donateCredit`) from the pool as that call read it and
from the call's own arguments. Each credit's growth is a 256-bit word, so the sum of the
credits wraps by its type, as the contract's counter does.

## Choices to judge

* **The same vocabulary as the solvency headlines.** The history is taken up at a block's end at
  which the manager is fresh (`FreshAtBlockEnd`), under the manager's forks
  (`UnderManagerForks`), with the hash premise over what the manager hashed (`NoSlotCollision`).
  Swaps and donations are found among the calls of what a block did (`Call`, `Item`, `blockDid`,
  `everywhere`).
* **Read at block ends only.** The statement compares the ends of two blocks. A block's end is
  where the chain commits to its state, so the counter can be read there by anyone, and no swap
  or donation is half done there. It says nothing of the moments inside a block; the fees-owed
  headline does.
* **The pool as the call read it.** A swap or donation reads the pool after its before-callback
  returns, if it makes one, and otherwise as it starts: the world the manager finds after that
  callback, or the world the call starts in.
* **The hash premise** covers the whole history, as in the solvency headlines.
* **The position holds liquidity, in place of a premise about its ticks.** That a range's two
  ticks stay initialised cannot be checked from two readings, it is not certain for an arbitrary
  range, and if it fails the conclusion is false. The main statement asks instead that the
  position holds liquidity, and owes the proof that such a position keeps its two ticks
  initialised (`HeldLiquidityKeepsTicks`).
* **No ordering of the ticks is asked.** A position that holds liquidity after the manager was
  fresh has its ticks in order by the manager's own code (`LiquidityOnlyInOrder`, owed).
* **The credits are an outcome** that the conclusion asserts to be `ok`. The counter is read as a
  `uint256`, whose addition wraps. No premise is made about any token: the counters are the
  manager's own books.

The statement this one replaced is `Blanc.V4.v4_fees_accrue` (`Blanc/Uniswap/V4/FeeAccrual.lean`),
frozen and then rescinded on 2026-12-04. It compares any two observed places of the point list and
asks that the range's two ticks stay initialised.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4

/-! ## 1. What a swap or a donation credits -/

/-- The first call a call's code made, with the world its caller found when it was over. -/
def firstCall : List Item → Option (Call × World)
  | [] => none
  | .step _ :: rest => firstCall rest
  | .call call _ after :: _ => some (call, after)

/-- **The before-callback** among what a manager call's code did: its first call, if that call's
calldata selects `sel` (the hook's `beforeSwap` or `beforeDonate`). -/
def beforeCallback (inside : List Item) (sel : Nat) : Option (Call × World) :=
  match firstCall inside with
  | some (call, after) =>
    if calldataSelector call.message.context.calldata = sel then some (call, after) else none
  | none => none

/-- **The world in which a swap or a donation reads the pool**: the one the manager finds after
its before-callback, if it makes one, and otherwise the one the call starts in. The manager makes
no call between there and its update of the pool. -/
def poolReadIn (call : Call) (inside : List Item) (sel : Nat) : World :=
  match beforeCallback inside sel with
  | some (_, after) => after
  | none => call.start

/-- The hook's `beforeAddLiquidity` selector. -/
def selBeforeAdd : Nat :=
  selector ("beforeAddLiquidity(address," ++ keySig ++ ",(int24,int24,int256,bytes32),bytes)")

/-- The hook's `beforeRemoveLiquidity` selector. -/
def selBeforeRemove : Nat :=
  selector ("beforeRemoveLiquidity(address," ++ keySig ++ ",(int24,int24,int256,bytes32),bytes)")

/-- **The before-callback a call makes first**, by its selector, if it is one of the manager's
three calls that make one: a swap, a donation, or a liquidity call (which calls
`beforeAddLiquidity` for a positive change and `beforeRemoveLiquidity` otherwise). -/
def beforeSelOf (made : Call) : Option Nat :=
  let cd := made.message.context.calldata
  if calldataSelector cd = selSwap then some selBeforeSwap
  else if calldataSelector cd = selDonate then some selBeforeDonate
  else if calldataSelector cd = selModifyLiquidity then
    some (if 0 < Blanc.CL.wrapI 256 (calldataWord cd 7) then selBeforeAdd else selBeforeRemove)
  else none

/-- **The world in which a call to the manager reads the pool**: the one in which its
before-callback has returned, if its code made that callback first, and otherwise the one the
call starts in. The manager reads and updates the pool there and nowhere earlier in the call. -/
def readsPoolIn (call : Call) (inside : List Item) : World :=
  match beforeSelOf call with
  | some sel => poolReadIn call inside sel
  | none => call.start

/-- **What a call credits** on a side of the pool with key `key`, as the pool's arithmetic
specification computes it on the pool view `v` from the call's own arguments (and, for a swap,
the reply of its before-callback, found in `inside`, what the call's code did):

* a `swap` that pays in on the side credits what the specification's swap gives, step by step,
  each credit with the tick its step starts in;
* a `donate` credits the specification's donation credit at the pool's tick;
* any other call credits nothing.

The result is an outcome: a specification swap that reverts or runs out of fuel is not read as no
credits. -/
def callCredits (v : Blanc.CL.PoolView) (key : PoolKey) (side : Side) (call : Call)
    (inside : List Item) : Blanc.CL.Outcome (List Blanc.CL.StepCredit) :=
  let cd := call.message.context.calldata
  if calldataSelector cd = selSwap then
    let paid : Fin 2 := if calldataWord cd 5 ≠ 0 then 0 else 1
    if paid ≠ side.idx then .ok []
    else
      match swapParams cd key ((beforeCallback inside selBeforeSwap).map (·.1.result)) with
      | none => .revert
      | some q => Blanc.CL.swapCredits v q
  else if calldataSelector cd = selDonate then
    match Blanc.CL.donateCredit v (calldataWord cd 5) (calldataWord cd 6) side.idx with
    | some c => .ok [c]
    | none => .revert
  else .ok []

/-- **What one item credits** to a side of the pool with key `key`: for a successful call to the
manager that ran its code, whose calldata names a key with the pool's id, what the call credits
(`callCredits`) on the pool as stored where the call read it (`readsPoolIn`). Anything else credits
nothing. -/
def itemCredits (key : PoolKey) (side : Side) : Item → Blanc.CL.Outcome (List Blanc.CL.StepCredit)
  | .step _ => .ok []
  | .call call inside _ =>
    if RunsAs manager call.message.context = true ∧ call.ranCode = true ∧
        succeeded call.result = true ∧
        (calldataKey call.message.context.calldata 0).id = key.id then
      callCredits (poolView (readsPoolIn call inside) key) key side call inside
    else .ok []

/-- **The growth a list of credits adds**: a `uint256`, the additions wrapping as the contract's
counter does. -/
def totalGrowth (cs : List Blanc.CL.StepCredit) : U256 :=
  cs.foldr (fun c total => c.growth + total) 0

/-- Outcomes in order, as one: the first that is not `ok` decides. -/
def collect : List (Blanc.CL.Outcome (List Blanc.CL.StepCredit)) →
    Blanc.CL.Outcome (List Blanc.CL.StepCredit)
  | [] => .ok []
  | .ok cs :: rest => (collect rest).map (cs ++ ·)
  | .revert :: _ => .revert
  | .outOfFuel :: _ => .outOfFuel

/-! ## 2. The blocks in between -/

/-- **The credits** to a side of a pool in the blocks after `m` through `n`: those of every swap
and donation there, one made inside another's callback included. Each is growth per unit of
active liquidity. They are listed with a call before the calls made inside it, which is not
always the order they were earned in (a donation inside a swap's before-callback comes first in
time); their sum does not depend on the order. -/
def creditsAfter (hist : History) (key : PoolKey) (side : Side) (m n : Nat) :
    Blanc.CL.Outcome (List Blanc.CL.StepCredit) :=
  collect ((didAfter hist m n).map (itemCredits key side))

/-- **The range's two ticks stay initialised** in the blocks after `m` through `n`: each has
positive gross liquidity in every world of what those blocks did. So neither is cleared and
initialised again in between, which would reset the counters the growth inside is read from. -/
def TicksStayInitialised (hist : History) (key : PoolKey) (r : TickRange) (m n : Nat) : Prop :=
  ∀ item ∈ didAfter hist m n, ∀ w ∈ item.worlds,
    0 < tickLiquidityGrossAt w.state key r.lo ∧ 0 < tickLiquidityGrossAt w.state key r.hi

/-! ## 3. The precursor: by range -/

/-- **Fee accrual for a range whose ticks stay initialised** (a precursor, not the headline). In every history under the manager's forks at the end of whose
block `k` the manager is fresh, for every pool key, range of ticks and side, and blocks
`k ≤ m ≤ n`: if the range's two ticks stay initialised in the blocks after `m` through `n`, and
the storage slots of the pool and of the two ticks do not collide, then the credits of the swaps
and donations of those blocks are an outcome `ok cs`, and

  growth inside the range at the end of block `n`
    = growth inside the range at the end of block `m`
      + the growth of each credit whose tick is in the range,

in `uint256` (the addition wraps).

**Proved** as `v4_fees_accrue_by_range_native` in `Proof/FeeAccrualCallBooks.lean`. -/
def v4_fees_accrue_by_range : Prop :=
  ∀ (hist : History), UnderManagerForks hist →
    ∀ (key : PoolKey) (r : TickRange) (side : Side) (k m n : Nat)
      (mn : m ≤ n) (nIn : n < hist.runs.length),
      FreshAtBlockEnd hist k → k ≤ m →
      TicksStayInitialised hist key r m n →
      NoSlotCollision hist {key.idPre, poolPre key, tickPre key r.lo, tickPre key r.hi} →
      ∃ cs, creditsAfter hist key side m n = .ok cs ∧
        (feeGrowthInsideInState hist.runs[n].post.state key side.idx r.lo r.hi).toU256 =
          (feeGrowthInsideInState hist.runs[m].post.state key side.idx r.lo r.hi).toU256 +
            totalGrowth (cs.filter fun c => decide (r.Contains c.tick))

/-! ## 4. The statement -/

/-- **The fee growth inside a position's range when a block ends**, on a side: what
`Pool.getFeeGrowthInside` computes from the state the block leaves, a `uint256`. It is the
counter the position's fees are computed from. -/
def growthInsideAfter {cfg : ChainConfig} (r : Block.Run cfg) (x : Pos) (side : Side) : U256 :=
  (feeGrowthInsideInState r.post.state x.key side.idx x.lo x.hi).toU256

/-- **A credit was earned in the position's range**: the tick it was earned at lies from the
position's lower tick up to, not including, its upper. -/
def isInRange (x : Pos) (c : Blanc.CL.StepCredit) : Bool :=
  decide ((x.lo : Int) ≤ c.tick ∧ c.tick < (x.hi : Int))

/-- **The position holds liquidity** from the end of block `m` through block `n`: its recorded
liquidity is positive at the end of block `m` and in every world of what the blocks after it
through `n` did. -/
def HoldsLiquidity (hist : History) (x : Pos) (m n : Nat)
    (mIn : m < hist.runs.length := by omega) : Prop :=
  0 < positionLiquidityAt hist.runs[m].post.state x ∧
    ∀ item ∈ didAfter hist m n, ∀ w ∈ item.worlds, 0 < positionLiquidity w x

/-- **Uniswap v4 fee accrual** (an internal step since 2026-12-05; see the file header). In every history under the manager's forks at the end of whose
block `k` the manager is fresh, for every position, side, and blocks `k ≤ m ≤ n`: if the position
holds liquidity from the end of block `m` through block `n`, and its storage slots do not
collide, then the credits of the swaps and donations of the blocks after `m` through `n` in the
position's pool are an outcome `ok cs`, and

  growth inside the position's range at the end of block `n`
    = growth inside it at the end of block `m`
      + the growth of each credit whose tick is in the range,

in `uint256` (the addition wraps).

No premise is made about any token, any hook, or any caller. Nor is the position's lower tick
asked to be below its upper: a position that holds liquidity after the manager was fresh has its
ticks in order, because the manager's code refuses any other (`LiquidityOnlyInOrder`, owed).

How each premise is accepted:

* `UnderManagerForks hist`: anyone can check it (a block's fork follows from its timestamp).
* `FreshAtBlockEnd hist k`: anyone can check it (an account proof against the block's header).
* `HoldsLiquidity hist x m n`: the position's holder makes it true, by keeping liquidity in the
  position. That nobody else can take it out is a different guarantee (integrity).
* `NoSlotCollision`: virtually certain (it fails only if two of the hashes land within 8 slots
  of each other or of an end of the slot space).

**Proved** as `v4_fee_growth_accrues_native` in `Proof/FeeAccrualProof.lean`. -/
def v4_fee_growth_accrues : Prop :=
  ∀ (hist : History), UnderManagerForks hist →
    ∀ (x : Pos) (side : Side) (k m n : Nat) (mn : m ≤ n) (nIn : n < hist.runs.length),
      FreshAtBlockEnd hist k → k ≤ m →
      HoldsLiquidity hist x m n →
      NoSlotCollision hist x.readPre.toFinset →
      ∃ cs, creditsAfter hist x.key side m n = .ok cs ∧
        growthInsideAfter hist.runs[n] x side =
          growthInsideAfter hist.runs[m] x side +
            totalGrowth (cs.filter (isInRange x))

/-! ## 5. What the headline's proof owes beyond the precursor -/

/-- **Owed by the headline's proof: liquidity is only ever held with the ticks in order.** After
the manager was fresh, a position whose record holds liquidity at a block's end has its lower tick
below its upper: the record was written by a liquidity call, and the manager's code refuses one
whose ticks are not in order (`Pool.checkTicks`). This is why no headline asks for the order.
Proved as `liquidityOnlyInOrder_native` in `Proof/FeeAccrualCallBooks.lean`. -/
def LiquidityOnlyInOrder : Prop :=
  ∀ (hist : History), UnderManagerForks hist →
    ∀ (x : Pos) (k m : Nat) (mIn : m < hist.runs.length),
      FreshAtBlockEnd hist k → k ≤ m →
      NoSlotCollision hist x.readPre.toFinset →
      0 < positionLiquidityAt hist.runs[m].post.state x → x.lo < x.hi

/-- **Owed by the headline's proof: a position that holds liquidity keeps its two ticks
initialised.** The manager counts a position's liquidity in the gross liquidity of both its ticks,
so while the position's is positive neither tick's can be zero. (Inside a removal the manager
lowers the ticks' gross liquidity before the position's own, so this is not a comparison world by
world: what is left in the position after the removal is what the ticks still count.)
Proved as `heldLiquidityKeepsTicks_native` in `Proof/FeeAccrualProof.lean`. -/
def HeldLiquidityKeepsTicks : Prop :=
  ∀ (hist : History), UnderManagerForks hist →
    ∀ (x : Pos) (ordered : x.lo < x.hi) (k m n : Nat) (mn : m ≤ n) (nIn : n < hist.runs.length),
      FreshAtBlockEnd hist k → k ≤ m →
      HoldsLiquidity hist x m n →
      NoSlotCollision hist x.readPre.toFinset →
      TicksStayInitialised hist x.key ⟨x.lo, x.hi, ordered⟩ m n

/-- The hash premise over a set of listed preimages gives it over any smaller set. -/
theorem NoSlotCollision.mono {hist : History} {a b : Finset Bytes} (sub : a ⊆ b)
    (h : NoSlotCollision hist b) : NoSlotCollision hist a := by
  have mem : ∀ x, x ∈ managerHashed hist ++ a.toList ++ constantPres →
      x ∈ managerHashed hist ++ b.toList ++ constantPres := by
    intro x hx
    simp only [List.mem_append, Finset.mem_toList] at hx ⊢
    rcases hx with (hx | hx) | hx
    · exact .inl (.inl hx)
    · exact .inl (.inr (sub hx))
    · exact .inr hx
  exact ⟨fun x hx y hy ne => h.1 x (mem x hx) y (mem y hy) ne,
    fun x hx => h.2 x (mem x hx)⟩

/-- **The statement follows from the precursor and the two owed facts.** -/
theorem growth_accrues_of_by_range (byRange : v4_fees_accrue_by_range)
    (inOrder : LiquidityOnlyInOrder) (keeps : HeldLiquidityKeepsTicks) :
    v4_fee_growth_accrues := by
  intro hist forks x side k m n mn nIn fresh km holds apart
  have ordered : x.lo < x.hi := inOrder hist forks x k m (by omega) fresh km apart holds.1
  obtain ⟨cs, credits, growth⟩ :=
    byRange hist forks x.key ⟨x.lo, x.hi, ordered⟩ side k m n mn nIn fresh km
      (keeps hist forks x ordered k m n mn nIn fresh km holds apart)
      (apart.mono (by
        intro b hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        simp only [List.mem_toFinset, Pos.readPre, List.mem_cons, List.not_mem_nil, or_false]
        rcases hb with rfl | rfl | rfl | rfl
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.inl rfl))
        · exact .inr (.inr (.inr (.inl rfl)))))
  refine ⟨cs, credits, ?_⟩
  have same : cs.filter (isInRange x) =
      cs.filter fun c => decide ((⟨x.lo, x.hi, ordered⟩ : TickRange).Contains c.tick) :=
    List.filter_congr fun _ _ => by unfold isInRange; exact decide_eq_decide.mpr Iff.rfl
  rw [same]
  exact growth

end Blanc.V4.Headline

import Blanc.Uniswap.V4.FeeAccrual
import Blanc.Uniswap.V4.Review.SolvencyProposed
import Blanc.Uniswap.V4.Review.Edited.Swap
import Blanc.Uniswap.V4.Review.SurfaceCheck

/-!
# Uniswap v4 fee accrual: the headline, restated (a draft for the user's review)

The frozen statement is `Blanc.V4.v4_fees_accrue` (`Blanc/Uniswap/V4/FeeAccrual.lean`), which is
proved. This file restates it under the principles the user settled on the solvency headlines
(Plans `reports/v4-headline-principles-20261203.md`). Nothing here is frozen, and the statements
in sections 3 and 4 are **statements only**.

The headline is `v4_fees_accrue_headline` (section 4). Its one premise about the pool is that
the position holds liquidity in between, which a liquidity provider makes true by keeping their
liquidity in. It does not ask that the position's ticks be in order: that follows from the
position holding liquidity. `v4_fees_accrue_by_range` (section 3) is its precursor, about any
range whose two ticks stay initialised; the headline follows from it and two owed facts
(`headline_of_by_range`, proved in section 5).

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
(`Blanc.CL.Next.swapCredits`, `Blanc.CL.Next.donateCredit`) from the pool as that call read it and
from the call's own arguments. It is never read back from the counter. Those two are an edited
copy of the model's (`Edited/Swap.lean`) in which a credit's growth is a 256-bit word, so the
sum of credits below wraps by its type, as the contract's counter does.

## What changed against the frozen statement

* **The same vocabulary as the solvency headlines.** The history is taken up at a block's end at
  which the manager is fresh (`FreshAtBlockEnd`), under the manager's forks
  (`UnderManagerForks`), with the hash premise over what the manager hashed (`NoSlotCollision`).
  Swaps and donations are found among the calls of what a block did (`Call`, `Item`, `blockDid`,
  `everywhere`). No place, point or visit is on the surface.
* **Read at block ends only.** The frozen statement compares any two observed places. This one
  compares the ends of two blocks. A block's end is where the chain commits to its state, so the
  counter can be read there by anyone, and no swap or donation is half done there. It gives up
  the moments inside a block.
* **The pool as the call read it.** A swap or donation reads the pool after its before-callback
  returns, if it makes one, and otherwise as it starts. The frozen statement names this by a
  position in the point list; here it is the world the manager finds after that callback, or the
  world the call starts in.
* **The hash premise** covers the whole history, as in the solvency headlines; the frozen one
  stops at the later moment.

* **The premise about the ticks is replaced in the headline.** The frozen statement asks that
  the range's two ticks stay initialised. That cannot be checked from two readings, it is not
  certain for an arbitrary range, and if it fails the conclusion is false. The headline asks
  instead that the position holds liquidity, and owes the proof that such a position keeps its
  two ticks initialised (`HeldLiquidityKeepsTicks`).
* **No ordering of the ticks is asked.** The frozen statement takes a range with its lower tick
  below its upper. The headline takes any position: one that holds liquidity after the manager
  was fresh has its ticks in order by the manager's own code (`LiquidityOnlyInOrder`, owed).

## What is kept

The credits carried as an
outcome that the conclusion asserts to be `ok`; the counter read as a `uint256`, whose addition
wraps. No premise about any token: the counters are the manager's own books.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.V4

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

/-- **A swap's effective parameters**, from its calldata on a key and its before-callback's reply
if it made one: the amount after `Hooks.beforeSwap` (the hook's specified delta is applied only
when the hook has the return-delta flag) and the LP-fee override (read only for a dynamic-fee
pool). A reply that is not a success leaves none. -/
def swapParamsOf (cd : Bytes) (key : PoolKey) (reply : Option (Except Fault Frame.Result)) :
    Option Blanc.CL.SwapParams :=
  let zeroForOne := calldataWord cd 5 ≠ 0
  let amount := Blanc.CL.wrapI 256 (calldataWord cd 6)
  let limit := bits (calldataWord cd 7) 0 160
  match reply with
  | none => some ⟨amount, zeroForOne, limit, 0⟩
  | some result =>
    match replyBytes? result with
    | none => none
    | some out =>
      let specified := Blanc.CL.wrapI 128 (bits (replyWord out 1) 128 128)
      let amount' := if hookHas key.hooks beforeSwapReturnsDeltaBit then
          Blanc.CL.beforeSwapAmount amount specified else some amount
      amount'.map fun a => ⟨a, zeroForOne, limit, Blanc.CL.beforeSwapFeeOverride key.fee (replyWord out 2)⟩

/-- **What one item credits** to a side of the pool with key `key`. A successful call to the
manager that ran its code, whose calldata names a key with the pool's id:

* a `swap` that pays in on the side credits what the specification's swap gives, step by step,
  from the pool as the swap read it, each credit with the tick its step starts in;
* a `donate` credits the specification's donation credit at the pool's tick.

Anything else credits nothing. The result is an outcome: a specification swap that reverts or
runs out of fuel is not read as no credits. -/
def itemCredits (key : PoolKey) (side : Side) : Item → Blanc.CL.Outcome (List Blanc.CL.Next.StepCredit)
  | .step _ => .ok []
  | .call call inside _ =>
    let cd := call.message.context.calldata
    if RunsAs manager call.message.context = true ∧ call.ranCode = true ∧
        succeeded call.result = true ∧ (calldataKey cd 0).id = key.id then
      if calldataSelector cd = selSwap then
        let paid : Fin 2 := if calldataWord cd 5 ≠ 0 then 0 else 1
        if paid ≠ side.idx then .ok []
        else
          match swapParamsOf cd key ((beforeCallback inside selBeforeSwap).map (·.1.result)) with
          | none => .revert
          | some q => Blanc.CL.Next.swapCredits (poolView (poolReadIn call inside selBeforeSwap) key) q
      else if calldataSelector cd = selDonate then
        match Blanc.CL.Next.donateCredit (poolView (poolReadIn call inside selBeforeDonate) key)
            (calldataWord cd 5) (calldataWord cd 6) side.idx with
        | some c => .ok [c]
        | none => .revert
      else .ok []
    else .ok []

/-- **The growth a list of credits adds**: a `uint256`, the additions wrapping as the contract's
counter does. -/
def totalGrowth (cs : List Blanc.CL.Next.StepCredit) : U256 :=
  cs.foldr (fun c total => c.growth + total) 0

/-- Outcomes in order, as one: the first that is not `ok` decides. -/
def collect : List (Blanc.CL.Outcome (List Blanc.CL.Next.StepCredit)) →
    Blanc.CL.Outcome (List Blanc.CL.Next.StepCredit)
  | [] => .ok []
  | .ok cs :: rest => (collect rest).map (cs ++ ·)
  | .revert :: _ => .revert
  | .outOfFuel :: _ => .outOfFuel

/-! ## 2. The blocks in between -/

/-- **What the blocks after `m` through `n` did**: every item, with the items inside its calls,
in order. -/
def didAfter (hist : History) (m n : Nat) : List Item :=
  ((hist.runs.take (n + 1)).drop (m + 1)).flatMap fun r => everywhere (blockDid r)

/-- **The credits** to a side of a pool in the blocks after `m` through `n`: those of every swap
and donation there, one made inside another's callback included. Each is growth per unit of
active liquidity. They are listed with a call before the calls made inside it, which is not
always the order they were earned in (a donation inside a swap's before-callback comes first in
time); their sum does not depend on the order. -/
def creditsAfter (hist : History) (key : PoolKey) (side : Side) (m n : Nat) :
    Blanc.CL.Outcome (List Blanc.CL.Next.StepCredit) :=
  collect ((didAfter hist m n).map (itemCredits key side))

/-- The worlds an item shows: the one an instruction is about to execute in; the one a call
starts in and the one its caller finds when it is over. -/
def Item.worlds : Item → List World
  | .step before => [before.state.world]
  | .call made _ after => [made.start, after]

/-- **The range's two ticks stay initialised** in the blocks after `m` through `n`: each has
positive gross liquidity in every world of what those blocks did. So neither is cleared and
initialised again in between, which would reset the counters the growth inside is read from. -/
def TicksStayInitialised (hist : History) (key : PoolKey) (r : TickRange) (m n : Nat) : Prop :=
  ∀ item ∈ didAfter hist m n, ∀ w ∈ item.worlds,
    0 < (tickInfo w key r.lo).liquidityGross ∧ 0 < (tickInfo w key r.hi).liquidityGross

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

**Statement only**: see the file header. -/
def v4_fees_accrue_by_range : Prop :=
  ∀ (hist : History), UnderManagerForks hist →
    ∀ (key : PoolKey) (r : TickRange) (side : Side) (k m n : Nat)
      (mn : m ≤ n) (nIn : n < hist.runs.length),
      FreshAtBlockEnd hist k → k ≤ m →
      TicksStayInitialised hist key r m n →
      NoSlotCollision hist {key.idPre, poolPre key, tickPre key r.lo, tickPre key r.hi} →
      ∃ cs, creditsAfter hist key side m n = .ok cs ∧
        feeGrowthInside (stateWorld hist.runs[n].post.state) key side r =
          feeGrowthInside (stateWorld hist.runs[m].post.state) key side r +
            totalGrowth (cs.filter fun c => decide (r.Contains c.tick))

/-! ## 4. The statement -/

/-- **The fee growth inside a position's range when a block ends**, on a side: what
`Pool.getFeeGrowthInside` computes from the state the block leaves, a `uint256`. It is the
counter the position's fees are computed from. -/
def growthInsideAfter {cfg : ChainConfig} (r : Block.Run cfg) (x : Pos) (side : Side) : U256 :=
  (feeGrowthInsideAt (stateWorld r.post.state) x.key side.idx x.lo x.hi).toU256

/-- **A credit was earned in the position's range**: the tick it was earned at lies from the
position's lower tick up to, not including, its upper. -/
def isInRange (x : Pos) (c : Blanc.CL.Next.StepCredit) : Bool :=
  decide ((x.lo : Int) ≤ c.tick ∧ c.tick < (x.hi : Int))

/-- **The position holds liquidity** from the end of block `m` through block `n`: its recorded
liquidity is positive at the end of block `m` and in every world of what the blocks after it
through `n` did. -/
def HoldsLiquidity (hist : History) (x : Pos) (m n : Nat)
    (mIn : m < hist.runs.length := by omega) : Prop :=
  0 < positionLiquidity (stateWorld hist.runs[m].post.state) x ∧
    ∀ item ∈ didAfter hist m n, ∀ w ∈ item.worlds, 0 < positionLiquidity w x

/-- **Uniswap v4 fee accrual.** In every history under the manager's forks at the end of whose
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

**Statement only**: see the file header. -/
def v4_fees_accrue_headline : Prop :=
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

/-- **Owed, statement only: liquidity is only ever held with the ticks in order.** After the
manager was fresh, a position whose record holds liquidity at a block's end has its lower tick
below its upper: the record was written by a liquidity call, and the manager's code refuses one
whose ticks are not in order (`Pool.checkTicks`). This is why no headline asks for the order. -/
def LiquidityOnlyInOrder : Prop :=
  ∀ (hist : History), UnderManagerForks hist →
    ∀ (x : Pos) (k m : Nat) (mIn : m < hist.runs.length),
      FreshAtBlockEnd hist k → k ≤ m →
      NoSlotCollision hist x.readPre.toFinset →
      0 < positionLiquidity (stateWorld hist.runs[m].post.state) x → x.lo < x.hi

/-- **Owed, statement only: a position that holds liquidity keeps its two ticks initialised.**
The manager counts a position's liquidity in the gross liquidity of both its ticks, so while the
position's is positive neither tick's can be zero. (Inside a removal the manager lowers the ticks'
gross liquidity before the position's own, so this is not a comparison world by world: what is
left in the position after the removal is what the ticks still count.) -/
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

/-- **The headline follows from the precursor and the two owed facts.** -/
theorem headline_of_by_range (byRange : v4_fees_accrue_by_range)
    (inOrder : LiquidityOnlyInOrder) (keeps : HeldLiquidityKeepsTicks) :
    v4_fees_accrue_headline := by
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

/-! ## The machine check of the surface -/

#assert_surface_clean Blanc.V4.Headline.v4_fees_accrue_headline
#assurance_surface Blanc.V4.Headline.v4_fees_accrue_headline
#assurance_surface Blanc.V4.Headline.v4_fees_accrue_by_range

-- For comparison: the frozen statement.
#assurance_surface Blanc.V4.v4_fees_accrue

/--
error: the assurance surface of Blanc.V4.v4_fees_accrue reaches 6 of the 6 point-list names and 7 of the 21 view names
-/
#guard_msgs in
#assert_surface_clean Blanc.V4.v4_fees_accrue

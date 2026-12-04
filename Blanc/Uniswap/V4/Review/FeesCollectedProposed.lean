import Blanc.Uniswap.V4.Review.FeeAccrualProposed

/-!
# Uniswap v4: the fees a position collects (a draft for the user's review)

A follow-up to the fee accrual headline (`FeeAccrualProposed.lean`), drafted on 2026-12-04 after
an independent review of that statement. Nothing here is frozen, and the statement in section 4
is a **statement only**.

## Why a second statement

The fee accrual headline is about a counter: the growth one unit of liquidity earns inside a
range. It does not say what a liquidity provider is paid. The manager works that out each time
the position is changed by a liquidity call:

  fees = liquidity before the call × growth inside the range since the last call ÷ 2^128,

rounded down, and then it starts counting afresh. Because of the rounding, the total a provider
collects depends on when they collect: two credits of half a unit of growth each pay 1 if
collected together and 0 if collected one at a time. So the provider's statement is about each
liquidity call, not about a stretch of time.

## What it says

Take a position and a side (one of the pool's two currencies), and follow the history from a
block's end at which the manager is fresh. At every liquidity call on the position, the fees the
manager counts for it on that side are exactly the position's liquidity before the call, times
the growth credited in its range since its previous liquidity call, over `2^128`, rounded down.

"Since its previous liquidity call" needs the calls in the order they took effect, which is not
the order they started in: a swap made inside a liquidity call's before-callback takes effect
before that liquidity call does. Section 1 puts the calls in that order.

## What it does not say

* What the caller ends up with. The manager reports these fees and adds them to what the call
  credits its caller, but a hook with the right permissions may take part of that credit. What a
  provider is finally paid is the withdrawal statement's subject.
* That a position's liquidity or its last collection can be changed only by its owner. That is
  integrity. This statement is about the liquidity calls that did happen.

## No premise about the position

The statement does not ask that the position hold liquidity or that its ticks be in order. If the
position holds no liquidity before a call, both sides of the equation are zero. If it does, it has
held it since its previous call, so its two ticks stayed initialised and its ticks are in order.
The proof owes that case split; the reader is asked for nothing.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4

/-! ## 1. Calls in the order they took effect -/

/-- `modifyLiquidity`'s selector. -/
def selModifyLiquidity : Nat :=
  selector ("modifyLiquidity(" ++ keySig ++ ",(int24,int24,int256,bytes32),bytes)")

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

/-- Whether a call's code first called its before-callback. -/
def startsWithCallback (made : Call) (inside : List Item) : Bool :=
  match beforeSelOf made with
  | some sel => (beforeCallback inside sel).isSome
  | none => false

mutual

/-- **The calls of one item, in the order they took effect.** A call takes effect when its code
starts, except that a call which first makes its before-callback takes effect when that callback
returns: the manager reads and updates the pool only then. Instructions are left out. -/
def itemInEffectOrder : Item → List Item
  | .step _ => []
  | .call made inside after =>
    if startsWithCallback made inside then afterFirstCall (.call made inside after) inside
    else .call made inside after :: listInEffectOrder inside

/-- The calls of a list whose first call is a before-callback, with their `owner` (the call that
made them) placed after that callback and what it did. -/
def afterFirstCall (owner : Item) : List Item → List Item
  | [] => [owner]
  | .step _ :: rest => afterFirstCall owner rest
  | .call made inside after :: rest =>
    itemInEffectOrder (.call made inside after) ++ owner :: listInEffectOrder rest

/-- The calls of a list of items, in the order they took effect. -/
def listInEffectOrder : List Item → List Item
  | [] => []
  | item :: rest => itemInEffectOrder item ++ listInEffectOrder rest

end

/-! ## 2. What happens to a position's fees -/

/-- **The position a liquidity call names**: the calldata's pool key, the caller as owner, the
two ticks and the salt. -/
def positionNamed (made : Call) : Pos :=
  let cd := made.message.context.calldata
  ⟨calldataKey cd 0, made.message.context.caller, TickIndex.ofInt (bits (calldataWord cd 5) 0 24),
    TickIndex.ofInt (bits (calldataWord cd 6) 0 24), Nat.toU256 (calldataWord cd 8)⟩

/-- **A liquidity call on a position, as it took effect.** -/
structure Collection where
  /-- The position's recorded liquidity where the call read the pool, before its change. -/
  liquidityBefore : Nat
  /-- The fees the call reports for the position on the side: the side's part of the second
  value `modifyLiquidity` returns (`feesAccrued`). -/
  feesReported : Int

/-- **One thing that happened to a position's fees.** -/
inductive FeeEvent where
  /-- A swap or a donation in the position's pool made these credits on the side. -/
  | earned (credits : List Blanc.CL.StepCredit)
  /-- A liquidity call on the position. -/
  | collected (collection : Collection)

/-- **What one call is to a position's fees on a side**: a successful `modifyLiquidity` to the
manager naming the position is a collection; any other item is the credits it makes in the
position's pool on the side (none, unless it is a swap or a donation there). An outcome, as the
credits are. -/
def feeEvent (x : Pos) (side : Side) : Item → Blanc.CL.Outcome FeeEvent
  | .step before => (itemCredits x.key side (.step before)).map .earned
  | .call made inside after =>
    let cd := made.message.context.calldata
    if RunsAs manager made.message.context = true ∧ made.ranCode = true ∧
        succeeded made.result = true ∧ calldataSelector cd = selModifyLiquidity ∧
        positionNamed made = x then
      match replyBytes? made.result with
      | none => .revert
      | some out =>
        let readIn := poolReadIn made inside
          (if 0 < Blanc.CL.wrapI 256 (calldataWord cd 7) then selBeforeAdd else selBeforeRemove)
        .ok (.collected ⟨positionLiquidity readIn x, balanceDeltaPart (replyWord out 1) side.idx⟩)
    else (itemCredits x.key side (.call made inside after)).map .earned

/-- Outcomes in order, as one list: the first that is not `ok` decides. -/
def allOk {α : Type} : List (Blanc.CL.Outcome α) → Blanc.CL.Outcome (List α)
  | [] => .ok []
  | .ok a :: rest => (allOk rest).map (a :: ·)
  | .revert :: _ => .revert
  | .outOfFuel :: _ => .outOfFuel

/-- **What happened to a position's fees on a side after block `k`**, in the order it took
effect: every credit in its pool and every liquidity call on it, to the end of the history. -/
def feeTimeline (hist : History) (x : Pos) (side : Side) (k : Nat) :
    Blanc.CL.Outcome (List FeeEvent) :=
  -- The blocks after block `k`, in order, to the end of the history.
  let blocksAfter := hist.runs.drop (k + 1)
  -- What those blocks did: their top-level calls, one block after another. Each call holds,
  -- nested inside it, what its code did.
  let topLevelCalls := blocksAfter.flatMap fun block => blockDid block
  -- Every call, the nested ones included, in the order they took effect.
  let callsInEffectOrder := listInEffectOrder topLevelCalls
  -- What each call is to the position's fees on this side: credits earned, or a collection.
  -- Each is an outcome, since working out a swap's credits can fail.
  let events := callsInEffectOrder.map (feeEvent x side)
  -- One outcome for the whole list: `ok` with every event if each one is `ok`; otherwise the
  -- first that is not.
  allOk events

/-! ## 3. Each collection with what was earned before it -/

/-- **Each collection, with the growth credited in the position's range since the one before**
(since the start, for the first). Going along the events, the growth of the credits earned in the
range is added up, wrapping as the contract's counter does; a collection takes the sum so far and
starts it again from zero. -/
def collectionsWithGrowth (x : Pos) : U256 → List FeeEvent → List (Collection × U256)
  | _, [] => []
  | growth, .earned credits :: rest =>
    collectionsWithGrowth x (growth + totalGrowth (credits.filter (isInRange x))) rest
  | growth, .collected collection :: rest => (collection, growth) :: collectionsWithGrowth x 0 rest

/-! ## 4. The statement -/

/-- **Uniswap v4: the fees a position collects.** In every history under the manager's forks at
the end of whose block `k` the manager is fresh, for every position and side: if the position's
storage slots do not collide, then what happened to its fees after block `k` is an outcome
`ok events`, and at every liquidity call on the position

  the fees reported = liquidity before the call × growth since its previous call ÷ 2^128,

rounded down, where the growth is what was credited in the position's range in between.

No premise is made about any token, any hook, any caller, or the position itself.

How each premise is accepted:

* `UnderManagerForks hist`: anyone can check it (a block's fork follows from its timestamp).
* `FreshAtBlockEnd hist k`: anyone can check it (an account proof against the block's header).
* `NoSlotCollision`: virtually certain (it fails only if two of the hashes land within 8 slots
  of each other or of an end of the slot space).

**Statement only**: see the file header. -/
def v4_fees_collected_headline : Prop :=
  ∀ (hist : History), UnderManagerForks hist →
    ∀ (x : Pos) (side : Side) (k : Nat),
      FreshAtBlockEnd hist k →
      NoSlotCollision hist x.readPre.toFinset →
      ∃ events, feeTimeline hist x side k = .ok events ∧
        ∀ collection growth, (collection, growth) ∈ collectionsWithGrowth x 0 events →
          collection.feesReported = (collection.liquidityBefore * growth.toNat / 2 ^ 128 : Nat)

end Blanc.V4.Headline

/-! ## The machine check of the surface -/

#assert_surface_clean Blanc.V4.Headline.v4_fees_collected_headline
#assurance_surface Blanc.V4.Headline.v4_fees_collected_headline

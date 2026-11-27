import Blanc.Uniswap.V4.Ledger

/-!
# Fee accrual (F11), as a statement

Between two observed places of a history, the fee growth inside a range of a pool, on side `i`,
rises by exactly the sum, modulo `2^256`, of what was credited between them while the pool's
stored tick was in the range, and by nothing else.

**The credits** are defined from the arithmetic specification (C1) and from places in the
history, never from the counters:

* for each **kept swap** on the pool that pays in on side `i` (a frame of the manager, kept, whose
  calldata selects `swap`, on a key with the pool's id; `zeroForOne` pays in on side 0): the step
  credits `Blanc.CL.swapCredits` gives for the pool as the swap's before-callback left it (the
  world at its **update place**) with the amount and the LP-fee override that callback set
  (`Blanc.CL.beforeSwapAmount`, `Blanc.CL.beforeSwapFeeOverride`, read from its reply), each
  credit carrying the stored tick its step starts in;
* for each **kept donation** to the pool: `Blanc.CL.donateCredit` at the stored tick, from the
  pool at its update place.

A swap's or donation's **update place** is the return boundary of its before-callback when the
frame's first call is that callback, and otherwise the point after the frame's entry. No observed
place lies between the update place and the update: the manager calls nothing in between. Each
kept swap or donation counts once, one made inside another's callback included. The credits are an
outcome (`Blanc.CL.Outcome`): a revert or exhausted fuel in any of them makes the outcome not `ok`,
and the statement then fails; running out is never read as no credits.

**The outcome is carried explicitly**: the conclusion asserts that the credits are `ok cs` and
says what `cs` does. The statement therefore assumes nothing about the fuel, and is right
whichever way the fuel lemma lands; what it leaves owed to its proof is that every kept swap's
computation ends `ok` (the swap fuel suffices, for a tick spacing of at least 1, and a kept swap
does not revert in the specification). Each step credit is keyed by the stored tick at the
step's **start** (`Blanc.CL.StepCredit.tick`, `⟨s.tick, growth⟩` in `swapStep`), as the
contract's growth-inside reading requires.

**Tick spacing.** The closure reaches `TickBitmap.compress` through `swapCredits`, with the
spacing of the statement's `key`. The statement does not assume a spacing of at least 1; a proof
derives it for every key that has a kept swap or donation (`initialize` refuses a spacing below 1
and `swap` and `donate` refuse a pool that is not initialised; the calldata key equals `key` under
the hash premise, since their ids agree), so neither behaviour of `compress` at spacing 0 matters.
-/

namespace Blanc.V4

open Jaune

/-- A credit to one side of a pool: the place of its update, the stored tick it is earned in, and
the growth it adds. -/
structure Credit where
  place : Nat
  tick : Int
  growth : Nat

/-- The positions after `j` that lie in the frame entered at `j` (the visit at `j` has path `π`):
the maximal run of points whose frame path extends `π`. -/
def frameWindow (pts : List Point) (j : Nat) (π : List Nat) : List (Point × Nat) :=
  ((pts.zipIdx).drop (j + 1)).takeWhile fun (pt, _) =>
    match pt.path with
    | some π' => π.isPrefixOf π'
    | none => false

/-- The frame's first call site (a visit at path `π` whose step spawns), with its position. -/
def firstCall (pts : List Point) (j : Nat) (π : List Nat) : Option (Point × Nat) :=
  (frameWindow pts j π).find? fun (pt, _) =>
    match pt.visit with
    | some v => v.path == π && (spawnOf v).isSome
    | none => false

/-- The position the call sited at `k` (at path `π`) returns to: its return boundary, or the next
point when the child finished at entry. -/
def returnPlace (pts : List Point) (j : Nat) (π : List Nat) (k : Nat) (sp : Spawn) : Nat :=
  if sp.atEntry then k + 1
  else
    match ((frameWindow pts j π).filter fun (_, k') => k < k').find? fun (pt, _) =>
        pt.closes && pt.path == some π with
    | some (_, k') => k'
    | none => k + 1

/-- The before-callback of the frame entered at `j`, if its first call selects `sel`: its spawn
and its return place. -/
def beforeCallback (pts : List Point) (j : Nat) (π : List Nat) (sel : Nat) : Option (Spawn × Nat) :=
  match firstCall pts j π with
  | some (pt, k) =>
    match pt.visit.bind spawnOf with
    | some sp =>
      if calldataSelector sp.child.message.context.calldata = sel then some (sp, returnPlace pts j π k sp)
      else none
    | none => none
  | none => none

/-- The update place of the frame entered at `j`. -/
def updatePlace (pts : List Point) (j : Nat) (π : List Nat) (sel : Nat) : Nat :=
  match beforeCallback pts j π sel with
  | some (_, u) => u
  | none => j + 1

/-- The world at a position (the last point's, past the end). -/
def worldAt (pts : List Point) (k : Nat) : World :=
  match pts[k]? with
  | some pt => pt.world
  | none => (pts.getLast?.map Point.world).getD (stateWorld .empty)

/-- The reply bytes of a successful call. -/
def replyBytes? : Except Fault Frame.Result → Option Bytes
  | .ok (.success out ..) => some out
  | _ => none

/-- The effective swap parameters of a swap frame with calldata `cd` on key `k`, given its
before-callback (if made): the amount after `Hooks.beforeSwap` (the hook's specified delta is
applied only when the hook has `BEFORE_SWAP_RETURNS_DELTA_FLAG`), and the LP-fee override (read
only for a dynamic-fee pool). A reply that is not a success leaves none (the frame then reverts). -/
def swapParams (cd : Bytes) (k : PoolKey) (before : Option Spawn) : Option Blanc.CL.SwapParams :=
  let zeroForOne := calldataWord cd 5 ≠ 0
  let amount := Blanc.CL.wrapI 256 (calldataWord cd 6)
  let limit := bits (calldataWord cd 7) 0 160
  match before with
  | none => some ⟨amount, zeroForOne, limit, 0⟩
  | some sp =>
    match replyBytes? sp.result with
    | none => none
    | some out =>
      let specified := Blanc.CL.wrapI 128 (bits (replyWord out 1) 128 128)
      let amount' := if hookHas k.hooks beforeSwapReturnsDeltaBit then
          Blanc.CL.beforeSwapAmount amount specified else some amount
      amount'.map fun a => ⟨a, zeroForOne, limit, Blanc.CL.beforeSwapFeeOverride k.fee (replyWord out 2)⟩

/-- The credits to side `i` of the frame entered at `j` with visit `v`, when it is a kept swap or
donation on the pool with key `key`; `ok []` for any other frame. -/
def frameCredits (pts : List Point) (key : PoolKey) (i : Fin 2) (j : Nat) (pt : Point) :
    Blanc.CL.Outcome (List Credit) :=
  match pt.visit with
  | none => .ok []
  | some v =>
    let ctx := v.node.start.context
    let cd := ctx.calldata
    let k := calldataKey cd 0
    if v.frameStart = true ∧ v.kept = true ∧ pt.rootCommits = true ∧ InManager ctx = true ∧ k.id = key.id then
      if calldataSelector cd = selSwap then
        let before := (beforeCallback pts j v.path selBeforeSwap).map (·.1)
        let u := updatePlace pts j v.path selBeforeSwap
        let side : Fin 2 := if calldataWord cd 5 ≠ 0 then 0 else 1
        if side ≠ i then .ok []
        else match swapParams cd key before with
          | none => .revert
          | some q =>
            (Blanc.CL.swapCredits (poolView (worldAt pts u) key) q).map fun cs =>
              cs.map fun c => ⟨u, c.tick, c.growth⟩
      else if calldataSelector cd = selDonate then
        let u := updatePlace pts j v.path selBeforeDonate
        match Blanc.CL.donateCredit (poolView (worldAt pts u) key) (calldataWord cd 5) (calldataWord cd 6) i with
        | some c => .ok [⟨u, c.tick, c.growth⟩]
        | none => .revert
      else .ok []
    else .ok []

/-- Sequence outcomes in order; the first that is not `ok` decides. -/
def seqOutcomes : List (Blanc.CL.Outcome (List Credit)) → Blanc.CL.Outcome (List Credit)
  | [] => .ok []
  | o :: os =>
    match o with
    | .ok cs => (seqOutcomes os).map (cs ++ ·)
    | .revert => .revert
    | .outOfFuel => .outOfFuel

/-- **The credits** of a history to side `i` of the pool with key `key`, from the frames entered
from `p` to `q`, in order. -/
def History.credits (tr : History) (key : PoolKey) (i : Fin 2) (p q : tr.Place) :
    Blanc.CL.Outcome (List Credit) :=
  seqOutcomes (((tr.points.zipIdx).filter fun (_, j) => p.val ≤ j ∧ j ≤ q.val).map fun (pt, j) =>
    frameCredits tr.points key i j pt)

/-- The two ticks of the range are initialised (gross liquidity positive) at every place from `r₁`
to `r₂`, so neither is cleared and initialised again in between. -/
def History.TicksInitialisedBetween (tr : History) (key : PoolKey) (lo hi : Int) (r₁ r₂ : tr.Place) :
    Prop :=
  ∀ r : tr.Place, r₁ ≤ r → r ≤ r₂ →
    0 < (tickInfo (tr.world r) key lo).liquidityGross ∧ 0 < (tickInfo (tr.world r) key hi).liquidityGross

/-- **F11, v4 fee accrual** (`v4_fees_accrue`). For every history, pool key, range `lo < hi`, side
`i`, rooted place `p`, and observed places `r₁ ≤ r₂` at or after `p`: if the two ticks are
initialised at every place from `r₁` to `r₂`, and the words the manager hashes from `p` to `r₂`
(every tick and bitmap word a swap visits among them), the pool's id and base, and the two ticks'
records are hash-separated, then the credits from `p` to `r₂` are an outcome `ok cs`, and

  growth inside `[lo, hi)` at `r₂`
    = growth inside at `r₁` + the growth of each credit placed strictly between `r₁` and `r₂`
      at a stored tick in `[lo, hi)`,   modulo `2^256`.

No token premise and no ether premise: the counters are the manager's own books. -/
def v4_fees_accrue : Prop :=
  ∀ (tr : History) (key : PoolKey) (lo hi : Int) (i : Fin 2) (p r₁ r₂ : tr.Place),
    tr.Rooted p → p ≤ r₁ → r₁ ≤ r₂ → tr.Observed r₁ → tr.Observed r₂ → lo < hi →
    tr.TicksInitialisedBetween key lo hi r₁ r₂ →
    tr.SlotsApart p r₂ [key.idPre, poolPre key, tickPre key lo, tickPre key hi] →
    ∃ cs, tr.credits key i p r₂ = .ok cs ∧
      feeGrowthInside (tr.world r₂) key i lo hi =
        (feeGrowthInside (tr.world r₁) key i lo hi +
          ((cs.filter fun c => decide (r₁.val < c.place ∧ c.place < r₂.val ∧ lo ≤ c.tick ∧ c.tick < hi)).map
            (·.growth)).sum) % 2 ^ 256

end Blanc.V4

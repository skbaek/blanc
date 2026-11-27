import Blanc.Uniswap.V4.Ledger
import Blanc.CL.SwapFuel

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
kept swap or donation counts once, one made inside another's callback included. Only the swaps
and donations whose update place lies strictly between the two endpoints are computed (review
finding D). The credits are an outcome (`Blanc.CL.Outcome`): a revert or exhausted fuel in any of them makes the outcome not `ok`,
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

/-- The update place of the frame entered at `j` with visit `v`: its swap's or donation's (by the
calldata's selector), and the point after the entry for any other frame. -/
def frameUpdate (pts : List Point) (j : Nat) (v : Frame.Run.Visit) : Nat :=
  let cd := v.node.start.context.calldata
  if calldataSelector cd = selSwap then updatePlace pts j v.path selBeforeSwap
  else if calldataSelector cd = selDonate then updatePlace pts j v.path selBeforeDonate
  else j + 1

/-- The frame entered at position `j` updates strictly between the positions `a` and `b`. -/
def UpdatesBetween (pts : List Point) (a b j : Nat) (pt : Point) : Prop :=
  match pt.visit with
  | some v => a < frameUpdate pts j v ∧ frameUpdate pts j v < b
  | none => False

instance (pts : List Point) (a b j : Nat) (pt : Point) : Decidable (UpdatesBetween pts a b j pt) := by
  unfold UpdatesBetween; split <;> infer_instance

/-- **The credits** of a history to side `i` of the pool with key `key` between `r₁` and `r₂`: of
the frames entered at or after `p` whose update place lies strictly between `r₁` and `r₂`, in
order (finding D: only the frames the equation uses, so the hash premise up to `r₂` covers every
word their computation reads; a frame entered at or after `r₂`, or updating after it, is not
here). A frame entered before `r₁` that updates after it is here. No manager frame is open at a
rooted `p`, so every swap or donation that updates after `p` is entered after it. -/
def History.credits (tr : History) (key : PoolKey) (i : Fin 2) (p r₁ r₂ : tr.Place) :
    Blanc.CL.Outcome (List Credit) :=
  seqOutcomes (((tr.points.zipIdx).filter fun (pt, j) =>
      decide (p.val ≤ j) && decide (UpdatesBetween tr.points r₁.val r₂.val j pt)).map fun (pt, j) =>
    frameCredits tr.points key i j pt)

/-- The two ticks of the range are initialised (gross liquidity positive) at every place from `r₁`
to `r₂` that is never undone (finding E: a place inside a frame or root that is later undone does
not bear on the books at `r₂`; its world is replaced by the undoing), so neither is cleared and
initialised again in between. -/
def History.TicksInitialisedBetween (tr : History) (key : PoolKey) (lo hi : Int) (r₁ r₂ : tr.Place) :
    Prop :=
  ∀ r : tr.Place, r₁ ≤ r → r ≤ r₂ → (tr.pt r).kept = true →
    0 < (tickInfo (tr.world r) key lo).liquidityGross ∧ 0 < (tickInfo (tr.world r) key hi).liquidityGross

/-- **F11, v4 fee accrual** (`v4_fees_accrue`). For every history, pool key in the contract's
widths, range `lo < hi` of `int24` ticks, side `i`, rooted place `p` ("the manager has just been
deployed and nothing has used it yet"), and observed places `r₁ ≤ r₂` at or after `p`: if the two
ticks are initialised at every never-undone place from `r₁` to `r₂`, and the words the manager
hashes from `p` to `r₂` (every tick and bitmap word a swap visits among them), the pool's id and
base, and the two ticks' records are hash-separated, then the credits of the swaps and donations
that update strictly between `r₁` and `r₂` are an outcome `ok cs`, and

  growth inside `[lo, hi)` at `r₂`
    = growth inside at `r₁` + the growth of each credit at a stored tick in `[lo, hi)`,
      modulo `2^256`.

No token premise and no ether premise: the counters are the manager's own books. -/
def v4_fees_accrue : Prop :=
  ∀ (tr : History) (key : PoolKey) (lo hi : Int) (i : Fin 2) (p r₁ r₂ : tr.Place),
    tr.Rooted p → p ≤ r₁ → r₁ ≤ r₂ → tr.Observed r₁ → tr.Observed r₂ →
    key.InRange → IsTick lo → IsTick hi → lo < hi →
    tr.TicksInitialisedBetween key lo hi r₁ r₂ →
    tr.SlotsApart p r₂ [key.idPre, poolPre key, tickPre key lo, tickPre key hi] →
    ∃ cs, tr.credits key i p r₁ r₂ = .ok cs ∧
      feeGrowthInside (tr.world r₂) key i lo hi =
        (feeGrowthInside (tr.world r₁) key i lo hi +
          ((cs.filter fun c => decide (lo ≤ c.tick ∧ c.tick < hi)).map (·.growth)).sum) % 2 ^ 256

/-! ### What the arithmetic already gives about the outcome (finding D)

`Blanc.CL.swap_ne_outOfFuel` (C1 close 3) excludes running out of fuel for a swap whose view has a
tick spacing in `[1, 32767]`, a stored tick in `[MIN_TICK − 1, MAX_TICK]`, an `int256` amount and
a valid fee. The amount is an `int256` for every swap the statement computes (proved below); the
spacing, the stored tick and the fee are facts about the stored words at the update place, owed by
the proof from the manager's invariants (`initialize` refuses a spacing outside `[1, 32767]`, the
stored tick stays in range, the stored and overriding fees are validated). What remains owed beyond
them is that a kept swap or donation does not `revert` in the specification: the refinement. -/

/-- `wrapI n` lands in `intN`. -/
theorem wrapI_inI {n : Nat} (hn : 0 < n) (x : Int) : Blanc.CL.InI n (Blanc.CL.wrapI n x) := by
  unfold Blanc.CL.wrapI Blanc.CL.InI
  have hpow : (2 : Int) ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    rw [pow_succ]; ring
  rw [hpow]
  have hq : (0 : Int) < 2 ^ (n - 1) := pow_pos (by norm_num only) _
  have h0 : 0 ≤ x % (2 * 2 ^ (n - 1)) := Int.emod_nonneg _ (by omega)
  have h1 : x % (2 * 2 ^ (n - 1)) < 2 * 2 ^ (n - 1) := Int.emod_lt_of_pos _ (by omega)
  split <;> omega

theorem ite_none_some {c : Prop} [Decidable c] {x a : Int}
    (h : (if c then none else some x) = some a) : a = x := by
  split at h
  · cases h
  · exact (Option.some.inj h).symm

/-- A before-callback's delta keeps an `int256` amount an `int256` (the sum is checked). -/
theorem beforeSwapAmount_inI {x d a : Int} (hx : Blanc.CL.InI 256 x)
    (ha : Blanc.CL.beforeSwapAmount x d = some a) : Blanc.CL.InI 256 a := by
  unfold Blanc.CL.beforeSwapAmount at ha
  by_cases h0 : d = 0
  · rw [if_pos h0] at ha; rw [← Option.some.inj ha]; exact hx
  · rw [if_neg h0] at ha
    unfold Blanc.CL.checkedI at ha
    generalize x + d = S at ha
    by_cases hin : Blanc.CL.InI 256 S
    · rw [if_pos hin] at ha
      simp only at ha
      rw [ite_none_some ha]; exact hin
    · rw [if_neg hin] at ha; cases ha

/-- Every swap the statement computes has an `int256` amount: the calldata word read as an
`int256`, and after a before-callback's delta, the checked sum. -/
theorem swapParams_amount_inI {cd : Bytes} {k : PoolKey} {before : Option Spawn}
    {q : Blanc.CL.SwapParams} (h : swapParams cd k before = some q) :
    Blanc.CL.InI 256 q.amountSpecified := by
  have hw := wrapI_inI (n := 256) (by norm_num) (calldataWord cd 6)
  rcases before with _ | sp
  · simp only [swapParams, Option.some.injEq] at h
    rw [← h]; dsimp only; exact hw
  · simp only [swapParams] at h
    rcases hr : replyBytes? sp.result with _ | out
    · simp [hr] at h
    · simp only [hr] at h
      obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp h
      have hq : q.amountSpecified = a := by rw [← he]
      rw [hq]
      by_cases hh : hookHas k.hooks beforeSwapReturnsDeltaBit = true
      · rw [if_pos hh] at ha; exact beforeSwapAmount_inI hw ha
      · rw [if_neg hh] at ha; rw [← Option.some.inj ha]; exact hw

/-- A swap whose view meets `swap_ne_outOfFuel`'s conditions has credits that are not
`outOfFuel`. -/
theorem swapCredits_ne_outOfFuel {v : Blanc.CL.PoolView} {q : Blanc.CL.SwapParams}
    (hs1 : 1 ≤ v.tickSpacing) (hs2 : v.tickSpacing ≤ 32767)
    (ht1 : -887273 ≤ v.tick) (ht2 : v.tick ≤ 887272)
    (ha1 : -2 ^ 255 ≤ q.amountSpecified) (ha2 : q.amountSpecified < 2 ^ 255)
    (hfee : ∀ pf lp sf, Blanc.CL.swapFees v.protocolFee q.zeroForOne v.lpFee q.lpFeeOverride
      = some (pf, lp, sf) → sf ≤ Blanc.CL.SwapMath.maxSwapFee) :
    Blanc.CL.swapCredits v q ≠ .outOfFuel := by
  have h := Blanc.CL.swap_ne_outOfFuel hs1 hs2 ht1 ht2 ha1 ha2 hfee
  unfold Blanc.CL.swapCredits
  cases e : Blanc.CL.swap v q <;> simp_all [Blanc.CL.Outcome.map]

end Blanc.V4

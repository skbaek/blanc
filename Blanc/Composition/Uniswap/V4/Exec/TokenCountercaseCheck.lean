import Blanc.Composition.Uniswap.V4.Exec.WithdrawalCheck
import Blanc.Composition.Uniswap.V4.Headline.TokenTheorems

/-!
# Decided checks of the token statements' definitions, for the second review's countercases 6 and 7

The second review of 2026-12-10 (`reports/v4-second-review-verdict-20261210.md`, §6 and §7) found
two defects in the token statements. The repaired statements are in `Headline/TokenTheorems.lean`
and `Headline/SolvencyByRules.lean`. This module gives the Boolean checks that
`Exec/WitnessTokenCountercase.lean` evaluates on executed runs, each proved equal to the definition
it checks (`…_iff`). Nothing here is about the code of WETH or USDC: each check reads a trace.

* `debitOkB`, `rule2OnB`: rule 2 of the seven (`FallsOnlyInUse`, `SolvencyByRules.lean`), for one
  change of world and for the changes along a list of items (the rule-2 part of `RulesOver`).
  `TokenBehaves` is not checked as a whole: its history parts (`KeepsRulesToCall`, `BelowLimit`'s
  liquidity calls, `TokenPaysOut`) need a history with blocks, which the countercase does not build.
* `UsdcInOrderAt`, `KeepsUsdcInOrderAt`, `inOrderAtB`, `keepsInOrderAtB`: a local copy of
  `KeepsUsdcInOrder` (`UsdcInOrder` in `ad0c712f8^1`) with the implementation and the admin as
  parameters. The copy is for the stand-in proxy, whose implementation is not `usdcImpl`, so the
  real named wiring cannot be the one tested; the copy tests the same thing, that the two ends of a
  call that runs as USDC agree on the wiring.
* `NonceSilentAt`, `nonceSilentB`: the nonce part of `UsdcAdminSilent` (`Headline/TokenTheorems.lean`),
  which the countercase can read on a run. Its block part (`PlainAtBlockEnd` and the index
  `freshAt`) needs blocks in the history and is not checked.
-/

namespace Blanc.V4.Witness.TokenCountercase

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline Blanc.V4.Witness.Withdrawal

/-! ### Rule 2 of the seven: `FallsOnlyInUse` -/

/-- The use a change of world may name, for a debit: the manager sent the call that made it, or a
spender the manager had an allowance for in the world before the change. -/
def useOkB (B : RuleBook) (move : Move) : Option Call → Bool
  | none => false
  | some made => decide (sentBy made = manager) || decide (0 < B.allowance move.before manager (sentBy made))

/-- `FallsOnlyInUse`, decided for one change of world. -/
def debitOkB (B : RuleBook) (move : Move) : Bool :=
  if B.token.balance move.after manager < B.token.balance move.before manager then
    useOkB B move move.use
  else true

theorem useOkB_iff (B : RuleBook) (move : Move) (u : Option Call) :
    useOkB B move u = true ↔ ∃ made, u = some made ∧
      (sentBy made = manager ∨ 0 < B.allowance move.before manager (sentBy made)) := by
  cases u with
  | none =>
    constructor
    · intro h
      exact Bool.noConfusion h
    · rintro ⟨made, h, _⟩
      cases h
  | some made =>
    constructor
    · intro h
      refine ⟨made, rfl, ?_⟩
      unfold useOkB at h
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      exact h
    · rintro ⟨m, hm, h⟩
      cases hm
      unfold useOkB
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact h

theorem debitOkB_iff (B : RuleBook) (move : Move) :
    debitOkB B move = true ↔ FallsOnlyInUse B move := by
  unfold debitOkB FallsOnlyInUse
  by_cases hP : B.token.balance move.after manager < B.token.balance move.before manager
  · rw [if_pos hP]
    rw [useOkB_iff]
    constructor
    · intro h _
      exact h
    · intro h
      exact h hP
  · rw [if_neg hP]
    constructor
    · intro _ h
      exact absurd h hP
    · intro _
      rfl

/-- Rule 2 over the changes of world along `items` from `start` to `finish`, decided: the
rule-2 part of `RulesOver` (`debitBy`). -/
def rule2OnB (B : RuleBook) (start : World) (items : List Item) (finish : World) : Bool :=
  (movesOver B.token.addr start items finish).all (debitOkB B)

theorem rule2OnB_iff (B : RuleBook) (start : World) (items : List Item) (finish : World) :
    rule2OnB B start items finish = true ↔
      ∀ move ∈ movesOver B.token.addr start items finish, FallsOnlyInUse B move := by
  unfold rule2OnB
  rw [List.all_eq_true]
  constructor
  · intro h move hm
    exact (debitOkB_iff B move).mp (h move hm)
  · intro h move hm
    exact (debitOkB_iff B move).mpr (h move hm)

/-! ### The local copy of `KeepsUsdcInOrder` (as at `ad0c712f8^1`) -/

/-- **`UsdcInOrder` as it was at `ad0c712f8^1`, with the wiring as a parameter**: the proxy's
implementation slot holds `impl` and its admin slot `admin`; open for a payment to `r`; supply below
`2^127`. -/
def UsdcInOrderAt (impl admin : Address) (w : World) (r : Address) : Prop :=
  sload usdc w usdcImplSlot = impl.toNat ∧ sload usdc w usdcAdminSlot = admin.toNat ∧
    UsdcOpen w r ∧ sload usdc w 11 < 2 ^ 127

/-- **`KeepsUsdcInOrder` as it was at `ad0c712f8^1`**, with the wiring as a parameter: every call
running as USDC that starts in order ends in order. -/
def KeepsUsdcInOrderAt (impl admin : Address) (r : Address) (items : List Item) : Prop :=
  ∀ made inside after, Item.call made inside after ∈ everywhere items →
    RunsAs usdc made.message.context = true → UsdcInOrderAt impl admin made.start r →
      UsdcInOrderAt impl admin after r

/-- `UsdcInOrderAt`, decided. -/
def inOrderAtB (impl admin : Address) (w : World) (r : Address) : Bool :=
  decide (sload usdc w usdcImplSlot = impl.toNat) && decide (sload usdc w usdcAdminSlot = admin.toNat) &&
    decide (sload usdc w 1 / 2 ^ 160 % 2 ^ 8 = 0) && decide (usdcWord w manager < 2 ^ 255) &&
    decide (usdcWord w r < 2 ^ 255) && decide (sload usdc w 11 < 2 ^ 127)

theorem inOrderAtB_iff (impl admin : Address) (w : World) (r : Address) :
    inOrderAtB impl admin w r = true ↔ UsdcInOrderAt impl admin w r := by
  unfold inOrderAtB UsdcInOrderAt UsdcOpen
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- A Boolean fact about three Booleans: `!a || !b || c` is the implication `a → b → c`. -/
theorem boolImp_iff (a b c : Bool) :
    ((!a || !b) || c) = true ↔ (a = true → b = true → c = true) := by
  cases a <;> cases b <;> cases c <;> decide

/-- One item of the old statement, decided: a call that runs as USDC and starts in order ends in
order; any other item is trivially fine. -/
def itemInOrderB (impl admin : Address) (r : Address) : Item → Bool
  | .call made _ after =>
    ((!RunsAs usdc made.message.context || !inOrderAtB impl admin made.start r) ||
      inOrderAtB impl admin after r)
  | .step _ => true

/-- `KeepsUsdcInOrderAt`, decided over the calls of a list of items. -/
def keepsInOrderAtB (impl admin : Address) (r : Address) (items : List Item) : Bool :=
  (everywhere items).all (itemInOrderB impl admin r)

theorem keepsInOrderAtB_iff (impl admin : Address) (r : Address) (items : List Item) :
    keepsInOrderAtB impl admin r items = true ↔ KeepsUsdcInOrderAt impl admin r items := by
  unfold keepsInOrderAtB KeepsUsdcInOrderAt
  rw [List.all_eq_true]
  constructor
  · intro h made inside after hmem hrun hstart
    have hi := h _ hmem
    unfold itemInOrderB at hi
    exact (inOrderAtB_iff impl admin after r).mp
      ((boolImp_iff _ _ _).mp hi hrun ((inOrderAtB_iff impl admin made.start r).mpr hstart))
  · intro h x hx
    cases x with
    | step b => rfl
    | call made inside after =>
      unfold itemInOrderB
      apply (boolImp_iff _ _ _).mpr
      intro hrun hs
      exact (inOrderAtB_iff impl admin after r).mpr
        (h made inside after hx hrun ((inOrderAtB_iff impl admin made.start r).mp hs))

/-! ### The nonce part of `UsdcAdminSilent` -/

/-- **The admin's nonce where the call starts is its nonce in the base state** (the nonce part of
`UsdcAdminSilent`, with the base state the history's state at the reading's end). -/
def NonceSilentAt (a : Address) (start : World) (base : State) : Prop :=
  (start.state.get a).nonce = (base.get a).nonce

/-- `NonceSilentAt`, decided. -/
def nonceSilentB (a : Address) (start : World) (base : State) : Bool :=
  decide ((start.state.get a).nonce = (base.get a).nonce)

theorem nonceSilentB_iff (a : Address) (start : World) (base : State) :
    nonceSilentB a start base = true ↔ NonceSilentAt a start base := by
  unfold nonceSilentB NonceSilentAt
  simp only [decide_eq_true_eq]

end Blanc.V4.Witness.TokenCountercase

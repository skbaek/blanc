import Blanc.Composition.Uniswap.V4.Exec.WithdrawalCheck
import Blanc.Composition.Uniswap.V4.Headline.WithdrawalVia

/-!
# Decided checks of the withdrawal drafts before and after the second review

The second review of 2026-12-10 (`reports/v4-second-review-20261210.md`, its points 1 and 5)
described two scenarios that make the drafts of that morning false. The drafts were repaired in
`ad0c712f8`. This module states the two definitions the review faulted as they were before that
commit (`ad0c712f8^1`), as local copies, and gives Boolean checks of the old and the repaired
definitions, each proved equal to its definition (`…_iff`). `Exec/WitnessCountercase.lean` runs
both scenarios on the deployed position manager in Jaune and evaluates these checks.

* `ReadyAtOld`: the call statement's `ReadyAt` (`Headline/WithdrawalCall.lean`) before the review.
  Its caller is any account that may act on the position (`Lp.ApprovedOrOwner`). The repaired
  `ReadyAt` asks that the caller own it, and that no frame of the manager is in progress; its
  check is `Exec/WithdrawalCheck.lean`'s `readyAtB` (`readyAtB_iff`).
* `RequestByOld`, `WithdrawnThroughOld`: the `ALMProxy` statement's conclusion
  (`Headline/WithdrawalVia.lean`) before the review, over the calls *tried* inside the outer call.
  `RequestByOld` is a copy of `RequestBy` as the review left it; on 2026-12-11 `RequestBy` was
  narrowed to the request with the stated bytes (`requestBy_iff_old`). The repaired
  `WithdrawnThrough` reads the calls kept through the outer call's return
  (`everywhere [outer.made.kept]`); its check is `withdrawnThroughB`. `IsPlainCallTo`, which
  `RequestByOld` uses, asks since 2026-12-11 that the call is a call, not a creation.

Nothing here is about the code of `ALMProxy`: `WithdrawnThrough` reads the trace of the outer call,
whatever code ran as the outer account.
-/

namespace Blanc.V4.Witness.Countercase

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline Blanc.V4.Witness.Withdrawal
open Blanc.V4.Witness.Additions (runsPosmB runsPosmB_iff)

/-! ### Countercase 1: `ReadyAt` before the review -/

/-- **`ReadyAt` as it was at `ad0c712f8^1`** (`Headline/WithdrawalCall.lean`): in world `w` the
position is as read, `caller` may act on it (its owner, the address approved for it, or an operator
of its owner), and both contracts are at rest. The old call statement read it at
`c.made.call.start` with `caller = sentBy c.made.call`. -/
def ReadyAtOld (w : World) (held : Holding) (caller : Address) : Prop :=
  HeldAs w.state held ∧ Lp.ApprovedOrOwner w caller held.t ∧ Locked w ∧ Lp.NoRequest w

/-- `ReadyAtOld`, decided. -/
def readyAtOldB (w : World) (held : Holding) (caller : Address) : Bool :=
  heldAsB w.state held && approvedOrOwnerB w caller held.t && lockedB w && noRequestB w

theorem readyAtOldB_iff (w : World) (held : Holding) (caller : Address) :
    readyAtOldB w held caller = true ↔ ReadyAtOld w held caller := by
  unfold readyAtOldB ReadyAtOld
  simp only [Bool.and_eq_true, heldAsB_iff, approvedOrOwnerB_iff, lockedB_iff, noRequestB_iff,
    and_assoc]

/-- The parts of the repaired `ReadyAt` (`readyAtB`), named, for the verdict lines. -/
def readyAtParts (c : CallTried) (held : Holding) (caller : Address) : List (String × Bool) :=
  [("1 HeldAs", heldAsB c.made.call.start.state held),
    ("2 SubscriberSetAt", subscriberSetAtB c.made.call.start.state held),
    ("3 caller owns", decide (caller = held.owner)),
    ("4 Locked", lockedB c.made.call.start), ("5 NoRequest", noRequestB c.made.call.start),
    ("6 NoFrameInProgress", noFrameInProgressB manager c)]

theorem readyAtB_eq_parts (c : CallTried) (held : Holding) (caller : Address) :
    readyAtB c held caller = (readyAtParts c held caller).all (·.2) := by
  unfold readyAtB readyAtParts
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc]

/-! ### Countercase 5: `WithdrawnThrough` before the review -/

/-- `IsPlainCallTo`, decided both ways (`Exec/WithdrawalCheck.lean` proves one direction). -/
theorem isPlainCallToB_iff (made : Call) (a : Address) :
    isPlainCallToB made a = true ↔ IsPlainCallTo made a := by
  unfold isPlainCallToB IsPlainCallTo GoesTo
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- **`RequestBy` as it was at `ad0c712f8^1`** (`Headline/WithdrawalVia.lean`): `inner` is one of
the calls tried inside `outer`, sent by `a`, a plain call to the position manager running its
code. The review left `RequestBy` as it was; on 2026-12-11 it was narrowed to the call carrying the
request for the position and the ask (`requestBy_iff_old`). -/
def RequestByOld (outer : CallTried) (a : Address) (inner : CallTried) : Prop :=
  inner ∈ callsTried outer.before outer.made.inside ∧ sentBy inner.made.call = a ∧
    IsPlainCallTo inner.made.call Posm.addr ∧ Lp.RunsPosm inner.made.call.message.context

/-- `RequestBy` is `RequestByOld` restricted to the call whose data is the request for the position
and the ask. -/
theorem requestBy_iff_old (outer : CallTried) (a : Address) (held : Holding) (ask : Ask)
    (inner : CallTried) :
    RequestBy outer a held ask inner ↔
      RequestByOld outer a inner ∧
        inner.made.call.message.context.calldata = requestOf held ask := by
  unfold RequestBy RequestByOld
  simp only [and_assoc]

/-- **`WithdrawnThrough` as it was at `ad0c712f8^1`** (`Headline/WithdrawalVia.lean`): the outer
call succeeds, and one of the calls tried inside it, by `a` to the position manager, makes the
withdrawal (`WithdrawnIn` on what that call kept). -/
def WithdrawnThroughOld (books : RuleBooks) (held : Holding) (ask : Ask) (outer : CallTried)
    (a : Address) : Prop :=
  succeeded outer.made.call.result = true ∧
    ∃ inner, RequestByOld outer a inner ∧
      WithdrawnIn books held ask inner.made.call.result inner.made.kept

/-- `WithdrawnThroughOld`, decided. -/
def withdrawnThroughOldB (books : RuleBooks) (held : Holding) (ask : Ask) (outer : CallTried)
    (a : Address) : Bool :=
  succeeded outer.made.call.result &&
    (callsTriedC outer.before outer.made.inside).any fun inner =>
      decide (sentBy inner.made.call = a) && isPlainCallToB inner.made.call Posm.addr &&
        runsPosmB inner.made.call.message.context &&
        withdrawnInB books held ask inner.made.call.result (keptC inner.made)

theorem withdrawnThroughOldB_iff (books : RuleBooks) (held : Holding) (ask : Ask)
    (outer : CallTried) (a : Address) :
    withdrawnThroughOldB books held ask outer a = true ↔
      WithdrawnThroughOld books held ask outer a := by
  unfold withdrawnThroughOldB WithdrawnThroughOld RequestByOld
  rw [callsTriedC_eq]
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq, isPlainCallToB_iff,
    runsPosmB_iff, keptC_eq, withdrawnInB_iff, and_assoc]

/-- An item of what the outer call kept that witnesses the repaired `WithdrawnThrough`: a call by
`a`, running the position manager's code, in which the withdrawal is made. -/
def keptWitnessB (books : RuleBooks) (held : Holding) (ask : Ask) (a : Address) : Item → Bool
  | .call made inside after =>
    decide (sentBy made = a) && runsPosmB made.message.context &&
      withdrawnInB books held ask made.result (.call made inside after)
  | .step _ => false

/-- The repaired `WithdrawnThrough` (`Headline/WithdrawalVia.lean`), decided. -/
def withdrawnThroughB (books : RuleBooks) (held : Holding) (ask : Ask) (outer : CallTried)
    (a : Address) : Bool :=
  succeeded outer.made.call.result &&
    (everywhere [keptC outer.made]).any (keptWitnessB books held ask a)

theorem withdrawnThroughB_iff (books : RuleBooks) (held : Holding) (ask : Ask)
    (outer : CallTried) (a : Address) :
    withdrawnThroughB books held ask outer a = true ↔ WithdrawnThrough books held ask outer a := by
  unfold withdrawnThroughB WithdrawnThrough
  rw [keptC_eq, Bool.and_eq_true, List.any_eq_true]
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨item, hm, h⟩
    rcases item with b | ⟨made, inside, after⟩
    · simp only [keptWitnessB, Bool.false_eq_true] at h
    · simp only [keptWitnessB, Bool.and_eq_true, decide_eq_true_eq, runsPosmB_iff,
        withdrawnInB_iff, and_assoc] at h
      exact ⟨made, inside, after, hm, h⟩
  · rintro ⟨made, inside, after, hm, h⟩
    refine ⟨_, hm, ?_⟩
    simp only [keptWitnessB, Bool.and_eq_true, decide_eq_true_eq, runsPosmB_iff, withdrawnInB_iff,
      and_assoc]
    exact h

end Blanc.V4.Witness.Countercase

import Blanc.Uniswap.V4.Headline.WithdrawalCall
import Blanc.Uniswap.V4.Exec.AdditionsCheck

/-!
# Computable checks of the withdrawal statements' definitions, proved sound

`v4_withdraws_headline` (`Headline/Withdrawal.lean`) and `v4_withdraws_in_call_headline`
(`Headline/WithdrawalCall.lean`) read what code tried and kept through `keeping`, `ownCalls` and
`callsTried`, which are noncomputable (a classical `if`). This module gives computable mirrors of
them, each proved equal to the definition (`keepingC_eq`, `callsTriedC_eq`, `takesInC_eq`,
`paymentsInC_eq`; `ownCallsC` and `liquidityCallsC` are `Exec/AdditionsCheck.lean`'s), and Boolean
checks of the statements' parts:

* decided both ways (`…_iff`), so a check that says no shows the definition false:
  `PaysEther`, `PaysToken`, `Pays`, `PaidAsOwedAt`, `FeesCountAfresh`, `WithdrawnIn` (and each of
  its six parts, `withdrawnParts`), `HeldAs`, `Lp.ApprovedOrOwner`, `ReadyAt`, `Keeps`,
  `LeftAlone`, `NoCallFromZero`;
* sound (`…_of_check`): `LeftAloneInside`, `UntouchedInside`, `BelowLimit`, `MinimaMet`,
  `TriedAsAsked`, `PlainAt`, `RecipientFits`, `AskFits`, `NotPast`, `NotPastIn`, `IsPlainCallTo`,
  and `Asks` and `SendsAs` given their gas part, which reads the gas figure the statements take as a
  parameter (and, for `SendsAs`, the block's admission and its deadline part, read from the block).

The executed witness (`Exec/WitnessWithdrawal.lean`) evaluates these checks on runs of the
deployed position manager and manager in Jaune.
-/

namespace Blanc.V4.Witness.Withdrawal

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline
open Blanc.V4.Witness.Additions (oursB oursB_iff runsPosmB runsPosmB_iff ownCallsC ownCallsC_eq
  byPosmToManagerB byPosmToManagerB_iff liquidityCallsC liquidityCallsC_eq bothSides of_bothSides)

/-! ### What was tried and kept, computably -/

/-- `keeping`, with a decided test in place of the classical one. -/
def keepingC : (CallContext → Bool) → List Item → List Item
  | _, [] => []
  | f, .step before :: rest => .step before :: keepingC f rest
  | f, .call made inside after :: rest =>
    .call made (if f made.message.context then keepingC f inside
        else if succeeded made.result then keepingC (fun _ => false) inside else []) after ::
      keepingC f rest

theorem keepingC_eq : ∀ (l : List Item) (f : CallContext → Bool) (P : CallContext → Prop),
    (∀ ctx, f ctx = true ↔ P ctx) → keepingC f l = keeping P l
  | [], _, _, _ => by rw [keepingC, keeping]
  | .step b :: rest, f, P, hf => by rw [keepingC, keeping, keepingC_eq rest f P hf]
  | .call made inside after :: rest, f, P, hf => by
    rw [keepingC, keeping, keepingC_eq inside f P hf, keepingC_eq rest f P hf,
      keepingC_eq inside (fun _ => false) (fun _ => False) (fun _ => by simp only [Bool.false_eq_true])]
    have e := hf made.message.context
    by_cases h : P made.message.context <;> simp only [e, h, ↓reduceIte]

/-- `CallMade.attempt`, computably. -/
def attemptC (c : CallMade) : Item := .call c.call (keepingC oursB c.inside) c.after

theorem attemptC_eq (c : CallMade) : attemptC c = c.attempt := by
  unfold attemptC CallMade.attempt
  rw [keepingC_eq _ _ _ oursB_iff]

/-- `CallMade.kept`, computably. -/
def keptC (c : CallMade) : Item := .call c.call (keepingC (fun _ => false) c.inside) c.after

theorem keptC_eq (c : CallMade) : keptC c = c.kept := by
  unfold keptC CallMade.kept
  rw [keepingC_eq _ _ (fun _ => False) (fun _ => by simp only [Bool.false_eq_true])]

/-- `callsTried`, computably. -/
def callsTriedC : List Item → List Item → List CallTried
  | _, [] => []
  | done, .step before :: rest => callsTriedC (done ++ [.step before]) rest
  | done, .call made inside after :: rest =>
    ⟨done, ⟨made, inside, after⟩⟩ :: (callsTriedC done inside ++
      callsTriedC (done ++ [.call made
        (if succeeded made.result then keepingC (fun _ => false) inside else []) after]) rest)

theorem callsTriedC_eq : ∀ (l done : List Item), callsTriedC done l = callsTried done l
  | [], _ => by rw [callsTriedC, callsTried]
  | .step b :: rest, done => by rw [callsTriedC, callsTried, callsTriedC_eq rest]
  | .call made inside after :: rest, done => by
    rw [callsTriedC, callsTried, callsTriedC_eq inside, callsTriedC_eq rest,
      keepingC_eq inside (fun _ => false) (fun _ => False) (fun _ => by simp only [Bool.false_eq_true])]

/-- `takesIn`, computably. -/
def takesInC (run : Item) : List CallMade :=
  (callsAmong (ownCallsC [run])).filter fun c => byPosmToManagerB selTake c.call

theorem takesInC_eq (run : Item) : takesInC run = takesIn run := by
  unfold takesInC takesIn
  rw [ownCallsC_eq]
  apply List.filter_congr
  intro c _
  rw [Bool.eq_iff_iff, byPosmToManagerB_iff]
  simp only [decide_eq_true_eq]

/-- `paymentsIn`, computably. -/
def paymentsInC (run : Item) : List CallMade := (takesInC run).flatMap fun take => callsAmong take.inside

theorem paymentsInC_eq (run : Item) : paymentsInC run = paymentsIn run := by
  unfold paymentsInC paymentsIn
  rw [takesInC_eq]

/-! ### Small decisions -/

theorem bothSides_iff {f : Side → Bool} : bothSides f = true ↔ ∀ side, f side = true := by
  refine ⟨of_bothSides, fun h => ?_⟩
  unfold bothSides
  simp only [h, Bool.and_self]

/-- `Locked`, decided. -/
def lockedB (w : World) : Bool := decide (tload manager w unlockedSlot = 0)

theorem lockedB_iff (w : World) : lockedB w = true ↔ Locked w := by
  unfold lockedB Locked; exact decide_eq_true_iff

/-- `Lp.NoRequest`, decided. -/
def noRequestB (w : World) : Bool := decide (bits (tload Posm.addr w Posm.lockSlot) 0 160 = 0)

theorem noRequestB_iff (w : World) : noRequestB w = true ↔ Lp.NoRequest w := by
  unfold noRequestB Lp.NoRequest; exact decide_eq_true_iff

/-- `Lp.Accepted`, decided. -/
def acceptedB (out : Bytes) : Bool :=
  decide (out = []) || (decide (32 ≤ out.length) && decide (replyWord out 0 = 1))

theorem acceptedB_iff (out : Bytes) : acceptedB out = true ↔ Lp.Accepted out := by
  unfold acceptedB Lp.Accepted
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true]

/-- `Lp.ApprovedOrOwner`, decided. -/
def approvedOrOwnerB (w : World) (a : Address) (t : U256) : Bool :=
  decide (Lp.owner w t ≠ 0) && decide (a ≠ 0) &&
    (decide (a = Lp.owner w t) || decide (a = Lp.approved w t) ||
      decide (bits (sload Posm.addr w (hashSlot (Posm.operatorPre (Lp.owner w t) a) 0)) 0 8 ≠ 0))

theorem approvedOrOwnerB_iff (w : World) (a : Address) (t : U256) :
    approvedOrOwnerB w a t = true ↔ Lp.ApprovedOrOwner w a t := by
  unfold approvedOrOwnerB Lp.ApprovedOrOwner Lp.IsOperator
  simp only [ne_eq, decide_not, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not, Bool.or_eq_true, decide_eq_true_eq, or_assoc, and_assoc]

/-- `Lp.Admits`, decided. -/
def admitsB (r : Address) : Bool := decide (r ≠ manager ∧ r ≠ Posm.addr ∧ r ≠ 1 ∧ r ≠ 2)

theorem admits_of_check {r : Address} (h : admitsB r = true) : Lp.Admits r := by
  unfold Lp.Admits; exact of_decide_eq_true h

/-! ### The payments -/

/-- `PaysEther`, decided. -/
def paysEtherB (c : CallMade) (r : Address) (x : Nat) : Bool :=
  decide (c.call.message.kind = .call) && decide (c.call.message.context.caller = manager) &&
    decide (c.call.message.context.recipient = r) && c.call.message.transfersValue &&
    decide (c.call.message.context.value.toNat = x) && succeeded c.call.result

theorem paysEtherB_iff (c : CallMade) (r : Address) (x : Nat) :
    paysEtherB c r x = true ↔ PaysEther c r x := by
  unfold paysEtherB PaysEther
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- What `PaysToken` asks of the call's result, decided. -/
def tokenResultB (B : RuleBook) (c : CallMade) (r : Address) (x : Nat) : Bool :=
  match c.call.result with
  | .ok (.success out _ _ w' _ _) =>
    acceptedB out && decide (B.token.balance w' r = B.token.balance c.call.start r + x)
  | _ => false

theorem tokenResultB_iff (B : RuleBook) (c : CallMade) (r : Address) (x : Nat) :
    tokenResultB B c r x = true ↔ ∃ out gl sg w' sub tr,
      c.call.result = .ok (.success out gl sg w' sub tr) ∧ Lp.Accepted out ∧
        B.token.balance w' r = B.token.balance c.call.start r + x := by
  unfold tokenResultB
  split
  · rename_i out gl sg w' sub tr hr
    simp only [Bool.and_eq_true, acceptedB_iff, decide_eq_true_eq, hr]
    constructor
    · intro h; exact ⟨out, gl, sg, w', sub, tr, rfl, h⟩
    · rintro ⟨_, _, _, _, _, _, he, h⟩
      cases he; exact h
  · rename_i hn
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro out gl sg w' sub tr he
    exact absurd he (hn out gl sg w' sub tr)

/-- `PaysToken`, decided. -/
def paysTokenB (B : RuleBook) (c : CallMade) (r : Address) (x : Nat) : Bool :=
  decide (c.call.message.kind = .call) && decide (c.call.message.context.caller = manager) &&
    decide (c.call.message.context.recipient = B.token.addr) &&
    decide (c.call.message.context.value = 0) &&
    decide (c.call.message.context.calldata = Lp.transferCalldata r x) && tokenResultB B c r x

theorem paysTokenB_iff (B : RuleBook) (c : CallMade) (r : Address) (x : Nat) :
    paysTokenB B c r x = true ↔ PaysToken B c r x := by
  unfold paysTokenB PaysToken
  simp only [Bool.and_eq_true, decide_eq_true_eq, tokenResultB_iff, and_assoc]

/-- `Pays`, decided. -/
def paysB (books : RuleBooks) (K : PoolKey) (w : World) (t : U256) (x : Nat) (r : Address)
    (side : Side) (c : CallMade) : Bool :=
  if currencyOf K side = 0 then paysEtherB c r (Lp.owed w t x side.idx)
  else paysTokenB (books.forSide side) c r (Lp.owed w t x side.idx)

theorem paysB_iff (books : RuleBooks) (K : PoolKey) (w : World) (t : U256) (x : Nat) (r : Address)
    (side : Side) (c : CallMade) : paysB books K w t x r side c = true ↔ Pays books K w t x r side c := by
  unfold paysB Pays
  split
  · exact paysEtherB_iff _ _ _
  · exact paysTokenB_iff _ _ _ _

/-- `List.Forall₂`, decided by a Boolean relation. -/
def forall2B {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => f a b && forall2B f as bs
  | _, _ => false

theorem forall2B_iff {α β : Type} {f : α → β → Bool} {R : α → β → Prop}
    (hf : ∀ a b, f a b = true ↔ R a b) :
    ∀ l₁ l₂, forall2B f l₁ l₂ = true ↔ List.Forall₂ R l₁ l₂
  | [], [] => by simp only [forall2B, List.forall₂_nil_right_iff]
  | a :: as, b :: bs => by
    rw [forall2B, Bool.and_eq_true, hf, forall2B_iff hf as bs, List.forall₂_cons]
  | [], _ :: _ => by
    simp only [forall2B, Bool.false_eq_true, List.forall₂_nil_left_iff, reduceCtorEq]
  | _ :: _, [] => by
    simp only [forall2B, Bool.false_eq_true, List.forall₂_nil_right_iff, reduceCtorEq]

/-- `PaidAsOwedAt`, decided. -/
def paidAsOwedB (books : RuleBooks) (held : Holding) (ask : Ask) (w : World) (kept : Item) : Bool :=
  forall2B (paysB books held.pool w held.t ask.amount ask.recipient)
    (Lp.owedSides w held.t ask.amount) (paymentsInC kept)

theorem paidAsOwedB_iff (books : RuleBooks) (held : Holding) (ask : Ask) (w : World) (kept : Item) :
    paidAsOwedB books held ask w kept = true ↔ PaidAsOwedAt books held ask w kept := by
  unfold paidAsOwedB PaidAsOwedAt
  rw [forall2B_iff (fun _ _ => paysB_iff _ _ _ _ _ _ _ _), paymentsInC_eq]

/-- `FeesCountAfresh`, decided. -/
def feesCountAfreshB (removal : CallMade) (t : U256) : Bool :=
  let p := Lp.position removal.call.start t
  bothSides fun side =>
    decide (positionLast removal.after p side.idx = feeGrowthInsideAt removal.after p.key side.idx p.lo p.hi)

theorem feesCountAfreshB_iff (removal : CallMade) (t : U256) :
    feesCountAfreshB removal t = true ↔ FeesCountAfresh removal t := by
  unfold feesCountAfreshB FeesCountAfresh
  simp only [bothSides_iff, decide_eq_true_eq]

/-! ### The outcome -/

/-- **The six parts of `WithdrawnIn`, each decided**, once the call's result is a success in `w'`
and the position manager's only liquidity call `removal` is found; `none` if the call did not
succeed or there is not exactly one such call (then part 1 or 2 fails). -/
def withdrawnParts (books : RuleBooks) (held : Holding) (ask : Ask)
    (result : Except Fault Frame.Result) (kept : Item) : Option (CallMade × List (String × Bool)) :=
  match result with
  | .ok (.success _ _ _ w' _ _) =>
    match liquidityCallsC kept with
    | [removal] =>
      some (removal,
        [("1 returns, both contracts at rest", lockedB w' && noRequestB w'),
         ("2 exactly one removal", true),
         ("3 paid as owed where the removal starts", paidAsOwedB books held ask removal.call.start kept),
         ("4 fees count afresh, if liquidity remains",
           !decide (ask.amount < Lp.liquidity removal.call.start held.t) || feesCountAfreshB removal held.t),
         ("5 liquidity lower by exactly the amount",
           decide (Lp.liquidity w' held.t = Lp.liquidity removal.call.start held.t - ask.amount)),
         ("6 no subscriber", decide (Lp.hasSubscriber w' held.t = false))])
    | _ => none
  | _ => none

/-- `WithdrawnIn`, decided. -/
def withdrawnInB (books : RuleBooks) (held : Holding) (ask : Ask)
    (result : Except Fault Frame.Result) (kept : Item) : Bool :=
  match result with
  | .ok (.success _ _ _ w' _ _) =>
    match liquidityCallsC kept with
    | [removal] =>
      lockedB w' && noRequestB w' && paidAsOwedB books held ask removal.call.start kept &&
        (!decide (ask.amount < Lp.liquidity removal.call.start held.t) || feesCountAfreshB removal held.t) &&
        decide (Lp.liquidity w' held.t = Lp.liquidity removal.call.start held.t - ask.amount) &&
        decide (Lp.hasSubscriber w' held.t = false)
    | _ => false
  | _ => false

/-- The check is exactly the definition: where it says yes the withdrawal was made, and where it
says no it was not. -/
theorem withdrawnInB_iff (books : RuleBooks) (held : Holding) (ask : Ask)
    (result : Except Fault Frame.Result) (kept : Item) :
    withdrawnInB books held ask result kept = true ↔ WithdrawnIn books held ask result kept := by
  unfold withdrawnInB WithdrawnIn ReturnsTo
  rw [liquidityCallsC_eq]
  split
  · rename_i out gl sg w' sub tr
    split
    · rename_i removal hl
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq, lockedB_iff, noRequestB_iff, paidAsOwedB_iff, feesCountAfreshB_iff, hl]
      constructor
      · rintro ⟨⟨⟨⟨⟨hlk, hnr⟩, hpaid⟩, hfees⟩, hliq⟩, hsub⟩
        refine ⟨w', removal, ⟨⟨out, gl, sg, sub, tr, rfl⟩, hlk, hnr⟩, rfl, hpaid, ?_, hliq, hsub⟩
        intro hlt
        rcases hfees with h | h
        · exact absurd hlt h
        · exact h
      · rintro ⟨w'', removal', ⟨⟨o, g, s, sb, t, he⟩, hlk, hnr⟩, hr, hpaid, hfees, hliq, hsub⟩
        simp only [Except.ok.injEq, Frame.Result.success.injEq] at he
        obtain ⟨-, -, -, rfl, -, -⟩ := he
        simp only [List.cons.injEq, and_true] at hr
        subst hr
        refine ⟨⟨⟨⟨⟨hlk, hnr⟩, hpaid⟩, ?_⟩, hliq⟩, hsub⟩
        by_cases hlt : ask.amount < Lp.liquidity removal.call.start held.t
        · exact Or.inr (hfees hlt)
        · exact Or.inl hlt
    · rename_i hn
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro w'' removal _ hr
      exact absurd hr (hn removal)
  · rename_i hn
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro w'' removal ⟨⟨o, g, s, sb, t, he⟩, _⟩
    exact absurd he (hn o g s w'' sb t)

/-! ### The position where a call starts -/

/-- `HeldAs`, decided. -/
def heldAsB (w : World) (held : Holding) : Bool :=
  decide (held.owner ≠ 0) && decide (Lp.owner w held.t = held.owner) &&
    decide (Lp.poolKey w held.t = held.pool) && decide (Lp.liquidity w held.t = held.liquidity) &&
    decide (Lp.hasSubscriber w held.t = held.subscribed)

theorem heldAsB_iff (w : World) (held : Holding) : heldAsB w held = true ↔ HeldAs w held := by
  unfold heldAsB HeldAs
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- `NoFrameInProgress`, decided: no instruction of a call still running ran as `a`. -/
def noFrameInProgressB (a : Address) (c : CallTried) : Bool :=
  c.before.all fun
    | .step b => !RunsAs a b.context
    | .call .. => true

theorem noFrameInProgressB_iff (a : Address) (c : CallTried) :
    noFrameInProgressB a c = true ↔ NoFrameInProgress a c := by
  unfold noFrameInProgressB NoFrameInProgress
  rw [List.all_eq_true]
  constructor
  · intro h b hb
    have this : (!RunsAs a b.context) = true := h _ hb
    simpa only [Bool.not_eq_true'] using this
  · intro h item hitem
    cases item with
    | step b =>
      have this := h b hitem
      simpa only [Bool.not_eq_true'] using this
    | call => rfl

/-- `SubscriberSetAt`, decided. -/
def subscriberSetAtB (w : World) (held : Holding) : Bool :=
  decide (held.subscribed = true → Lp.subscriber w held.t ≠ 0)

theorem subscriberSetAtB_iff (w : World) (held : Holding) :
    subscriberSetAtB w held = true ↔ SubscriberSetAt w held := by
  unfold subscriberSetAtB SubscriberSetAt
  exact decide_eq_true_iff

/-- `ReadyAt`, decided. -/
def readyAtB (c : CallTried) (held : Holding) (caller : Address) : Bool :=
  heldAsB c.made.call.start held && subscriberSetAtB c.made.call.start held &&
    decide (caller = held.owner) && lockedB c.made.call.start &&
    noRequestB c.made.call.start && noFrameInProgressB manager c

theorem readyAtB_iff (c : CallTried) (held : Holding) (caller : Address) :
    readyAtB c held caller = true ↔ ReadyAt c held caller := by
  unfold readyAtB ReadyAt
  simp only [Bool.and_eq_true, heldAsB_iff, subscriberSetAtB_iff, decide_eq_true_eq, lockedB_iff,
    noRequestB_iff, noFrameInProgressB_iff, and_assoc]

/-- `PlainAt`, decided. -/
def plainAtB (w : World) (r : Address) : Bool :=
  decide ((w.state.getCode r).size = 0 ∧ (w.state.get r).nonce ≠ 0 ∧
    ∀ f ∈ managerForks, r ∉ f.ruleSet.precompiles)

theorem plainAt_of_check {w : World} {r : Address} (h : plainAtB w r = true) : PlainAt w r := by
  unfold PlainAt; exact of_decide_eq_true h

/-! ### The conduct -/

/-- `Keeps`, decided. -/
def keepsB (t : U256) (before after : World) : Bool :=
  decide (Lp.owner after t = Lp.owner before t) && decide (Lp.liquidity before t ≤ Lp.liquidity after t) &&
    decide (Lp.hasSubscriber after t = Lp.hasSubscriber before t)

theorem keepsB_iff (t : U256) (before after : World) : keepsB t before after = true ↔ Keeps t before after := by
  unfold keepsB Keeps
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- One item's part of `LeftAlone`. -/
def leftAloneAtB (t : U256) : Item → Bool
  | .call made _ after =>
    !(runsPosmB made.message.context && approvedOrOwnerB made.start (sentBy made) t) ||
      keepsB t made.start after
  | .step _ => true

/-- `LeftAlone`, decided. -/
def leftAloneB (t : U256) (items : List Item) : Bool := (everywhere items).all (leftAloneAtB t)

theorem leftAloneB_iff (t : U256) (items : List Item) : leftAloneB t items = true ↔ LeftAlone t items := by
  unfold leftAloneB LeftAlone
  rw [List.all_eq_true]
  constructor
  · intro h made inside after hm hr ha
    have := h _ hm
    simp only [leftAloneAtB, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      keepsB_iff] at this
    rcases this with (h1 | h1) | h1
    · rw [(runsPosmB_iff _).mpr hr] at h1; cases h1
    · rw [(approvedOrOwnerB_iff _ _ _).mpr ha] at h1; cases h1
    · exact h1
  · intro h it hm
    cases it with
    | step _ => rfl
    | call made inside after =>
      simp only [leftAloneAtB, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, keepsB_iff]
      by_cases hr : Lp.RunsPosm made.message.context
      · by_cases ha : Lp.ApprovedOrOwner made.start (sentBy made) t
        · exact Or.inr (h made inside after hm hr ha)
        · left; right; cases e : approvedOrOwnerB made.start (sentBy made) t
          · rfl
          · exact absurd ((approvedOrOwnerB_iff _ _ _).mp e) ha
      · left; left; cases e : runsPosmB made.message.context
        · rfl
        · exact absurd ((runsPosmB_iff _).mp e) hr

/-- The calls by an account that may act on `t` that did not leave it as it was: where
`LeftAlone` fails. -/
def touchingCalls (t : U256) (items : List Item) : List Call :=
  (everywhere items).filterMap fun it => if leftAloneAtB t it then none else
    match it with
    | .call made _ _ => some made
    | .step _ => none

/-- `NoCallFromZero`, decided. -/
def noCallFromZeroB (items : List Item) : Bool :=
  (everywhere items).all fun
    | .call made _ _ => !runsPosmB made.message.context || decide (sentBy made ≠ 0)
    | .step _ => true

theorem noCallFromZeroB_iff (items : List Item) : noCallFromZeroB items = true ↔ NoCallFromZero items := by
  unfold noCallFromZeroB NoCallFromZero
  rw [List.all_eq_true]
  constructor
  · intro h made inside after hm hr
    have := h _ hm
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at this
    rcases this with h1 | h1
    · rw [(runsPosmB_iff _).mpr hr] at h1; cases h1
    · exact h1
  · intro h it hm
    cases it with
    | step _ => rfl
    | call made inside after =>
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      by_cases hr : Lp.RunsPosm made.message.context
      · exact Or.inr (h made inside after hm hr)
      · left; cases e : runsPosmB made.message.context
        · rfl
        · exact absurd ((runsPosmB_iff _).mp e) hr

/-- `LeftAloneInside`, decided. -/
def leftAloneInsideB (t : U256) (run : Item) : Bool :=
  (callsAmong (ownCallsC [run])).all fun c => oursB c.call.message.context || leftAloneB t c.inside

theorem leftAloneInside_of_check {t : U256} {run : Item} (h : leftAloneInsideB t run = true) :
    LeftAloneInside t run := by
  intro c hc hn
  unfold leftAloneInsideB at h
  rw [ownCallsC_eq, List.all_eq_true] at h
  have := h c hc
  simp only [Bool.or_eq_true] at this
  rcases this with h1 | h1
  · exact absurd ((oursB_iff _).mp h1) hn
  · exact (leftAloneB_iff _ _).mp h1

/-- `UntouchedInside`, decided. -/
def untouchedInsideB (t : U256) (run : Item) : Bool := leftAloneInsideB t run && noCallFromZeroB [run]

theorem untouchedInside_of_check {t : U256} {run : Item} (h : untouchedInsideB t run = true) :
    UntouchedInside t run := by
  unfold untouchedInsideB at h
  rw [Bool.and_eq_true] at h
  exact ⟨leftAloneInside_of_check h.1, (noCallFromZeroB_iff _).mp h.2⟩

/-- `BelowLimit`, decided. -/
def belowLimitB (B : RuleBook) (run : Item) : Bool :=
  (liquidityCallsC run).all fun c => decide (B.token.balance c.call.start manager < 2 ^ 127)

theorem belowLimit_of_check {B : RuleBook} {run : Item} (h : belowLimitB B run = true) : BelowLimit B run := by
  intro c hc
  unfold belowLimitB at h
  rw [liquidityCallsC_eq, List.all_eq_true] at h
  exact of_decide_eq_true (h c hc)

/-- `MinimaMet`, decided. -/
def minimaMetB (held : Holding) (ask : Ask) (run : Item) : Bool :=
  (liquidityCallsC run).all fun c =>
    decide (ask.min0.val ≤ Lp.principal c.call.start held.t ask.amount 0) &&
      decide (ask.min1.val ≤ Lp.principal c.call.start held.t ask.amount 1)

theorem minimaMet_of_check {held : Holding} {ask : Ask} {run : Item} (h : minimaMetB held ask run = true) :
    MinimaMet held ask run := by
  intro c hc
  unfold minimaMetB at h
  rw [liquidityCallsC_eq, List.all_eq_true] at h
  have := h c hc
  rw [Bool.and_eq_true] at this
  exact ⟨of_decide_eq_true this.1, of_decide_eq_true this.2⟩

/-- `TriedAsAsked`, decided. -/
def triedAsAskedB (held : Holding) (ask : Ask) (run : Item) : Bool :=
  untouchedInsideB held.t run && minimaMetB held ask run

theorem triedAsAsked_of_check {held : Holding} {ask : Ask} {run : Item}
    (h : triedAsAskedB held ask run = true) : TriedAsAsked held ask run := by
  unfold triedAsAskedB at h
  rw [Bool.and_eq_true] at h
  exact ⟨untouchedInside_of_check h.1, minimaMet_of_check h.2⟩

/-! ### The request -/

/-- `PoolCovered`, decided. -/
def poolCoveredB (K : PoolKey) : Bool :=
  decide (hookHas K.hooks 9 = false) && decide (hookHas K.hooks 8 = false) &&
    bothSides (fun side => decide (currencyOf K side ≠ manager) && decide (currencyOf K side ≠ Posm.addr)) &&
    decide (K.tickSpacing.val ≠ 0)

theorem poolCovered_of_check {K : PoolKey} (h : poolCoveredB K = true) : PoolCovered K := by
  unfold poolCoveredB at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  refine ⟨⟨of_decide_eq_true h.1.1.1, of_decide_eq_true h.1.1.2⟩, fun side => ?_, of_decide_eq_true h.2⟩
  have := of_bothSides h.1.2 side
  rw [Bool.and_eq_true] at this
  exact ⟨of_decide_eq_true this.1, of_decide_eq_true this.2⟩

/-- `RecipientFits`, decided. -/
def recipientFitsB (held : Holding) (ask : Ask) : Bool :=
  admitsB ask.recipient && (!ask.toSender || decide (ask.recipient = held.owner))

theorem recipientFits_of_check {held : Holding} {ask : Ask} (h : recipientFitsB held ask = true) :
    RecipientFits held ask := by
  unfold recipientFitsB at h
  rw [Bool.and_eq_true] at h
  refine ⟨admits_of_check h.1, fun hs => ?_⟩
  have h2 := h.2
  rw [hs] at h2
  simpa only [Bool.not_true, Bool.false_or, decide_eq_true_eq] using h2

/-- `AskFits`, decided. -/
def askFitsB (held : Holding) (ask : Ask) : Bool :=
  decide (ask.amount ≤ held.liquidity) && decide (0 < held.liquidity) && recipientFitsB held ask &&
    poolCoveredB held.pool

theorem askFits_of_check {held : Holding} {ask : Ask} (h : askFitsB held ask = true) : AskFits held ask := by
  unfold askFitsB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, recipientFits_of_check h.1.2, poolCovered_of_check h.2⟩

/-- `IsPlainCallTo`, decided. -/
def isPlainCallToB (made : Call) (a : Address) : Bool :=
  decide (made.message.target = some a) && decide (made.message.context.recipient = a) &&
    made.message.transfersValue && decide (made.message.context.value = 0) &&
    decide (made.message.context.isStatic = false)

theorem isPlainCallTo_of_check {made : Call} {a : Address} (h : isPlainCallToB made a = true) :
    IsPlainCallTo made a := by
  unfold isPlainCallToB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨⟨h.1.1.1.1, h.1.1.1.2⟩, h.1.1.2, h.1.2, h.2⟩

/-- `NotPast`, decided. -/
def notPastB (deadline : Nat) (made : Call) : Bool :=
  decide (made.message.context.block.timestamp.toNat ≤ deadline) && decide (deadline < 2 ^ 256)

theorem notPast_of_check {deadline : Nat} {made : Call} (h : notPastB deadline made = true) :
    NotPast deadline made := by
  unfold notPastB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

/-- `NotPastIn`, decided. -/
def notPastInB (deadline : Nat) (block : BlockContext) : Bool :=
  decide (block.timestamp.toNat ≤ deadline) && decide (deadline < 2 ^ 256)

theorem notPastIn_of_check {deadline : Nat} {block : BlockContext} (h : notPastInB deadline block = true) :
    NotPastIn deadline block := by
  unfold notPastInB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

/-- **`Asks` without its gas part, decided.** -/
def asksB (held : Holding) (ask : Ask) (depth : Nat) (made : Call) : Bool :=
  isPlainCallToB made Posm.addr && runsPosmB made.message.context &&
    decide (made.message.context.calldata = requestOf held ask) &&
    notPastB ask.deadline made && decide (depth + 5 ≤ made.message.context.depthLeft) && askFitsB held ask

/-- Where the check says yes, the call carries the request, for any gas figure the call's gas
covers. -/
theorem asks_of_check {gasFigure : Lp.GasFigure} {held : Holding} {ask : Ask} {depth : Nat}
    {made : Call} (hgas : gasFigure made.message.context.block.fork made.start held ask ≤ made.message.gas)
    (h : asksB held ask depth made = true) : Asks gasFigure held ask depth made := by
  unfold asksB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hp, hr⟩, hcd⟩, hnp⟩, hd⟩, hf⟩ := h
  exact ⟨isPlainCallTo_of_check hp, (runsPosmB_iff _).mp hr, hcd, notPast_of_check hnp, hgas, hd,
    askFits_of_check hf⟩

/-- `Lp.FeeMarket`, decided. -/
def feeMarketB (tx : Jaune.Transaction) : Bool :=
  match tx.type with
  | .eip1559 .. => true
  | _ => false

theorem feeMarket_of_check {tx : Jaune.Transaction} (h : feeMarketB tx = true) : Lp.FeeMarket tx := by
  unfold feeMarketB at h
  unfold Lp.FeeMarket
  split at h <;> simp_all only [imp_false, Bool.false_eq_true]

/-- **`SendsAs` without its gas part and its admission, decided.** -/
def sendsB (tx : Jaune.Transaction) (admitted : Transaction.Admitted) (held : Holding) (ask : Ask) : Bool :=
  decide (ask.amount ≤ held.liquidity) && recipientFitsB held ask && decide (admitted.sender = held.owner) &&
    feeMarketB tx && decide (tx.type.to? = some Posm.addr) && decide (tx.value = 0) &&
    decide (tx.data = requestOf held ask)

/-- Where the check says yes, the owner sends the withdrawal, given that the block admits the
transaction, the deadline has not passed in it (`notPastInB` decides it), and the transaction's
gas covers the gas figure. -/
theorem sends_of_check {gasFigure : Lp.GasFigure} {hist : History} {landing : BlockInProgress hist}
    {tx : Jaune.Transaction} {admitted : Transaction.Admitted} {held : Holding} {ask : Ask}
    (hadm : AdmittedNext landing tx admitted) (hnp : NotPastIn ask.deadline landing.block)
    (hgas : CoversGas gasFigure landing tx admitted held ask)
    (h : sendsB tx admitted held ask = true) : SendsAs gasFigure landing tx admitted held ask := by
  unfold sendsB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨ha, hr⟩, hs⟩, hfm⟩, hto⟩, hv⟩, hd⟩ := h
  exact ⟨ha, recipientFits_of_check hr, hadm, hs, hnp, feeMarket_of_check hfm, ⟨hto, hv, hd⟩, hgas⟩

/-! ### The run of the transaction -/

/-- **Where the transaction runs, its execution is the run of its call**: `Ran` and the block's
admission give `IsRunAs` for the same execution. So the witness obtains one execution, by running
the transaction, and both parts of the statement speak of it. -/
theorem isRun_of_ran {hist : History} {landing : BlockInProgress hist} {tx : Jaune.Transaction}
    {admitted : Transaction.Admitted} {execution : TopLevel.Execution}
    (hadm : AdmittedNext landing tx admitted) (ran : Ran landing tx execution) :
    IsRunAs landing tx admitted execution := by
  obtain ⟨run, bout, hrun, hex⟩ := ran
  unfold Transaction.run at hrun
  obtain ⟨adm', ha, hrun⟩ := Except.bind_eq_ok hrun
  unfold AdmittedNext at hadm
  rw [hadm] at ha
  cases ha
  obtain ⟨prep, hp, hrun⟩ := Except.bind_eq_ok hrun
  obtain ⟨message, hm, hs⟩ := Except.bind_eq_ok hrun
  have hmr : run.messageResult = message := by
    unfold Transaction.settle at hs
    obtain ⟨_, _, hs⟩ := Except.bind_eq_ok hs
    cases hs
    rfl
  have hm' := Except.mapError_eq_ok_iff.mp hm
  unfold TopLevel.run at hm'
  obtain ⟨pr, hpr, hrun2⟩ := Except.bind_eq_ok hm'
  cases pr with
  | refused r =>
    simp only [TopLevel.Prepared.toPreparation, TopLevel.Preparation.run] at hrun2
    cases hrun2
    rw [hmr] at hex
    cases hex
  | frame m c refund =>
    simp only [TopLevel.Prepared.toPreparation, TopLevel.Preparation.run] at hrun2
    cases hrt : (⟨m, c⟩ : Frame).runTop with
    | error e => rw [hrt] at hrun2; cases hrun2
    | ok res =>
      rw [hrt] at hrun2
      cases hrun2
      rw [hmr] at hex
      exact ⟨prep, ⟨m, c⟩, ⟨hp, refund, hpr⟩, hex⟩

end Blanc.V4.Witness.Withdrawal

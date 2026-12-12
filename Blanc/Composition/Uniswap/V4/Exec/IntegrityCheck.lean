import Blanc.Composition.Uniswap.V4.Exec.AdditionsCheck

/-!
# Computable checks of the position-integrity statement's definitions, proved sound

`v4_position_kept_headline` (`Headline/Integrity.lean`) reads persistent states and the items a block did.
This module gives Boolean checks of the parts that can be read on one executed
transaction, each proved to imply (or to be equivalent to) the part it checks:

* `approvedOrOwnerB` is `Lp.ApprovedOrOwner` (`approvedOrOwnerB_iff`); `samePositionB` is
  `SamePosition` (`samePositionB_iff`);
* `noNewActorB` implies the second part of `KeptBy` (nobody new at a call's return), for every
  account (`noNewActor_of_check`). It is a sufficient check: the same owner, the approved address
  zero or already able to act, and no word of the position manager's storage whose low byte is
  nonzero at the return unless it was nonzero at the start (so no operator word is set);
* `keptByB` implies `KeptAtEnds`, the first two parts of `KeptBy`, which were all of it as first
  drafted (`keptAtEnds_of_check`); `permitAcceptedB` is `PermitAccepted` (`permitAcceptedB_iff`),
  and `noPermitB` implies `NoPermitAccepted`, the signature premise as narrowed on 2026-12-10
  (`noPermit_of_check`); `noCallFromZeroB` implies `NoCallFromZero` (`noCallFromZero_of_check`);
* `s2_fails_of_check`: two Boolean values refute the implication of the statement's second
  conclusion at a given world and account.

**Repair (b)** of the evidence note `d14-integrity-price-20261210.md` was taken on 2026-12-10:
`KeptBy` (`Headline/Integrity.lean`) now has a third part about every call nested in a call by an
account that may act at the reading. Here that part alone is `NestedClause`, and `KeptAtEnds` and
`NestedClause` together give `KeptBy` (`keptBy_of_parts`). `nestedViolationB` finds a violation of
`NestedClause`; `not_nestedClause_of_check` proves that a violation it finds refutes it, and
`not_keptBy_of_check` that it refutes `KeptBy` in any history whose hash premise keeps the
violating account's operator word apart. `nestedClauseB` is a sufficient check of `NestedClause`
(`nestedClause_of_check`), so with `keptByB` it shows `KeptBy` true on a run, for any history
(`keptBy_of_check`).

**The restriction of 2026-12-11.** `KeptBy`'s parts 2 and 3 now speak only of accounts whose
operator word is kept apart (`PosmSlotsApart hist read t account run`). `KeptAtEnds` and
`NestedClause` keep the first draft's form, about every account: they are stronger, so the checks
that show them show `KeptBy` for any history and `run`. A refutation needs the restriction's
premise for the account it finds, a fact about a history's hashes that a constructed world does not
have; `not_keptBy_of_check` takes it.

**The conclusion read by the withdrawal** (`LeftTheSame`, section 6 of `Headline/Integrity.lean`):
`leftTheSameB` decides it (`leftTheSameB_iff`). It is read over a list of items, as every part
here is: what a completed block did and what a block in progress did before a transaction are
both lists of top-level calls, so one check serves both.

The executed witness is `Exec/WitnessIntegrity.lean`.
-/

namespace Blanc.V4.Witness.Integrity

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline Blanc.V4.Witness.Additions

/-! ### Who may act on a position -/

/-- `Lp.IsOperator`, decided. -/
def isOperatorB (w : World) (h a : Address) : Bool :=
  bits (sload Posm.addr w (hashSlot (Posm.operatorPre h a) 0)) 0 8 != 0

theorem isOperatorB_iff (w : World) (h a : Address) : isOperatorB w h a = true ↔ Lp.IsOperator w h a := by
  unfold isOperatorB Lp.IsOperator
  simp only [bne_iff_ne, ne_eq]
  rfl

/-- `Lp.ApprovedOrOwner`, decided. -/
def approvedOrOwnerB (w : World) (a : Address) (t : U256) : Bool :=
  decide (Lp.owner w t ≠ 0) && decide (a ≠ 0) &&
    (decide (a = Lp.owner w t) || decide (a = Lp.approved w t) || isOperatorB w (Lp.owner w t) a)

theorem approvedOrOwnerB_iff (w : World) (a : Address) (t : U256) :
    approvedOrOwnerB w a t = true ↔ Lp.ApprovedOrOwner w a t := by
  unfold approvedOrOwnerB
  change _ ↔ Lp.owner w t ≠ 0 ∧ a ≠ 0 ∧
    (a = Lp.owner w t ∨ a = Lp.approved w t ∨ Lp.IsOperator w (Lp.owner w t) a)
  simp only [ne_eq, decide_not, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not, Bool.or_eq_true, decide_eq_true_eq, isOperatorB_iff, or_assoc, and_assoc]

/-! ### The same position -/

theorem bothSides_iff (f : Side → Bool) : bothSides f = true ↔ ∀ side, f side = true := by
  refine ⟨of_bothSides, fun h => ?_⟩
  unfold bothSides
  simp only [h, Bool.and_self]

/-- `SamePosition`, decided. -/
def samePositionB (t : U256) (before after : World) : Bool :=
  decide (Lp.owner after t = Lp.owner before t) && decide (Lp.position after t = Lp.position before t) &&
    decide (Lp.liquidity after t = Lp.liquidity before t) &&
    bothSides (fun side => decide (positionLast after (Lp.position after t) side.idx =
      positionLast before (Lp.position before t) side.idx)) &&
    decide (Lp.hasSubscriber after t = Lp.hasSubscriber before t) &&
    decide (Lp.subscriber after t = Lp.subscriber before t) &&
    decide (Posm.info after t / 2 ^ 8 = Posm.info before t / 2 ^ 8)

theorem samePositionB_iff (t : U256) (before after : World) :
    samePositionB t before after = true ↔ SamePosition t before after := by
  unfold samePositionB SamePosition SamePositionState
  simp only [Bool.and_eq_true, decide_eq_true_eq, bothSides_iff, and_assoc]
  rfl

/-! ### Nobody new at a call's return -/

/-- The position manager's storage at `w`. -/
def posmStorage (w : World) : Std.TreeMap U256 U256 compare := (w.state.get Posm.addr).storage

/-- The slots the position manager's storage holds at `w`. -/
def posmSlots (w : World) : List U256 := Std.TreeMap.keys (posmStorage w)

/-- **No word of the position manager's storage turns on**: every word whose low byte is nonzero
at `after` had a nonzero low byte at `start`. Since an operator word is a `bool` read from its low
byte, no account becomes an operator of anybody. Checked over the slots `after` holds; a slot it
does not hold reads zero. -/
def opKeptB (start after : World) : Bool :=
  (posmSlots after).all fun k =>
    bits ((posmStorage after).getD k 0).toNat 0 8 == 0 || bits ((posmStorage start).getD k 0).toNat 0 8 != 0

theorem isOperator_of_opKept {start after : World} (h : opKeptB start after = true) {o a : Address}
    (hop : Lp.IsOperator after o a) : Lp.IsOperator start o a := by
  unfold Lp.IsOperator Lp.IsOperatorAt storageWord State.getStorage at hop ⊢
  have hk : (hashSlot (Posm.operatorPre o a) 0).toU256 ∈ posmStorage after := by
    by_contra hn
    apply hop
    have : (after.state.get Posm.addr).storage.get (hashSlot (Posm.operatorPre o a) 0).toU256 = 0 :=
      Std.TreeMap.getD_eq_fallback hn
    rw [this]
    decide
  have := List.all_eq_true.mp h _ (Std.TreeMap.mem_keys.mpr hk)
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at this
  rcases this with h0 | h1
  · exact absurd h0 hop
  · exact h1

/-- **Nobody new may act on `t` at `after`**, a sufficient check: the same owner as at `start`;
the approved address zero, or one that could act at `start`; and no operator word turned on. -/
def noNewActorB (start after : World) (t : U256) : Bool :=
  decide (Lp.owner after t = Lp.owner start t) &&
    (decide (Lp.approved after t = 0) || approvedOrOwnerB start (Lp.approved after t) t) &&
    opKeptB start after

theorem noNewActor_of_check {start after : World} {t : U256} (h : noNewActorB start after t = true) :
    ∀ account, Lp.ApprovedOrOwner after account t → Lp.ApprovedOrOwner start account t := by
  unfold noNewActorB at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ho, happ⟩, hop⟩ := h
  intro a canAct
  change Lp.owner after t ≠ 0 ∧ a ≠ 0 ∧
    (a = Lp.owner after t ∨ a = Lp.approved after t ∨ Lp.IsOperator after (Lp.owner after t) a) at canAct
  obtain ⟨hne, ha0, hor⟩ := canAct
  rw [ho] at hne
  rcases hor with h1 | h2 | h3
  · exact ⟨hne, ha0, Or.inl (h1.trans ho)⟩
  · rcases happ with hz | hs
    · exact absurd (h2.trans hz) ha0
    · rw [← h2] at hs
      exact (approvedOrOwnerB_iff _ _ _).mp hs
  · rw [ho] at h3
    exact ⟨hne, ha0, Or.inr (Or.inr (isOperator_of_opKept hop h3))⟩

/-! ### The conduct premise and the two virtually certain ones -/

/-- **`KeptBy` as first drafted**: its first two parts, about the two ends of each call to the
position manager sent by an account that may act on `t` at `read`. -/
def KeptAtEnds (read : World) (t : U256) (items : List Item) : Prop :=
  ∀ made inside after, Item.call made inside after ∈ everywhere items →
    Lp.RunsPosm made.message.context → Lp.ApprovedOrOwner read (sentBy made) t →
    SamePosition t made.start after ∧
      ∀ account, Lp.ApprovedOrOwner after account t → Lp.ApprovedOrOwner made.start account t

/-- `KeptAtEnds`, checked: every call to the position manager sent by an account that may act on
`t` at `read` leaves `t` the same and lets nobody new in at its return. -/
def keptByB (read : World) (t : U256) (items : List Item) : Bool :=
  (everywhere items).all fun
    | .call made _ after =>
      !runsPosmB made.message.context || !approvedOrOwnerB read (sentBy made) t ||
        (samePositionB t made.start after && noNewActorB made.start after t)
    | .step _ => true

theorem keptAtEnds_of_check {read : World} {t : U256} {items : List Item}
    (h : keptByB read t items = true) : KeptAtEnds read t items := by
  intro made inside after hmem hposm hread
  have := List.all_eq_true.mp h _ hmem
  simp only at this
  rw [(runsPosmB_iff _).mpr hposm, (approvedOrOwnerB_iff _ _ _).mpr hread] at this
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
  exact ⟨(samePositionB_iff _ _ _).mp this.1, noNewActor_of_check this.2⟩

/-- `PermitAccepted`, decided. -/
def permitAcceptedB (owner : Address) (t : U256) (made : Call) : Bool :=
  let cd := made.message.context.calldata
  runsPosmB made.message.context && succeeded made.result &&
    decide ((calldataSelector cd = selPermit ∧ calldataWord cd 1 = t.toNat) ∨
      (calldataSelector cd = selPermitForAll ∧ wordAddr (calldataWord cd 0) = owner ∧
        calldataWord cd 2 ≠ 0))

theorem permitAcceptedB_iff (owner : Address) (t : U256) (made : Call) :
    permitAcceptedB owner t made = true ↔ PermitAccepted owner t made := by
  unfold permitAcceptedB PermitAccepted
  simp only [Bool.and_eq_true, decide_eq_true_eq, runsPosmB_iff, and_assoc]

/-- `NoPermitAccepted`, decided: no call is one in which the position manager accepted a permit
for `t` or a permit-for-all for `owner`. -/
def noPermitB (owner : Address) (t : U256) (items : List Item) : Bool :=
  (everywhere items).all fun
    | .call made _ _ => !permitAcceptedB owner t made
    | .step _ => true

theorem noPermit_of_check {owner : Address} {t : U256} {items : List Item}
    (h : noPermitB owner t items = true) : NoPermitAccepted owner t items := by
  intro made inside after hmem hacc
  have := List.all_eq_true.mp h _ hmem
  simp only at this
  rw [(permitAcceptedB_iff owner t made).mpr hacc] at this
  exact absurd this (by decide)

/-- `NoCallFromZero`, decided. -/
def noCallFromZeroB (items : List Item) : Bool :=
  (everywhere items).all fun
    | .call made _ _ => !runsPosmB made.message.context || decide (sentBy made ≠ 0)
    | .step _ => true

theorem noCallFromZero_of_check {items : List Item} (h : noCallFromZeroB items = true) :
    NoCallFromZero items := by
  intro made inside after hmem hposm
  have := List.all_eq_true.mp h _ hmem
  simp only [(runsPosmB_iff _).mpr hposm, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
  exact this

/-! ### The second conclusion, refuted at one world -/

/-- **Where the check finds `account` able to act at `seen` but not at `read`, the implication the
second conclusion asserts there is false.** -/
theorem s2_fails_of_check {seen read : World} {account : Address} {t : U256}
    (hs : approvedOrOwnerB seen account t = true) (hr : approvedOrOwnerB read account t = false) :
    ¬ (Lp.ApprovedOrOwner seen account t → Lp.ApprovedOrOwner read account t) := by
  intro himp
  have := (approvedOrOwnerB_iff _ _ _).mpr (himp ((approvedOrOwnerB_iff _ _ _).mp hs))
  rw [hr] at this
  cases this

/-! ### Repair (b): `KeptBy`'s third part, about the calls nested in a member's call -/

/-- **The third part of `KeptBy`, alone**: inside every call to the position manager sent by an
account that may act on `t` at `read`, every nested call starts in a world where nobody may act on
`t` who could not where the outer call started. -/
def NestedClause (read : World) (t : U256) (items : List Item) : Prop :=
  ∀ made inside after, Item.call made inside after ∈ everywhere items →
    Lp.RunsPosm made.message.context → Lp.ApprovedOrOwner read (sentBy made) t →
    ∀ n ninside nafter, Item.call n ninside nafter ∈ everywhere inside →
      ∀ account, Lp.ApprovedOrOwner n.start account t → Lp.ApprovedOrOwner made.start account t

/-- **The first draft and the nested clause give `KeptBy`**, for any history and `run`: they speak
of every account, `KeptBy` of those whose operator word is kept apart. -/
theorem keptBy_of_parts {hist : History} {run : List Item} {read : World} {t : U256}
    {items : List Item} (hends : KeptAtEnds read t items) (hnested : NestedClause read t items) :
    KeptBy hist read t run items :=
  fun made inside after hmem hposm hread =>
    ⟨(hends made inside after hmem hposm hread).1,
      fun account _ => (hends made inside after hmem hposm hread).2 account,
      fun n ninside nafter hn account _ => hnested made inside after hmem hposm hread n ninside nafter hn account⟩

/-- A violation of the nested clause: a member's call to the position manager, a call nested in it,
and an account (the owner or the approved address where the nested call starts) that may act
there but not where the member's call started. -/
structure NestedViolation where
  outer : Call
  nested : Call
  account : Address

/-- The violations of the nested clause among the candidates (owner and approved address at each
nested call's start). -/
def nestedViolationB (read : World) (t : U256) (items : List Item) : List NestedViolation :=
  (everywhere items).flatMap fun
    | .call made inside _ =>
      if runsPosmB made.message.context && approvedOrOwnerB read (sentBy made) t then
        (everywhere inside).flatMap fun
          | .call n _ _ =>
            ([Lp.owner n.start t, Lp.approved n.start t].filter fun a =>
              approvedOrOwnerB n.start a t && !approvedOrOwnerB made.start a t).map
                fun a => ⟨made, n, a⟩
          | .step _ => []
      else []
    | .step _ => []

/-- **A violation the check finds refutes the nested clause**, and so `KeptBy`. -/
theorem not_nestedClause_of_check {read : World} {t : U256} {items : List Item}
    (h : nestedViolationB read t items ≠ []) : ¬ NestedClause read t items := by
  intro hc
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ h
  unfold nestedViolationB at hv
  simp only [List.mem_flatMap] at hv
  obtain ⟨item, hitem, hv⟩ := hv
  match item with
  | .step _ => simp only [List.not_mem_nil] at hv
  | .call made inside after =>
    simp only at hv
    split at hv
    · rename_i hguard
      simp only [Bool.and_eq_true] at hguard
      simp only [List.mem_flatMap] at hv
      obtain ⟨nitem, hn, hv⟩ := hv
      match nitem with
      | .step _ => simp only [List.not_mem_nil] at hv
      | .call n ninside nafter =>
        simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hv
        obtain ⟨a, ⟨_, hs, hr⟩, _⟩ := hv
        have := hc made inside after hitem ((runsPosmB_iff _).mp hguard.1)
          ((approvedOrOwnerB_iff _ _ _).mp hguard.2) n ninside nafter hn a
          ((approvedOrOwnerB_iff _ _ _).mp hs)
        rw [← approvedOrOwnerB_iff, hr] at this
        cases this
    · simp only [List.not_mem_nil] at hv

/-- **A violation the check finds refutes `KeptBy`**, in any history whose hash premise keeps the
violating account's operator word apart (`KeptBy`'s parts 2 and 3 speak of no other account). -/
theorem not_keptBy_of_check {hist : History} {run : List Item} {read : World} {t : U256}
    {items : List Item} {v : NestedViolation} (found : v ∈ nestedViolationB read t items)
    (apart : PosmSlotsApart hist read t v.account run) : ¬ KeptBy hist read t run items := by
  intro hk
  unfold nestedViolationB at found
  simp only [List.mem_flatMap] at found
  obtain ⟨item, hitem, hv⟩ := found
  match item with
  | .step _ => simp only [List.not_mem_nil] at hv
  | .call made inside after =>
    simp only at hv
    split at hv
    · rename_i hguard
      simp only [Bool.and_eq_true] at hguard
      simp only [List.mem_flatMap] at hv
      obtain ⟨nitem, hn, hv⟩ := hv
      match nitem with
      | .step _ => simp only [List.not_mem_nil] at hv
      | .call n ninside nafter =>
        simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hv
        obtain ⟨a, ⟨_, hs, hr⟩, rfl⟩ := hv
        have mayAct : Lp.ApprovedOrOwner made.start a t :=
          (hk made inside after hitem ((runsPosmB_iff _).mp hguard.1)
          ((approvedOrOwnerB_iff _ _ _).mp hguard.2)).2.2 n ninside nafter hn a apart
            ((approvedOrOwnerB_iff _ _ _).mp hs)
        rw [← approvedOrOwnerB_iff, hr] at mayAct
        cases mayAct
    · simp only [List.not_mem_nil] at hv

/-- **The nested clause, a sufficient check**: inside every call to the position manager sent by
an account that may act on `t` at `read`, every nested call starts with nobody able to act who
could not where the outer call started (`noNewActorB`). -/
def nestedClauseB (read : World) (t : U256) (items : List Item) : Bool :=
  (everywhere items).all fun
    | .call made inside _ =>
      !runsPosmB made.message.context || !approvedOrOwnerB read (sentBy made) t ||
        (everywhere inside).all fun
          | .call n _ _ => noNewActorB made.start n.start t
          | .step _ => true
    | .step _ => true

theorem nestedClause_of_check {read : World} {t : U256} {items : List Item}
    (h : nestedClauseB read t items = true) : NestedClause read t items := by
  intro made inside after hmem hposm hread n ninside nafter hn
  have := List.all_eq_true.mp h _ hmem
  simp only at this
  rw [(runsPosmB_iff _).mpr hposm, (approvedOrOwnerB_iff _ _ _).mpr hread] at this
  simp only [Bool.not_true, Bool.false_or] at this
  have hinner : noNewActorB made.start n.start t = true := List.all_eq_true.mp this _ hn
  exact noNewActor_of_check hinner

/-- **The two checks together show `KeptBy`**, the conduct premise as repaired. -/
theorem keptBy_of_check {hist : History} {run : List Item} {read : World} {t : U256}
    {items : List Item} (hends : keptByB read t items = true) (hnested : nestedClauseB read t items = true) :
    KeptBy hist read t run items :=
  keptBy_of_parts (keptAtEnds_of_check hends) (nestedClause_of_check hnested)

/-! ### The conclusion the withdrawal reads: `LeftTheSame` -/

/-- `LeftTheSame`, decided: every call to the position manager sent by an account that may act on
`t` where the call starts leaves `t` the same. -/
def leftTheSameB (t : U256) (items : List Item) : Bool :=
  (everywhere items).all fun
    | .call made _ after =>
      !runsPosmB made.message.context || !approvedOrOwnerB made.start (sentBy made) t ||
        samePositionB t made.start after
    | .step _ => true

theorem leftTheSameB_iff (t : U256) (items : List Item) :
    leftTheSameB t items = true ↔ LeftTheSame t items := by
  constructor
  · intro h made inside after hmem hposm hstart
    have := List.all_eq_true.mp h _ hmem
    simp only at this
    rw [(runsPosmB_iff _).mpr hposm, (approvedOrOwnerB_iff _ _ _).mpr hstart] at this
    simp only [Bool.not_true, Bool.false_or] at this
    exact (samePositionB_iff _ _ _).mp this
  · intro h
    refine List.all_eq_true.mpr fun item hmem => ?_
    match item, hmem with
    | .step _, _ => rfl
    | .call made inside after, hmem =>
      show (!runsPosmB made.message.context || !approvedOrOwnerB made.start (sentBy made) t ||
        samePositionB t made.start after) = true
      cases hp : runsPosmB made.message.context
      · rfl
      · cases hs : approvedOrOwnerB made.start (sentBy made) t
        · rfl
        · have hsame := (samePositionB_iff t made.start after).mpr
            (h made inside after hmem ((runsPosmB_iff _).mp hp) ((approvedOrOwnerB_iff _ _ _).mp hs))
          simp only [hsame, Bool.or_true]

/-- **Where the check is false, `LeftTheSame` is false.** -/
theorem not_leftTheSame_of_check {t : U256} {items : List Item} (h : leftTheSameB t items = false) :
    ¬ LeftTheSame t items := by
  intro hl
  rw [(leftTheSameB_iff t items).mpr hl] at h
  cases h

end Blanc.V4.Witness.Integrity

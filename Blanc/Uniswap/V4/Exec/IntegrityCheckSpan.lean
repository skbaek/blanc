import Blanc.Uniswap.V4.Exec.IntegrityCheck
import Blanc.Uniswap.V4.Exec.WithdrawalCheck
import Blanc.Uniswap.V4.Headline.Conduct

/-!
# Computable checks of the one conduct premise and of the companion's span

`Headline/Conduct.lean` states the one conduct premise (`OwnersSideSendsNothing`) and
`Headline/Integrity.lean` the companion's conclusion (`ClosedAndSameThroughout`, over the span
`OverWithdrawalSpan`). This module gives Boolean checks of those definitions that can be read on one
executed transaction, each proved to imply (or to be equivalent to) the definition it checks.

* `aboutB` is `PosmAction.About` (`aboutB_iff`); `actsQuietB` says no action of a list is about `t`.
* `NamesPosition` is decided where it can be: `notNamesB` decides its first three parts, and its
  modify part is decided by a certificate, a list of entry and actions whose request is the data
  (`quietCertB`). `not_namesPosition_of_check` shows a passing check refutes `NamesPosition`.
  A certificate is not parsed from the data: the caller names it, and the check compares the data
  with the request the certificate builds. So the check is sound and sufficient, not complete.
* `setsOpB` refutes `SetsOperator` (`not_setsOperator_of_check`); `ownersQuietB` is
  `OwnersSideSendsNothing` over a list of items (`ownersQuiet_of_check`); its signature part is
  `permitAcceptedB` (`Headline`'s `PermitAccepted`, `permitAcceptedB_iff`).
* `not_ownersQuiet_of_approve`: an approval of `t` by an account that may act on `t` refutes
  `OwnersSideSendsNothing`, whatever else the items do.
* `nobodyNewFreeB` implies `NobodyNewFree`, the second conclusion over a list of calls without the
  hash premise of `NobodyNewIn` (`nobodyNewFree_of_check`); this is stronger than `NobodyNewIn`
  for every run, so it gives `NobodyNewIn` with any hashed run.
* `spanInsidesC` computes the insides `OverWithdrawalSpan` reads from one attempt, and
  `overSpan_of_check` turns a check over them into the span's conjunct for that attempt
  (`attemptItemC_eq` identifies the computable attempt with `CallMade.attempt`).

The span of `v4_position_kept_throughout` also reads the blocks before the reading's successor
(`blockDid`) and the transaction's earlier part (`didSoFar`). These are not built here: the runs
land in a fresh block, so both lists are empty, and that is what `Exec/WitnessIntegritySpan.lean`
evaluates.
-/

namespace Blanc.V4.Witness.IntegritySpan

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline Blanc.V4.Witness.Additions
  Blanc.V4.Witness.Integrity

/-! ### What a call's data is about -/

/-- `PosmAction.About`, decided. -/
def aboutB (t : U256) (a : PosmAction) : Bool :=
  !decide (0x0b ≤ a.code ∧ a.code ≤ 0x16) && a.code != 0x02 && a.code != 0x05 &&
    (decide (a.params.length < 32) || a.params.take 32 == wordOf t.toNat)

theorem aboutB_iff (t : U256) (a : PosmAction) : aboutB t a = true ↔ a.About t := by
  unfold aboutB PosmAction.About PosmAction.Settles
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    bne_iff_ne, ne_eq, beq_iff_eq, Bool.or_eq_true, and_assoc]

/-- No action of `acts` is about `t`, decided. -/
def actsQuietB (t : U256) (acts : List PosmAction) : Bool := acts.all fun a => !aboutB t a

theorem actsQuietB_iff (t : U256) (acts : List PosmAction) :
    actsQuietB t acts = true ↔ ∀ a ∈ acts, ¬ a.About t := by
  unfold actsQuietB
  rw [List.all_eq_true]
  constructor
  · intro h a ha hab
    have := h a ha
    simp only [(aboutB_iff t a).mpr hab, Bool.not_true, Bool.false_eq_true] at this
  · intro h a ha
    cases hb : aboutB t a
    · rfl
    · exact absurd ((aboutB_iff t a).mp hb) (h a ha)

/-- A certificate that the data is the request running `acts` at entry `e` (`actionsRequest`), with
no action of `acts` about `t`: the modify part of `NamesPosition` is then false. -/
def quietCertB (t : U256) (cd : Bytes) (certs : List (Entry × List PosmAction)) : Bool :=
  certs.any fun c => cd == actionsRequest c.1 c.2 && decide (cd.length < 2 ^ 32) && actsQuietB t c.2

theorem quietCert_of_check {t : U256} {cd : Bytes} {certs : List (Entry × List PosmAction)}
    (h : quietCertB t cd certs = true) :
    ∃ entry acts, cd = actionsRequest entry acts ∧ cd.length < 2 ^ 32 ∧ ∀ a ∈ acts, ¬ a.About t := by
  unfold quietCertB at h
  obtain ⟨c, _, hc⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨hcd, hlen⟩, hq⟩ := hc
  exact ⟨c.1, c.2, hcd, hlen, (actsQuietB_iff t c.2).mp hq⟩

/-- The call's data names none of the first three kinds of position, and its modify part is
certified quiet. Decided, in place of `¬ NamesPosition`. -/
def notNamesB (t : U256) (cd : Bytes) (certs : List (Entry × List PosmAction)) : Bool :=
  !(calldataSelector cd == selApprove && calldataWord cd 1 == t.toNat) &&
  !((calldataSelector cd == selTransferFrom || calldataSelector cd == selSafeTransferFrom ||
      calldataSelector cd == selSafeTransferFromData) && calldataWord cd 2 == t.toNat) &&
  !((calldataSelector cd == selSubscribe || calldataSelector cd == selUnsubscribe) &&
      calldataWord cd 0 == t.toNat) &&
  (!(calldataSelector cd == selModifyLiquidities ||
      calldataSelector cd == selModifyLiquiditiesWithoutUnlock) || quietCertB t cd certs)

/-- **A passing check refutes `NamesPosition`**, so the data is not one the owner's side may send
about `t`. -/
theorem not_namesPosition_of_check {t : U256} {cd : Bytes} {certs : List (Entry × List PosmAction)}
    (h : notNamesB t cd certs = true) : ¬ NamesPosition t cd := by
  intro hn
  have hA : ¬ (calldataSelector cd = selApprove ∧ calldataWord cd 1 = t.toNat) := by
    rintro ⟨x, y⟩
    unfold notNamesB at h
    simp only [x, y, beq_self_eq_true, Bool.true_and, Bool.not_true, Bool.false_and,
      Bool.false_eq_true] at h
  have hB : ¬ ((calldataSelector cd = selTransferFrom ∨ calldataSelector cd = selSafeTransferFrom ∨
      calldataSelector cd = selSafeTransferFromData) ∧ calldataWord cd 2 = t.toNat) := by
    rintro ⟨x, y⟩
    unfold notNamesB at h
    rcases x with x | x | x <;>
      simp only [x, y, beq_self_eq_true, Bool.or_true, Bool.true_or, Bool.true_and, Bool.not_true,
        Bool.and_false, Bool.false_and, Bool.false_eq_true] at h
  have hC : ¬ ((calldataSelector cd = selSubscribe ∨ calldataSelector cd = selUnsubscribe) ∧
      calldataWord cd 0 = t.toNat) := by
    rintro ⟨x, y⟩
    unfold notNamesB at h
    rcases x with x | x <;>
      simp only [x, y, beq_self_eq_true, Bool.or_true, Bool.true_or, Bool.true_and, Bool.not_true,
        Bool.and_false, Bool.false_and, Bool.false_eq_true] at h
  have hD : ¬ ((calldataSelector cd = selModifyLiquidities ∨
      calldataSelector cd = selModifyLiquiditiesWithoutUnlock) ∧
      ¬ ∃ entry acts, cd = actionsRequest entry acts ∧ cd.length < 2 ^ 32 ∧ ∀ a ∈ acts, ¬ a.About t) := by
    rintro ⟨x, y⟩
    apply y
    have hq : quietCertB t cd certs = true := by
      unfold notNamesB at h
      rcases x with x | x <;>
        simp only [x, beq_self_eq_true, Bool.or_true, Bool.true_or, Bool.not_true, Bool.false_or,
          Bool.and_eq_true] at h <;>
        exact h.2
    exact quietCert_of_check hq
  simp only [NamesPosition] at hn
  rcases hn with h1 | h1 | h1 | h1
  · exact hA h1
  · exact hB h1
  · exact hC h1
  · exact hD h1

/-! ### Whom the owner's side may let act: `SetsOperator` -/

/-- `SetsOperator` is false of the data, decided. -/
def setsOpB (cd : Bytes) : Bool :=
  !(calldataSelector cd == selSetApprovalForAll && calldataWord cd 1 != 0)

theorem not_setsOperator_of_check {cd : Bytes} (h : setsOpB cd = true) : ¬ SetsOperator cd := by
  rintro ⟨x, y⟩
  have hb : (calldataWord cd 1 != 0) = true := bne_iff_ne.mpr y
  unfold setsOpB at h
  simp only [x, hb, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_eq_true] at h

/-! ### `OwnersSideSendsNothing`, over a list of items -/

/-- `OwnersSideSendsNothing`, decided over the calls of a list: each call to the position manager
(1) sent by an account that may act on `t` in `read`, if it succeeded, names no position `t`
(`notNamesB`); (2) sent by the owner, if it succeeded, sets no operator (`setsOpB`); (3) is not a permit for `t` or permit-for-all for the
owner that the position manager accepted (`permitAcceptedB`). -/
def ownersQuietB (read : World) (t : U256) (certs : List (Entry × List PosmAction))
    (items : List Item) : Bool :=
  (everywhere items).all fun
    | .call made _ _ =>
      !runsPosmB made.message.context ||
        ((!succeeded made.result || !approvedOrOwnerB read (sentBy made) t ||
            notNamesB t made.message.context.calldata certs) &&
          (!succeeded made.result || !decide (sentBy made = Lp.owner read t) ||
            setsOpB made.message.context.calldata) &&
          !permitAcceptedB (Lp.owner read t) t made)
    | .step _ => true

theorem ownersQuiet_of_check {read : World} {t : U256} {certs : List (Entry × List PosmAction)}
    {items : List Item} (h : ownersQuietB read t certs items = true) :
    OwnersSideSendsNothing read t items := by
  intro made inside after hmem hposm
  have := List.all_eq_true.mp h _ hmem
  simp only [(runsPosmB_iff _).mpr hposm, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
  obtain ⟨⟨h1, h2⟩, h3⟩ := this
  refine ⟨fun hok hap => ?_, fun hok hown => ?_, fun hp => ?_⟩
  · have hA := (approvedOrOwnerB_iff _ _ _).mpr hap
    rw [hok, hA] at h1
    exact not_namesPosition_of_check (by simpa only [Bool.not_true, Bool.false_or] using h1)
  · have hB : decide (sentBy made = Lp.owner read t) = true := decide_eq_true hown
    rw [hok, hB] at h2
    exact not_setsOperator_of_check (by simpa only [Bool.not_true, Bool.false_or] using h2)
  · have hC := (permitAcceptedB_iff _ _ _).mpr hp
    rw [hC] at h3
    simp only [Bool.not_true, Bool.false_eq_true] at h3

/-- **An approval of `t` that succeeded, by an account that may act on `t`, refutes
`OwnersSideSendsNothing`.** -/
theorem not_ownersQuiet_of_approve {read : World} {t : U256} {items : List Item} {made : Call}
    {inside : List Item} {after : World} (hmem : Item.call made inside after ∈ everywhere items)
    (hposm : Lp.RunsPosm made.message.context) (hok : succeeded made.result = true) (hread : Lp.ApprovedOrOwner read (sentBy made) t)
    (hsel : calldataSelector made.message.context.calldata = selApprove)
    (hw : calldataWord made.message.context.calldata 1 = t.toNat) :
    ¬ OwnersSideSendsNothing read t items := by
  intro hq
  exact (hq made inside after hmem hposm).1 hok hread (Or.inl ⟨hsel, hw⟩)

/-! ### The second conclusion's nobody-new part, without the hash premise -/

/-- **Nobody who may act on `t` where a call of `items` starts could not act on it in `read`**,
for every account, decided (`noNewActorB`, read from `read` to each call's start). -/
def NobodyNewFree (read : World) (t : U256) (items : List Item) : Prop :=
  ∀ made inside after, Item.call made inside after ∈ everywhere items →
    ∀ account, Lp.ApprovedOrOwner made.start account t → Lp.ApprovedOrOwner read account t

def nobodyNewFreeB (read : World) (t : U256) (items : List Item) : Bool :=
  (everywhere items).all fun
    | .call made _ _ => noNewActorB read made.start t
    | .step _ => true

theorem nobodyNewFree_of_check {read : World} {t : U256} {items : List Item}
    (h : nobodyNewFreeB read t items = true) : NobodyNewFree read t items := by
  intro made inside after hmem account hacc
  have := List.all_eq_true.mp h _ hmem
  simp only at this
  exact noNewActor_of_check this account hacc

/-! ### The span of a withdrawal attempt -/

/-- The computable attempt of a call: its own frames' kept insides (`CallMade.attempt`). -/
def attemptItemC (made : Call) (inside : List Item) (after : World) : Item :=
  .call made (Blanc.V4.Witness.Withdrawal.keepingC oursB inside) after

theorem attemptItemC_eq (made : Call) (inside : List Item) (after : World) :
    attemptItemC made inside after = CallMade.attempt ⟨made, inside, after⟩ := by
  unfold attemptItemC CallMade.attempt
  rw [Blanc.V4.Witness.Withdrawal.keepingC_eq inside oursB Lp.Ours oursB_iff]

/-- The insides `OverWithdrawalSpan` reads from one item: those of the calls the item's own frames
made to outside code (not the two contracts), as `ownCallsC` lists them. -/
def spanInsidesC (attempt : Item) : List (List Item) :=
  (ownCallsC [attempt]).filterMap fun
    | .call made inside _ => if oursB made.message.context then none else some inside
    | .step _ => none

/-- **A check over the span's insides is the span's conjunct**: every call in `callsAmong` of the
attempt's own calls that is not one of the two contracts has an inside that passes. -/
theorem overSpan_of_check (P : List Item → Prop) (attempt : Item)
    (hP : ∀ L ∈ spanInsidesC attempt, P L) :
    ∀ c ∈ callsAmong (ownCalls [attempt]), ¬ Lp.Ours c.call.message.context → P c.inside := by
  intro c hc hnot
  have hc' := hc
  rw [← ownCallsC_eq] at hc'
  simp only [callsAmong, List.mem_filterMap] at hc'
  obtain ⟨item, hitem, hf⟩ := hc'
  match item, hitem, hf with
  | .step _, _, hf => cases hf
  | .call m i af, hitem, hf =>
    have hcm : c = ⟨m, i, af⟩ := by
      simp only [Option.some.injEq] at hf
      exact hf.symm
    subst hcm
    apply hP
    unfold spanInsidesC
    rw [List.mem_filterMap]
    refine ⟨.call m i af, hitem, ?_⟩
    have hf' : oursB m.message.context = false := by
      cases h : oursB m.message.context
      · rfl
      · exact absurd ((oursB_iff _).mp h) hnot
    simp only [hf', Bool.false_eq_true, ↓reduceIte]

/-! ### The call statement's conduct: `KeptAsReadInside` -/

/-- `KeptAsReadInside`, checked: over each inside the span reads from `run` (`spanInsidesC`),
`KeptBy` for `read` (its two checks) and `NoPermitAccepted` for the owner in `read`. -/
def keptAsReadInsideB (read : World) (t : U256) (run : Item) : Bool :=
  (spanInsidesC run).all fun L =>
    Blanc.V4.Witness.Integrity.keptByB read t L && Blanc.V4.Witness.Integrity.nestedClauseB read t L &&
      Blanc.V4.Witness.Integrity.noPermitB (Lp.owner read t) t L

theorem keptAsReadInside_of_check {hist : History} {read : World} {t : U256} {hashed : List Item}
    {run : Item} (h : keptAsReadInsideB read t run = true) : KeptAsReadInside hist read t hashed run := by
  have hall := List.all_eq_true.mp h
  refine And.intro (overSpan_of_check _ run fun L hL => ?_) (overSpan_of_check _ run fun L hL => ?_)
  · have hL' := hall L hL
    rw [Bool.and_eq_true, Bool.and_eq_true] at hL'
    exact Blanc.V4.Witness.Integrity.keptBy_of_check hL'.1.1 hL'.1.2
  · have hL' := hall L hL
    rw [Bool.and_eq_true] at hL'
    exact Blanc.V4.Witness.Integrity.noPermit_of_check hL'.2

/-! ### The call statement's hash premises, for the position manager

`CertainInside`'s position-manager part (the second half of `WithdrawalSlotsApart`) and its callers'
part (`CallersApartInside`) are decided here. The manager's half (`ManagerSlotsApart`) lists its
words through a `Finset`, whose list is not computable, so it is not checked. -/

/-- `SlotsApart` (`Headline/Solvency.lean`), decided. -/
def slotsApartB (plain : Nat) (P : List Bytes) : Bool :=
  P.all (fun x => P.all fun y =>
      decide (x = y) || decide (8 < Blanc.V4.Headline.slotDistance (keccakN x) (keccakN y))) &&
    P.all fun x => decide (plain + 1 ≤ keccakN x ∧ keccakN x + 8 ≤ 2 ^ 256)

theorem slotsApart_of_check {plain : Nat} {P : List Bytes} (h : slotsApartB plain P = true) :
    Blanc.V4.Headline.SlotsApart plain P := by
  unfold slotsApartB at h
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  refine ⟨fun x hx y hy hne => ?_, fun x hx => of_decide_eq_true (h.2 x hx)⟩
  have hxy := List.all_eq_true.mp (h.1 x hx) y hy
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hxy
  exact hxy.resolve_left hne

/-- `PosmSlotsApart`, decided. -/
def posmSlotsApartB (hist : History) (w : World) (t : U256) (a : Address) (run : List Item) : Bool :=
  slotsApartB Posm.plainSlots
    ((hist.runs.flatMap fun r => hashedBy Posm.addr (blockDid r)) ++ hashedBy Posm.addr run ++
      (Posm.listedPre w t a ++ [asciiBytes "LockedBy"]))

theorem posmSlotsApart_of_check {hist : History} {w : World} {t : U256} {a : Address}
    {run : List Item} (h : posmSlotsApartB hist w t a run = true) : PosmSlotsApart hist w t a run :=
  slotsApart_of_check h

/-- `CallersSlotsApartIn`, decided over one list of items. -/
def callersSlotsApartInB (hist : History) (read : World) (t : U256) (hashed items : List Item) :
    Bool :=
  (everywhere items).all fun
    | .call made _ _ => !runsPosmB made.message.context || posmSlotsApartB hist read t (sentBy made) hashed
    | .step _ => true

/-- `CallersApartInside`, decided: `CallersSlotsApartIn` over each inside the span reads from
`run`. -/
def callersApartInsideB (hist : History) (read : World) (t : U256) (hashed : List Item)
    (run : Item) : Bool :=
  (spanInsidesC run).all (callersSlotsApartInB hist read t hashed)

theorem callersApartInside_of_check {hist : History} {read : World} {t : U256}
    {hashed : List Item} {run : Item} (h : callersApartInsideB hist read t hashed run = true) :
    CallersApartInside hist read t hashed run := by
  refine overSpan_of_check _ run fun L hL => ?_
  intro made inside after hmem hposm
  have hL' := List.all_eq_true.mp (List.all_eq_true.mp h L hL) _ hmem
  simp only at hL'
  rw [(runsPosmB_iff _).mpr hposm, Bool.not_true, Bool.false_or] at hL'
  exact posmSlotsApart_of_check hL'

end Blanc.V4.Witness.IntegritySpan

import Blanc.Composition.Uniswap.V4.Headline.IntegrityAdditions

/-!
# A computable check of the additions statement's definitions, proved sound

`v4_adds_as_asked_headline` (`Headline/IntegrityAdditions.lean`) reads the calls the two contracts'
own code made through `contractCalls`, which is noncomputable (a classical `if`). This module
gives its computable counterpart (`contractCallsC`, proved equal by `contractCallsC_eq`) and
Boolean checks of the statement's parts, each proved to imply the part it checks:

* `carriesB` implies `CarriesAddition`; `keyFiledB` implies `Addition.KeyFiledAsNamed`;
  `paySettlesB` implies `Payment.Settles`; `hookTakesNoShareB` is `HookTakesNoShare`
  (`hookTakesNoShareB_iff`);
* `addedAsAskedB` implies `AddedAsAsked` (`addedAsAsked_of_check`), through
  `liquidityCallsC_eq`, `charged_of_check` and `feesSettled_of_check`.

The executed witness (`Exec/WitnessAdditions.lean`) evaluates these checks on runs of the
deployed position manager and manager in Jaune. Only the top-level names of the statement's module
are used.
-/

namespace Blanc.V4.Witness.Additions

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-! ### The calls the two contracts' own code made, computably -/

/-- `Lp.Ours`, decided. -/
def oursB (ctx : CallContext) : Bool :=
  decide ((ctx.recipient = manager ∧ ctx.code = managerCode) ∨
    (ctx.recipient = Posm.addr ∧ ctx.code = Posm.code))

theorem oursB_iff (ctx : CallContext) : oursB ctx = true ↔ Lp.Ours ctx := by
  unfold oursB Lp.Ours
  exact decide_eq_true_iff

/-- `Lp.RunsPosm`, decided. -/
def runsPosmB (ctx : CallContext) : Bool := decide (ctx.recipient = Posm.addr ∧ ctx.code = Posm.code)

theorem runsPosmB_iff (ctx : CallContext) : runsPosmB ctx = true ↔ Lp.RunsPosm ctx := by
  unfold runsPosmB Lp.RunsPosm
  exact decide_eq_true_iff

/-- `ownCalls`, with a decided test in place of the classical one. -/
def ownCallsC : List Item → List Item
  | [] => []
  | .step _ :: rest => ownCallsC rest
  | .call made inside after :: rest =>
    .call made inside after ::
      ((if oursB made.message.context then ownCallsC inside else []) ++ ownCallsC rest)

theorem ownCallsC_eq : ∀ l : List Item, ownCallsC l = ownCalls l
  | [] => by rw [ownCallsC, ownCalls]
  | .step _ :: rest => by rw [ownCallsC, ownCalls, ownCallsC_eq rest]
  | .call made inside after :: rest => by
    rw [ownCallsC, ownCalls, ownCallsC_eq inside, ownCallsC_eq rest]
    by_cases h : Lp.Ours made.message.context <;>
      simp only [oursB_iff, h, ↓reduceIte, List.nil_append]

/-- The calls in preorder, descending only into the two contracts' own code. -/
def contractCallsC : List Item → List CallMade
  | [] => []
  | .step _ :: rest => contractCallsC rest
  | .call made inside after :: rest =>
    ⟨made, inside, after⟩ ::
      ((if oursB made.message.context then contractCallsC inside else []) ++ contractCallsC rest)

theorem contractCallsC_eq : ∀ items : List Item, contractCallsC items = contractCalls items
  | [] => by rw [contractCallsC, contractCalls]
  | .step _ :: rest => by rw [contractCallsC, contractCalls, contractCallsC_eq rest]
  | .call made inside after :: rest => by
    rw [contractCallsC, contractCalls, contractCallsC_eq inside, contractCallsC_eq rest]
    by_cases h : Lp.Ours made.message.context <;>
      simp only [oursB_iff, h, ↓reduceIte, List.nil_append]

/-- `ByPosmToManager`, decided. -/
def byPosmToManagerB (sel : Nat) (made : Call) : Bool :=
  (match made.caller with
    | some ctx => runsPosmB ctx
    | none => false) &&
    decide (made.message.context.recipient = manager) &&
    decide (calldataSelector made.message.context.calldata = sel)

theorem byPosmToManagerB_iff (sel : Nat) (made : Call) :
    byPosmToManagerB sel made = true ↔ ByPosmToManager sel made := by
  unfold byPosmToManagerB ByPosmToManager
  cases h : made.caller <;>
    simp only [Bool.and_eq_true, runsPosmB_iff, decide_eq_true_eq, and_assoc, Option.some.injEq,
      exists_eq_left', Bool.false_and, Bool.false_eq_true, reduceCtorEq, false_and, exists_const]

/-- `liquidityCallsIn`, computably. -/
def liquidityCallsC (run : Item) : List CallMade :=
  (contractCallsC [run]).filter fun c => byPosmToManagerB selModifyLiquidity c.call

theorem liquidityCallsC_eq (run : Item) : liquidityCallsC run = liquidityCallsIn run := by
  unfold liquidityCallsC liquidityCallsIn
  rw [contractCallsC_eq]
  apply List.filter_congr
  intro c _
  rw [Bool.eq_iff_iff, byPosmToManagerB_iff]
  simp only [decide_eq_true_eq]

/-! ### The premises about the call -/

/-- `CarriesAddition`, decided. -/
def carriesB (entry : Entry) (move : Addition) (ask : AddAsk) (pay : Payment) (made : Call) : Bool :=
  runsPosmB made.message.context &&
    decide (made.message.context.calldata = additionRequest entry move ask pay) &&
    succeeded made.result

theorem carries_of_check {entry : Entry} {move : Addition} {ask : AddAsk} {pay : Payment}
    {made : Call} (h : carriesB entry move ask pay made = true) :
    CarriesAddition entry move ask pay made := by
  unfold carriesB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨(runsPosmB_iff _).mp h.1.1, h.1.2, h.2⟩

/-- `Addition.KeyFiledAsNamed`, decided. -/
def keyFiledB (move : Addition) (w : World) : Bool :=
  match move with
  | .mint key .. =>
    let filed := filedUnder w (bits key.id 56 200)
    decide ((filed.tickSpacing : Int) = 0 ∨ filed = key)
  | .increase _ => true

theorem keyFiled_of_check {move : Addition} {w : World} (h : keyFiledB move w = true) :
    move.KeyFiledAsNamed w := by
  cases move with
  | mint key lo hi owner => simpa only [keyFiledB, Addition.KeyFiledAsNamed, decide_eq_true_eq] using h
  | increase t => trivial

/-- `Payment.Settles`, decided. -/
def paySettlesB (pay : Payment) : Bool :=
  pay.before.all (fun a => decide (0x0b ≤ a.code ∧ a.code ≤ 0x16)) &&
    pay.after.all (fun a => decide (0x0b ≤ a.code ∧ a.code ≤ 0x16))

theorem paySettles_of_check {pay : Payment} (h : paySettlesB pay = true) : pay.Settles := by
  unfold paySettlesB at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨fun a ha => h.1 a ha, fun a ha => h.2 a ha⟩

/-! ### The conclusion -/

/-- `HookTakesNoShare`, decided. -/
def hookTakesNoShareB (key : PoolKey) (figure : Nat) : Bool :=
  if 0 < figure then hookHas key.hooks 1 == false else hookHas key.hooks 0 == false

theorem hookTakesNoShareB_iff (key : PoolKey) (figure : Nat) :
    hookTakesNoShareB key figure = true ↔ HookTakesNoShare key figure := by
  unfold hookTakesNoShareB HookTakesNoShare
  split <;> simp only [beq_false, Bool.not_eq_eq_eq_not, Bool.not_true]

/-- Both sides. -/
def bothSides (f : Side → Bool) : Bool := f .token0 && f .token1

theorem of_bothSides {f : Side → Bool} (h : bothSides f = true) (side : Side) : f side = true := by
  unfold bothSides at h
  simp only [Bool.and_eq_true] at h
  cases side
  · exact h.1
  · exact h.2

/-- `Charged`'s first part on a side: the charge net of fees is within the maximum. -/
def withinMaxB (ask : AddAsk) (out : Bytes) (side : Side) : Bool :=
  decide (-netOfFees out side ≤ ask.maxOn side)

/-- `Charged`'s second part on a side, without its antecedent: the charge net of fees is the
specification's amount. -/
def exactB (ask : AddAsk) (p : Pos) (poolRead : World) (out : Bytes) (side : Side) : Bool :=
  decide (netOfFees out side = -(Blanc.CL.principalUp side.idx ask.liquidity.val p.lo p.hi
    (sqrtPrice poolRead p.key) (tick poolRead p.key) : Int))

/-- `Charged`, decided. -/
def chargedB (ask : AddAsk) (p : Pos) (poolRead : World) (out : Bytes) : Bool :=
  bothSides (withinMaxB ask out) &&
    (!hookTakesNoShareB p.key ask.liquidity.val || bothSides (exactB ask p poolRead out))

theorem charged_of_check {ask : AddAsk} {p : Pos} {poolRead : World} {out : Bytes}
    (h : chargedB ask p poolRead out = true) : Charged ask p poolRead out := by
  unfold chargedB at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  refine ⟨fun side => of_decide_eq_true (of_bothSides h.1 side), fun hn side => ?_⟩
  rcases h.2 with hf | he
  · rw [(hookTakesNoShareB_iff _ _).mpr hn] at hf
    cases hf
  · exact of_decide_eq_true (of_bothSides he side)

/-- `FeesSettled`'s two parts on a side. -/
def feesSettledOnB (t : U256) (p : Pos) (liq : CallMade) (out : Bytes) (after : World)
    (side : Side) : Bool :=
  decide (feesReported out side = Lp.feesOwed (readsPoolIn liq.call liq.inside) t side.idx) &&
    decide (positionLast after p side.idx = feeGrowthInsideAt (snapshotWorld liq) p.key side.idx p.lo p.hi)

/-- `FeesSettled`, decided. -/
def feesSettledB (t : U256) (p : Pos) (liq : CallMade) (out : Bytes) (after : World) : Bool :=
  bothSides (feesSettledOnB t p liq out after)

theorem feesSettled_of_check {t : U256} {p : Pos} {liq : CallMade} {out : Bytes} {after : World}
    (h : feesSettledB t p liq out after = true) : FeesSettled t p liq out after := by
  unfold feesSettledB at h
  have hs := of_bothSides h
  unfold feesSettledOnB at hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
  exact ⟨fun side => (hs side).1, fun side => (hs side).2⟩

/-- `Addition.Before`, decided. -/
def beforeB (move : Addition) (w : World) : Bool :=
  match move with
  | .mint .. => decide (Lp.owner w (nextPositionNumber w) = 0)
  | .increase t => decide (Lp.owner w t ≠ 0)

theorem before_of_check {move : Addition} {w : World} (h : beforeB move w = true) : move.Before w := by
  cases move with
  | mint key lo hi owner => simpa only [beforeB, Addition.Before, decide_eq_true_eq] using h
  | increase t => simpa only [beforeB, Addition.Before, decide_eq_true_eq] using h

/-- **The seven parts of `AddedAsAsked`, each decided**, once the position manager's only liquidity
call `liq` and its reply `out` are found; `none` if there is not exactly one such call or it did
not succeed. -/
def addedPartsB (move : Addition) (ask : AddAsk) (made : Call) (inside : List Item) (after : World) :
    Option (CallMade × Bytes × List (String × Bool)) :=
  let t := move.tokenId made.start
  let p := move.pos made.start
  match liquidityCallsC (.call made inside after) with
  | [liq] =>
    match liq.call.result with
    | .ok (.success out ..) =>
      some (liq, out,
        [("1 asks once, as named", decide (liq.call.message.context.calldata = addCalldata p ask)),
         ("2 charged", chargedB ask p (readsPoolIn liq.call liq.inside) out),
         ("3 fees settled", feesSettledB t p liq out after),
         ("4 the position named", decide (Lp.position after t = p)),
         ("5 liquidity up by the figure",
           decide (Lp.liquidity after t = move.liquidityBefore made.start + ask.liquidity.val)),
         ("6 held as named", decide (Lp.owner after t = move.holder made)),
         ("7 before", beforeB move made.start)])
    | _ => none
  | _ => none

/-- `AddedAsAsked`, decided. -/
def addedAsAskedB (move : Addition) (ask : AddAsk) (made : Call) (inside : List Item)
    (after : World) : Bool :=
  let t := move.tokenId made.start
  let p := move.pos made.start
  match liquidityCallsC (.call made inside after) with
  | [liq] =>
    match liq.call.result with
    | .ok (.success out ..) =>
      decide (liq.call.message.context.calldata = addCalldata p ask) &&
        chargedB ask p (readsPoolIn liq.call liq.inside) out &&
        feesSettledB t p liq out after &&
        decide (Lp.position after t = p) &&
        decide (Lp.liquidity after t = move.liquidityBefore made.start + ask.liquidity.val) &&
        decide (Lp.owner after t = move.holder made) &&
        beforeB move made.start
    | _ => false
  | _ => false

/-- **The check is sound**: where it says yes, the addition was made as asked. -/
theorem addedAsAsked_of_check {move : Addition} {ask : AddAsk} {made : Call} {inside : List Item}
    {after : World} (h : addedAsAskedB move ask made inside after = true) :
    AddedAsAsked move ask made inside after := by
  unfold addedAsAskedB at h
  split at h
  · rename_i liq hl
    split at h
    · rename_i out gl sg w' sub tr hr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨hcd, hch⟩, hfs⟩, hpos⟩, hliq⟩, hown⟩, hbef⟩ := h
      refine ⟨liq, out, ⟨?_, hcd, gl, sg, w', sub, tr, hr⟩, charged_of_check hch,
        feesSettled_of_check hfs, hpos, hliq, hown, before_of_check hbef⟩
      rw [← liquidityCallsC_eq]
      exact hl
    · cases h
  · cases h

end Blanc.V4.Witness.Additions

import Blanc.Chain.CodeHistoryOperationInput
import Blanc.Chain.CodeHistoryTopSuffix
import Blanc.Chain.CodeHistorySettlementCut

/-! Code propagation from the start of an operation, or from a quiet cut in its own points. -/

namespace Blanc.Chain

open Jaune Blanc.Lift

variable {a : Address} {code : ByteArray}

variable [SteadyCode code]

/-- A trace can be entered with the code already stored at `a`, or seeded at a quiet coded point.
Either route supplies the code to the next trace segment. -/
structure CodePropagation (a : Address) (code : ByteArray) (pts : List Point) (before after : State) : Prop where
  fromStart : before.getCode a = code →
    CodePoints a code pts ∧ after.getCode a = code
  fromQuiet : ∀ i pt, pts[i]? = some pt → Quiet a pt →
    pt.world.state.getCode a = code →
      CodePoints a code (pts.drop i) ∧ after.getCode a = code

omit [SteadyCode code] in
theorem CodePropagation.nil (s : State) : CodePropagation a code [] s s :=
  ⟨fun hc => ⟨(fun _ h => nomatch h), hc⟩, fun i _ hi => by rw [List.getElem?_nil] at hi; cases hi⟩

omit [SteadyCode code] in
theorem CodePropagation.append {l r : List Point} {s t u : State}
    (hl : CodePropagation a code l s t) (hr : CodePropagation a code r t u) :
    CodePropagation a code (l ++ r) s u where
  fromStart hc := by
    obtain ⟨hp, hnext⟩ := hl.fromStart hc
    obtain ⟨hq, hfinal⟩ := hr.fromStart hnext
    exact ⟨codePoints_append hp hq, hfinal⟩
  fromQuiet i pt hi hq hc := by
    rcases drop_at_append hi with ⟨h, hd⟩ | ⟨h, hd⟩
    · obtain ⟨hp, hnext⟩ := hl.fromQuiet i pt h hq hc
      obtain ⟨hr, hfinal⟩ := hr.fromStart hnext
      rw [hd]
      exact ⟨codePoints_append hp hr, hfinal⟩
    · rw [hd]
      exact hr.fromQuiet _ pt h hq hc

omit [SteadyCode code] in
theorem CodePropagation.mark (pt : Point) (hv : pt.visit = none) :
    CodePropagation a code [pt] pt.world.state pt.world.state where
  fromStart hc := ⟨codePoints_cons (pointCode_of_noVisit hv hc) (fun _ h => nomatch h), hc⟩
  fromQuiet i p hi _ hc := by
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst p
      exact ⟨codePoints_cons (pointCode_of_noVisit hv hc) (fun _ h => nomatch h), hc⟩
    | succ i => simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at hi

/-- The message's trace and the transaction's gas refunds and scans preserve the seed from
the transaction's prepared checkpoint to the accepted output. -/
private theorem tx_code_after_checkpoint {block : BlockContext} (b : Nat) {q : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {run : Transaction.Result} {bo : BlockOutput}
    (hn : block.rules.stateGas = none) (h : Transaction.run block q bout tx index = .ok (run, bo)) :
    CodePropagation a code (topPoints b run.messageResult ++ txSettlementPoints b run)
      run.entry.checkpoint.world.state run.state := by
  obtain ⟨_, prepared, hp, hentry, htop⟩ := transaction_run_input h
  obtain ⟨_, hb, hin, hinit⟩ := transaction_prepare_start hp
  rw [← hentry] at hb hin hinit
  have hn' : run.entry.message.context.block.rules.stateGas = none := by rw [hb]; exact hn
  have hstate := txState_eq_sweep h
  refine ⟨?_, ?_⟩
  · intro hc
    obtain ⟨hpts, heffects, hdel⟩ := top_code_from_input b hn' hin (hinit _) hc htop
    obtain ⟨hsettle, hfinal⟩ := tx_settlement_code_from_message b heffects hdel
    exact ⟨codePoints_append hpts hsettle, hstate ▸ hfinal⟩
  · intro i pt hi hq hc
    rcases drop_at_append hi with ⟨htoppt, hdrop⟩ | ⟨hsettlept, hdrop⟩
    · obtain ⟨hpts, heffects, hdel⟩ := top_code_quiet_suffix b hn' hin (hinit _) htop htoppt hq hc
      obtain ⟨hsettle, hfinal⟩ := tx_settlement_code_from_message b heffects hdel
      exact ⟨hdrop ▸ codePoints_append hpts hsettle, hstate ▸ hfinal⟩
    · obtain ⟨hpts, hfinal⟩ := tx_settlement_code_quiet_suffix b hsettlept hc hq
      exact ⟨hdrop ▸ hpts, hstate ▸ hfinal⟩

private theorem tx_code_propagates {block : BlockContext} (b : Nat) {q : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {run : Transaction.Result} {bo : BlockOutput}
    (hn : block.rules.stateGas = none) (h : Transaction.run block q bout tx index = .ok (run, bo)) :
    CodePropagation a code (txPoints b run) q run.state := by
  obtain ⟨_, prepared, hp, hentry, _⟩ := transaction_run_input h
  have horig := (transaction_prepare_start hp).1
  rw [← hentry] at horig
  rw [txPoints_eq_settlement, horig]
  let first : Point := {world := stateWorld q, block := b}
  let checkpoint : Point := {world := run.entry.checkpoint.world, block := b}
  have hinitial : CodePropagation a code [first] q checkpoint.world.state := by
    refine ⟨?_, ?_⟩
    · intro hc
      have hs := (transaction_prepare_code SteadyCode.size_ne hc hp).2.2
      rw [← hentry] at hs
      exact ⟨(CodePropagation.mark first rfl).fromStart hc |>.1, hs⟩
    · intro i pt hi _ hc
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst pt
        have hs := (transaction_prepare_code SteadyCode.size_ne hc hp).2.2
        rw [← hentry] at hs
        exact ⟨(CodePropagation.mark first rfl).fromStart hc |>.1, hs⟩
      | succ i => simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at hi
  exact hinitial.append ((CodePropagation.mark checkpoint rfl).append (tx_code_after_checkpoint b hn h))

private theorem sys_code_propagates {block : BlockContext} (b : Nat) {q : State} {target : Address}
    {data : Bytes} {sr : SystemCall.Result}
    (hn : block.rules.stateGas = none)
    (h : SystemCall.run block q target (q.getCode target) data = .ok sr) :
    CodePropagation a code (sysPoints b sr) q sr.settlement.state := by
  obtain ⟨hstate, hblock, hin, hinit, htop⟩ := systemRun_input h
  have hn' : sr.input.message.context.block.rules.stateGas = none := by rw [hblock]; exact hn
  have hmessage : CodePropagation a code (topPoints b sr.messageResult) sr.input.checkpoint.world.state sr.settlement.state :=
    ⟨fun hc =>
        let ht := top_code_from_input b hn' hin (hinit _) hc htop
        ⟨ht.1, ht.2.1⟩,
      fun i pt hi hq hc =>
        let ht := top_code_quiet_suffix b hn' hin (hinit _) htop hi hq hc
        ⟨ht.1, ht.2.1⟩⟩
  unfold sysPoints
  rw [← hstate]
  exact (CodePropagation.mark {world := sr.input.checkpoint.world, block := b} rfl).append hmessage

private theorem withdrawal_code_propagates (b : Nat) (q : State) (ws : List Withdrawal) :
    CodePropagation a code ((ws.scanl withdrawalStep q).tail.map (settlementPoint b ·)) q
      (processWithdrawalsState q ws) := by
  have hkeep (s : State) (wd : Withdrawal) (hc : s.getCode a = code) :
      (withdrawalStep s wd).getCode a = code :=
    code_addBalance SteadyCode.size_ne hc _ _
  have hlast : processWithdrawalsState q ws = ((ws.scanl withdrawalStep q).getLast?.getD q) :=
    (scanl_getLast _ _ _).symm
  refine ⟨?_, ?_⟩
  · intro hc
    have hpoints := code_scan (xs := ws) hc hkeep
    refine ⟨fun pt hp => ?_, hlast ▸ code_last hc hpoints⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hp
    exact pointCode_of_noVisit rfl (hpoints s (List.mem_of_mem_tail hs))
  · intro i pt hp _ hc
    obtain ⟨st, hs, rfl, hdrop⟩ := scan_tail_map_cut withdrawalStep (settlementPoint b ·) ws q i pt hp
    have hpoints := code_scan (xs := ws.drop (i + 1)) hc hkeep
    refine ⟨?_, ?_⟩
    · rw [hdrop]
      intro pt hpt
      obtain ⟨s, hm, rfl⟩ := List.mem_map.mp hpt
      exact pointCode_of_noVisit rfl (hpoints s hm)
    · rw [hlast, scanl_final_after_cut _ _ _ _ _ hs]
      exact code_last hc hpoints

private theorem rewards_code_propagates (b : Nat) (q : State) (cb : Address)
    (reward : Nat) (credits : List (Address × Nat)) :
    CodePropagation a code (opPoints b q (.rewards cb reward credits)) q
      (opAfter q (.rewards cb reward credits)) := by
  let s := opAfter q (.rewards cb reward credits)
  have hpres (hc : q.getCode a = code) : s.getCode a = code := by
    have hcredit := code_addBalance SteadyCode.size_ne hc cb reward.toU256
    change (creditAll credits (q.addBalance cb reward.toU256)).getCode a = code
    unfold creditAll
    rw [← scanl_getLast]
    exact code_last hcredit (code_scan hcredit (fun _ credit h => code_addBalance SteadyCode.size_ne h credit.1 _))
  let pt : Point := {world := stateWorld s, block := b}
  have ht := CodePropagation.mark (a := a) (code := code) pt rfl
  exact ⟨fun hc => ht.fromStart (hpres hc), ht.fromQuiet⟩

/-- The actual next prefix agrees with the operation points' settlement state. Its trace allows
either incoming code at `a` or a quiet interior seed. -/
theorem stepRun_code_propagates {block : BlockContext} (b : Nat) {q next : Jaune.Body.InterimResult}
    {op : BodyOperation} {rec : Body.OperationResult} (hn : block.rules.stateGas = none)
    (h : Body.stepRecorded block q op = .ok (rec, next)) :
    next.state = opAfter q.state rec ∧ CodePropagation a code (opPoints b q.state rec) q.state next.state := by
  cases op with
  | transaction tx i =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨⟨run, bout⟩, hrun, h⟩ := Except.bind_eq_ok h
    cases h
    exact ⟨rfl, tx_code_propagates b hn hrun⟩
  | systemCall addr data i =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨bytes, _, h⟩ := Except.bind_eq_ok h
    obtain ⟨run, hr, h⟩ := Except.bind_eq_ok h
    cases h
    exact ⟨rfl, sys_code_propagates b hn (Except.mapError_eq_ok_iff.mp hr)⟩
  | requestCall kind addr i =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨run, hr, h⟩ := Except.bind_eq_ok h
    cases h
    exact ⟨rfl, sys_code_propagates b hn (requestCall_native hr)⟩
  | withdrawals ws i =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    cases h
    exact ⟨rfl, withdrawal_code_propagates b q.state ws⟩
  | rewards cb reward credits =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    cases h
    exact ⟨rfl, rewards_code_propagates b q.state cb reward credits⟩
  | depositRequests =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h
    exact ⟨rfl, CodePropagation.nil q.state⟩
  | buildAccessList =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    cases h
    exact ⟨rfl, CodePropagation.nil q.state⟩
  | checkAccessListLimit =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h
    exact ⟨rfl, CodePropagation.nil q.state⟩

end Blanc.Chain

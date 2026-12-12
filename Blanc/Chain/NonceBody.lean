import Blanc.Chain.NonceTransaction

/-! Nonce monotonicity and unchanged plain-account checkpoints in recorded body operations. -/

namespace Blanc.Chain

open Jaune

private structure StepNonceEffects (rules : ForkRules) (a : Address) (before : State) (record : Body.OperationResult)
    (after : State) : Prop where
  lower : ∀ {n : Nat}, 0 < n → NonceAtLeast a n before → NonceAtLeast a n after
  plain : ∀ {n : UInt64}, (¬ rules.isPrecompile a) → systemAddress ≠ a →
    n ≠ 0 → KeptAs a n ByteArray.empty before →
    n < (after.get a).nonce ∨
      (KeptAs a n ByteArray.empty after ∧
        (∀ tx, record = .transaction tx → tx.sender ≠ a ∧ PlainPrepared a n tx.messageResult) ∧
        ∀ root, record.execution? = some root →
          KeptAs a n ByteArray.empty root.frame.checkpoint.world.state ∧
          KeptAs a n ByteArray.empty root.running.state.world.state ∧ root.running.context.caller ≠ a)

private theorem nonexecution_step_nonceEffects {rules : ForkRules} {a : Address} {before after : State}
    {record : Body.OperationResult} (hr : record.execution? = none)
    (htx : ∀ tx, record ≠ .transaction tx)
    (keep : ∀ {n : UInt64} {code : ByteArray}, n ≠ 0 → KeptAs a n code before → KeptAs a n code after) :
    StepNonceEffects rules a before record after where
  lower hn h := by
    have hk := keep (h.nonce_ne_zero hn) (show KeptAs a (before.get a).nonce (before.get a).code before
      from ⟨rfl, rfl⟩)
    unfold NonceAtLeast
    rw [hk.1]
    exact h
  plain _ _ hn h := .inr ⟨keep hn h, fun tx hx => (htx tx hx).elim, fun root hex => by rw [hr] at hex; cases hex⟩

private theorem system_step_nonceEffects {block : BlockContext} {a target : Address}
    {s : State} {data : Bytes} {run : SystemCall.Result} {record : Body.OperationResult}
    (legacy : block.rules.stateGas = none)
    (honly : block.rules.settlement.selfdestructOnlyCreated = true)
    (hrun : SystemCall.run block s target (s.getCode target) data = .ok run)
    (hex : record.execution? = run.messageResult.execution?) (htx : ∀ tx, record ≠ .transaction tx) :
    StepNonceEffects block.rules a s record run.settlement.state where
  lower hn h := systemRun_nonce_atLeast legacy honly hn h hrun
  plain hpre hsys hn h := by
    obtain ⟨hafter, hroots⟩ := systemRun_plain_root legacy honly hpre hn h hrun
    refine .inr ⟨hafter, fun tx hx => (htx tx hx).elim, fun root hr => ?_⟩
    rw [hex] at hr
    obtain ⟨hcp, hroot, hcaller⟩ := hroots root hr
    exact ⟨hcp, hroot, hcaller ▸ hsys⟩

/-- One accepted operation preserves every positive nonce lower bound. From a plain
state, it either advances the nonce or supplies exact plain-account and caller facts for
its transaction and root. -/
private theorem step_nonceEffects {block : BlockContext} {q next : Body.InterimResult}
    {op : BodyOperation} {record : Body.OperationResult} {a : Address}
    (legacy : block.rules.stateGas = none)
    (honly : block.rules.settlement.selfdestructOnlyCreated = true)
    (hstep : Body.stepRecorded block q op = .ok (record, next)) :
    StepNonceEffects block.rules a q.state record next.state := by
  cases op with
  | transaction tx index =>
    simp only [Body.stepRecorded, Body.stepWith] at hstep
    obtain ⟨⟨run, bout⟩, hrun, hstep⟩ := Except.bind_eq_ok hstep
    cases hstep
    refine ⟨fun hn h => transaction_nonce_atLeast legacy honly hn h hrun, fun hpre _ hn h => ?_⟩
    rcases transaction_nonceAdvancesOrPlain legacy honly hpre hn h hrun with
        hgrow | ⟨hstate, hs, hp, hroot⟩
    · exact .inl hgrow
    · exact .inr ⟨hstate, (fun tx htx => by cases htx; exact ⟨hs, hp⟩), hroot⟩
  | systemCall address data index =>
    simp only [Body.stepRecorded, Body.stepWith] at hstep
    obtain ⟨bytes, _, hstep⟩ := Except.bind_eq_ok hstep
    obtain ⟨run, hrun, hstep⟩ := Except.bind_eq_ok hstep
    cases hstep
    exact system_step_nonceEffects legacy honly (Except.mapError_eq_ok_iff.mp hrun)
      rfl (fun _ h => nomatch h)
  | requestCall type address index =>
    simp only [Body.stepRecorded, Body.stepWith] at hstep
    obtain ⟨run, hrun, hstep⟩ := Except.bind_eq_ok hstep
    cases hstep
    exact system_step_nonceEffects legacy honly (requestCall_native hrun)
      rfl (fun _ h => nomatch h)
  | withdrawals ws index =>
    simp only [Body.stepRecorded, Body.stepWith] at hstep
    cases hstep
    refine nonexecution_step_nonceEffects rfl (fun _ h => nomatch h) (fun {n code} hn h => ?_)
    change KeptAs a n code (ws.foldl withdrawalStep q.state)
    exact h.foldl (fun _ wd _ hk => hk.addBalance hn wd.address _)
  | rewards cb reward credits =>
    simp only [Body.stepRecorded, Body.stepWith] at hstep
    cases hstep
    refine nonexecution_step_nonceEffects rfl (fun _ h => nomatch h) (fun hn h => ?_)
    unfold creditAll
    exact (h.addBalance hn cb _).foldl (fun _ credit _ hk => hk.addBalance hn credit.1 _)
  | depositRequests =>
    simp only [Body.stepRecorded, Body.stepWith] at hstep
    obtain ⟨_, _, hstep⟩ := Except.bind_eq_ok hstep
    cases hstep
    exact nonexecution_step_nonceEffects rfl (fun _ h => nomatch h) (fun _ h => h)
  | buildAccessList =>
    simp only [Body.stepRecorded, Body.stepWith] at hstep
    cases hstep
    exact nonexecution_step_nonceEffects rfl (fun _ h => nomatch h) (fun _ h => h)
  | checkAccessListLimit =>
    simp only [Body.stepRecorded, Body.stepWith] at hstep
    obtain ⟨_, _, hstep⟩ := Except.bind_eq_ok hstep
    cases hstep
    exact nonexecution_step_nonceEffects rfl (fun _ h => nomatch h) (fun _ h => h)

/-- The nonce effects of a recorded body or any of its recorded operation ranges. -/
private theorem body_nonceEffects {block : BlockContext} {q : Body.InterimResult}
    {ops : List BodyOperation} {res : Body.RecordedResult} {a : Address}
    (legacy : block.rules.stateGas = none)
    (honly : block.rules.settlement.selfdestructOnlyCreated = true)
    (hrun : Body.runRecorded block q ops = .ok res) :
    (∀ {n : Nat}, 0 < n → NonceAtLeast a n q.state → NonceAtLeast a n res.final.state) ∧
      ∀ {n : UInt64}, (¬ block.rules.isPrecompile a) → systemAddress ≠ a →
        n ≠ 0 → KeptAs a n ByteArray.empty q.state →
        n < (res.final.state.get a).nonce ∨
          (KeptAs a n ByteArray.empty res.final.state ∧
            (∀ tx, .transaction tx ∈ res.records → tx.sender ≠ a ∧ PlainPrepared a n tx.messageResult) ∧
            ∀ root ∈ res.records.filterMap Body.OperationResult.execution?,
              KeptAs a n ByteArray.empty root.frame.checkpoint.world.state ∧
              KeptAs a n ByteArray.empty root.running.state.world.state ∧ root.running.context.caller ≠ a) := by
  induction ops generalizing q res with
  | nil =>
    cases hrun
    refine ⟨fun _ h => h, fun _ _ _ h => .inr ⟨h, ?_, ?_⟩⟩
    · intro tx htx
      exact (List.not_mem_nil htx).elim
    · intro root hroot
      exact (List.not_mem_nil hroot).elim
  | cons op ops ih =>
    unfold Body.runRecorded at hrun
    obtain ⟨⟨record, next⟩, hstep, hrun⟩ := Except.bind_eq_ok hrun
    obtain ⟨⟨tail, final⟩, hrest, hrun⟩ := Except.bind_eq_ok hrun
    cases hrun
    have head := step_nonceEffects (a := a) legacy honly hstep
    obtain ⟨tailLower, tailPlain⟩ := ih hrest
    refine ⟨fun hn h => tailLower hn (head.lower hn h), fun {n} hpre hsys hn h => ?_⟩
    rcases head.plain hpre hsys hn h with hgrow | ⟨hnext, htx, hroot⟩
    · exact .inl (UInt64.lt_iff_toNat_lt.mpr
        (tailLower (Nat.succ_pos _) (UInt64.lt_iff_toNat_lt.mp hgrow)))
    · rcases tailPlain hpre hsys hn hnext with hgrow | ⟨hfinal, htailTx, htailRoot⟩
      · exact .inl hgrow
      · refine .inr ⟨hfinal, ?_, ?_⟩
        · intro tx hm
          rcases List.mem_cons.mp hm with heq | hmem
          · exact htx tx heq.symm
          · exact htailTx tx hmem
        · intro root hr
          obtain ⟨record', hrecord', hentry⟩ := List.mem_filterMap.mp hr
          rcases List.mem_cons.mp hrecord' with rfl | hmem
          · exact hroot root hentry
          · exact htailRoot root (List.mem_filterMap.mpr ⟨record', hmem, hentry⟩)

/-- Any recorded body range keeps a positive nonce lower bound. -/
theorem body_nonce_atLeast {block : BlockContext} {q : Body.InterimResult}
    {ops : List BodyOperation} {res : Body.RecordedResult} {a : Address} {n : Nat}
    (legacy : block.rules.stateGas = none)
    (honly : block.rules.settlement.selfdestructOnlyCreated = true)
    (hn : 0 < n) (h : NonceAtLeast a n q.state)
    (hrun : Body.runRecorded block q ops = .ok res) :
    NonceAtLeast a n res.final.state :=
  (body_nonceEffects (a := a) legacy honly hrun).1 hn h

/-- An unchanged endpoint nonce forces every entered root and transaction preparation
of the range to have kept the initially plain account, and excludes the account as
a caller or transaction sender. -/
theorem body_nonceAdvancesOrPlain {block : BlockContext} {q : Body.InterimResult}
    {ops : List BodyOperation} {res : Body.RecordedResult} {a : Address} {n : UInt64}
    (legacy : block.rules.stateGas = none)
    (honly : block.rules.settlement.selfdestructOnlyCreated = true)
    (hpre : ¬ block.rules.isPrecompile a) (hsys : systemAddress ≠ a)
    (hn : n ≠ 0) (h : KeptAs a n ByteArray.empty q.state)
    (hrun : Body.runRecorded block q ops = .ok res) :
    n < (res.final.state.get a).nonce ∨
      (KeptAs a n ByteArray.empty res.final.state ∧
        (∀ tx, .transaction tx ∈ res.records → tx.sender ≠ a ∧ PlainPrepared a n tx.messageResult) ∧
        ∀ root ∈ res.records.filterMap Body.OperationResult.execution?,
          KeptAs a n ByteArray.empty root.frame.checkpoint.world.state ∧
          KeptAs a n ByteArray.empty root.running.state.world.state ∧ root.running.context.caller ≠ a) :=
  (body_nonceEffects (a := a) legacy honly hrun).2 hpre hsys hn h

end Blanc.Chain

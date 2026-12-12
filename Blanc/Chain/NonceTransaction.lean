import Blanc.Chain.NoncePrepare
import Blanc.Chain.NonceSettlement
import Blanc.Chain.PlainBalance

/-! Sender admission, message preparation and settlement for a nonce-protected account. -/

namespace Blanc.Chain

open Jaune CallView

private theorem prepare_fee_paid {block : BlockContext} {s : State}
    {admitted : Transaction.Admitted} {tx : Jaune.Transaction} {prepared : Transaction.Prepared}
    (hp : Transaction.prepare block s admitted tx = .ok prepared) :
    ∃ fee, (s.incrementNonce admitted.sender).subtractBalance admitted.sender fee =
      some prepared.input.checkpoint.world.state := by
  unfold Transaction.prepare at hp
  obtain ⟨paid, hpaid, hp⟩ := Except.bind_eq_ok hp
  unfold Option.toExcept at hpaid
  split at hpaid
  · cases hpaid
  · rename_i feePaid hfee
    cases hpaid
    cases hp
    exact ⟨_, hfee⟩

theorem transaction_prepare_nonce_atLeast {block : BlockContext} {s : State}
    {admitted : Transaction.Admitted} {tx : Jaune.Transaction} {prepared : Transaction.Prepared}
    {a : Address} {n : Nat} (hn : 0 < n) (h : NonceAtLeast a n s)
    (hmax : (s.get admitted.sender).nonce ≠ UInt64.max)
    (hp : Transaction.prepare block s admitted tx = .ok prepared) :
    NonceAtLeast a n prepared.input.checkpoint.world.state := by
  obtain ⟨fee, hpaid⟩ := prepare_fee_paid hp
  rw [(State.of_subtractBalance hpaid).2]
  exact (h.incrementNonce hmax).setBalance hn _ _

/-- The sender's guarded nonce increment survives the fee debit. Anyone else with a
positive nonce keeps both nonce and code. -/
theorem transaction_prepare_nonceAdvancesOrKeptAs {block : BlockContext} {s : State}
    {admitted : Transaction.Admitted} {tx : Jaune.Transaction} {prepared : Transaction.Prepared}
    {a : Address} {n : UInt64} {code : ByteArray} (hn : n ≠ 0) (h : KeptAs a n code s)
    (hmax : (s.get admitted.sender).nonce ≠ UInt64.max)
    (hp : Transaction.prepare block s admitted tx = .ok prepared) :
    n < (prepared.input.checkpoint.world.state.get a).nonce ∨
      (KeptAs a n code prepared.input.checkpoint.world.state ∧ admitted.sender ≠ a) := by
  by_cases hsender : admitted.sender = a
  · left
    have hstep : NonceAtLeast admitted.sender (n.toNat + 1) (s.incrementNonce admitted.sender) := by
      unfold NonceAtLeast
      rw [incrementNonce_get_toNat_self hmax, hsender, h.1]
    obtain ⟨fee, hpaid⟩ := prepare_fee_paid hp
    have hpaid' : NonceAtLeast admitted.sender (n.toNat + 1) prepared.input.checkpoint.world.state := by
      rw [(State.of_subtractBalance hpaid).2]
      exact hstep.setBalance (Nat.succ_pos _) _ _
    rw [UInt64.lt_iff_toNat_lt, ← hsender]
    exact hpaid'
  · exact .inr ⟨transaction_prepare_keptAs hn h hsender hp, hsender⟩

theorem topLevel_prepare_nonce_atLeast {input : TopLevel.Input} {m : Message}
    {cp : Frame.State} {refund : Nat} {a : Address} {n : Nat}
    (legacy : input.message.context.block.rules.stateGas = none)
    (hn : 0 < n) (h : NonceAtLeast a n input.checkpoint.world.state)
    (hp : TopLevel.prepare input = .ok (.frame m cp refund)) :
    NonceAtLeast a n cp.world.state :=
  Nat.le_trans h (UInt64.le_iff_toNat_le.mp (topLevel_prepare_nonceAdvancesOrKept legacy
    (h.nonce_ne_zero hn) hp).le)

private theorem positive_word {n : UInt64} (hn : n ≠ 0) : 0 < n.toNat :=
  Nat.pos_of_ne_zero fun h => hn (UInt64.toNat_inj.mp (h.trans UInt64.toNat_zero.symm))

private theorem keptAs_nonce_atLeast {a : Address} {n : UInt64} {code : ByteArray} {s : State}
    (h : KeptAs a n code s) : NonceAtLeast a n.toNat s := by
  unfold NonceAtLeast
  rw [h.1]

/-- A prepared frame entering with the tracked nonzero nonce and empty code keeps them at its
root and at every nested call it tries. -/
theorem prepared_call_starts_of_plain_checkpoint {input : TopLevel.Input} {f : Frame}
    {refund : Nat} {execution : TopLevel.Execution} {a : Address} {n : UInt64}
    (legacy : input.message.context.block.rules.stateGas = none)
    (hpre : ¬ input.message.context.block.rules.isPrecompile a)
    (hcode : InputCodeOK input) (hn : n ≠ 0)
    (hcp : KeptAs a n ByteArray.empty f.checkpoint.world.state)
    (hp : TopLevel.prepare input = .ok (.frame f.message f.checkpoint refund))
    (hex : f.topLevelExecution? = some execution) :
    KeptAs a n ByteArray.empty execution.running.state.world.state ∧
      ∀ made inside after, Item.call made inside after ∈ everywhere (tried execution.run) →
        KeptAs a n ByteArray.empty made.start.state := by
  have hb := prepare_checkpoint_block legacy hp
  have hdep := prepared_dep_of_nonce ((keptAs_nonce_atLeast hcp).nonce_ne_zero (positive_word hn)) hp
  obtain ⟨running, hentry, rfl⟩ := Frame.topLevelExecution?_eq_some hex
  have hkeep := (enterWith_keeps_account a f f.checkpoint (hcp.protected hn) hdep).1 running hentry
  have hrun := hcp.of_accountKept hkeep
  refine ⟨hrun, ?_⟩
  obtain ⟨hpc, hctx, _⟩ := Frame.enterWith_run hentry
  intro made inside after seen
  by_cases hrec : f.message.context.recipient = a
  · have hk : f.message.kind = .call := hdep.resolve_right fun hne => hne hrec
    have hempty : running.context.code.size = 0 := by
      rw [hctx]
      exact prepare_call_code_of_plain_checkpoint legacy hcode hp (by rw [hcp.2]; rfl) hk hrec
    exact (tried_emptyCode hempty hpc (TopLevel.Execution.ofEntry f running hentry).run
      made inside after seen).elim
  · have hne : running.context.recipient ≠ a := by rw [hctx]; exact hrec
    have hrunLegacy : running.context.block.rules.stateGas = none := by rw [hctx, hb]; exact legacy
    have hrunPre : ¬ running.context.block.rules.isPrecompile a := by rw [hctx, hb]; exact hpre
    have hempty : (running.state.world.state.get a).code.size = 0 := by rw [hrun.2]; rfl
    exact hrun.of_accountKept (tried_starts_plainKept (TopLevel.Execution.ofEntry f running hentry).run
      hrunLegacy hrunPre hne (hrun.protected hn) hempty made inside after seen)

/-- The transaction's sender increment and actual authorizations are in force by its own
call start and by every nested call it tries. -/
theorem prepared_call_starts_transaction_nonce_atLeast {block : BlockContext} {s : State}
    {admitted : Transaction.Admitted} {tx : Jaune.Transaction} {prepared : Transaction.Prepared}
    {f : Frame} {execution : TopLevel.Execution} {refund : Nat} {a : Address} {n : Nat}
    (legacy : block.rules.stateGas = none) (hn : 0 < n) (h : NonceAtLeast a n s)
    (hmax : (s.get admitted.sender).nonce ≠ UInt64.max)
    (hprep : Transaction.prepare block s admitted tx = .ok prepared)
    (htop : TopLevel.prepare prepared.input = .ok (.frame f.message f.checkpoint refund))
    (hex : f.topLevelExecution? = some execution) :
    NonceAtLeast a n execution.running.state.world.state ∧
      ∀ made inside after, Item.call made inside after ∈ everywhere (tried execution.run) →
        NonceAtLeast a n made.start.state := by
  have hb := (transaction_prepare_start hprep).2.1
  have hin : prepared.input.message.context.block.rules.stateGas = none := by rw [hb]; exact legacy
  have hcp := topLevel_prepare_nonce_atLeast hin hn (transaction_prepare_nonce_atLeast hn h hmax hprep) htop
  have hm : f.message.context.block.rules.stateGas = none := by
    rw [prepare_checkpoint_block hin htop]
    exact hin
  exact prepared_call_starts_nonce_atLeast hn hcp htop hex hm

/-- At every tried call start, an initially plain account either has a higher nonce or still
has the original nonce and empty code. In the latter case, it did not send the transaction. -/
theorem prepared_call_starts_transaction_nonceAdvancesOrPlain {block : BlockContext} {s : State}
    {admitted : Transaction.Admitted} {tx : Jaune.Transaction} {prepared : Transaction.Prepared}
    {f : Frame} {execution : TopLevel.Execution} {refund : Nat} {a : Address} {n : UInt64}
    (legacy : block.rules.stateGas = none) (hpre : ¬ block.rules.isPrecompile a)
    (hn : n ≠ 0) (h : KeptAs a n ByteArray.empty s)
    (hmax : (s.get admitted.sender).nonce ≠ UInt64.max)
    (hprep : Transaction.prepare block s admitted tx = .ok prepared)
    (htop : TopLevel.prepare prepared.input = .ok (.frame f.message f.checkpoint refund))
    (hex : f.topLevelExecution? = some execution) :
    (NonceAtLeast a (n.toNat + 1) execution.running.state.world.state ∧
      ∀ made inside after, Item.call made inside after ∈ everywhere (tried execution.run) →
        NonceAtLeast a (n.toNat + 1) made.start.state) ∨
    (KeptAs a n ByteArray.empty execution.running.state.world.state ∧ admitted.sender ≠ a ∧
      execution.running.context.caller ≠ a ∧
      KeptAs a n ByteArray.empty f.checkpoint.world.state ∧
      ∀ made inside after, Item.call made inside after ∈ everywhere (tried execution.run) →
        KeptAs a n ByteArray.empty made.start.state) := by
  obtain ⟨_, hb, hcode, _⟩ := transaction_prepare_start hprep
  have hin : prepared.input.message.context.block.rules.stateGas = none := by rw [hb]; exact legacy
  have hpre' : ¬ prepared.input.message.context.block.rules.isPrecompile a := by rw [hb]; exact hpre
  have hm : f.message.context.block.rules.stateGas = none := by
    rw [prepare_checkpoint_block hin htop]
    exact hin
  have hstrict : NonceAtLeast a (n.toNat + 1) f.checkpoint.world.state → _ :=
    fun hcp => prepared_call_starts_nonce_atLeast (Nat.succ_pos _) hcp htop hex hm
  rcases transaction_prepare_nonceAdvancesOrKeptAs hn h hmax hprep with hFee | ⟨hFee, hsender⟩
  · exact .inl (hstrict (topLevel_prepare_nonce_atLeast hin (Nat.succ_pos _)
      (UInt64.lt_iff_toNat_lt.mp hFee) htop))
  · rcases topLevel_prepare_nonceAdvancesOrKept hin (by rw [hFee.1]; exact hn) htop with hauth | hauth
    · rw [hFee.1] at hauth
      exact .inl (hstrict (UInt64.lt_iff_toNat_lt.mp hauth))
    · have hcp := hFee.of_accountKept hauth
      obtain ⟨hroot, hcalls⟩ :=
        prepared_call_starts_of_plain_checkpoint hin hpre' hcode hn hcp htop hex
      obtain ⟨running, he, rfl⟩ := Frame.topLevelExecution?_eq_some hex
      refine .inr ⟨hroot, hsender, ?_, hcp, hcalls⟩
      change running.context.caller ≠ a
      rw [(Frame.enterWith_run he).2.1, (topLevel_prepare_designator hin htop).1,
        (transaction_prepare_etherCuts hprep).1]
      exact hsender

/-- A successful transaction run identifies the admission, preparation and recorded result. -/
private theorem transaction_run_admission {block : BlockContext} {s : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {run : Transaction.Result} {next : BlockOutput}
    (h : Transaction.run block s bout tx index = .ok (run, next)) :
    ∃ admitted prepared, Transaction.admit block s bout tx index = .ok admitted ∧
      Transaction.prepare block s admitted tx = .ok prepared ∧
      run.entry = prepared.input ∧ run.sender = admitted.sender ∧
      TopLevel.run run.entry = .ok run.messageResult := by
  unfold Transaction.run at h
  obtain ⟨admitted, had, h⟩ := Except.bind_eq_ok h
  obtain ⟨prepared, hp, h⟩ := Except.bind_eq_ok h
  obtain ⟨msg, hm, h⟩ := Except.bind_eq_ok h
  unfold Transaction.settle at h
  obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
  cases h
  exact ⟨admitted, prepared, had, hp, rfl, rfl, Except.mapError_eq_ok_iff.mp hm⟩

theorem transaction_nonce_atLeast {block : BlockContext} {s : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {run : Transaction.Result} {next : BlockOutput}
    {a : Address} {n : Nat} (legacy : block.rules.stateGas = none)
    (honly : block.rules.settlement.selfdestructOnlyCreated = true)
    (hn : 0 < n) (h : NonceAtLeast a n s)
    (hrun : Transaction.run block s bout tx index = .ok (run, next)) :
    NonceAtLeast a n run.state := by
  obtain ⟨admitted, prepared, had, hp, he, -, htop⟩ := transaction_run_admission hrun
  have hmax := transaction_admitted_sender_nonce had
  have hpState := transaction_prepare_nonce_atLeast hn h hmax hp
  obtain ⟨-, -, hb, hdel, hcreated⟩ :=
    transaction_prepare_nonce (a := a) ⟨h.nonce_ne_zero hn, rfl⟩ hmax hp
  have hlegacy : run.entry.message.context.block.rules.stateGas = none := by rw [he, hb]; exact legacy
  have hpRun : NonceAtLeast a n run.entry.checkpoint.world.state := he ▸ hpState
  obtain ⟨hsettle, hkept⟩ := topLevel_settlement_nonce_atLeast hlegacy
    (by rw [he, hb]; exact honly) hn hpRun (fun ht => topLevel_prepare_nonce_atLeast hlegacy hn hpRun ht)
    (he ▸ hdel) (he ▸ hcreated) htop
  rw [← txSettledState_of_run hrun]
  exact txSettledState_nonce_atLeast hn hsettle hkept


/-- In the quiet arm, every frame checkpoint records unchanged nonce and empty code after
preparation's actual authorization list. -/
def PlainPrepared (a : Address) (n : UInt64) : TopLevel.Result → Prop
  | .refused _ => True
  | .frame frame _ _ => KeptAs a n ByteArray.empty frame.checkpoint.world.state

private theorem topLevel_nonceAdvancesOrPlain {input : TopLevel.Input} {run : TopLevel.Result}
    {a : Address} {n : UInt64} (legacy : input.message.context.block.rules.stateGas = none)
    (honly : input.message.context.block.rules.settlement.selfdestructOnlyCreated = true)
    (hpre : ¬ input.message.context.block.rules.isPrecompile a) (hcode : InputCodeOK input)
    (hn : n ≠ 0) (hplain : KeptAs a n ByteArray.empty input.checkpoint.world.state)
    (hdel : a ∉ input.checkpoint.selfDestructs) (hcreated : a ∉ input.checkpoint.createdAccounts)
    (hrun : TopLevel.run input = .ok run) :
    a ∉ (run.settlement input).accountsToDelete ∧
      (n < ((run.settlement input).state.get a).nonce ∨
        (KeptAs a n ByteArray.empty (run.settlement input).state ∧ PlainPrepared a n run ∧
          ∀ root, run.execution? = some root →
            KeptAs a n ByteArray.empty root.frame.checkpoint.world.state ∧
            KeptAs a n ByteArray.empty root.running.state.world.state ∧
              root.running.context.caller = input.message.context.caller)) := by
  unfold TopLevel.run at hrun
  obtain ⟨prepared, hp, hrun⟩ := Except.bind_eq_ok hrun
  cases prepared with
  | refused reason =>
    cases hrun
    cases reason <;>
      exact ⟨Std.HashSet.not_mem_emptyWithCapacity, .inr ⟨hplain, trivial, fun _ h => nomatch h⟩⟩
  | frame m cp refund =>
    change (Frame.mk m cp).runTop.map (.frame ⟨m, cp⟩ refund) = .ok run at hrun
    obtain ⟨top, htop, rfl⟩ := map_ok_source hrun
    rcases topLevel_prepare_nonceAdvancesOrKept legacy (by rw [hplain.1]; exact hn) hp with hinc | hkeep
    · rw [hplain.1] at hinc
      obtain ⟨hbound, hnodelete⟩ := prepared_settlement_nonce_atLeast legacy honly (Nat.succ_pos _)
        (show NonceAtLeast a (n.toNat + 1) cp.world.state from UInt64.lt_iff_toNat_lt.mp hinc)
        hdel hcreated hp htop
      exact ⟨hnodelete, .inl (UInt64.lt_iff_toNat_lt.mpr hbound)⟩
    · have hcp := hplain.of_accountKept hkeep
      have hbound := keptAs_nonce_atLeast hcp
      have hn' := positive_word hn
      have hnodelete := (prepared_settlement_nonce_atLeast legacy honly hn'
        hbound hdel hcreated hp htop).2
      have hroot : ∀ root, (Frame.mk m cp).topLevelExecution? = some root →
          KeptAs a n ByteArray.empty root.frame.checkpoint.world.state ∧
          KeptAs a n ByteArray.empty root.running.state.world.state ∧
            root.running.context.caller = input.message.context.caller := by
        intro root hroot
        have hr := (prepared_call_starts_of_plain_checkpoint legacy hpre hcode hn hcp hp hroot).1
        obtain ⟨running, he, rfl⟩ := Frame.topLevelExecution?_eq_some hroot
        refine ⟨hcp, hr, ?_⟩
        change running.context.caller = input.message.context.caller
        rw [(Frame.enterWith_run he).2.1, (topLevel_prepare_designator legacy hp).1]
      refine ⟨hnodelete, .inr ⟨?_, hcp, hroot⟩⟩
      cases top with
      | halt | revert => simp only [TopLevel.Result.settlement, legacy]; exact hcp
      | success out gas meter world sub trail =>
        have hb := prepare_checkpoint_block legacy hp
        have hdep := prepared_dep_of_nonce (hbound.nonce_ne_zero hn') hp
        have hempty : (cp.world.state.get a).code.size = 0 := by rw [hcp.2]; rfl
        have hself : m.context.recipient = a → m.context.code.size = 0 := fun hrec =>
          prepare_call_code_of_plain_checkpoint legacy hcode hp hempty
            (hdep.resolve_right fun hne => hne hrec) hrec
        have hpost := runTop_plainKept (f := ⟨m, cp⟩)
          (by rw [hb]; exact legacy) (by rw [hb]; exact hpre) (hcp.protected hn) hempty hdep hself htop
        simp only [TopLevel.Result.settlement, legacy]
        exact hcp.of_accountKept hpost

/-- An actual transaction either increases the account's positive nonce, or leaves the
account plain at preparation, root entry and settlement. The quiet arm excludes the
transaction's sender even if it did not enter a root. -/
theorem transaction_nonceAdvancesOrPlain {block : BlockContext} {s : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {run : Transaction.Result} {next : BlockOutput}
    {a : Address} {n : UInt64} (legacy : block.rules.stateGas = none)
    (honly : block.rules.settlement.selfdestructOnlyCreated = true)
    (hpre : ¬ block.rules.isPrecompile a) (hn : n ≠ 0)
    (h : KeptAs a n ByteArray.empty s)
    (hrun : Transaction.run block s bout tx index = .ok (run, next)) :
    n < (run.state.get a).nonce ∨
      (KeptAs a n ByteArray.empty run.state ∧ run.sender ≠ a ∧
        PlainPrepared a n run.messageResult ∧
        ∀ root, run.messageResult.execution? = some root →
          KeptAs a n ByteArray.empty root.frame.checkpoint.world.state ∧
          KeptAs a n ByteArray.empty root.running.state.world.state ∧ root.running.context.caller ≠ a) := by
  obtain ⟨admitted, prepared, had, hp, he, hsender, htop⟩ := transaction_run_admission hrun
  have hmax := transaction_admitted_sender_nonce had
  obtain ⟨-, -, hb, hdel, hcreated⟩ :=
    transaction_prepare_nonce (a := a) ⟨by rw [h.1]; exact hn, h.2⟩ hmax hp
  have hlegacy : run.entry.message.context.block.rules.stateGas = none := by rw [he, hb]; exact legacy
  have honly' : run.entry.message.context.block.rules.settlement.selfdestructOnlyCreated = true := by
    rw [he, hb]
    exact honly
  have hstrict : NonceAtLeast a (n.toNat + 1) (run.messageResult.settlement run.entry).state →
      a ∉ (run.messageResult.settlement run.entry).accountsToDelete → n < (run.state.get a).nonce := by
    intro hbound hnodelete
    rw [← txSettledState_of_run hrun, UInt64.lt_iff_toNat_lt]
    exact txSettledState_nonce_atLeast (Nat.succ_pos _) hbound hnodelete
  rcases transaction_prepare_nonceAdvancesOrKeptAs hn h hmax hp with hinc | ⟨hplain, hne⟩
  · have hentry : NonceAtLeast a (n.toNat + 1) run.entry.checkpoint.world.state := by
      rw [he]
      exact UInt64.lt_iff_toNat_lt.mp hinc
    obtain ⟨hbound, hnodelete⟩ := topLevel_settlement_nonce_atLeast hlegacy honly' (Nat.succ_pos _) hentry
      (fun ht => topLevel_prepare_nonce_atLeast hlegacy (Nat.succ_pos _) hentry ht)
      (he ▸ hdel) (he ▸ hcreated) htop
    exact .inl (hstrict hbound hnodelete)
  · have hpre' : ¬ run.entry.message.context.block.rules.isPrecompile a := by
      rw [he, hb]
      exact hpre
    have hcode : InputCodeOK run.entry := he ▸ (transaction_prepare_start hp).2.2.1
    obtain ⟨hnodelete, hf⟩ := topLevel_nonceAdvancesOrPlain hlegacy honly' hpre' hcode hn
      (he ▸ hplain) (he ▸ hdel) (he ▸ hcreated) htop
    rcases hf with hinc | ⟨hstate, hprepared, hroots⟩
    · exact .inl (hstrict (UInt64.lt_iff_toNat_lt.mp hinc) hnodelete)
    · refine .inr ⟨?_, by rw [hsender]; exact hne, hprepared, fun root hr => ?_⟩
      · rw [← txSettledState_of_run hrun]
        exact txSettledState_keptAs hn hstate hnodelete
      · obtain ⟨hcp, hroot, hcaller⟩ := hroots root hr
        exact ⟨hcp, hroot, by rw [hcaller, he, (transaction_prepare_etherCuts hp).1]; exact hne⟩


/-- A native system call, including a checked request call, preserves a positive nonce
bound regardless of the tracked account's code. -/
theorem systemRun_nonce_atLeast {block : BlockContext} {s : State} {target a : Address}
    {data : Bytes} {run : SystemCall.Result} {n : Nat}
    (legacy : block.rules.stateGas = none)
    (honly : block.rules.settlement.selfdestructOnlyCreated = true)
    (hn : 0 < n) (h : NonceAtLeast a n s)
    (hrun : SystemCall.run block s target (s.getCode target) data = .ok run) :
    NonceAtLeast a n run.settlement.state := by
  obtain ⟨hs, hb, _, hdel, htop⟩ := systemRun_input hrun
  have hlegacy : run.input.message.context.block.rules.stateGas = none := by rw [hb]; exact legacy
  have hstart : NonceAtLeast a n run.input.checkpoint.world.state := hs ▸ h
  have hcreated : a ∉ run.input.checkpoint.createdAccounts := by
    rw [systemRun_input_eq hrun]
    unfold TopLevel.systemInput
    dsimp only
    split <;> exact Std.HashSet.not_mem_emptyWithCapacity
  exact (topLevel_settlement_nonce_atLeast hlegacy (by rw [hb]; exact honly) hn hstart
    (fun ht => topLevel_prepare_nonce_atLeast hlegacy hn hstart ht) (hdel a) hcreated htop).1

/-- System calls have no authorization list. A plain account stays plain at their
checkpoints, roots and settlement, and the system address is the root caller. -/
theorem systemRun_plain_root {block : BlockContext} {s : State} {target a : Address}
    {data : Bytes} {run : SystemCall.Result} {n : UInt64}
    (legacy : block.rules.stateGas = none)
    (honly : block.rules.settlement.selfdestructOnlyCreated = true)
    (hpre : ¬ block.rules.isPrecompile a)
    (hn : n ≠ 0) (h : KeptAs a n ByteArray.empty s)
    (hrun : SystemCall.run block s target (s.getCode target) data = .ok run) :
    KeptAs a n ByteArray.empty run.settlement.state ∧
      ∀ root, run.messageResult.execution? = some root →
        KeptAs a n ByteArray.empty root.frame.checkpoint.world.state ∧
        KeptAs a n ByteArray.empty root.running.state.world.state ∧
          root.running.context.caller = systemAddress := by
  refine ⟨systemRun_plainKept legacy honly hpre hn rfl h hrun, ?_⟩
  intro root hr
  obtain ⟨hs, hb, hcode, _, htop⟩ := systemRun_input hrun
  have hlegacy : run.input.message.context.block.rules.stateGas = none := by rw [hb]; exact legacy
  have hpre' : ¬ run.input.message.context.block.rules.isPrecompile a := by rw [hb]; exact hpre
  obtain ⟨⟨refund, hp⟩, he⟩ := topLevel_root_prepared htop hr
  have hnoAuth : NoAuthorizationBy a run.input.authorizationList := by
    rw [systemRun_input_eq hrun]
    intro auth hauth
    exact nomatch hauth
  have hcp := (show KeptAs a n ByteArray.empty run.input.checkpoint.world.state from hs ▸ h)
    |>.of_accountKept (prepare_kept_of_not hnoAuth hlegacy hp)
  have hroot := (prepared_call_starts_of_plain_checkpoint hlegacy hpre' hcode hn hcp hp
    root.frame_topLevelExecution?).1
  refine ⟨hcp, hroot, ?_⟩
  rw [(Frame.enterWith_run he).2.1, (topLevel_prepare_designator hlegacy hp).1, systemRun_input_eq hrun]
  rfl

end Blanc.Chain

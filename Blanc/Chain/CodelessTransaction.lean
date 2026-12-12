import Blanc.Chain.CodelessHistory
import Blanc.Chain.CodeHistoryTopCut
import Blanc.Chain.PlainBalance
import Blanc.Chain.RootCallerCode
import Jaune.FrameRun.KindCoherence

/-! # A codeless account through transaction and system-call execution -/

namespace Blanc.Chain

open Jaune CallView

/-- Before entering the transaction message, the sender's nonce increment raises its floor by one.
The fee debit preserves the resulting floor and empty code. -/
theorem transaction_prepare_bare {block : BlockContext} {q : State} {adm : Transaction.Admitted}
    {tx : Jaune.Transaction} {prep : Transaction.Prepared} {a : Address} {n : Nat}
    (hb : Bare a n q) (hmax : (q.get adm.sender).nonce ≠ UInt64.max)
    (hp : Transaction.prepare block q adm tx = .ok prep) :
    Bare a (n + if adm.sender = a then 1 else 0) prep.input.checkpoint.world.state := by
  have hinc : Bare a (n + if adm.sender = a then 1 else 0) (q.incrementNonce adm.sender) := by
    by_cases hs : adm.sender = a
    · subst a
      rw [ite_eq_left rfl, Bare, State.incrementNonce_get_self hmax]
      refine ⟨hb.1, ?_⟩
      have hm : (q.get adm.sender).nonce.toNat + 1 < UInt64.size := by
        change (q.get adm.sender).nonce.toNat + 1 < 2 ^ 64
        have hlt := (q.get adm.sender).nonce.toNat_lt
        by_contra! hbad
        exact hmax (UInt64.toNat_inj.mp (by change _ = 2 ^ 64 - 1; omega))
      change n + 1 ≤ ((q.get adm.sender).nonce + 1).toNat
      rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt hm]
      exact Nat.add_le_add_right hb.2 _
    · rw [ite_eq_right hs, Nat.add_zero]
      exact hb.of_get (by rw [show (q.incrementNonce adm.sender).get a = q.get a from
        State.get_writeAccount_ne _ _ hs _]; exact ⟨rfl, rfl⟩)
  unfold Transaction.prepare at hp
  obtain ⟨paid, hpaid, hp⟩ := Except.bind_eq_ok hp
  have hsubtract : ∃ fee, (q.incrementNonce adm.sender).subtractBalance adm.sender fee = some paid := by
    unfold Option.toExcept at hpaid
    split at hpaid
    · cases hpaid
    · cases hpaid
      exact ⟨_, by assumption⟩
  obtain ⟨fee, hfee⟩ := hsubtract
  cases hp
  exact hinc.subtractBalance hfee

/-- The recorded running context comes from the input without delegation or state gas. A
codeless account that the root never creates at runs empty code at every visit of the root. -/
private theorem topLevel_root_bare {input : TopLevel.Input} {run : TopLevel.Result}
    {a : Address} {n : Nat} {root : TopLevel.Execution}
    (hn : input.message.context.block.rules.stateGas = none)
    (hd : input.message.context.block.rules.delegationEnabled = false)
    (hpre : ¬ input.message.context.block.rules.isPrecompile a)
    (hin : InputCodeOK input) (hb : Bare a n input.checkpoint.world.state)
    (hsd : a ∉ input.checkpoint.selfDestructs) (hnc : RootNoCreateAt a root)
    (h : TopLevel.run input = .ok run) (hr : run.execution? = some root) :
    root.running.context = input.message.context ∧
      ∀ v ∈ root.run.visits, v.node.start.context.recipient = a → v.node.start.context.code.size = 0 := by
  obtain ⟨⟨_, hp⟩, he⟩ := topLevel_root_prepared h hr
  obtain ⟨hm, hcp⟩ := prepare_noDelegation hn hd hp
  have hctx := (Frame.enterWith_run he).2.1.trans (congrArg Message.context hm)
  refine ⟨hctx, ?_⟩
  have hown : root.running.context.recipient ≠ a ∨ root.running.context.code.size = 0 := by
    rw [hctx]
    by_cases hrec : input.message.context.recipient = a
    · have hk := hnc.1.resolve_right (fun hne => hne (by rw [hm]; exact hrec))
      have hk' : input.message.kind = .call := by rw [← hm]; exact hk
      exact .inr (by rw [(hin hk').2, hrec]; exact hb.1)
    · exact .inl hrec
  have hstart : Bare a n root.running.state.world.state :=
    (enterWith_bare (by rw [hcp]; exact hb) hnc.1).1 _ he
  have hdel : a ∉ root.running.state.selfDestructs := by
    change a ∉ root.running.state.substate.selfDestructs
    rw [enterWith_selfDestructs he, hcp]
    exact hsd
  intro v hv
  have hvisit : Frame.Run.Event.visit v ∈ root.run.events := by
    obtain ⟨e, hem, hve⟩ := List.mem_filterMap.mp hv
    cases e <;> cases hve
    exact hem
  exact eventsFrom_bare_code root.run _ _ _ _ _ (by rw [hctx]; exact hn)
    (by rw [hctx]; exact hpre) hown hstart hdel hnc.2 hvisit

/-- A successful transaction preserves empty code, raises the nonce floor by one for its sender,
and gives the sender, fork, and codeless-visit facts for its recorded root. -/
theorem transaction_bare {block : BlockContext} {q : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {run : Transaction.Result} {next : BlockOutput}
    {a : Address} {n : Nat} (hn : block.rules.stateGas = none)
    (hd : block.rules.delegationEnabled = false) (hpre : ¬ block.rules.isPrecompile a)
    (hroot : ∀ root, run.messageResult.execution? = some root → RootNoCreateAt a root)
    (hb : Bare a n q) (h : Transaction.run block q bout tx index = .ok (run, next)) :
    Bare a (n + if run.sender = a then 1 else 0) run.state ∧
      ∀ root, run.messageResult.execution? = some root →
        root.running.context = run.entry.message.context ∧
        root.running.context.caller = run.sender ∧ root.running.context.block = block ∧
        ∀ v ∈ root.run.visits, v.node.start.context.recipient = a → v.node.start.context.code.size = 0 := by
  have hset := txSettledState_of_run h
  unfold Transaction.run at h
  obtain ⟨admitted, had, h⟩ := Except.bind_eq_ok h
  obtain ⟨prepared, hp, h⟩ := Except.bind_eq_ok h
  obtain ⟨message, hm, h⟩ := Except.bind_eq_ok h
  obtain ⟨-, hblock, hcode, hsd⟩ := transaction_prepare_start hp
  have hcoh := Transaction.prepare_kindCoherent hp
  have hb' := transaction_prepare_bare hb (transaction_admitted_sender_nonce had) hp
  have hn' : prepared.input.message.context.block.rules.stateGas = none := hblock ▸ hn
  have hd' : prepared.input.message.context.block.rules.delegationEnabled = false := hblock ▸ hd
  have hpre' : ¬ prepared.input.message.context.block.rules.isPrecompile a := hblock ▸ hpre
  have htop := Except.mapError_eq_ok_iff.mp hm
  unfold Transaction.settle at h
  obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
  cases h
  obtain ⟨hs, hdel⟩ := topLevel_settlement_bare hn' hd' hpre' hcoh hcode hb' (hsd a) hroot htop
  refine ⟨hset ▸ txSettledState_bare hs hdel, fun root hr => ?_⟩
  obtain ⟨hctx, hvisits⟩ := topLevel_root_bare hn' hd' hpre' hcode hb' (hsd a) (hroot root hr) htop hr
  refine ⟨hctx, ?_, by rw [hctx, hblock], hvisits⟩
  rw [hctx]
  unfold Transaction.prepare at hp
  obtain ⟨_, _, hp⟩ := Except.bind_eq_ok hp
  cases hp
  rfl

/-- A successful native system call keeps the nonce floor and empty code. Its recorded root
uses the system caller and the current block. -/
theorem systemRun_bare {block : BlockContext} {q : State} {target a : Address}
    {data : Bytes} {run : SystemCall.Result} {n : Nat}
    (hn : block.rules.stateGas = none) (hd : block.rules.delegationEnabled = false)
    (hpre : ¬ block.rules.isPrecompile a)
    (hroot : ∀ root, run.messageResult.execution? = some root → RootNoCreateAt a root)
    (hb : Bare a n q) (h : SystemCall.run block q target (q.getCode target) data = .ok run) :
    Bare a n run.settlement.state ∧
      ∀ root, run.messageResult.execution? = some root →
        root.running.context.caller = systemAddress ∧ root.running.context.block = block ∧
        ∀ v ∈ root.run.visits, v.node.start.context.recipient = a → v.node.start.context.code.size = 0 := by
  obtain ⟨hstate, hblock, hcode, hsd, htop⟩ := systemRun_input h
  have heq := systemRun_input_eq h
  have hcoh : run.input.message.KindCoherent := by
    rw [heq]
    exact TopLevel.systemInput_kindCoherent _ _ _ _ _
  have hn' : run.input.message.context.block.rules.stateGas = none := hblock ▸ hn
  have hd' : run.input.message.context.block.rules.delegationEnabled = false := hblock ▸ hd
  have hpre' : ¬ run.input.message.context.block.rules.isPrecompile a := hblock ▸ hpre
  have hb' : Bare a n run.input.checkpoint.world.state := hstate ▸ hb
  refine ⟨(topLevel_settlement_bare hn' hd' hpre' hcoh hcode hb' (hsd a) hroot htop).1, ?_⟩
  intro root hr
  obtain ⟨hctx, hvisits⟩ := topLevel_root_bare hn' hd' hpre' hcode hb' (hsd a) (hroot root hr) htop hr
  exact ⟨by rw [hctx, heq]; rfl, by rw [hctx, hblock], hvisits⟩

end Blanc.Chain

import Blanc.Chain.PlaceHistory

/-!
# A contract absent from its root's deletion set survives the operation

Contract-neutral (goal `blanc-uniswap-line-v1`, the USDC upgraders). `topLevel_settlement_code_noDeletion`
and `PlaceCarry.op_carry_of` keep an account's code and a property of its storage through a body
operation when no visit running as the account is at `SELFDESTRUCT`. A contract that may
self-destruct (an upgrader) is kept as well when its address is absent from the root's settled
self-destruct set (`settledDeleting`): the settlement reports no deletion of it, the transaction's
settlement keeps its code and storage, and a property of its storage carried from the root's
checkpoint to its settled world holds after the operation (`op_account_settled`).
-/

namespace Blanc.Chain

open Jaune

/-- **The settlement of an accepted message keeps a contract off its deletion set** when the
contract is absent from the root's settled self-destruct set (`topLevel_settlement_code_noDeletion`
with the root's deletion set in place of the visits' opcode exclusion). -/
theorem topLevel_settlement_code_notDeleting {input : TopLevel.Input} {run : TopLevel.Result}
    {a : Address} {code : ByteArray}
    (hsize : code.size ≠ 0) (hnd : ¬ isValidDelegation code)
    (hn : input.message.context.block.rules.stateGas = none) (hin : InputCodeOK input)
    (hc : input.checkpoint.world.state.getCode a = code) (hd : a ∉ input.checkpoint.selfDestructs)
    (h : TopLevel.run input = .ok run)
    (notDel : ∀ root, run.execution? = some root → a ∉ settledDeleting root) :
    (run.settlement input).state.getCode a = code ∧ a ∉ (run.settlement input).accountsToDelete := by
  have accepted := h
  unfold TopLevel.run at h
  obtain ⟨prepared, hp, h⟩ := Except.bind_eq_ok h
  cases prepared with
  | refused refusal =>
    cases h
    cases refusal <;> exact ⟨hc, Std.HashSet.not_mem_emptyWithCapacity⟩
  | frame m cp refund =>
    let f : Frame := ⟨m, cp⟩
    obtain ⟨hck, -, hdeposit, hb⟩ := prepare_code_noStateGas hsize hnd hn hin hc hp
    have hnc : m.context.block.rules.stateGas = none := by rw [hb]; exact hn
    have hcd : a ∉ cp.selfDestructs := fun ha => hd ((prepare_deletions_noStateGas hn hp) ▸ ha)
    change f.runTop.map (.frame f refund) = .ok run at h
    obtain ⟨top, htop, rfl⟩ := map_ok_source h
    cases hr : f.topLevelExecution? with
    | none =>
      have henter : enterWith f cp = .done (.ok top) := runTop_done_of_no_execution htop hr
      cases top with
      | halt | revert => simp only [TopLevel.Result.settlement, hn]; exact ⟨hck, Std.HashSet.not_mem_emptyWithCapacity⟩
      | success =>
        simp only [TopLevel.Result.settlement, hn]
        exact ⟨enterWith_done_code hsize hck hdeposit henter,
          fun ha => hcd (enterWith_done_success_deletions hnc henter ▸ ha)⟩
    | some root =>
      obtain ⟨running, hentry, rfl⟩ := Frame.topLevelExecution?_eq_some hr
      let root := TopLevel.Execution.ofEntry f running hentry
      have hroot : (TopLevel.Result.frame f refund top).execution? = some root := hr
      have hcode := topLevel_root_code_noStateGas hsize hnd hn hin hc accepted hroot
      have hsettle : root.settled = .ok top := Frame.runTop_settled htop hr
      have hworld : (settledWorld root).state.getCode a = code := by
        apply root_points_keep_code root 0 hsize hcode.checkpoint hcode.entry hcode.depositOther
          { world := settledWorld root, block := 0, restored := !Frame.settlementCommits root.frame root.outcome,
            deleting := settledDeleting root }
        exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
      have hdel := notDel root hroot
      unfold settledWorld at hworld
      unfold settledDeleting at hdel
      rw [hsettle] at hworld hdel
      cases top with
      | halt | revert =>
        simp only [TopLevel.Result.settlement, hn]
        exact ⟨hworld, Std.HashSet.not_mem_emptyWithCapacity⟩
      | success out gas meter world sub trail =>
        simp only [TopLevel.Result.settlement, hn]
        exact ⟨hworld, fun ha => hdel (Std.HashSet.mem_toList.mpr ha)⟩

private theorem top_settled_storage {input : TopLevel.Input} {run : TopLevel.Result} {a : Address}
    {code : ByteArray} {P : Storage → Prop} (hsize : code.size ≠ 0) (hnd : ¬ isValidDelegation code)
    (hn : input.message.context.block.rules.stateGas = none)
    (hck : input.checkpoint.world.state.getCode a = code) (h : TopLevel.run input = .ok run)
    (hR : ∀ root, run.execution? = some root → P (root.frame.checkpoint.world.state.get a).storage →
      P ((settledWorld root).state.get a).storage) :
    P (input.checkpoint.world.state.get a).storage → P ((run.settlement input).state.get a).storage := by
  have contract : HoldsContractCode input.checkpoint.world a :=
    ⟨by change (input.checkpoint.world.state.getCode a).size ≠ 0; rw [hck]; exact hsize,
      by change ¬ isValidDelegation (input.checkpoint.world.state.getCode a); rw [hck]; exact hnd⟩
  intro hp
  rcases topLevel_settlement_storage contract hn h with ⟨_, hu⟩ | ⟨root, hr, _, hu, hset⟩
  · change ((run.settlement input).state.get a).storage = (input.checkpoint.world.state.get a).storage at hu
    rw [hu]
    exact hp
  · rw [hset]
    change (root.frame.checkpoint.world.state.get a).storage =
      (input.checkpoint.world.state.get a).storage at hu
    exact hR root hr (by rw [hu]; exact hp)

private theorem foldl_credit_kept {α : Type} {a : Address} (f : α → Address) (v : α → U256)
    {code : ByteArray} (hsize : code.size ≠ 0) :
    ∀ (xs : List α) (s : State), s.getCode a = code →
      (xs.foldl (fun acc x => acc.addBalance (f x) (v x)) s).getCode a = code ∧
        StorageUnchanged a s (xs.foldl (fun acc x => acc.addBalance (f x) (v x)) s)
  | [], s, hc => ⟨hc, StorageUnchanged.refl a s⟩
  | x :: xs, s, hc => by
    have h1 := code_addBalance hsize hc (f x) (v x)
    have hs1 := addBalance_storageUnchanged a
      (Or.inr (by change (s.getCode a).size ≠ 0; rw [hc]; exact hsize)) (f x) (v x)
    obtain ⟨h2, hs2⟩ := foldl_credit_kept f v hsize xs _ h1
    exact ⟨h2, hs1.trans hs2⟩

/-- **A body operation keeps a contract absent from its root's deletion set**: the contract keeps
its code, and a property `P` of its storage that the root carries from its checkpoint to its
settled world (`hR`) holds after the operation. -/
theorem op_account_settled {block : BlockContext} {q next : Jaune.Body.InterimResult}
    {op : BodyOperation} {rec : Body.OperationResult} {a : Address} {code : ByteArray}
    {P : Storage → Prop} (hsize : code.size ≠ 0) (hnd : ¬ isValidDelegation code)
    (hn : block.rules.stateGas = none) (hc : q.state.getCode a = code)
    (h : Body.stepRecorded block q op = .ok (rec, next))
    (notDel : ∀ root, rec.execution? = some root → a ∉ settledDeleting root)
    (hR : ∀ root, rec.execution? = some root → P (root.frame.checkpoint.world.state.get a).storage →
      P ((settledWorld root).state.get a).storage)
    (hp0 : P (q.state.get a).storage) :
    next.state.getCode a = code ∧ P (next.state.get a).storage := by
  have hexec := h
  rw [stepRecorded_opAfter h]
  cases op with
  | transaction tx i =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨⟨run, bout⟩, hrun, h⟩ := Except.bind_eq_ok h
    cases h
    obtain ⟨_, prepared, hp, hentry, htop⟩ := transaction_run_input hrun
    obtain ⟨_, hb', hin, hinit⟩ := transaction_prepare_start hp
    have hck := (transaction_prepare_code hsize hc hp).2.2
    have hpre := transaction_prepare_storageUnchanged (by rw [hc]; exact hsize) hp
    rw [← hentry] at hb' hin hinit hck hpre
    have hn' : run.entry.message.context.block.rules.stateGas = none := by rw [hb']; exact hn
    obtain ⟨hset, hdel⟩ := topLevel_settlement_code_notDeleting hsize hnd hn' hin hck (hinit a) htop
      (fun root hr => notDel root hr)
    have hfin := txSettledState_storageUnchanged hsize hn' hset hdel
    change (run.state.getCode a = code) ∧ P (run.state.get a).storage
    rw [← txSettledState_of_run hrun]
    refine ⟨txSettledState_keep_code hsize hset hdel, ?_⟩
    change ((txSettledState run).get a).storage =
      ((run.messageResult.settlement run.entry).state.get a).storage at hfin
    rw [hfin]
    exact top_settled_storage hsize hnd hn' hck htop hR (by
      change (run.entry.checkpoint.world.state.get a).storage = (q.state.get a).storage at hpre
      rw [hpre]
      exact hp0)
  | systemCall addr d i =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨data, _, h⟩ := Except.bind_eq_ok h
    obtain ⟨sr, hr, h⟩ := Except.bind_eq_ok h
    cases h
    obtain ⟨hstate, hb', hin, hinit, htop⟩ := systemRun_input (Except.mapError_eq_ok_iff.mp hr)
    have hn' : sr.input.message.context.block.rules.stateGas = none := by rw [hb']; exact hn
    have hck : sr.input.checkpoint.world.state.getCode a = code := by rw [hstate]; exact hc
    exact ⟨(topLevel_settlement_code_notDeleting hsize hnd hn' hin hck (hinit a) htop notDel).1,
      top_settled_storage hsize hnd hn' hck htop hR (by rw [hstate]; exact hp0)⟩
  | requestCall kind addr i =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨sr, hr, h⟩ := Except.bind_eq_ok h
    cases h
    obtain ⟨hstate, hb', hin, hinit, htop⟩ := systemRun_input (requestCall_native hr)
    have hn' : sr.input.message.context.block.rules.stateGas = none := by rw [hb']; exact hn
    have hck : sr.input.checkpoint.world.state.getCode a = code := by rw [hstate]; exact hc
    exact ⟨(topLevel_settlement_code_notDeleting hsize hnd hn' hin hck (hinit a) htop notDel).1,
      top_settled_storage hsize hnd hn' hck htop hR (by rw [hstate]; exact hp0)⟩
  | withdrawals ws i =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    cases h
    obtain ⟨hcode, hu⟩ := foldl_credit_kept (fun wd : Withdrawal => wd.address)
      (fun wd => wd.amount * (10 ^ 9).toU256) hsize ws q.state hc
    change (processWithdrawalsState q.state ws).getCode a = code ∧
      P ((processWithdrawalsState q.state ws).get a).storage
    change ((processWithdrawalsState q.state ws).get a).storage = (q.state.get a).storage at hu
    exact ⟨hcode, by rw [hu]; exact hp0⟩
  | rewards cb reward credits =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    cases h
    have h1 := code_addBalance hsize hc cb reward.toU256
    have hs1 := addBalance_storageUnchanged a
      (Or.inr (by change (q.state.getCode a).size ≠ 0; rw [hc]; exact hsize)) cb reward.toU256
    obtain ⟨hcode, hu⟩ := foldl_credit_kept (fun c : Address × Nat => c.1) (fun c => c.2.toU256) hsize
      credits _ h1
    change ((creditAll credits (q.state.addBalance cb reward.toU256)).get a).storage =
      ((q.state.addBalance cb reward.toU256).get a).storage at hu
    change (creditAll credits (q.state.addBalance cb reward.toU256)).getCode a = code ∧
      P ((creditAll credits (q.state.addBalance cb reward.toU256)).get a).storage
    change ((q.state.addBalance cb reward.toU256).get a).storage = (q.state.get a).storage at hs1
    exact ⟨hcode, by rw [hu, hs1]; exact hp0⟩
  | depositRequests =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h
    exact ⟨hc, hp0⟩
  | buildAccessList =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    cases h
    exact ⟨hc, hp0⟩
  | checkAccessListLimit =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h
    exact ⟨hc, hp0⟩

end Blanc.Chain

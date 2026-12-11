import Blanc.Chain.CodePersists
import Blanc.Chain.RootCallerCode

/-!
# An account with a nonzero nonce keeps its code, through a history

Contract-neutral (goal `blanc-uniswap-line-v1`). An account whose nonce is nonzero keeps a nonzero
nonce and exactly its code, empty included, under the forks without state gas whose
`SELFDESTRUCT` schedules only an account created in the same transaction (Cancun through BPO2),
unless an EIP-7702 authorization recovering to it is applied:

* inside a frame run it is never created nor scheduled for deletion (`frame_raw_nonce`): a
  creation at it collides (its nonce);
* through a transaction, a system call and a block's operations (`topLevel_settlement_nonce`,
  `transaction_nonce`, `stepRun_nonce`): an authorization changes only its authority; the
  touched-empty sweep skips it; fee and reward credits move only balances;
* through the blocks of a history and a block in progress, to where a block's next transaction's
  call starts (`nonce_code_at_next_call`), given no delegation by it in the blocks after the one
  read and in the block's earlier transactions.
-/

namespace Blanc.Chain

open Jaune

open private spawn_from_nonce from Blanc.Chain.CodeHistoryConstructor

/-! ## 1. A frame run neither creates nor schedules an account with a nonzero nonce -/

/-- An account with a nonzero nonce at a spawning step's start is not among the created accounts
its child enters with, if it was not among the checkpoint's. -/
theorem entered_not_created_nonce {r : Frame.Running} {child : Frame} {p : Pending} {pc : Nat}
    {a : Address} (legacy : r.context.block.rules.stateGas = none) (hs : step r = .ok (.spawn child p pc))
    (hn : (r.state.world.state.get a).nonce ≠ 0)
    (hck : a ∉ child.checkpoint.createdAccounts) : a ∉ child.enteredCreatedAccounts := by
  unfold Frame.enteredCreatedAccounts
  rcases (spawn_from_nonce legacy hn hs).2 with hk | hne
  · rw [hk]; exact hck
  · split
    · exact hck
    · intro ha
      rcases Std.HashSet.mem_insert.mp ha with ha | ha
      · exact hne (LawfulBEq.eq_of_beq ha)
      · exact hck ha

/-- **A frame run never creates or schedules an account with a nonzero nonce**, under the forks
after Cancun, through nested calls and reverted children, whatever code runs as that account. -/
theorem frame_raw_nonce {a : Address} {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out))
    (hn : r.context.block.rules.stateGas = none)
    (honly : r.context.block.rules.settlement.selfdestructOnlyCreated = true)
    (hnonce : (r.state.world.state.get a).nonce ≠ 0)
    (hs : a ∉ r.state.selfDestructs) (hc : a ∉ r.state.createdAccounts) :
    ExitCP a out := by
  cases t with
  | halt hstep =>
    cases out with
    | error => trivial
    | ok e =>
      obtain ⟨hca, hsd⟩ := step_cp (out := .exit e) hn honly hs (fun _ => hc) (by rw [hstep]; rfl)
      exact ⟨hsd, hca ▸ hc⟩
  | next hstep rest =>
    obtain ⟨hca, hsd⟩ := step_cp hn honly hs (fun _ => hc) hstep
    exact frame_raw_nonce rest hn honly ((step_protects _ _ hstep a).1 hnonce) hsd (hca ▸ hc)
  | @callDone _ child _ _ _ _ _ hstep he hres rest =>
    obtain ⟨hca, hsd⟩ := step_cp hn honly hs (fun _ => hc) hstep
    have hbn : child.message.context.block.rules.stateGas = none := by
      obtain ⟨_, hm⟩ := step_spawn_message hstep
      rw [(MessageOp.step_spawn_context hm).1]; exact hn
    have hsd' := resumeCaller_noDelete hres hsd (fun _ _ _ _ _ _ hh => by
      rw [hh] at he
      rw [enterWith_done_success_deletions hbn he]
      exact start_noDeletion hsd)
    obtain ⟨result, rfl, hca'⟩ := resumeCaller_createdAccounts hres
    have hnot : a ∉ result.trail.createdAccounts := by
      rw [enterWith_done_createdAccounts he]
      exact entered_not_created_nonce hn hstep hnonce (hca ▸ hc)
    exact frame_raw_nonce rest hn honly ((resumed_protects hstep (.inl he) hres a).1 hnonce) hsd'
      (hca' ▸ hnot)
  | @callRan _ child _ _ cr raw _ _ hstep he run hres rest =>
    obtain ⟨hca, hsd⟩ := step_cp hn honly hs (fun _ => hc) hstep
    have hctx := (step_spawn_enter_context hstep he).1
    have hcp := step_protects r (.spawn child _ _) hstep
    have hcrn : (cr.state.world.state.get a).nonce ≠ 0 :=
      ((enter_protects child hcp.2).1 cr he).1 a |>.1 ((hcp.1 a).1 hnonce)
    have hcrsd : a ∉ cr.state.selfDestructs := by
      change a ∉ cr.state.substate.selfDestructs
      rw [enterWith_selfDestructs he]
      exact start_noDeletion hsd
    have hcrca : a ∉ cr.state.createdAccounts := by
      rw [enterWith_createdAccounts he]
      exact entered_not_created_nonce hn hstep hnonce (hca ▸ hc)
    have hraw := frame_raw_nonce run (by rw [hctx]; exact hn) (by rw [hctx]; exact honly)
      hcrn hcrsd hcrca
    have hbn : child.message.context.block.rules.stateGas = none := by
      obtain ⟨_, hm⟩ := step_spawn_message hstep
      rw [(MessageOp.step_spawn_context hm).1]; exact hn
    have hsd' := resumeCaller_noDelete hres hsd (fun _ _ _ _ _ _ hh => by
      obtain ⟨e, he', hsettle⟩ := Except.bind_eq_ok hh
      rw [settle_success_deletions hbn hsettle]
      subst he'
      exact hraw.1)
    obtain ⟨result, hr, hca'⟩ := resumeCaller_createdAccounts hres
    have hnot : a ∉ result.trail.createdAccounts := by
      obtain ⟨e, he', hsettle⟩ := Except.bind_eq_ok hr
      rw [settle_createdAccounts hsettle]
      subst he'
      exact hraw.2
    exact frame_raw_nonce rest hn honly
      ((resumed_protects hstep (.inr ⟨cr, raw, ⟨run⟩, he, rfl⟩) hres a).1 hnonce) hsd'
      (hca' ▸ hnot)
  | @callDoneEnd _ child _ _ _ _ hstep he hres =>
    obtain ⟨hca, hsd⟩ := step_cp hn honly hs (fun _ => hc) hstep
    have hbn : child.message.context.block.rules.stateGas = none := by
      obtain ⟨_, hm⟩ := step_spawn_message hstep
      rw [(MessageOp.step_spawn_context hm).1]; exact hn
    cases out with
    | error => trivial
    | ok e =>
      obtain ⟨result, rfl, hca', hsd'⟩ := resumeCaller_exit_cp hres
      refine ⟨?_, ?_⟩
      · rw [hsd']
        intro ha
        cases result with
        | success out gas meter w sub trail =>
          rcases Std.HashSet.mem_union_iff.mp ha with ha | ha
          · exact hsd ha
          · rw [enterWith_done_success_deletions hbn he] at ha
            exact start_noDeletion hsd ha
        | revert | halt => exact hsd ha
      · rw [hca', enterWith_done_createdAccounts he]
        exact entered_not_created_nonce hn hstep hnonce (hca ▸ hc)
  | @callRanEnd _ child _ _ cr raw _ hstep he run hres =>
    obtain ⟨hca, hsd⟩ := step_cp hn honly hs (fun _ => hc) hstep
    have hctx := (step_spawn_enter_context hstep he).1
    have hcp := step_protects r (.spawn child _ _) hstep
    have hcrn : (cr.state.world.state.get a).nonce ≠ 0 :=
      ((enter_protects child hcp.2).1 cr he).1 a |>.1 ((hcp.1 a).1 hnonce)
    have hcrsd : a ∉ cr.state.selfDestructs := by
      change a ∉ cr.state.substate.selfDestructs
      rw [enterWith_selfDestructs he]
      exact start_noDeletion hsd
    have hcrca : a ∉ cr.state.createdAccounts := by
      rw [enterWith_createdAccounts he]
      exact entered_not_created_nonce hn hstep hnonce (hca ▸ hc)
    have hraw := frame_raw_nonce run (by rw [hctx]; exact hn) (by rw [hctx]; exact honly)
      hcrn hcrsd hcrca
    have hbn : child.message.context.block.rules.stateGas = none := by
      obtain ⟨_, hm⟩ := step_spawn_message hstep
      rw [(MessageOp.step_spawn_context hm).1]; exact hn
    cases out with
    | error => trivial
    | ok e =>
      obtain ⟨result, hr, hca', hsd'⟩ := resumeCaller_exit_cp hres
      obtain ⟨e', he', hsettle⟩ := Except.bind_eq_ok hr
      subst he'
      refine ⟨?_, ?_⟩
      · rw [hsd']
        intro ha
        cases result with
        | success out gas meter w sub trail =>
          rcases Std.HashSet.mem_union_iff.mp ha with ha | ha
          · exact hsd ha
          · rw [settle_success_deletions hbn hsettle] at ha
            exact hraw.1 ha
        | revert | halt => exact hsd ha
      · rw [hca', settle_createdAccounts hsettle]
        exact hraw.2
termination_by sizeOf t

/-! ## 2. A top-level message -/

/-- **A frame entered at top level keeps an account with a nonzero nonce**: on success its world
keeps the account's nonce nonzero and its code, and the account is not scheduled for deletion. -/
theorem runTop_nonce {f : Frame} {a : Address} {code : ByteArray}
    {out : Bytes} {gas : Nat} {meter : StateGasMeter} {w : World} {sub : Substate} {trail : Trail}
    (hn : f.message.context.block.rules.stateGas = none)
    (honly : f.message.context.block.rules.settlement.selfdestructOnlyCreated = true)
    (hnonce : (f.checkpoint.world.state.get a).nonce ≠ 0)
    (hc : f.checkpoint.world.state.getCode a = code)
    (hd : a ∉ f.checkpoint.selfDestructs) (hca : a ∉ f.checkpoint.createdAccounts)
    (hdep : f.message.kind = .call ∨ f.message.context.recipient ≠ a)
    (h : f.runTop = .ok (.success out gas meter w sub trail)) :
    (w.state.get a).nonce ≠ 0 ∧ w.state.getCode a = code ∧ a ∉ sub.selfDestructs := by
  have keeps := enterWith_keeps_account a f f.checkpoint (Or.inl hnonce) hdep
  rw [Frame.runTop_eq] at h
  split at h
  · rename_i result henter
    rw [h] at henter
    have kept := keeps.2 _ _ _ _ _ _ henter
    refine ⟨by rw [kept.nonce]; exact hnonce, kept.code.trans hc, ?_⟩
    rw [enterWith_done_success_deletions hn henter]
    exact hd
  · rename_i running henter
    obtain ⟨e, he, hs⟩ := Except.bind_eq_ok h
    have entry := keeps.1 running henter
    have hrctx : running.context = f.message.context := (Frame.enterWith_run henter).2.1
    have hrn : (running.state.world.state.get a).nonce ≠ 0 := by rw [entry.nonce]; exact hnonce
    have hrc : running.state.world.state.getCode a = code := entry.code.trans hc
    have legacy : running.context.block.rules.stateGas = none := by rw [hrctx]; exact hn
    let t : Frame.Run running (.exit (Frame.run running)) := Frame.Run.canonical running
    have hecode := frame_nonce_keeps_code t legacy hrn hrc e he
    have henonce := (run_protects running _ t e he a).1 hrn
    have hraw := frame_raw_nonce t legacy (by rw [hrctx]; exact honly) hrn
      (by
        change a ∉ running.state.substate.selfDestructs
        rw [enterWith_selfDestructs henter]
        exact hd)
      (by
        rw [enterWith_createdAccounts henter]
        unfold Frame.enteredCreatedAccounts
        rcases hdep with hk | hne
        · rw [hk]; exact hca
        · split
          · exact hca
          · intro ha
            rcases Std.HashSet.mem_insert.mp ha with ha | ha
            · exact hne (LawfulBEq.eq_of_beq ha)
            · exact hca ha)
    rw [he] at hraw
    have kept := (settle_world hs).2 a hdep
    refine ⟨by rw [kept.nonce]; exact henonce, kept.code.trans hecode, ?_⟩
    rw [settle_success_deletions hn hs]
    exact hraw.1

/-- **No authorization recovering to `a` is in the list.** -/
def NoAuthorizationBy (a : Address) (auths : List Authorization) : Prop :=
  ∀ auth ∈ auths, recoverAuthority auth ≠ .ok a

theorem authorizationStep_kept_of_not {a : Address} {auth : Authorization}
    {input input' : TopLevel.Input} {refund refund' : U256}
    (hauth : recoverAuthority auth ≠ .ok a)
    (h : TopLevel.authorizationStep auth input refund = .ok (input', refund')) :
    AccountKept a input.checkpoint.world input'.checkpoint.world := by
  unfold TopLevel.authorizationStep at h
  dsimp only at h
  split_ifs at h with h1 h2
  · rw [← (Prod.mk.inj (Except.ok.inj h)).1]; exact AccountKept.refl a _
  · rw [← (Prod.mk.inj (Except.ok.inj h)).1]; exact AccountKept.refl a _
  · split at h
    · rw [← (Prod.mk.inj (Except.ok.inj h)).1]; exact AccountKept.refl a _
    · cases h
    · rename_i authority hrec
      split_ifs at h with h3 h4
      all_goals rw [← (Prod.mk.inj (Except.ok.inj h)).1]
      all_goals first
        | exact AccountKept.refl a _
        | exact writeDelegation_kept (s := input.checkpoint.addAccessedAddress authority)
            (fun he => hauth (he ▸ hrec))

theorem authorizationLoop_kept_of_not {a : Address} {auths : List Authorization}
    (hauth : NoAuthorizationBy a auths) {input input' : TopLevel.Input} {refund refund' : U256}
    (h : TopLevel.authorizationLoop auths input refund = .ok (input', refund')) :
    AccountKept a input.checkpoint.world input'.checkpoint.world := by
  induction auths generalizing input refund with
  | nil => cases h; exact AccountKept.refl a _
  | cons auth rest ih =>
    unfold TopLevel.authorizationLoop at h
    obtain ⟨⟨mid, rmid⟩, hstep, hrest⟩ := Except.bind_eq_ok h
    exact (authorizationStep_kept_of_not (hauth auth List.mem_cons_self) hstep).trans
      (ih (fun x hx => hauth x (List.mem_cons_of_mem _ hx)) hrest)

/-- **Top-level preparation keeps an account no authorization recovers to**, and a creation it
prepares is not at an account with a nonzero nonce. -/
theorem prepare_kept_of_not {input : TopLevel.Input} {m : Message} {cp : Frame.State} {refund : Nat}
    {a : Address} (hauth : NoAuthorizationBy a input.authorizationList)
    (hn : input.message.context.block.rules.stateGas = none)
    (h : TopLevel.prepare input = .ok (.frame m cp refund)) :
    AccountKept a input.checkpoint.world cp.world := by
  simp only [TopLevel.prepare, hn, TopLevel.prepareWithoutStateGas] at h
  split at h
  · split at h <;> cases h
    exact AccountKept.refl _ _
  · obtain ⟨⟨authorized, _⟩, ha, h⟩ := Except.bind_eq_ok h
    cases h
    have hkept : AccountKept a input.checkpoint.world authorized.checkpoint.world := by
      unfold TopLevel.applyAuthorizations at ha
      split at ha
      · cases ha
        exact AccountKept.refl _ _
      · obtain ⟨⟨mid, amount⟩, hl, ha⟩ := Except.bind_eq_ok ha
        dsimp only at ha
        split at ha
        · cases ha
        · cases ha
          exact (authorizationLoop_kept_of_not hauth hl :)
    unfold TopLevel.resolveCodeDelegation
    dsimp only
    split <;> exact hkept

/-- A prepared creation is not at an account with a nonzero nonce. -/
theorem prepared_dep_of_nonce {input : TopLevel.Input} {m : Message} {cp : Frame.State}
    {refund : Nat} {a : Address} (hnonce : (cp.world.state.get a).nonce ≠ 0)
    (h : TopLevel.prepare input = .ok (.frame m cp refund)) :
    m.kind = .call ∨ m.context.recipient ≠ a := by
  cases hk : m.kind with
  | call => exact .inl rfl
  | create =>
    refine .inr fun he => hnonce ?_
    have hf := top_create_fresh input m cp refund h hk
    unfold accountHasCodeOrNonce at hf
    rw [Bool.or_eq_false_iff, he] at hf
    have hn₀ : ¬ (0 : UInt64) < cp.world.state.getNonce a := of_decide_eq_false hf.1
    change cp.world.state.getNonce a = 0
    apply UInt64.toNat_inj.mp
    rw [UInt64.lt_iff_toNat_lt] at hn₀
    change ¬ 0 < (cp.world.state.getNonce a).toNat at hn₀
    change (cp.world.state.getNonce a).toNat = 0
    omega

/-- **At the settlement of an accepted top-level message, an account with a nonzero nonce keeps
it, keeps its code, and is not scheduled**, under the forks after Cancun, if no authorization of
the message recovers to it and it is neither scheduled nor created when the message starts. -/
theorem topLevel_settlement_nonce {input : TopLevel.Input} {run : TopLevel.Result}
    {a : Address} {code : ByteArray}
    (hn : input.message.context.block.rules.stateGas = none)
    (honly : input.message.context.block.rules.settlement.selfdestructOnlyCreated = true)
    (hauth : NoAuthorizationBy a input.authorizationList)
    (hnonce : (input.checkpoint.world.state.get a).nonce ≠ 0)
    (hc : input.checkpoint.world.state.getCode a = code) (hd : a ∉ input.checkpoint.selfDestructs)
    (hca : a ∉ input.checkpoint.createdAccounts)
    (h : TopLevel.run input = .ok run) :
    ((run.settlement input).state.get a).nonce ≠ 0 ∧ (run.settlement input).state.getCode a = code ∧
      a ∉ (run.settlement input).accountsToDelete := by
  unfold TopLevel.run at h
  obtain ⟨prepared, hp, h⟩ := Except.bind_eq_ok h
  cases prepared with
  | refused refusal =>
    cases h
    cases refusal <;> exact ⟨hnonce, hc, Std.HashSet.not_mem_emptyWithCapacity⟩
  | frame m cp refund =>
    have kept := prepare_kept_of_not hauth hn hp
    have hcn : (cp.world.state.get a).nonce ≠ 0 := by rw [kept.nonce]; exact hnonce
    have hcc : cp.world.state.getCode a = code := kept.code.trans hc
    have hb := prepare_checkpoint_block hn hp
    have hcd : a ∉ cp.selfDestructs := fun ha => hd ((prepare_deletions_noStateGas hn hp) ▸ ha)
    have hcca : a ∉ cp.createdAccounts := fun ha => hca ((prepare_created_noStateGas hn hp) ▸ ha)
    have hdep := prepared_dep_of_nonce hcn hp
    change (Frame.mk m cp).runTop.map (.frame ⟨m, cp⟩ refund) = .ok run at h
    obtain ⟨top, htop, rfl⟩ := map_ok_source h
    cases top with
    | halt | revert =>
      simp only [TopLevel.Result.settlement, hn]
      exact ⟨hcn, hcc, Std.HashSet.not_mem_emptyWithCapacity⟩
    | success out gas meter world sub trail =>
      obtain ⟨h1, h2, h3⟩ := runTop_nonce (f := ⟨m, cp⟩) (by rw [hb]; exact hn) (by rw [hb]; exact honly)
        hcn hcc hcd hcca hdep htop
      simp only [TopLevel.Result.settlement, hn]
      exact ⟨h1, h2, h3⟩

/-! ## 3. A transaction, a system call, a block's operations -/

/-- **A nonzero nonce and the code `code`**, at account `a` of a state. -/
def NonceCode (a : Address) (code : ByteArray) (s : State) : Prop :=
  (s.get a).nonce ≠ 0 ∧ s.getCode a = code

theorem NonceCode.addBalance {a : Address} {code : ByteArray} {s : State} (h : NonceCode a code s)
    (b : Address) (v : U256) : NonceCode a code (s.addBalance b v) := by
  have hk := State.setBalance_get_protected (Or.inl h.1 : s.Protected a) b (s.balance b + v)
  exact ⟨by unfold State.addBalance; rw [hk.2.2]; exact h.1,
    (show ((s.addBalance b v).get a).code = code from hk.2.1.trans h.2)⟩

theorem NonceCode.foldl {α : Type} {a : Address} {code : ByteArray} {f : State → α → State}
    {xs : List α} {s : State} (h : NonceCode a code s)
    (keep : ∀ st x, x ∈ xs → NonceCode a code st → NonceCode a code (f st x)) :
    NonceCode a code (xs.foldl f s) := by
  induction xs generalizing s with
  | nil => exact h
  | cons x xs ih =>
    exact ih (keep s x List.mem_cons_self h) (fun st y hy => keep st y (List.mem_cons_of_mem _ hy))

theorem destroyAccount_get_ne {s : State} {a b : Address} (hne : b ≠ a) :
    (destroyAccount s b).get a = s.get a := by
  unfold destroyAccount State.get
  rw [Std.TreeMap.getD_erase, ite_eq_right (fun he => hne (compare_eq_iff_eq.mp he))]

theorem NonceCode.selfDestruct {a : Address} {code : ByteArray} {rules : ForkRules} {s : State}
    {b : Address} (hne : b ≠ a) (h : NonceCode a code s) :
    NonceCode a code (selfDestructStep rules s b) := by
  have hg : (selfDestructStep rules s b).get a = s.get a := by
    unfold selfDestructStep
    split
    · exact destroyAccount_get_ne hne
    · exact State.get_set_ne _ hne _
  exact ⟨by rw [hg]; exact h.1, (show ((selfDestructStep rules s b).get a).code = code by rw [hg]; exact h.2)⟩

theorem NonceCode.sweep {a : Address} {code : ByteArray} {rules : ForkRules} {s : State}
    (b : Address) (h : NonceCode a code s) : NonceCode a code (sweepStep rules s b) := by
  unfold sweepStep
  split
  · split
    · rename_i hempty
      have hne : b ≠ a := by
        intro hab
        subst b
        exact h.1 hempty.2.2.1
      have hg := destroyAccount_get_ne (s := s) hne
      exact ⟨by rw [hg]; exact h.1, (show ((destroyAccount s b).get a).code = code by rw [hg]; exact h.2)⟩
    · exact h
  · exact h

/-- The account survives the actual settlement's two fee credits, deletion scan, and touched
account sweep, if it is not scheduled. -/
theorem txSettledState_nonce {run : Transaction.Result} {a : Address} {code : ByteArray}
    (hc : NonceCode a code (run.messageResult.settlement run.entry).state)
    (hd : a ∉ (run.messageResult.settlement run.entry).accountsToDelete) :
    NonceCode a code (txSettledState run) := by
  unfold txSettledState
  dsimp only
  rw [scanl_getLast, scanl_getLast]
  refine NonceCode.foldl (NonceCode.foldl ((hc.addBalance _ _).addBalance _ _)
    (fun st x hx hst => NonceCode.selfDestruct ?_ hst)) (fun st x _ hst => hst.sweep x)
  rintro rfl
  exact hd (Std.HashSet.mem_toList.mp hx)

/-- Transaction preparation keeps an account with a nonzero nonce and its code, through the
sender's nonce increment (the admitted sender's nonce is below `UInt64.max`) and fee debit; the
prepared input carries the transaction's authorizations, the block, and no pending deletion or
created account. -/
theorem transaction_prepare_nonce {block : BlockContext} {state : State}
    {admitted : Transaction.Admitted} {tx : Jaune.Transaction} {prepared : Transaction.Prepared}
    {a : Address} {code : ByteArray} (hc : NonceCode a code state)
    (hmax : (state.get admitted.sender).nonce ≠ UInt64.max)
    (hp : Transaction.prepare block state admitted tx = .ok prepared) :
    NonceCode a code prepared.input.checkpoint.world.state ∧
      prepared.input.authorizationList = tx.authorizationList ∧
      prepared.input.message.context.block = block ∧
      a ∉ prepared.input.checkpoint.selfDestructs ∧ a ∉ prepared.input.checkpoint.createdAccounts := by
  unfold Transaction.prepare at hp
  obtain ⟨feePaid, hfee, hp⟩ := Except.bind_eq_ok hp
  have hbalance : ∃ fee, (state.incrementNonce admitted.sender).subtractBalance admitted.sender fee =
      some feePaid := by
    unfold Option.toExcept at hfee
    split at hfee
    · cases hfee
    · cases hfee
      exact ⟨_, by assumption⟩
  obtain ⟨fee, hfee⟩ := hbalance
  have hinc : NonceCode a code (state.incrementNonce admitted.sender) := by
    by_cases hs : admitted.sender = a
    · subst hs
      refine ⟨?_, ?_⟩
      · rw [State.incrementNonce_get_self hmax]
        exact UInt64.add_one_ne_zero hmax
      · change ((state.incrementNonce admitted.sender).get admitted.sender).code = code
        rw [State.incrementNonce_get_code]
        exact hc.2
    · have hg : (state.incrementNonce admitted.sender).get a = state.get a :=
        State.get_writeAccount_ne _ _ hs _
      exact ⟨by rw [hg]; exact hc.1,
        (show ((state.incrementNonce admitted.sender).get a).code = code by rw [hg]; exact hc.2)⟩
  have hpaid : NonceCode a code feePaid := by
    rw [(State.of_subtractBalance hfee).2]
    have hk := State.setBalance_get_protected (Or.inl hinc.1 :
      (state.incrementNonce admitted.sender).Protected a) admitted.sender
      ((state.incrementNonce admitted.sender).balance admitted.sender - fee)
    exact ⟨by rw [hk.2.2]; exact hinc.1, (show (_ : Account).code = code from hk.2.1.trans hinc.2)⟩
  cases ht : tx.type.to? <;> simp only [ht, pure, Except.pure] at hp <;> cases hp <;>
    exact ⟨hpaid, rfl, rfl, Std.HashSet.not_mem_emptyWithCapacity, Std.HashSet.not_mem_emptyWithCapacity⟩

/-- **A transaction keeps an account with a nonzero nonce and its code**, under the forks after
Cancun, if none of its authorizations recovers to the account. -/
theorem transaction_nonce {block : BlockContext} {q : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {run : Transaction.Result} {next : BlockOutput}
    {a : Address} {code : ByteArray} (hn : block.rules.stateGas = none)
    (honly : block.rules.settlement.selfdestructOnlyCreated = true)
    (hauth : NoAuthorizationBy a tx.authorizationList) (hc : NonceCode a code q)
    (h : Transaction.run block q bout tx index = .ok (run, next)) :
    NonceCode a code run.state := by
  rw [← txSettledState_of_run h]
  unfold Transaction.run at h
  obtain ⟨admitted, had, h⟩ := Except.bind_eq_ok h
  obtain ⟨prepared, hp, h⟩ := Except.bind_eq_ok h
  obtain ⟨message, hm, h⟩ := Except.bind_eq_ok h
  obtain ⟨hin, hauths, hb, hsd, hca⟩ :=
    transaction_prepare_nonce hc (transaction_admitted_sender_nonce had) hp
  unfold Transaction.settle at h
  obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
  cases h
  obtain ⟨h1, h2, h3⟩ := topLevel_settlement_nonce (by rw [hb]; exact hn) (by rw [hb]; exact honly)
    (hauths ▸ hauth) hin.1 hin.2 hsd hca (Except.mapError_eq_ok_iff.mp hm)
  exact txSettledState_nonce ⟨h1, h2⟩ h3

theorem systemRun_nonce {block : BlockContext} {q : State} {target a : Address}
    {data : Bytes} {sr : SystemCall.Result} {code : ByteArray}
    (hn : block.rules.stateGas = none)
    (honly : block.rules.settlement.selfdestructOnlyCreated = true) (hc : NonceCode a code q)
    (h : SystemCall.run block q target (q.getCode target) data = .ok sr) :
    NonceCode a code sr.settlement.state := by
  unfold SystemCall.run at h
  obtain ⟨run, hrun, h⟩ := Except.bind_eq_ok h
  obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
  cases h
  obtain ⟨h1, h2, -⟩ := topLevel_settlement_nonce (input := TopLevel.systemInput block q target _ data)
    (a := a) (code := code) hn honly (fun _ h => nomatch h)
    (by unfold TopLevel.systemInput; dsimp only; split <;> exact hc.1)
    (by unfold TopLevel.systemInput; dsimp only; split <;> exact hc.2)
    (by unfold TopLevel.systemInput; dsimp only; split <;> exact Std.HashSet.not_mem_emptyWithCapacity)
    (by unfold TopLevel.systemInput; dsimp only; split <;> exact Std.HashSet.not_mem_emptyWithCapacity)
    hrun
  exact ⟨h1, h2⟩

/-- **No authorization recovering to `a`** in a body operation: a transaction's own list. -/
def OpNoAuthorizationBy (a : Address) : BodyOperation → Prop
  | .transaction tx _ => NoAuthorizationBy a tx.authorizationList
  | _ => True

/-- **An accepted body operation keeps an account with a nonzero nonce and its code**, under the
forks after Cancun, if it applies no authorization recovering to the account. -/
theorem stepRun_nonce {block : BlockContext} {q next : Jaune.Body.InterimResult}
    {op : BodyOperation} {rec : Body.OperationResult} {a : Address} {code : ByteArray}
    (hn : block.rules.stateGas = none)
    (honly : block.rules.settlement.selfdestructOnlyCreated = true)
    (hop : OpNoAuthorizationBy a op) (hc : NonceCode a code q.state)
    (h : Body.stepRecorded block q op = .ok (rec, next)) :
    NonceCode a code next.state := by
  cases op with
  | transaction tx idx =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨⟨run, bout⟩, hrun, h⟩ := Except.bind_eq_ok h
    cases h
    exact transaction_nonce hn honly hop hc hrun
  | systemCall address data idx =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨bytes, _, h⟩ := Except.bind_eq_ok h
    obtain ⟨sr, hsr, h⟩ := Except.bind_eq_ok h
    cases h
    exact systemRun_nonce hn honly hc (Except.mapError_eq_ok_iff.mp hsr)
  | requestCall type address idx =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨sr, hsr, h⟩ := Except.bind_eq_ok h
    cases h
    unfold SystemCall.runChecked at hsr
    dsimp only at hsr
    split at hsr
    · cases hsr
    · obtain ⟨actual, hactual, hsr⟩ := Except.bind_eq_ok hsr
      split at hsr
      · cases hsr
      · cases hsr
        exact systemRun_nonce hn honly hc (Except.mapError_eq_ok_iff.mp hactual)
  | withdrawals ws idx =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    cases h
    change NonceCode a code (ws.foldl withdrawalStep q.state)
    exact NonceCode.foldl hc (fun _ wd _ h => h.addBalance wd.address _)
  | rewards cb reward credits =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    cases h
    unfold creditAll
    exact NonceCode.foldl (hc.addBalance _ _) (fun _ credit _ h => h.addBalance credit.1 _)
  | depositRequests =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h
    exact hc
  | buildAccessList =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    cases h
    exact hc
  | checkAccessListLimit =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h
    exact hc

/-- A recorded run of body operations keeps an account with a nonzero nonce and its code, if no
operation applies an authorization recovering to it. -/
theorem body_nonce {block : BlockContext} {q : Jaune.Body.InterimResult}
    {ops : List BodyOperation} {res : Body.RecordedResult} {a : Address} {code : ByteArray}
    (hn : block.rules.stateGas = none)
    (honly : block.rules.settlement.selfdestructOnlyCreated = true)
    (hops : ∀ op ∈ ops, OpNoAuthorizationBy a op)
    (hc : NonceCode a code q.state) (h : Body.runRecorded block q ops = .ok res) :
    NonceCode a code res.final.state := by
  induction ops generalizing q res with
  | nil =>
    cases h
    exact hc
  | cons op ops ih =>
    unfold Body.runRecorded at h
    obtain ⟨⟨rec, next⟩, hstep, h⟩ := Except.bind_eq_ok h
    obtain ⟨⟨tail, endPrefix⟩, hbody, h⟩ := Except.bind_eq_ok h
    cases h
    exact ih (res := ⟨tail, endPrefix⟩) (fun o ho => hops o (List.mem_cons_of_mem _ ho))
      (stepRun_nonce hn honly (hops op List.mem_cons_self) hc hstep) hbody

/-! ## 4. A block's operations, a history, a block in progress -/

private theorem putIndex_go_mem {ξ : Type} :
    ∀ (k : Nat) (xs : List ξ) (p : Nat × ξ), p ∈ List.putIndex.go k xs → p.2 ∈ xs
  | _, [], _, h => nomatch h
  | k, x :: xs, p, h => by
    rw [List.putIndex.go] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (putIndex_go_mem (k + 1) xs p h)

/-- The operations of a list of transactions apply only their authorizations. -/
theorem transactionOperations_noAuth {a : Address} {txs : List Jaune.Transaction}
    (h : ∀ tx ∈ txs, NoAuthorizationBy a tx.authorizationList) :
    ∀ op ∈ Body.transactionOperations txs, OpNoAuthorizationBy a op := by
  intro op hop
  unfold Body.transactionOperations at hop
  obtain ⟨⟨i, tx⟩, hm, rfl⟩ := List.mem_map.mp hop
  exact h tx (putIndex_go_mem 0 txs _ hm)

/-- A block's pre-execution system calls apply no authorization. -/
theorem preExecutionOperations_noAuth (a : Address) (block : BlockContext) :
    ∀ op ∈ Body.preExecutionOperations block, OpNoAuthorizationBy a op := by
  intro op hop
  unfold Body.preExecutionOperations at hop
  simp only [List.mem_append] at hop
  rcases hop with hop | hop <;> split at hop <;>
    simp only [List.mem_singleton, List.not_mem_nil] at hop <;> (try subst hop) <;> trivial

/-- A block's operations apply only its transactions' authorizations. -/
theorem operations_noAuth {a : Address} {block : BlockContext} {txs : List Jaune.Transaction}
    {ommers : List Header} {wds : List Withdrawal}
    (h : ∀ tx ∈ txs, NoAuthorizationBy a tx.authorizationList) :
    ∀ op ∈ Body.operations block txs ommers wds, OpNoAuthorizationBy a op := by
  intro op hop
  unfold Body.operations at hop
  rcases List.mem_append.mp hop with hop | hop
  · rcases List.mem_append.mp hop with hop | hop
    · exact preExecutionOperations_noAuth a block op hop
    · exact transactionOperations_noAuth h op hop
  · cases op with
    | transaction tx i =>
      exfalso
      unfold Body.postExecutionOperations at hop
      rcases List.mem_append.mp hop with hop | hop
      · unfold Body.withdrawalOperations at hop
        split at hop
        · cases List.mem_singleton.mp hop
        · cases hop
      rcases List.mem_append.mp hop with hop | hop
      · unfold Body.requestOperations at hop
        split at hop
        · rcases List.mem_cons.mp hop with h | h
          · cases h
          · obtain ⟨⟨_, _⟩, _, h⟩ := List.mem_map.mp h
            cases h
        · cases hop
      · unfold Body.finalOperations at hop
        rcases List.mem_append.mp hop with h | h
        · split at h
          · cases h
          · cases List.mem_singleton.mp h
        · rcases List.mem_cons.mp h with h | h
          · cases h
          · cases List.mem_singleton.mp h
    | _ => trivial

/-- A block keeps an account with a nonzero nonce and its code from its parent's state to its
own, if none of its transactions carries an authorization recovering to the account. -/
theorem blockRun_nonce {cfg : ChainConfig} (r : Block.Run cfg) {a : Address} {code : ByteArray}
    (hf : CodePersistsFork r.fork)
    (hauth : ∀ tx ∈ r.body.transactions, NoAuthorizationBy a tx.authorizationList)
    (hc : NonceCode a code r.parent.state) : NonceCode a code r.post.state := by
  have hb := r.run_eq
  unfold Block.runBodyRecorded at hb
  obtain ⟨decoded, _, hb⟩ := Except.bind_eq_ok hb
  obtain ⟨⟨records, final⟩, hbody, hb⟩ := Except.bind_eq_ok hb
  have hr := (Except.ok.inj hb).symm
  have hn : (initBlockContext r.fork r.parent r.block.header).rules.stateGas = none := hf.1
  have honly : (initBlockContext r.fork r.parent r.block.header).rules.settlement.selfdestructOnlyCreated
      = true := hf.2
  have htxs : r.body.transactions = decoded := by rw [hr]
  have hstate := r.post_state
  rw [hr] at hstate
  rw [← hstate]
  exact body_nonce (res := ⟨records, final⟩) hn honly (operations_noAuth (htxs ▸ hauth)) hc hbody

/-- **An account with a nonzero nonce at the end of block `j` keeps it and its code at the end of
every later block**, if no later block carries an authorization recovering to it. -/
theorem isHistory_nonce {cfg : ChainConfig} {start now : BlockChain}
    {runs : List (Block.Run cfg)} (h : IsHistory cfg start runs now)
    (covered : ∀ r ∈ runs, CodePersistsFork r.fork) {a : Address} {code : ByteArray}
    (j : Nat) (hj : j < runs.length)
    (noAuth : ∀ k (hk : k < runs.length), j < k →
      ∀ tx ∈ runs[k].body.transactions, NoAuthorizationBy a tx.authorizationList)
    (hc : NonceCode a code runs[j].post.state) :
    NonceCode a code now.state := by
  induction h with
  | refl => exact absurd hj (Nat.not_lt_zero _)
  | @step runs last hpre ih =>
    have hcov : ∀ r ∈ runs, CodePersistsFork r.fork :=
      fun r hm => covered r (List.mem_append_left _ hm)
    have hlast := covered last (List.mem_append_right _ (List.mem_singleton_self _))
    have hlen : (runs ++ [last]).length = runs.length + 1 := by
      simp only [List.length_append, List.length_singleton]
    by_cases hjl : j < runs.length
    · have hc' : NonceCode a code runs[j].post.state := by
        rw [List.getElem_append_left hjl] at hc
        exact hc
      have hnow := ih hcov hjl (fun k hk hjk => by
        have h := noAuth k (by rw [hlen]; omega) hjk
        rw [List.getElem_append_left hk] at h
        exact h) hc'
      have hauth := noAuth runs.length (by rw [hlen]; omega) hjl
      rw [List.getElem_append_right (Nat.le_refl _)] at hauth
      simp only [Nat.sub_self, List.getElem_cons_zero] at hauth
      exact blockRun_nonce last hlast hauth hnow
    · have hj' : j = runs.length := by omega
      subst hj'
      rw [List.getElem_append_right (Nat.le_refl _)] at hc
      simpa only [Nat.sub_self, List.getElem_cons_zero] using hc

/-- **An account with a nonzero nonce at the end of block `j` of a history keeps it and its code
where the history ends**, if no later block carries an authorization recovering to it. -/
theorem history_nonce (hist : History) (hcov : hist.ForksSatisfy CodePersistsFork)
    {a : Address} {code : ByteArray} (j : Nat) (hj : j < hist.runs.length)
    (noAuth : ∀ blk ∈ hist.runs.drop (j + 1),
      ∀ tx ∈ blk.body.transactions, NoAuthorizationBy a tx.authorizationList)
    (hc : NonceCode a code hist.runs[j].post.state) :
    NonceCode a code hist.now.state := by
  refine isHistory_nonce hist.isHistory hcov j hj (fun k hk hjk => noAuth _ ?_) hc
  have hlt : k - (j + 1) < (hist.runs.drop (j + 1)).length := by
    rw [List.length_drop]; omega
  have he : (hist.runs.drop (j + 1))[k - (j + 1)] = hist.runs[k] := by
    rw [List.getElem_drop]
    congr 1
    omega
  exact he ▸ List.getElem_mem hlt

/-- A prepared transaction's top-level call starts with an account with a nonzero nonce and its
code as its block's state holds them, if the transaction carries no authorization recovering to
the account and its admitted sender's nonce is below `UInt64.max`. -/
theorem prepared_call_nonce {block : BlockContext} {σ : State} {adm : Transaction.Admitted}
    {tx : Jaune.Transaction} {prep : Transaction.Prepared} {f : Frame} {refund : Nat}
    {execution : TopLevel.Execution} {a : Address} {code : ByteArray}
    (hn : block.rules.stateGas = none) (hc : NonceCode a code σ)
    (hmax : (σ.get adm.sender).nonce ≠ UInt64.max)
    (hauth : NoAuthorizationBy a tx.authorizationList)
    (hprep : Transaction.prepare block σ adm tx = .ok prep)
    (htop : TopLevel.prepare prep.input = .ok (.frame f.message f.checkpoint refund))
    (hex : f.topLevelExecution? = some execution) :
    NonceCode a code execution.running.state.world.state := by
  obtain ⟨hin, hauths, hb, -, -⟩ := transaction_prepare_nonce hc hmax hprep
  have kept := prepare_kept_of_not (hauths ▸ hauth) (by rw [hb]; exact hn) htop
  have hcn : (f.checkpoint.world.state.get a).nonce ≠ 0 := by rw [kept.nonce]; exact hin.1
  have hdep := prepared_dep_of_nonce hcn htop
  obtain ⟨running, hentry, rfl⟩ := Frame.topLevelExecution?_eq_some hex
  have entry := (enterWith_keeps_account a f f.checkpoint (Or.inl hcn) hdep).1 running hentry
  exact ⟨show (running.state.world.state.get a).nonce ≠ 0 by rw [entry.nonce]; exact hcn,
    (show (running.state.world.state.get a).code = code from
      entry.code.trans (kept.code.trans hin.2))⟩

/-- **An account with a nonzero nonce at the end of block `j` keeps it and its code where the call
of a block's next transaction starts**, under forks code persists under, if no block after `j`,
none of the block's system calls and earlier transactions (`ops₁`, `ops₂`), and not the
transaction itself carries an authorization recovering to it. -/
theorem nonce_code_at_next_call (hist : History) (hcov : hist.ForksSatisfy CodePersistsFork)
    {a : Address} {code : ByteArray} (j : Nat) (hj : j < hist.runs.length)
    (noAuth : ∀ blk ∈ hist.runs.drop (j + 1),
      ∀ tx ∈ blk.body.transactions, NoAuthorizationBy a tx.authorizationList)
    (hc : NonceCode a code hist.runs[j].post.state)
    {block : BlockContext} (hblock : CodePersistsFork block.fork)
    {ops₁ ops₂ : List BodyOperation} {pre txs : Body.RecordedResult}
    (preRan : Body.runRecorded block (.init hist.now.state) ops₁ = .ok pre)
    (hops₁ : ∀ op ∈ ops₁, OpNoAuthorizationBy a op)
    (txsRan : Body.runRecorded block pre.final ops₂ = .ok txs)
    (hops₂ : ∀ op ∈ ops₂, OpNoAuthorizationBy a op)
    {adm : Transaction.Admitted} {tx : Jaune.Transaction} {prep : Transaction.Prepared}
    {f : Frame} {refund : Nat} {execution : TopLevel.Execution}
    (hmax : (txs.final.state.get adm.sender).nonce ≠ UInt64.max)
    (hauth : NoAuthorizationBy a tx.authorizationList)
    (hprep : Transaction.prepare block txs.final.state adm tx = .ok prep)
    (htop : TopLevel.prepare prep.input = .ok (.frame f.message f.checkpoint refund))
    (hex : f.topLevelExecution? = some execution) :
    NonceCode a code execution.running.state.world.state := by
  have hnow := history_nonce hist hcov j hj noAuth hc
  have hpre := body_nonce hblock.1 hblock.2 hops₁ hnow preRan
  have htxs := body_nonce hblock.1 hblock.2 hops₂ hpre txsRan
  exact prepared_call_nonce hblock.1 htxs hmax hauth hprep htop hex

end Blanc.Chain

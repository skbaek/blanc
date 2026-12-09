import Blanc.Chain.CodeHistoryTop

/-! A creation's own address has empty stored code until its own code deposit.
The creation setup sets its nonce, excluding another creation at that address
throughout its raw interpreter run. -/

namespace Blanc.Chain

open Jaune

private theorem writeAccount_empty_code (s : State) (rule : EmptyRule) (a : Address)
    (f : Account → Account) (h : (f (s.get a)).code = ByteArray.empty) :
    ((s.writeAccount rule a f).get a).code = ByteArray.empty := by
  cases rule <;> unfold State.writeAccount <;> dsimp only <;> split
  all_goals first
    | rw [State.get_erase_self]; rfl
    | rw [State.get_insert_self, h]

private theorem writeAccount_preserves_code (s : State) (rule : EmptyRule) (a : Address)
    (f : Account → Account) (h : (f (s.get a)).code = (s.get a).code) :
    ((s.writeAccount rule a f).get a).code = (s.get a).code := by
  by_cases he : (s.get a).code.size = 0
  · rw [ByteArray.size_eq_zero_iff.mp he] at h ⊢
    exact writeAccount_empty_code s rule a f h
  · exact State.get_writeAccount_code s rule a f h he

private def CodesEq (a : Address) (code : ByteArray) (s : State) (_ : TransientStorage) : Prop :=
  (s.get a).code = code

private theorem codesEq_closed (a : Address) (code : ByteArray) (ctx : CallContext) :
    Closed (CodesEq a code) ctx where
  storage _ s τ k v h := by
    by_cases hb : ctx.recipient = a
    · rw [hb]
      exact (writeAccount_preserves_code _ _ _ _ rfl).trans h
    · exact (congrArg Account.code (State.get_writeAccount_ne _ _ hb _)).trans h
  transient _ _ _ _ _ h := h
  nonce _ s τ h := by
    by_cases hb : ctx.recipient = a
    · rw [hb]
      exact (writeAccount_preserves_code _ _ _ _ rfl).trans h
    · exact (congrArg Account.code (State.get_writeAccount_ne _ _ hb _)).trans h
  balance _ s τ b v h := by
    by_cases hb : b = a
    · subst b
      exact (writeAccount_preserves_code _ _ _ _ rfl).trans h
    · exact (congrArg Account.code (State.get_writeAccount_ne _ _ hb _)).trans h
  present _ s τ b v h := by
    by_cases hb : b = a
    · subst b
      exact (congrArg Account.code (State.get_setPresent_self ..)).trans h
    · exact (congrArg Account.code (State.get_setPresent_ne _ hb _)).trans h

private theorem step_preserves_code {r : Frame.Running} {o : Step} {a : Address}
    (h : step r = .ok o) : StepCode a (r.state.world.state.get a).code o := by
  have stepEq := step_wk (R := CodesEq a (r.state.world.state.get a).code) (codesEq_closed _ _ _) rfl h
  cases o <;> exact stepEq

private def SameCodeOnSuccess (a : Address) (code : ByteArray) : Except Fault Frame.Result → Prop
  | .ok (.success _ _ _ w _ _) => w.state.getCode a = code
  | _ => True

private theorem resume_code {a : Address} {code : ByteArray} {f : Frame} {r : Frame.Result}
    (hck : f.checkpoint.world.state.getCode a = code) (hr : SameCodeOnSuccess a code (.ok r)) :
    (afterWorld f.checkpoint r).state.getCode a = code := by
  cases r with
  | success => exact hr
  | revert | halt => exact hck

private def CreateZeroNonce : MessageOp.Outcome → Prop
  | .done _ => True
  | .spawn f _ => f.message.kind = .create →
    (f.checkpoint.world.state.get f.message.context.recipient).nonce = 0

private theorem createZeroNonce_ofExcept {x : Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (hx : Walk (fun _ => True) CreateZeroNonce x) : CreateZeroNonce (MessageOp.Outcome.ofExcept x) := by
  cases x with
  | error => trivial
  | ok => exact hx

private theorem prepareCreate_zeroNonce (ctx : CallContext) (s : Frame.State) (v : U256)
    (b : Address) (i n : Nat) :
    CreateZeroNonce (prepareCreate.step ctx s v b i n) := by
  unfold prepareCreate.step
  apply createZeroNonce_ofExcept
  refine walkAny' fun _ => ?_
  refine walkAny' fun _ => ?_
  dsimp only
  split
  · exact walkAny' fun _ => trivial
  · split
    · exact walkAny' fun _ => trivial
    · rename_i h
      intro _
      exact by_contra (fun hn => h (.inl hn))

private theorem prepareCall_zeroNonce (ctx : CallContext) (s : Frame.State) (gas : Nat) (v : U256)
    (caller target addr : Address) (transfer static : Bool) (i n j k : Nat) (code : ByteArray) (d : Bool) :
    CreateZeroNonce (prepareCall.step ctx s gas v caller target addr transfer static i n j k code d) := by
  unfold prepareCall.step
  split
  · exact createZeroNonce_ofExcept (walkAny' (fun _ => trivial))
  · intro h
    cases h

private theorem spawn_create_zeroNonce {r : Frame.Running} {f : Frame} {p : Pending} {pc : Nat}
    (hn : r.context.block.rules.stateGas = none) (hs : step r = .ok (.spawn f p pc))
    (hk : f.message.kind = .create) :
    (f.checkpoint.world.state.get f.message.context.recipient).nonce = 0 := by
  obtain ⟨op, hop⟩ := step_spawn_message hs
  have h (op : MessageOp) : CreateZeroNonce (MessageOp.step r.context r.state op) := by
    cases op <;> simp only [MessageOp.step, hn]
    all_goals repeat' first
      | (with_reducible apply walkAny'; intro a; try (guard_hyp a : _ × _; rcases a with ⟨_, _⟩); try dsimp only)
      | exact prepareCall_zeroNonce ..
      | exact prepareCreate_zeroNonce ..
      | (with_reducible apply createZeroNonce_ofExcept)
      | exact (trivial : True)
      | split
  have hh := h op
  rw [hop] at hh
  exact hh hk

private theorem spawn_from_nonce {r : Frame.Running} {f : Frame} {p : Pending} {pc : Nat}
    {a : Address} (legacy : r.context.block.rules.stateGas = none)
    (hn : (r.state.world.state.get a).nonce ≠ 0)
    (hs : step r = .ok (.spawn f p pc)) :
    f.checkpoint.world.state.Protected a ∧ (f.message.kind = .call ∨ f.message.context.recipient ≠ a) := by
  have hcn := (step_protects _ _ hs).1 a |>.1 hn
  refine ⟨.inl hcn, ?_⟩
  cases hk : f.message.kind with
  | call => exact .inl rfl
  | create =>
    refine .inr fun ha => hcn ?_
    rw [← ha]
    exact spawn_create_zeroNonce legacy hs hk

private theorem code_after_done {r : Frame.Running} {f : Frame} {p : Pending} {pc : Nat}
    {a : Address} {code : ByteArray} {result : Except Fault Frame.Result}
    (legacy : r.context.block.rules.stateGas = none)
    (hn : (r.state.world.state.get a).nonce ≠ 0) (hc : r.state.world.state.getCode a = code)
    (hs : step r = .ok (.spawn f p pc)) (he : enter f = .done result) :
    SameCodeOnSuccess a code result := by
  rcases result with fault | result
  · trivial
  cases result with
  | revert | halt => trivial
  | success bytes gas meter w sub tr =>
    obtain ⟨hprot, hdep⟩ := spawn_from_nonce legacy hn hs
    have hck : f.checkpoint.world.state.getCode a = r.state.world.state.getCode a :=
      step_preserves_code (a := a) hs
    exact ((enter_keeps a f hprot hdep).2 bytes gas meter w sub tr he).code.trans (hck.trans hc)

private theorem code_after_run {r cr : Frame.Running} {f : Frame} {p : Pending} {pc : Nat}
    {a : Address} {code : ByteArray} {raw : Except Fault Frame.Exit}
    (legacy : r.context.block.rules.stateGas = none)
    (hn : (r.state.world.state.get a).nonce ≠ 0) (hc : r.state.world.state.getCode a = code)
    (hs : step r = .ok (.spawn f p pc)) (he : enter f = .run cr)
    (hr : ∀ e, raw = .ok e → (cr.state.world.state.get a).nonce ≠ 0 →
      cr.state.world.state.getCode a = code → e.state.world.state.getCode a = code) :
    SameCodeOnSuccess a code (raw >>= settle f) := by
  generalize hresult : raw >>= settle f = res
  rcases res with fault | result
  · trivial
  cases result with
  | revert | halt => trivial
  | success bytes gas meter w sub tr =>
    obtain ⟨hprot, hdep⟩ := spawn_from_nonce legacy hn hs
    have hck : f.checkpoint.world.state.getCode a = r.state.world.state.getCode a :=
      step_preserves_code (a := a) hs
    have hrun := ((enter_keeps a f hprot hdep).1 cr he).code.trans (hck.trans hc)
    have hcp := step_protects r (.spawn f p pc) hs
    have hn' := ((enter_protects f hcp.2).1 cr he).1 a |>.1 ((hcp.1 a).1 hn)
    obtain ⟨e, hexit, hsettle⟩ := Except.bind_eq_ok hresult
    exact ((settle_world hsettle).2 a hdep).code.trans (hr _ hexit hn' hrun)

/-- The raw execution of any frame preserves even empty code at an address whose nonce was
nonzero at entry. No creation in the frame can charge a code deposit at that address. -/
theorem frame_nonce_keeps_code {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) {a : Address} {code : ByteArray}
    (legacy : r.context.block.rules.stateGas = none)
    (hn : (r.state.world.state.get a).nonce ≠ 0) (hc : r.state.world.state.getCode a = code) :
    ∀ e, out = .ok e → e.state.world.state.getCode a = code := by
  cases t with
  | halt hs =>
    intro e he
    cases he
    exact (step_preserves_code (a := a) hs : _ = _).trans hc
  | next hs rest =>
    exact frame_nonce_keeps_code rest legacy ((step_protects _ _ hs a).1 hn)
      ((step_preserves_code (a := a) hs : _ = _).trans hc)
  | callDone hs he hres rest =>
    have hresult := code_after_done legacy hn hc hs he
    obtain ⟨res, hr, hw⟩ := resumeCaller_ok_world hres
    rw [hr] at hresult
    have hcc := resume_code (f := _) ((step_preserves_code (a := a) hs : _ = _).trans hc) hresult
    have hprotected := (resumed_protects hs (.inl he) hres a).1 hn
    exact frame_nonce_keeps_code rest legacy hprotected (hw ▸ hcc)
  | @callRan _ f p pc cr raw s _ hs he child hres rest =>
    have hresult := code_after_run legacy hn hc hs he
      (fun e he' hnc hcc => frame_nonce_keeps_code child ((step_spawn_enter_context hs he).1 ▸ legacy) hnc hcc e he')
    obtain ⟨res, hr, hw⟩ := resumeCaller_ok_world hres
    rw [hr] at hresult
    have hcc := resume_code (f := f) ((step_preserves_code (a := a) hs : _ = _).trans hc) hresult
    have hprotected := (resumed_protects hs (.inr ⟨cr, raw, ⟨child⟩, he, rfl⟩) hres a).1 hn
    exact frame_nonce_keeps_code rest legacy hprotected (hw ▸ hcc)
  | callDoneEnd hs he hres =>
    intro e he'
    rw [he'] at hres
    have hresult := code_after_done legacy hn hc hs he
    obtain ⟨res, hr, hw⟩ := resumeCaller_error_world hres
    rw [hr] at hresult
    exact hw ▸ resume_code (f := _) ((step_preserves_code (a := a) hs : _ = _).trans hc) hresult
  | @callRanEnd _ f _ _ cr raw _ hs he child hres =>
    intro e he'
    rw [he'] at hres
    have hresult := code_after_run legacy hn hc hs he
      (fun e he' hnc hcc => frame_nonce_keeps_code child ((step_spawn_enter_context hs he).1 ▸ legacy) hnc hcc e he')
    obtain ⟨res, hr, hw⟩ := resumeCaller_error_world hres
    rw [hr] at hresult
    exact hw ▸ resume_code (f := f) ((step_preserves_code (a := a) hs : _ = _).trans hc) hresult
termination_by sizeOf t

/-- A recorded root entered from its actual prepared message and checkpoint. -/
theorem topLevel_root_prepared {input : TopLevel.Input} {run : TopLevel.Result} {root : TopLevel.Execution}
    (accepted : TopLevel.run input = .ok run) (hr : run.execution? = some root) :
    (∃ refund, TopLevel.prepare input = .ok (.frame root.frame.message root.frame.checkpoint refund)) ∧
      enterWith root.frame root.frame.checkpoint = .run root.running := by
  unfold TopLevel.run at accepted
  obtain ⟨prepared, hp, ht⟩ := Except.bind_eq_ok accepted
  cases prepared with
  | refused => cases ht; cases hr
  | frame m cp refund =>
    simp only [TopLevel.Prepared.toPreparation, TopLevel.Preparation.run] at ht
    cases htop : (Frame.mk m cp).runTop with
    | error fault => rw [htop] at ht; cases ht
    | ok top =>
      rw [htop] at ht
      cases ht
      cases hroot : top.root with
      | none => simp only [TopLevel.Result.execution?, hroot, Option.map_none, reduceCtorEq] at hr
      | some running =>
        simp only [TopLevel.Result.execution?, hroot, Option.map_some, Option.some.injEq] at hr
        subst root
        refine ⟨⟨refund, hp⟩, ?_⟩
        have hentry := Frame.runTop_root htop
        rw [hroot] at hentry
        cases he : enterWith ⟨m, cp⟩ cp with
        | done => rw [he] at hentry; cases hentry
        | run r => rw [he] at hentry; cases hentry; exact he

private theorem enterWith_world {f : Frame} {start : Frame.State} {r : Frame.Running}
    (h : enterWith f start = .run r) :
    f.message.transfer f.enteredWorld = .ok r.state.world := by
  unfold enterWith at h
  dsimp only at h
  split at h
  · cases h
  · rename_i world hw
    split at h
    · split at h
      · cases h
      · cases h
        exact hw
    · cases h
      exact hw

/-- Before a prepared top-level creation deposits its code, every raw exit still has empty
code at the new address. -/
theorem topLevel_create_raw_empty {input : TopLevel.Input} {run : TopLevel.Result} {root : TopLevel.Execution}
    (accepted : TopLevel.run input = .ok run) (hr : run.execution? = some root)
    (hn : root.running.context.block.rules.stateGas = none) (hk : root.frame.message.kind = .create) :
    ∀ e, root.outcome = .ok e →
      (e.state.world.state.getCode root.frame.message.context.recipient).size = 0 := by
  obtain ⟨⟨refund, hp⟩, he⟩ := topLevel_root_prepared accepted hr
  have hclear := top_create_fresh input root.frame.message root.frame.checkpoint refund hp hk
  unfold accountHasCodeOrNonce at hclear
  rw [Bool.or_eq_false_iff] at hclear
  have hcode : root.frame.checkpoint.world.state.getCode root.frame.message.context.recipient = ByteArray.empty :=
    ByteArray.size_eq_zero_iff.mp (beq_iff_eq.mp (by
      have h := hclear.2
      cases he : (root.frame.checkpoint.world.state.getCode root.frame.message.context.recipient).isEmpty with
      | false => rw [he] at h; cases h
      | true => exact he))
  have hn₀ : ¬ (0 : UInt64) < root.frame.checkpoint.world.state.getNonce root.frame.message.context.recipient :=
    of_decide_eq_false hclear.1
  have hnonce : (root.frame.checkpoint.world.state.get root.frame.message.context.recipient).nonce = 0 := by
    change root.frame.checkpoint.world.state.getNonce root.frame.message.context.recipient = 0
    apply UInt64.toNat_inj.mp
    rw [UInt64.lt_iff_toNat_lt] at hn₀
    change ¬ 0 < (root.frame.checkpoint.world.state.getNonce root.frame.message.context.recipient).toNat at hn₀
    change (root.frame.checkpoint.world.state.getNonce root.frame.message.context.recipient).toNat = 0
    omega
  let a := root.frame.message.context.recipient
  have hsetup : root.frame.enteredWorld = root.frame.checkpoint.world.createSetUp a := by
    unfold Frame.enteredWorld
    rw [hk]
  have hz : ((root.frame.enteredWorld.state).get a).nonce ≠ 0 := by
    rw [hsetup]
    exact (createSetUp_protects (by rw [hnonce]; decide)).2
  have hc : root.frame.enteredWorld.state.getCode a = ByteArray.empty := by
    rw [hsetup]
    change ((root.frame.checkpoint.world.state.setStorage a .empty).incrementNonce a).getCode a = ByteArray.empty
    calc
      _ = (root.frame.checkpoint.world.state.setStorage a .empty).getCode a := writeAccount_preserves_code _ _ _ _ rfl
      _ = _ := by unfold State.getCode; rw [State.setStorage_get_self]; exact hcode
  have ht := transfer_kept (a := a) (Or.inl hz) (enterWith_world he)
  intro e he'
  rw [frame_nonce_keeps_code root.run hn (by rw [ht.nonce]; exact hz) (ht.code.trans hc) e he']
  rfl

end Blanc.Chain

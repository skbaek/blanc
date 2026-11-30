import Blanc.Chain.CodeHistoryTopCut
import Blanc.Chain.CodeHistoryOperationInput

/-! Storage words at the native preparation, entry, exit, and settlement of a top-level message. -/

namespace Blanc.Chain

open Jaune

/-- Top-level authorization and delegation preparation preserve protected storage and the
transient state at their actual checkpoint. -/
theorem prepare_accountKept {input : TopLevel.Input} {m : Message} {cp : Frame.State}
    {refund : Nat} {a : Address} (hc : HoldsContractCode input.checkpoint.world a)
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
          exact authorizations_keep a _ input mid _ amount hc hl
    unfold TopLevel.resolveCodeDelegation
    dsimp only
    split <;> exact hkept

/-- A prepared creation's deposit targets another address if this checkpoint has nonempty code
at the protected address. -/
theorem prepared_deposit_other {input : TopLevel.Input} {m : Message} {cp : Frame.State}
    {refund : Nat} {a : Address} (hc : (cp.world.state.getCode a).size ≠ 0)
    (h : TopLevel.prepare input = .ok (.frame m cp refund)) :
    m.kind = .call ∨ m.context.recipient ≠ a := by
  cases hk : m.kind with
  | call => exact .inl rfl
  | create =>
    refine .inr fun he => hc ?_
    have hf := top_create_fresh input m cp refund h hk
    unfold accountHasCodeOrNonce at hf
    rw [Bool.or_eq_false_iff, he] at hf
    have hcode := hf.2
    cases hempty : (cp.world.state.getCode a).isEmpty with
    | false => rw [hempty] at hcode; cases hcode
    | true => exact beq_iff_eq.mp hempty

/-- A frame entered with either the top-level or nested start state preserves the account's
persistent/transient words at entry, as does its successful result if it finished at entry. -/
theorem enterWith_keeps_account (a : Address) (f : Frame) (s : Frame.State)
    (hp : f.checkpoint.world.state.Protected a)
    (hdep : f.message.kind = .call ∨ f.message.context.recipient ≠ a) :
    (∀ r, enterWith f s = .run r → AccountKept a f.checkpoint.world r.state.world) ∧
      (∀ bytes gas meters w sub trail, enterWith f s = .done (.ok (.success bytes gas meters w sub trail)) →
        AccountKept a f.checkpoint.world w) := by
  have hSetup : AccountKept a f.checkpoint.world f.enteredWorld := by
    unfold Frame.enteredWorld
    cases hk : f.message.kind with
    | call => exact AccountKept.refl _ _
    | create =>
      rw [hk] at hdep
      rcases hdep with h | h
      · cases h
      · exact createSetUp_kept h
  unfold enterWith
  dsimp only
  split
  · exact ⟨(fun _ h => nomatch h), fun _ _ _ _ _ _ h => nomatch h⟩
  · rename_i world ht
    have htransfer := hSetup.trans (transfer_kept (hSetup.prot hp) ht)
    split
    · split
      · rename_i address _ _
        refine ⟨fun _ h => (nomatch h), fun out gas meter w sub trail h => ?_⟩
        injection h with hout
        obtain ⟨e, he, hsettle⟩ := Except.bind_eq_ok hout
        have hw := (settle_world hsettle).2 a hdep
        rw [runPrecompile_world _ he] at hw
        exact htransfer.trans hw
      · exact ⟨fun _ h => by cases h; exact htransfer, fun _ _ _ _ _ _ h => nomatch h⟩
    · exact ⟨fun _ h => by cases h; exact htransfer, fun _ _ _ _ _ _ h => nomatch h⟩

private theorem ofHalt_not_finished {pc : Nat} (x : Except (ExceptionalHalt × Frame.State) Frame.State)
    (out : Bytes) (s : Frame.State) : Step.ofHalt pc x ≠ .exit (.finished out s) := by
  cases x with
  | error p => rcases p with ⟨reason, state⟩; intro h; cases h
  | ok => intro h; cases h

private theorem nextOp_not_finished (r : Frame.Running) (op : NextOp) (out : Bytes) (s : Frame.State) :
    NextOp.step r op ≠ .exit (.finished out s) := by
  cases op with
  | plain | push | dupn | swapn | exchange => exact ofHalt_not_finished _ _ _
  | message m =>
    change (MessageOp.step r.context r.state m).toStep _ ≠ _
    cases MessageOp.step r.context r.state m
    · exact ofHalt_not_finished _ _ _
    · intro h; cases h

/-- A successful terminal native instruction other than `SELFDESTRUCT` keeps the world's state and
transient storage. A next instruction or jump cannot emit a successful exit. -/
theorem finished_step_state {r : Frame.Running} {out : Bytes} {s : Frame.State}
    (hself : r.getOp ≠ some (.halt .selfdestruct)) (h : step r = .ok (.exit (.finished out s))) :
    s.world.state = r.state.world.state ∧ s.world.transientStorage = r.state.world.transientStorage := by
  unfold step at h
  split at h
  · cases h
  · exact (nextOp_not_finished _ _ _ _ (Except.ok.inj h)).elim
  · unfold Step.ofJump at h
    split at h
    · rename_i p _
      cases p
      cases h
    · cases h
  · rename_i op hgo
    have hno : op ≠ .selfdestruct := fun ho => hself (hgo.trans (congrArg (some ∘ Op.halt) ho))
    cases hr : HaltOp.step r.context r.state op with
    | error f => rw [hr] at h; cases h
    | ok e =>
      rw [hr] at h
      cases h
      exact HaltOp.run_wkNB (R := fun σ τ => σ = r.state.world.state ∧ τ = r.state.world.transientStorage)
        r.context (s := r.state) ⟨rfl, rfl⟩ op hno hr

/-- A successful terminal native instruction preserves a protected account's words if its own
recipient did not execute `SELFDESTRUCT`. A next instruction or jump cannot emit a successful exit. -/
theorem finished_step_keeps_account {a : Address} {r : Frame.Running} {out : Bytes} {s : Frame.State}
    (hp : r.state.world.state.Protected a)
    (hself : r.context.recipient = a → r.getOp ≠ some (.halt .selfdestruct))
    (h : step r = .ok (.exit (.finished out s))) :
    AccountKept a r.state.world s.world := by
  by_cases he : r.context.recipient = a
  · obtain ⟨hw, ht⟩ := finished_step_state (hself he) h
    exact AccountKept.of_get (congrArg (fun state => State.get state a) hw) (by rw [ht])
  · exact step_keeps a r (.exit (.finished out s)) he hp h

/-- An actual halted node with a successful raw result has the same account words before and
after that terminal instruction. -/
theorem finished_node_keeps_account {a : Address} {n : Frame.Run.Node} {out : Bytes} {s : Frame.State}
    (hp : n.start.state.world.state.Protected a)
    (hself : n.start.context.recipient = a → n.start.getOp ≠ some (.halt .selfdestruct))
    (hh : n.head = .halt (.ok (.finished out s))) :
    AccountKept a n.start.state.world s.world := by
  rcases n with ⟨r, o, t⟩
  cases t with
  | halt h => cases hh; exact finished_step_keeps_account hp hself h
  | next | callDone | callRan | callDoneEnd | callRanEnd => cases hh

end Blanc.Chain

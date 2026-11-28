import Blanc.Lift.UniswapV4.PoolManagerCreation.AbsSound
import Blanc.Chain.History

/-!
# A creation frame's boundary: entry, settlement, resumption

Facts over Jaune's frame boundary used by the creation lemma (`Creation.lean`), stated for any
creation: what a `callRan` head carries (`head_callRan`), the point `History.points` gives its
return boundary (`eventPoint_exit_callRan`), the world and the self-destruct set a successful
creation's settlement and resumption leave (`settle_create_success`, `resume_success`), the state
a creation is entered in (`enter_create`), and that every state write on the way keeps "every slot
of the account but slot 0 zero" (`Abs.ZeroBut0`). Contract-neutral.
-/

namespace Blanc.V4.CreationSettle

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.Abs

/-! ### The call site -/

theorem head_callRan {n : Frame.Run.Node} {f : Frame} {cr : Frame.Running}
    {raw : Except Fault Frame.Exit} {pc : Nat} {s : Frame.State}
    (h : n.head = .callRan f cr raw pc s) :
    ∃ pending, step n.start = .ok (.spawn f pending pc) ∧ enter f = .run cr ∧
      Nonempty (Frame.Run cr (.exit raw)) ∧
      resumeCaller n.start.context.block.rules f pending (raw >>= settle f) = .ok s := by
  obtain ⟨start, exit, run⟩ := n
  cases run with
  | callRan hs he child hr rest =>
    simp only [Frame.Run.Node.head, Frame.Run.Head.callRan.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨_, hs, he, ⟨child⟩, hr⟩
  | halt _ => simp only [Frame.Run.Node.head, reduceCtorEq] at h
  | next _ _ => simp only [Frame.Run.Node.head, reduceCtorEq] at h
  | callDone _ _ _ _ => simp only [Frame.Run.Node.head, reduceCtorEq] at h
  | callDoneEnd _ _ _ => simp only [Frame.Run.Node.head, reduceCtorEq] at h
  | callRanEnd _ _ _ _ => simp only [Frame.Run.Node.head, reduceCtorEq] at h

theorem eventPoint_exit_callRan {b : Nat} {commits : Bool} {outer : List (List Address)}
    {caller : Frame.Run.Visit} {f : Frame} {cr : Frame.Running} {raw : Except Fault Frame.Exit}
    {pc : Nat} {s : Frame.State} (h : caller.node.head = .callRan f cr raw pc s) :
    let pt := (eventPoint b commits outer (.exit caller)).1
    pt.world = s.world ∧ pt.kept = (caller.kept && commits) ∧
      pt.openFrames = caller.node.start.context :: caller.enclosing ∧
      pt.deleting = selfDestructsOf s ++ outer.tail.flatten := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [eventPoint, h]

/-! ### Settlement and resumption -/

theorem chargeGas_keeps {s t : Frame.State} {c : Nat} (h : s.chargeGas c = .ok t) :
    t.world = s.world ∧ t.substate = s.substate := by
  unfold Frame.State.chargeGas Frame.State.liftMachine at h
  split at h
  · cases h
  · cases h; exact ⟨rfl, rfl⟩

theorem chargeStateGas_keeps {s t : Frame.State} {c : Nat} (h : s.chargeStateGas c = .ok t) :
    t.world = s.world ∧ t.substate = s.substate := by
  unfold Frame.State.chargeStateGas Frame.State.liftMachine at h
  split at h
  · cases h
  · cases h; exact ⟨rfl, rfl⟩

theorem chargeDeposit_keeps {rules : ForkRules} {code : Bytes} {s t : Frame.State}
    (h : chargeDeposit rules code s = .ok t) : t.world = s.world ∧ t.substate = s.substate := by
  unfold chargeDeposit at h
  simp only [bind, Except.bind] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (rename_i hu _; cases h; exact chargeGas_keeps hu)
    | (rename_i u hu; obtain ⟨hw, hs⟩ := chargeGas_keeps hu
       obtain ⟨hw', hs'⟩ := chargeStateGas_keeps h
       exact ⟨hw'.trans hw, hs'.trans hs⟩)

/-- A successful creation's settlement: the world is the frame's with the output installed as
the recipient's code, the self-destruct set the frame's. -/
theorem settle_create_success {f : Frame} {out : Bytes} {s1 : Frame.State} {out' : Bytes}
    {g : Nat} {m : StateGasMeter} {w : World} {sub : Substate} {hist : Trail}
    (hk : f.message.kind = .create)
    (h : settle f (.finished out s1) = .ok (.success out' g m w sub hist)) :
    out' = out ∧ w.state = s1.world.state.setCode f.message.context.recipient ⟨⟨out⟩⟩ ∧
      w.transientStorage = s1.world.transientStorage ∧ sub.selfDestructs = s1.substate.selfDestructs := by
  unfold settle at h
  simp only [hk] at h
  split at h
  · rename_i s2 hd
    simp only [Frame.Result.ofSuccess, Except.ok.injEq, Frame.Result.success.injEq] at h
    obtain ⟨rfl, -, -, rfl, rfl, -⟩ := h
    unfold depositCode at hd
    cases hc : chargeDeposit f.message.context.block.rules out
        (s1.recordTouch f.message.context.block.rules true f.message.context.recipient) with
    | error e => rw [hc] at hd; cases hd
    | ok s3 =>
      rw [hc] at hd
      cases hd
      obtain ⟨hw, hs⟩ := chargeDeposit_keeps hc
      refine ⟨rfl, ?_, ?_, ?_⟩
      · change Jaune.State.setCode s3.world.state _ _ = _
        rw [hw]; rfl
      · change s3.world.transientStorage = _
        rw [hw]; rfl
      · change s3.substate.selfDestructs = _
        rw [hs]; rfl
  · cases h

/-- Resuming the caller after a successful child: the child's world, the caller's self-destruct
set joined with the child's. -/
theorem resume_success {rules : ForkRules} {p : Pending} {saved s : Frame.State} {out : Bytes}
    {g : Nat} {m : StateGasMeter} {w : World} {sub : Substate} {hist : Trail}
    (h : resume rules p saved (.success out g m w sub hist) = .ok (.ok s)) :
    s.world = w ∧ s.substate.selfDestructs = saved.substate.selfDestructs.union sub.selfDestructs := by
  unfold resume at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | (cases h; exact ⟨rfl, rfl⟩)
    | cases h

/-! ### Entry -/

theorem enter_run {f : Frame} {cr : Frame.Running} (h : enter f = .run cr) :
    ∃ world, f.message.transfer f.enteredWorld = .ok world ∧ cr = Frame.entered f f.startState world := by
  unfold enter enterWith at h
  dsimp only at h
  split at h
  · cases h
  · rename_i world hw
    split at h
    · split at h
      · cases h
      · cases h; exact ⟨world, hw, rfl⟩
    · cases h; exact ⟨world, hw, rfl⟩

/-! ### Every slot but slot 0 zero, through the account writes on the way -/

theorem zeroBut0_setBalance {w : State} {b a : Address} {v : U256} (h : ZeroBut0 (w.get a)) :
    ZeroBut0 ((w.setBalance b v).get a) :=
  zeroBut0_writeAccount h fun hba => by subst hba; exact h

theorem zeroBut0_incrementNonce {w : State} {b a : Address} (h : ZeroBut0 (w.get a)) :
    ZeroBut0 ((w.incrementNonce b).get a) :=
  zeroBut0_writeAccount h fun hba => by subst hba; exact h

theorem zeroBut0_setCode {w : State} {b a : Address} {c : ByteArray} (h : ZeroBut0 (w.get a)) :
    ZeroBut0 ((w.setCode b c).get a) :=
  zeroBut0_writeAccount h fun hba => by subst hba; exact h

theorem zeroBut0_writeAccount_self {w : State} {r : EmptyRule} {a : Address}
    {upd : Account → Account} (hx : ZeroBut0 (upd (w.get a))) :
    ZeroBut0 ((w.writeAccount r a upd).get a) := by
  unfold State.writeAccount
  dsimp only
  have key : ∀ c : Bool, ZeroBut0 (State.get (if c = true then Std.TreeMap.erase w a
      else Std.TreeMap.insert w a (upd (w.get a))) a) := by
    intro c
    cases c
    · simp only [Bool.false_eq_true, ↓reduceIte, State.get, Std.TreeMap.getD_insert_self]
      exact hx
    · simp only [↓reduceIte, State.get, Std.TreeMap.getD_erase_self]
      exact zeroBut0_nil
  split <;> exact key _

theorem zeroBut0_setStorage_empty (w : State) (a : Address) :
    ZeroBut0 ((w.setStorage a .empty).get a) := by
  unfold State.setStorage
  refine zeroBut0_writeAccount_self ?_
  intro k _
  simp only [Storage.get, Storage.empty, Std.TreeMap.empty_eq_emptyc, Std.TreeMap.getD_emptyc]

theorem createSetUp_facts (W : World) (a : Address) :
    (W.createSetUp a).transientStorage = W.transientStorage ∧
      ZeroBut0 ((W.createSetUp a).state.get a) :=
  ⟨rfl, zeroBut0_incrementNonce (zeroBut0_setStorage_empty _ _)⟩

theorem transfer_facts {m : Message} {W W' : World} {a : Address} (h : m.transfer W = .ok W')
    (hz : ZeroBut0 (W.state.get a)) :
    W'.transientStorage = W.transientStorage ∧ ZeroBut0 (W'.state.get a) := by
  unfold Message.transfer at h
  split at h
  · split at h
    · cases h
    · rename_i W1 hW1
      cases h
      unfold World.subtractBalance at hW1
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hW1
      obtain ⟨st, hst, rfl⟩ := hW1
      unfold State.subtractBalance at hst
      split at hst
      · cases hst
      · cases hst
        exact ⟨rfl, zeroBut0_setBalance (zeroBut0_setBalance hz)⟩
  · cases h
    exact ⟨rfl, hz⟩

/-- The state a creation is entered in. -/
theorem enter_create {f : Frame} {cr : Frame.Running} (hk : f.message.kind = .create)
    (h : enter f = .run cr) :
    cr.pc = 0 ∧ cr.context = f.message.context ∧ cr.state.stack = [] ∧
      (∀ k, byteAt cr.state.memory k = 0) ∧
      cr.state.world.transientStorage = f.checkpoint.world.transientStorage ∧
      ZeroBut0 (cr.state.world.state.get f.message.context.recipient) ∧
      (∀ x, x ∈ cr.state.substate.selfDestructs → x ∈ f.checkpoint.substate.selfDestructs) := by
  obtain ⟨world, hw, rfl⟩ := enter_run h
  have hent : f.enteredWorld = f.checkpoint.world.createSetUp f.message.context.recipient := by
    unfold Frame.enteredWorld; rw [hk]
  rw [hent] at hw
  obtain ⟨ht0, hz0⟩ := createSetUp_facts f.checkpoint.world f.message.context.recipient
  obtain ⟨ht, hz⟩ := transfer_facts hw hz0
  refine ⟨rfl, rfl, rfl, fun k => ?_, ht.trans ht0, hz, fun x hx => ?_⟩
  · simp only [byteAt, Frame.entered, Frame.startState, Frame.State.memory, Memory.empty,
      Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_nil, Option.getD_none]
  · change x ∈ (if f.message.context.block.rules.settlement.selfdestructRefund = 0
      then (Std.HashSet.emptyWithCapacity : AddressSet) else f.checkpoint.substate.selfDestructs) at hx
    split at hx
    · exact absurd hx Std.HashSet.not_mem_emptyWithCapacity
    · exact hx

theorem getCode_setCode_self {w : State} {a : Address} {c : ByteArray} (hc : c.size ≠ 0) :
    (w.setCode a c).getCode a = c := by
  unfold State.getCode State.setCode State.writeAccount
  dsimp only
  have hnot : ¬ ({ w.get a with code := c } : Account).isEmpty := fun h => hc h.1
  split
  · rename_i h
    exact absurd (of_decide_eq_true h) hnot
  · simp only [State.get]
    rw [Std.TreeMap.getD_insert_self]

theorem stateGas_none_of_forks {b : BlockContext} (h : b.fork ∈ forks) : b.rules.stateGas = none := by
  simp only [forks, List.mem_cons, List.not_mem_nil, or_false] at h
  unfold BlockContext.rules
  rcases h with h | h | h | h | h <;> rw [h] <;> rfl

end Blanc.V4.CreationSettle

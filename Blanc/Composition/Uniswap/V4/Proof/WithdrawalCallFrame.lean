import Blanc.Composition.Uniswap.V4.Proof.CallTriedReached
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalCallJoin
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalCallKept
import Blanc.Uniswap.V4.Proof.F7BeforeHook
import Blanc.Chain.CallEntryWarm
import Blanc.Lift.CreationCollision

/-!
# The frame a withdrawal call runs

For the call statement (`v4_withdraws_in_call_headline`): a call tried in the block's next
transaction that carries the withdrawal request to the position manager (`Asks`), made where no
frame of the manager is in progress (`ReadyAt`), ran a frame `G` from its first instruction
(`withdrawalCall_frame`):

* the call's code ran: a call to the position manager with no value is not finished at entry,
  since its code address is the position manager's (`CodeHeldFrame.posm_route`,
  `Lp.enter_not_done_posm`);
* `G` is reached from the transaction's own frame outside the manager's code, with what the
  transaction did before the call standing before it (`callsTried_reached`);
* `G` has the entry facts (`TriedFrame`), its own account and sender warm (`SelfWarm`; for the
  transaction's own frame, `Lp.rootSelfWarm`: preparing a transaction warms its sender and
  recipient), the position manager's code held and run (`CodeHeldFrame`), the block in progress,
  and every nonempty code of the transaction's entry;
* the call returns where `G`'s run does (`Lp.ReturnsBack`).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline Blanc.Lift

/-! ## Preparing a transaction warms its sender and recipient -/

/-- **A prepared transaction's input has its sender and recipient warm**, in the block. -/
theorem Lp.transactionPrepare_warm {block : BlockContext} {σ : State} {adm : Transaction.Admitted}
    {tx : Jaune.Transaction} {prep : Transaction.Prepared}
    (hp : Transaction.prepare block σ adm tx = .ok prep) :
    prep.input.message.context.caller ∈ prep.input.checkpoint.accessedAddresses ∧
      prep.input.message.context.recipient ∈ prep.input.checkpoint.accessedAddresses ∧
      prep.input.message.context.block = block ∧
      prep.input.checkpoint.machine.gasLeft = prep.input.message.gas := by
  unfold Transaction.prepare at hp
  obtain ⟨st, -, hp⟩ := Except.bind_eq_ok hp
  cases hp
  exact ⟨Std.HashSet.mem_insertMany_list.2 (.inr (List.elem_iff.mpr
      (List.mem_append_right _ List.mem_cons_self))),
    Std.HashSet.mem_insertMany_list.2 (.inr (List.elem_iff.mpr
      (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))), rfl, rfl⟩

private theorem authorizationStep_keeps {auth : Authorization} {input prepared : TopLevel.Input}
    {refund refund' : U256} (h : TopLevel.authorizationStep auth input refund = .ok (prepared, refund')) :
    prepared.message = input.message ∧ prepared.checkpoint.machine = input.checkpoint.machine ∧
      ∀ a ∈ input.checkpoint.accessedAddresses, a ∈ prepared.checkpoint.accessedAddresses := by
  unfold TopLevel.authorizationStep at h
  dsimp only at h
  split_ifs at h
  · cases h; exact ⟨rfl, rfl, fun _ h => h⟩
  · cases h; exact ⟨rfl, rfl, fun _ h => h⟩
  · split at h
    · cases h; exact ⟨rfl, rfl, fun _ h => h⟩
    · cases h
    · split_ifs at h <;> cases h <;> exact ⟨rfl, rfl, fun _ ha => Std.HashSet.mem_insert.2 (.inr ha)⟩

private theorem authorizationLoop_keeps {auths : List Authorization} {input prepared : TopLevel.Input}
    {refund refund' : U256} (h : TopLevel.authorizationLoop auths input refund = .ok (prepared, refund')) :
    prepared.message = input.message ∧ prepared.checkpoint.machine = input.checkpoint.machine ∧
      ∀ a ∈ input.checkpoint.accessedAddresses, a ∈ prepared.checkpoint.accessedAddresses := by
  induction auths generalizing input refund with
  | nil => cases h; exact ⟨rfl, rfl, fun _ h => h⟩
  | cons auth rest ih =>
    unfold TopLevel.authorizationLoop at h
    obtain ⟨⟨mid, _⟩, hstep, hrem⟩ := Except.bind_eq_ok h
    obtain ⟨m1, c1, w1⟩ := authorizationStep_keeps hstep
    obtain ⟨m2, c2, w2⟩ := ih hrem
    exact ⟨m2.trans m1, c2.trans c1, fun a ha => w2 a (w1 a ha)⟩

/-- **Preparing a top-level message without state gas keeps its sender, recipient and block, and
every warm address.** -/
theorem Lp.topPrepare_keeps {input : TopLevel.Input} {m : Message} {cp : Frame.State} {refund : Nat}
    (hn : input.message.context.block.rules.stateGas = none)
    (h : TopLevel.prepare input = .ok (.frame m cp refund)) :
    m.context.caller = input.message.context.caller ∧
      m.context.recipient = input.message.context.recipient ∧
      m.context.block = input.message.context.block ∧
      (∀ a ∈ input.checkpoint.accessedAddresses, a ∈ cp.accessedAddresses) ∧
      m.gas = input.message.gas ∧ cp.machine = input.checkpoint.machine := by
  simp only [TopLevel.prepare, hn, TopLevel.prepareWithoutStateGas] at h
  split at h
  · split at h <;> cases h
    exact ⟨rfl, rfl, rfl, fun _ h => h, rfl, rfl⟩
  · obtain ⟨⟨authorized, _⟩, ha, h⟩ := Except.bind_eq_ok h
    cases h
    have keeps : authorized.message.context.caller = input.message.context.caller ∧
        authorized.message.context.recipient = input.message.context.recipient ∧
        authorized.message.context.block = input.message.context.block ∧
        (∀ a ∈ input.checkpoint.accessedAddresses, a ∈ authorized.checkpoint.accessedAddresses) ∧
        authorized.message.gas = input.message.gas ∧
        authorized.checkpoint.machine = input.checkpoint.machine := by
      unfold TopLevel.applyAuthorizations at ha
      split at ha
      · cases ha; exact ⟨rfl, rfl, rfl, fun _ h => h, rfl, rfl⟩
      · obtain ⟨⟨mid, _⟩, hl, ha⟩ := Except.bind_eq_ok ha
        obtain ⟨hm, hc, hw⟩ := authorizationLoop_keeps hl
        dsimp only at ha
        split at ha
        · cases ha
        · cases ha
          exact ⟨(congrArg (fun m : Message => m.context.caller) hm :
              mid.message.context.caller = _),
            (congrArg (fun m : Message => m.context.recipient) hm :
              mid.message.context.recipient = _),
            (congrArg (fun m : Message => m.context.block) hm : mid.message.context.block = _), hw,
            (congrArg (fun m : Message => m.gas) hm : mid.message.gas = _), hc⟩
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := keeps
    unfold TopLevel.resolveCodeDelegation
    dsimp only
    split
    · exact ⟨k1, k2, k3, k4, k5, k6⟩
    · exact ⟨k1, k2, k3, fun a h => Std.HashSet.mem_insert.2 (.inr (k4 a h)), k5, k6⟩

/-- The manager's forks warm by EIP-2929. -/
theorem managerForks_access {f : Fork} (hf : f ∈ managerForks) : f.ruleSet.access = .eip2929 := by
  unfold managerForks at hf
  rcases List.mem_cons.mp hf with rfl | hf
  · rfl
  rcases List.mem_cons.mp hf with rfl | hf
  · rfl
  rcases List.mem_cons.mp hf with rfl | hf
  · rfl
  rcases List.mem_cons.mp hf with rfl | hf
  · rfl
  rcases List.mem_cons.mp hf with rfl | hf
  · rfl
  cases hf

/-- The position manager is no precompile under the manager's forks. -/
theorem posm_not_precompile {f : Fork} (hf : f ∈ managerForks) : ¬ f.ruleSet.isPrecompile Posm.addr := by
  unfold managerForks at hf
  rcases List.mem_cons.mp hf with rfl | hf
  · decide +kernel
  rcases List.mem_cons.mp hf with rfl | hf
  · decide +kernel
  rcases List.mem_cons.mp hf with rfl | hf
  · decide +kernel
  rcases List.mem_cons.mp hf with rfl | hf
  · decide +kernel
  rcases List.mem_cons.mp hf with rfl | hf
  · decide +kernel
  cases hf

/-- **The transaction's own frame is `SelfWarm`**: preparing the transaction warms its sender and
recipient, preparing its message keeps them and the warm set, and entering keeps the set; the block
in progress runs a manager fork. -/
theorem Lp.rootSelfWarm {hist : History} {landing : BlockInProgress hist} {tx : Jaune.Transaction}
    {admitted : Transaction.Admitted} {execution : TopLevel.Execution}
    (run : IsRunAs landing tx admitted execution) : SelfWarm (rootNode execution) := by
  obtain ⟨prep, f, ⟨hp, refund, framed⟩, entry⟩ := run
  obtain ⟨warmCaller, warmRecipient, block, -⟩ := Lp.transactionPrepare_warm hp
  have noGas : landing.block.rules.stateGas = none := (managerForks_rules landing.fork_mem).1
  obtain ⟨k1, k2, k3, k4, -, -⟩ := Lp.topPrepare_keeps (by rw [block]; exact noGas) framed
  obtain ⟨running, he, rfl⟩ := Frame.topLevelExecution?_eq_some entry
  have ctx := (Frame.enterWith_run he).2.1
  have acc := Lp.enterWith_run_accessedAddresses he
  change running.context.recipient ∈ running.state.accessedAddresses ∧
    running.context.caller ∈ running.state.accessedAddresses ∧
    running.context.block.rules.stateGas = none ∧ running.context.block.rules.access = .eip2929
  rw [ctx, acc, k1, k2, k3, block]
  exact ⟨k4 _ warmRecipient, k4 _ warmCaller, noGas, managerForks_access landing.fork_mem⟩

/-! ## A call to the position manager runs its code -/

private theorem delegatecall_spawn_codeAddress' {ctx : CallContext} {s : Frame.State} {f : Frame}
    {p : Pending} {g : U256} {a : Address} {rest : List U256}
    (hn : ctx.block.rules.stateGas = none) (hstack : s.machine.stack = g :: a.toU256 :: rest)
    (spawn : MessageOp.step ctx s .delegatecall = .spawn f p) :
    f.message.disablePrecompiles = false → f.message.codeAddress = some a := by
  simp only [MessageOp.step, hn, Frame.State.pop, Frame.State.popToAddress,
    Frame.State.liftMachineValue, Machine.pop, Machine.popToAddress, hstack, toAddress_toU256,
    Frame.State.withMachine, bind, Except.bind] at spawn
  have spawned := CreationCollision.ofExcept_eq_spawn spawn
  split at spawned
  · cases spawned
  split at spawned
  · cases spawned
  split at spawned
  · cases spawned
  split at spawned
  · cases spawned
  split at spawned
  · cases spawned
  have hstep := Except.ok.inj spawned
  unfold prepareCall.step at hstep
  split at hstep
  · have pushed := CreationCollision.ofExcept_eq_spawn hstep
    obtain ⟨t, -, hpure⟩ := Except.bind_eq_ok pushed
    cases hpure
  · cases hstep
    intro on
    simp only [callMessage] at on ⊢
    exact congrArg some (accessDelegation_direct _ _ _ on)

private theorem callcode_spawn_recipient' {ctx : CallContext} {s : Frame.State} {f : Frame}
    {p : Pending} (hn : ctx.block.rules.stateGas = none)
    (spawn : MessageOp.step ctx s .callcode = .spawn f p) :
    f.message.context.recipient = ctx.recipient := by
  simp only [MessageOp.step, hn, bind, Except.bind] at spawn
  have spawned := CreationCollision.ofExcept_eq_spawn spawn
  repeat (split at spawned; · cases spawned)
  split at spawned
  · split at spawned <;> cases spawned
  · have hstep := Except.ok.inj spawned
    unfold prepareCall.step at hstep
    split at hstep
    · have pushed := CreationCollision.ofExcept_eq_spawn hstep
      obtain ⟨t, -, hpure⟩ := Except.bind_eq_ok pushed
      cases hpure
    · cases hstep
      rfl

/-- **A child a frame of `CodeHeldFrame` sends to the position manager runs at its code
address**, unless precompiles are disabled: a `CALL` or `STATICCALL` by its route; a `DELEGATECALL`
or `CALLCODE` keeps the sending frame's address, so the sending frame runs the position manager's
code, which sends no `CALLCODE` and delegates only to its own address; a creation is not sent to
an address holding code. -/
theorem CodeHeldFrame.posm_route {F w : Frame.Run.Node} (h : CodeHeldFrame Posm.addr Posm.code F)
    (hw : w ∈ Frame.Run.spine F.run) {f : Frame} {p : Pending} {pc : Nat}
    (hs : step w.start = .ok (.spawn f p pc)) (toPosm : f.message.context.recipient = Posm.addr) :
    f.message.disablePrecompiles = false → f.message.codeAddress = some f.message.context.recipient := by
  have ctx := spine_context F.run w hw
  have hn : w.start.context.block.rules.stateGas = none := by rw [ctx]; exact h.noStateGas
  have dts := posm_delegatesToSelfAs posmDelegatesToSelf
  have stored := (spine_keep_code F.run Posm.code_size_ne h.stored).1 w hw
  have coded : (w.start.state.world.state.get Posm.addr).code.size ≠ 0 := by
    change (w.start.state.world.state.getCode Posm.addr).size ≠ 0
    rw [stored]
    exact Posm.code_size_ne
  obtain ⟨op, hop, ho⟩ := spawn_opcode hs
  cases op with
  | call => exact call_spawn_codeAddress hn ho
  | staticcall => exact staticcall_spawn_codeAddress hn ho
  | callcode =>
    have hr := callcode_spawn_recipient' hn ho
    have hrec : F.start.context.recipient = Posm.addr := by
      rw [← ctx]
      exact hr.symm.trans toPosm
    obtain ⟨kinds, -⟩ := dts F hrec (h.executes hrec) h.entered h.noStateGas w hw .callcode hop
    rcases kinds with k | k | k <;> cases k
  | delegatecall =>
    have hr := delegatecall_spawn_recipient hn ho
    have hrec : F.start.context.recipient = Posm.addr := by
      rw [← ctx]
      exact hr.symm.trans toPosm
    obtain ⟨-, operand⟩ := dts F hrec (h.executes hrec) h.entered h.noStateGas w hw .delegatecall hop
    obtain ⟨g, rest, hstack⟩ := operand rfl
    rw [hrec] at hstack
    rw [toPosm]
    exact delegatecall_spawn_codeAddress' hn hstack ho
  | create =>
    have kind := message_create_kind w.start.context w.start.state
    rw [ho] at kind
    rcases create_recipient_ne hs coded with k | ne
    · cases kind.symm.trans k
    · exact (ne toPosm).elim
  | create2 =>
    have kind := message_create2_kind w.start.context w.start.state
    rw [ho] at kind
    rcases create_recipient_ne hs coded with k | ne
    · cases kind.symm.trans k
    · exact (ne toPosm).elim

/-- **A child sent to the position manager with no value, at its code address unless precompiles
are disabled, under a manager fork, is not finished at entry**: the value moves without fault and
the position manager is no precompile. -/
theorem Lp.enter_not_done_posm {f : Frame}
    (route : f.message.disablePrecompiles = false →
      f.message.codeAddress = some f.message.context.recipient)
    (toPosm : f.message.context.recipient = Posm.addr) (value : f.message.context.value = 0)
    (fork : f.message.context.block.fork ∈ managerForks) (res : Except Fault Frame.Result) :
    enter f ≠ .done res := by
  intro he
  unfold enter enterWith Message.transfer at he
  simp only [value, ne_eq, not_true_eq_false, and_false, ↓reduceIte] at he
  split at he
  · rename_i a ha
    split at he
    · rename_i on
      have dis : f.message.disablePrecompiles = false := by
        cases hd : f.message.disablePrecompiles
        · rfl
        · rw [hd] at on; cases on
      have same : a = Posm.addr := by
        have := ha.symm.trans (route dis)
        rw [toPosm] at this
        exact Option.some.inj this
      subst same
      rw [dis] at on
      have pre : f.message.context.block.rules.isPrecompile Posm.addr := of_decide_eq_true on
      exact posm_not_precompile fork pre
    · cases he
  · cases he

/-! ## The frame -/

/-- What every frame of the transaction's run reached from its own frame has. -/
def CallFrameFacts (landing : World × BlockContext) (G : Frame.Run.Node) : Prop :=
  TriedFrame G ∧ SelfWarm G ∧ CodeHeldFrame Posm.addr Posm.code G ∧
    G.start.context.block = landing.2 ∧
    ∀ a, (landing.1.state.getCode a).size ≠ 0 → G.start.state.world.state.getCode a = landing.1.state.getCode a

/-- Every child a frame with `CallFrameFacts` enters has them. -/
theorem CallFrameFacts.child {L : World × BlockContext} {F w : Frame.Run.Node} {f : Frame} {p : Pending}
    {pc : Nat} {cr : Frame.Running} {out : Except Fault Frame.Exit} (run : Frame.Run cr (.exit out))
    (h : CallFrameFacts L F) (hw : w ∈ Frame.Run.spine F.run) (hs : step w.start = .ok (.spawn f p pc))
    (he : enter f = .run cr) : CallFrameFacts L ⟨cr, out, run⟩ := by
  obtain ⟨tried, warm, held, block, codes⟩ := h
  refine ⟨tried.child run hw hs he, selfWarm_child run warm hw hs he,
    held.child Posm.code_size_ne Posm.code_not_designator (posm_delegatesToSelfAs posmDelegatesToSelf)
      run hw hs he, ?_, fun a size => ?_⟩
  · change cr.context.block = L.2
    rw [(step_spawn_enter_context hs he).1, spine_context F.run w hw]
    exact block
  · have atW := (spine_keep_code F.run size (codes a size)).1 w hw
    have coded : (w.start.state.world.state.get a).code.size ≠ 0 := by
      change (w.start.state.world.state.getCode a).size ≠ 0
      rw [atW]
      exact size
    change (cr.state.world.state.get a).code = _
    rw [(enter_code hs coded).1 cr he]
    exact atW

/-- What two runs from one start tried is the same. -/
theorem tried_eq_of_runs {r : Frame.Running} {a b : Except Fault Frame.Exit}
    (p : Frame.Run r (.exit a)) (q : Frame.Run r (.exit b)) : tried p = tried q := by
  cases Frame.Run.exit_unique p q
  cases Subsingleton.elim p q
  rfl

/-- Locate a tried call outside the manager, given the reason its message cannot
finish at entry. The position manager proves the route from its code, whereas a direct
proxy request names the code address itself. -/
theorem triedCall_frame {hist : History} {freshAt posmFreshAt : Nat}
    {held : Holding}
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {execution : TopLevel.Execution} {c : CallTried} (readFor : ReadForCall hist freshAt posmFreshAt held)
    (triedIn : TriedInNext landing tx admitted execution c) (outside : NoFrameInProgress manager c)
    (enters : ∀ {F w : Frame.Run.Node} {f : Frame} {p : Pending} {pc : Nat}
      {res : Except Fault Frame.Result}, CodeHeldFrame Posm.addr Posm.code F →
      w ∈ Frame.Run.spine F.run → step w.start = .ok (.spawn f p pc) →
      f.message.context.block.fork ∈ managerForks → f.message = c.made.call.message →
      enter f ≠ .done res) :
    ∃ (f : Frame) (s : Frame.State) (G : Frame.Run.Node),
      G.start = ⟨0, f.message.context, s⟩ ∧ c.made.call.message = f.message ∧
      c.made.call.start = s.world ∧ c.made.call.result = G.exit >>= settle f ∧
      c.made.inside = tried G.run ∧ s.machine.gasLeft = f.message.gas ∧
      CallFrameFacts (execution.running.state.world, landing.block) G ∧
      ReachedOutside manager (rootNode execution) c.before G := by
  obtain ⟨forks, placed, -⟩ := readFor
  obtain ⟨admits, isRun, member⟩ := triedIn
  have noGas : landing.block.rules.stateGas = none := (managerForks_rules landing.fork_mem).1
  have heldRoot := execution_posmHeld admits (posmLanding_rootCode forks placed.2 landing).1 isRun
  have facts := execution_rootFacts forks placed.1 admits isRun
  have rootBlock : (rootNode execution).start.context.block = landing.block := by
    obtain ⟨prep, f, ⟨hp, refund, framed⟩, entry⟩ := isRun
    obtain ⟨-, -, block, -⟩ := Lp.transactionPrepare_warm hp
    obtain ⟨-, -, k3, -, -, -⟩ := Lp.topPrepare_keeps (by rw [block]; exact noGas) framed
    obtain ⟨running, he, rfl⟩ := Frame.topLevelExecution?_eq_some entry
    change running.context.block = landing.block
    rw [(Frame.enterWith_run he).2.1, k3, block]
  have rootGas : execution.running.state.machine.gasLeft = execution.frame.message.gas := by
    obtain ⟨prep, f, ⟨hp, refund, framed⟩, entry⟩ := isRun
    obtain ⟨-, -, block, gas⟩ := Lp.transactionPrepare_warm hp
    obtain ⟨-, -, -, -, k5, k6⟩ := Lp.topPrepare_keeps (by rw [block]; exact noGas) framed
    obtain ⟨running, he, rfl⟩ := Frame.topLevelExecution?_eq_some entry
    change running.state.machine.gasLeft = f.message.gas
    rw [(Frame.enterWith_run he).2.2, k6, gas, k5]
  have root : CallFrameFacts (execution.running.state.world, landing.block) (rootNode execution) :=
    ⟨⟨facts, heldRoot.stored⟩, Lp.rootSelfWarm isRun, heldRoot, rootBlock, fun _ _ => rfl⟩
  have eta : ∀ r : Frame.Running, r = ⟨r.pc, r.context, r.state⟩ := fun _ => rfl
  rcases callsTried_reached (a := manager) (P := CallFrameFacts (execution.running.state.world, landing.block))
      (Q := fun m => m = c.made.call.message)
      (fun run h hw hs he => h.child run hw hs he)
      (fun {F w f p pc res} h hw hs he q => by
        obtain ⟨x, hx⟩ := step_spawn_message hs
        have block : f.message.context.block = w.start.context.block := (MessageOp.step_spawn_context hx).1
        refine enters h.2.2.1 hw hs ?_ q he
        rw [block, spine_context F.run w hw, h.2.2.2.1]
        exact landing.fork_mem)
      root member (.inr rfl) outside with rfl | ⟨G, rc⟩
  · refine ⟨execution.frame, execution.running.state, rootNode execution, ?_, rfl, rfl, rfl, rfl,
      rootGas, root, .here _⟩
    change execution.running = _
    rw [eta execution.running, facts.entered.pc, execution_context]
  · obtain ⟨f, he, msg, result⟩ := rc.spawn
    have start : G.start = ⟨0, f.message.context, G.start.state⟩ := by
      rw [eta G.start, rc.holds.1.facts.entered.pc, Frame.enter_run_context he]
    have gas : G.start.state.machine.gasLeft = f.message.gas := by
      rw [(Frame.enterWith_run he).2.2]
      rfl
    exact ⟨f, G.start.state, G, start, msg, rc.start, result, rc.inside, gas, rc.holds, rc.reached⟩

/-- **The frame a withdrawal call runs.** A call `c` tried in the block's next transaction that
carries a request to the position manager (`Asks`), where no frame of the manager is in progress
(`ReadyAt`), ran a frame `G` from its first instruction, in `c`'s message context and start world,
reached from the transaction's own frame outside the manager's code, with `CallFrameFacts` read
from the world the transaction's own call starts in and the block in progress; the call returns
where `G`'s run does, its result is what `G`'s exit settles to, and it lists what `G`'s run
tried. -/
theorem withdrawalCall_frame {gasFigure : Lp.GasFigure} {hist : History}
    {freshAt posmFreshAt : Nat} {held : Holding} {ask : Ask} {depth : Nat}
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {execution : TopLevel.Execution} {c : CallTried} (readFor : ReadForCall hist freshAt posmFreshAt held)
    (triedIn : TriedInNext landing tx admitted execution c)
    (asks : Asks gasFigure held ask depth c.made.call) (ready : ReadyAt c held (sentBy c.made.call)) :
    ∃ (f : Frame) (s : Frame.State) (G : Frame.Run.Node),
      G.start = ⟨0, f.message.context, s⟩ ∧ c.made.call.message = f.message ∧
      c.made.call.start = s.world ∧ Lp.ReturnsBack c.made f.message.context s ∧
      c.made.call.result = G.exit >>= settle f ∧ c.made.inside = tried G.run ∧
      s.machine.gasLeft = f.message.gas ∧
      CallFrameFacts (execution.running.state.world, landing.block) G ∧
      ReachedOutside manager (rootNode execution) c.before G := by
  obtain ⟨⟨⟨-, recip⟩, -, value0, -, kindCall⟩, -⟩ := asks
  obtain ⟨f, s, G, start, msg, world, result, inside, gas, facts, reached⟩ :=
    triedCall_frame readFor triedIn ready.2.2.2.2 fun h hw hs fork eq => by
      rw [← eq] at recip value0
      exact Lp.enter_not_done_posm (CodeHeldFrame.posm_route h hw hs recip) recip value0 fork _
  rw [msg] at recip kindCall
  exact ⟨f, s, G, start, msg, world, Lp.returnsBack_of_spawn result inside start kindCall recip,
    result, inside, gas, facts, reached⟩

end Blanc.V4.Proof

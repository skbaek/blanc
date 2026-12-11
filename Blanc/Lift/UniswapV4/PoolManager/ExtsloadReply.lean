import Blanc.Lift.UniswapV4.PoolManager.DispatchSpine
import Blanc.Lift.UniswapV4.PoolManager.SwapKeyHashed
import Blanc.Lift.AbsSound
import Blanc.Lift.CallBoundary
import Blanc.Lift.GasWalk
import Blanc.Lift.SpinePred

/-! The deployed pool manager's single-slot persistent storage getter. -/

namespace Blanc.Lift.UniswapV4.PoolManager.ExtsloadReply

open Jaune Blanc.Lift Blanc.Chain

private def Reply (word : U256) (nd : Frame.Run.Node) (_ : Option Frame.Run.Node) : Prop :=
  ∀ data s, nd.exit = .ok (.finished data s) → data = word.toBytes

private instance (word : U256) : SpineStep (Reply word) where
  step _ _ _ next k data s exit := k data s ((Blanc.Lift.parentNext_context next).2.trans exit)

private theorem revert_reply {nd : Frame.Run.Node} {word : U256}
    (hs : SFunc.RunSpine cert nd t_0330_c212 none) : Reply word nd none := by
  intro data s exit
  exact False.elim (runp_revertOnly_fin (P := fun _ _ => False) (by rfl)
    (hs.toRunP (ex := .finished data s) (VisitOf.self nd.run) (fun _ => exit)))

private theorem body_reply {nd : Frame.Run.Node} {ctx : CallContext} {M : Memory}
    {W : World} {sel key : U256}
    (argument : Bytes.toU256 (ctx.calldata.sliceD 4 32 0) = key)
    (hs : SFunc.RunSpine cert nd t_299b_c212 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = [sel]) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W) :
    Reply ((W.state.get ctx.recipient).storage.get key) nd none := by
  dsimp only [t_299b_c212] at hs
  repeat step_spine_input
  refine cpsStep_branch hs hc hst hm hw ?_ (fun _ _ hs _ _ _ _ => revert_reply hs)
  intro nx _ hs hc hst hm hw
  dsimp only [t_29a1_c212] at hs
  repeat step_spine_input
  refine cpsStep_branch hs hc hst hm hw ?_ (fun _ _ hs _ _ _ _ => revert_reply hs)
  intro nx _ hs hc hst hm hw
  dsimp only [t_29cb_c212] at hs
  step_spine
  step_spine_input
  rw [show (Bytes.toU256 [4]).toNat = 4 from rfl, argument] at hst
  step_spine_all
  intro data s exit
  cases hs with
  | last _ returned _ out =>
    rw [exit] at out
    cases out
    obtain ⟨dataEq, _⟩ := Abs.halt_return hst returned data s rfl
    rw [dataEq, Memory.read_eq_of_agreeOn (hm.agreeOn _ _),
      show (Bytes.toU256 []).toNat = 0 from rfl, show (Bytes.toU256 [0x20]).toNat = 32 from rfl,
      ← U256.length_toBytes ((W.state.get ctx.recipient).storage.get key)]
    exact Memory.read_write_exact _ 0 _

private theorem packet_selector (key : U256) :
    calldataSelector ([0x1e, 0x2e, 0xae, 0xaf] ++ key.toBytes) = 0x1e2eaeaf := by
  unfold calldataSelector
  rw [List.append_assoc, List.take_append_of_le_length (by decide)]
  decide +kernel

private theorem packet_argument (key : U256) :
    Bytes.toU256 (([0x1e, 0x2e, 0xae, 0xaf] ++ key.toBytes).sliceD 4 32 0) = key := by
  unfold List.sliceD
  rw [List.drop_append_of_le_length (by decide)]
  change Bytes.toU256 (key.toBytes.takeD 32 0) = key
  rw [List.takeD_eq_self 0 (U256.length_toBytes _).symm, U256.toU256_toBytes]

/-- Every successful fresh frame of the deployed getter returns the word at the requested key
in its entry world, for any gas grant. -/
theorem extsload_finished {F : Frame.Run.Node} {key : U256} {data : Bytes} {s : Frame.State}
    (codeEq : F.start.context.code = code) (pc0 : F.start.pc = 0)
    (stack0 : F.start.state.stack = []) (memory0 : F.start.state.memory = Memory.empty)
    (packet : F.start.context.calldata = [0x1e, 0x2e, 0xae, 0xaf] ++ key.toBytes)
    (exit : F.exit = .ok (.finished data s)) :
    data = ((F.start.state.world.state.get F.start.context.recipient).storage.get key).toBytes := by
  rcases F with ⟨r, raw, run⟩
  change raw = _ at exit
  subst raw
  obtain ⟨f, found, hs⟩ := lift_sound_spine cert_check (cert_law _) codeEq pc0
    (show Stops (.finished data s) from trivial) run
  rw [show cert.prog[0]? = some t_0000_c0 from rfl, Option.some.injEq] at found
  subst f
  have length : 4 ≤ r.context.calldata.length ∧ r.context.calldata.length < 2 ^ 128 := by
    rw [packet, List.length_append, U256.length_toBytes]
    decide
  have selectorEq : calldataSelector r.context.calldata = 0x1e2eaeaf := by
    rw [packet]
    exact packet_selector key
  have argument := packet_argument key
  rw [← packet] at argument
  have memory : r.state.memory.ByteEq Memory.empty := memory0 ▸ Memory.ByteEq.refl _
  have reply := manager_dispatch_spineWorld (R := Reply ((r.state.world.state.get r.context.recipient).storage.get key))
    (idx := 212) (fuel := 32) (target := t_299b_c212)
    length (calldataWord_shr_of_selector selectorEq (by decide))
    (by decide) (by decide +kernel) rfl hs rfl stack0 memory rfl
    (fun _ => body_reply argument)
  exact reply data s rfl

private theorem call_reply {f : Frame} {a : Address} {key : U256}
    (kind : f.message.kind = .call) (callee : f.message.codeAddress = some a)
    (ordinary : ¬ f.message.context.block.rules.isPrecompile a)
    (codeEq : f.message.context.code = code) (noValue : f.message.context.value = 0)
    (packet : f.message.context.calldata = [0x1e, 0x2e, 0xae, 0xaf] ++ key.toBytes)
    {cr : Frame.Running} (entered : enter f = .run cr)
    {raw : Except Fault Frame.Exit} (run : Frame.Run cr (.exit raw))
    {data : Bytes} {g : Nat} {meter : StateGasMeter} {w : World} {sub : Substate} {trail : Trail}
    (success : (raw >>= settle f) = .ok (.success data g meter w sub trail)) :
    data = ((f.checkpoint.world.state.get f.message.context.recipient).storage.get key).toBytes := by
  obtain ⟨cr', entry, pc, ctx, fresh⟩ := enter_call_fresh kind noValue callee ordinary
  rw [entered] at entry
  cases entry
  rcases raw with fault | ⟨output, s⟩ | ⟨output, s⟩ | ⟨reason, s⟩
  · cases success
  · change settle f (.finished output s) = _ at success
    rw [MessageExecution.settle_ok_call f output s kind] at success
    cases success
    have reply := extsload_finished (F := ⟨cr, _, run⟩) ((congrArg CallContext.code ctx).trans codeEq) pc fresh.stack
      fresh.memory (by rw [ctx]; exact packet) rfl
    rwa [fresh.world, ctx] at reply
  · cases success
  · cases success

/-- Every settled success of a lookup child returns its recipient's word from the checkpoint. -/
theorem extsload_spawn_success {nd : Frame.Run.Node} {sp : Spawn} {a : Address} {key : U256}
    (spawn : nodeSpawn nd = some sp) (kind : sp.child.message.kind = .call)
    (callee : sp.child.message.codeAddress = some a)
    (ordinary : ¬ sp.child.message.context.block.rules.isPrecompile a)
    (codeEq : sp.child.message.context.code = code) (noValue : sp.child.message.context.value = 0)
    (packet : sp.child.message.context.calldata = [0x1e, 0x2e, 0xae, 0xaf] ++ key.toBytes)
    {data : Bytes} {g : Nat} {meter : StateGasMeter} {w : World} {sub : Substate} {trail : Trail}
    (success : sp.result = .ok (.success data g meter w sub trail)) :
    data = ((sp.child.checkpoint.world.state.get sp.child.message.context.recipient).storage.get key).toBytes := by
  have enters := enter_call kind noValue callee ordinary
  rcases nd with ⟨start, o, run⟩
  cases run with
  | halt _ => cases spawn
  | next _ _ => cases spawn
  | callDone _ he _ _ =>
    obtain ⟨rfl⟩ := Option.some.inj spawn
    rw [enters] at he
    cases he
  | callDoneEnd _ he _ =>
    obtain ⟨rfl⟩ := Option.some.inj spawn
    rw [enters] at he
    cases he
  | callRan _ he child _ _ =>
    obtain ⟨rfl⟩ := Option.some.inj spawn
    exact call_reply kind callee ordinary codeEq noValue packet he child success
  | callRanEnd _ he child _ =>
    obtain ⟨rfl⟩ := Option.some.inj spawn
    exact call_reply kind callee ordinary codeEq noValue packet he child success

/-- The actual static lookup reads from the world at the call site. -/
theorem extsload_staticcall_reply {nd : Frame.Run.Node} {sp : Spawn} {a : Address}
    {gas target ii size oi os key : U256} {rest : List U256}
    (opcode : nd.start.context.code.getOp nd.start.pc = some (.next (.message .staticcall)))
    (stack : nd.start.state.stack = gas :: target :: ii :: size :: oi :: os :: rest)
    (rules : nd.start.context.block.rules.stateGas = none) (spawn : nodeSpawn nd = some sp)
    (callee : sp.child.message.codeAddress = some a)
    (ordinary : ¬ sp.child.message.context.block.rules.isPrecompile a)
    (codeEq : sp.child.message.context.code = code)
    (packet : sp.child.message.context.calldata = [0x1e, 0x2e, 0xae, 0xaf] ++ key.toBytes)
    {data : Bytes} {g : Nat} {meter : StateGasMeter} {w : World} {sub : Substate} {trail : Trail}
    (success : sp.result = .ok (.success data g meter w sub trail)) :
    data = ((nd.start.state.world.state.get target.toAddress).storage.get key).toBytes := by
  obtain ⟨pending, step⟩ := message_spawn_of_nodeSpawn opcode spawn
  obtain ⟨kind, _, noValue, recipient, _, _, checkpoint, _⟩ :=
    message_step_spawn_eq_of_staticcall stack rules step
  have reply := extsload_spawn_success spawn kind callee ordinary codeEq noValue packet success
  rwa [checkpoint, recipient] at reply

end Blanc.Lift.UniswapV4.PoolManager.ExtsloadReply

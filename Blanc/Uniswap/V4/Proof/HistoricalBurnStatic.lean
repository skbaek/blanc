import Blanc.Uniswap.V4.Proof.HistoricalBurnRead
import Blanc.Uniswap.V4.Proof.OwedCodeRoot
import Blanc.Chain.CodeHistoryRoute
import Blanc.Lift.SpineCall

/-! The burn's storage word at the protected static call and its parent continuation. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.V4
open Blanc.Lift.UniswapV4.PoolManager.ExtsloadReply (extsload_staticcall_reply)

private theorem accessDelegation_address {rules : ForkRules} {s : Frame.State} {a : Address}
    (h : getDelegatedCodeAddress (s.code a) = none) : (rules.accessDelegation s a).2.1 = a := by
  unfold ForkRules.accessDelegation
  split
  · simp only [GasSchedule.accessDelegation, h]
  · rfl

private theorem staticcall_direct_address {ctx : CallContext} {s : Frame.State}
    {gas target ii size oi os : U256} {rest : List U256} {child : Frame} {pending : Pending}
    (stack : s.stack = gas :: target :: ii :: size :: oi :: os :: rest)
    (rules : ctx.block.rules.stateGas = none)
    (direct : getDelegatedCodeAddress (s.code target.toAddress) = none)
    (spawn : MessageOp.step ctx s .staticcall = .spawn child pending) :
    child.message.codeAddress = some target.toAddress := by
  rcases s with ⟨⟨operands, memory, gasLeft, stateGas, returnData⟩, world, substate, trail⟩
  change operands = _ at stack
  subst operands
  simp only [MessageOp.step, rules, bind, Except.bind, Frame.State.pop, Frame.State.popToNat,
    Frame.State.popToAddress, Frame.State.liftMachineValue, Machine.popToNat,
    Machine.popToAddress, Machine.pop, Frame.State.withMachine] at spawn
  split at spawn
  · cases spawn
  · simp only [prepareCall.step] at spawn
    split at spawn
    · simp only [pure, Except.pure, bind, Except.bind] at spawn
      split at spawn <;> cases spawn
    · cases spawn
      simp only [callMessage]
      rw [accessDelegation_address]
      cases ctx.block.rules.access <;> exact direct

/-- The installed manager code supplies the lookup's executable code and the actual reply. -/
theorem burnRead_protectedReply {nd : Frame.Run.Node} {sp : Spawn} {p : Pos}
    {gas target ii size oi os : U256} {rest : List U256}
    (opcode : nd.start.getOp = some (.next (.message .staticcall)))
    (stack : nd.start.state.stack = gas :: target :: ii :: size :: oi :: os :: rest)
    (rules : nd.start.context.block.rules.stateGas = none) (spawn : nodeSpawn nd = some sp)
    (targetManager : target.toAddress = manager)
    (installed : nd.start.state.world.state.getCode manager = managerCode)
    (ordinary : ¬ nd.start.context.block.rules.isPrecompile manager)
    (packet : sp.child.message.context.calldata = [0x1e, 0x2e, 0xae, 0xaf] ++ (burnReadSlot p).toBytes)
    {data : Bytes} {g : Nat} {meter : StateGasMeter} {w : World} {sub : Substate} {trail : Trail}
    (success : sp.result = .ok (.success data g meter w sub trail)) :
    data = ((nd.start.state.world.state.get manager).storage.get (burnReadSlot p)).toBytes := by
  obtain ⟨_, step⟩ := message_spawn_of_nodeSpawn opcode spawn
  have recipient := (message_step_spawn_eq_of_staticcall stack rules step).2.2.2.1.trans targetManager
  obtain ⟨_, _, actual⟩ := nodeSpawn_step spawn
  have codeEq := spawn_code_at_recipient actual rules recipient managerCode_size_ne installed
    Owed.managerCode_not_designator (fun _ h => by rw [opcode] at h; cases h)
    (fun _ h => by rw [opcode] at h; cases h)
  have direct : getDelegatedCodeAddress (nd.start.state.code target.toAddress) = none := by
    change getDelegatedCodeAddress (nd.start.state.world.state.getCode target.toAddress) = none
    rw [targetManager, installed]
    unfold getDelegatedCodeAddress
    exact ite_eq_right Owed.managerCode_not_designator
  have address := (staticcall_direct_address stack rules direct step).trans (congrArg some targetManager)
  have childOrdinary : ¬ sp.child.message.context.block.rules.isPrecompile manager := by
    rw [(MessageOp.step_spawn_context step).1]
    exact ordinary
  have reply := extsload_staticcall_reply opcode stack rules spawn address childOrdinary
    (codeEq.trans Blanc.Lift.UniswapV4.PoolManager.code_eq_managerCode.symm) packet success
  rwa [targetManager] at reply

/-- The actual successor of a lookup either has failure flag zero or has the full liquidity
word in both its reply buffer and its 32-byte output window. -/
theorem burnRead_resumeWord {site nx : Frame.Run.Node} {p : Pos} {M : Memory}
    {gas target ptr : U256} {rest : List U256}
    (opcode : site.start.getOp = some (.next (.message .staticcall)))
    (next : site.parentNext = some nx)
    (stack : site.start.state.stack = gas :: target :: ptr :: 36 :: ptr :: 32 :: rest)
    (memory : site.start.state.memory.ByteEq M)
    (rules : site.start.context.block.rules.stateGas = none)
    (targetManager : target.toAddress = manager)
    (installed : site.start.state.world.state.getCode manager = managerCode)
    (ordinary : ¬ site.start.context.block.rules.isPrecompile manager)
    (packet : (M.read ptr.toNat 36).1 = [0x1e, 0x2e, 0xae, 0xaf] ++ (burnReadSlot p).toBytes) :
    let word := (site.start.state.world.state.get manager).storage.get (burnReadSlot p)
    nx.start.state.stack = 0 :: rest ∨
      nx.start.state.stack = 1 :: rest ∧
        nx.start.state.machine.returnData = word.toBytes ∧
        nx.start.state.memory.ByteEq (M.write ptr.toNat word.toBytes) := by
  dsimp only
  rcases staticCallNode_effects opcode next rules stack with fail | ok
  · exact .inl fail.1
  obtain ⟨sp, spawn, _, _, _, _, cd, _, st, copied, g, meter, sub, trail, success⟩ := ok
  have cd' := cd.trans (Memory.read_eq_of_agreeOn (memory.agreeOn _ _))
  have cd'' := cd'.trans packet
  have reply := burnRead_protectedReply opcode stack rules spawn targetManager installed ordinary cd'' success
  refine .inr ⟨st, reply, ?_⟩
  rw [reply, List.take_of_length_le (by rw [U256.length_toBytes]; decide)] at copied
  exact byteEq_of_eq copied (byteEq_write
    (fun j => (Memory.byteAt_extends _ _ j).trans (memory j)) _ _)

end Blanc.V4.Proof

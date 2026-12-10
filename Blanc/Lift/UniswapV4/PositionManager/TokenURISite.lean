import Blanc.Lift.SpinePredTable
import Blanc.Lift.UniswapV4.PositionManager.ExternalViewSites

/-! # Recipient of the position manager's token descriptor call -/

namespace Blanc.Lift.UniswapV4.PositionManager.ExternalViewSites

open Jaune Blanc.Chain Blanc.Lift

/-- The address embedded in the deployed frame's `tokenURI` call site. -/
def tokenDescriptor : Address := 0xd1428ba554f4c8450b763a0b2040a4935c63f06c

private def descriptorBytes : Bytes :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xd1, 0x42, 0x8b, 0xa5,
   0x54, 0xf4, 0xc8, 0x45, 0x0b, 0x76, 0x3a, 0x0b, 0x20, 0x40, 0xa4, 0x93, 0x5c, 0x63, 0xf0, 0x6c]

private def steps : List (Nat × Nat × NextOp) :=
  [(0x1fcd, 0x1fcc, .plain .gas), (0x1fcc, 0x1fcb, .plain .and),
   (0x1fcb, 0x1faa, .push descriptorBytes (by decide)), (0x1faa, 0x1fa9, .plain .sub),
   (0x1fa9, 0x1fa8, .plain .shl), (0x1fa8, 0x1fa6, .push [0xa0] (by decide)),
   (0x1fa6, 0x1fa4, .push [1] (by decide)), (0x1fa4, 0x1fa2, .push [1] (by decide))]

private def predecessors := steps.map fun (q, p, _) => (q, p)

private theorem predecessors_checked :
    startsAllAt (tablePredecessorAt predecessors) 0 (starts code.data.toList 0)
      code.data.toList = true := by decide +kernel

private theorem steps_checked : steps.all (fun (q, p, op) =>
    decide (q ≠ 0 ∧ predecessors.lookup q = some p ∧ jumpable code q = false ∧
      nextAtD CallSites.decT p op = true)) = true := by decide +kernel

private theorem predecessor_step {F x : Frame.Run.Node} {p q : Nat} {op : NextOp}
    (codeEq : F.start.context.code = code) (entry : F.start.pc = 0)
    (member : x ∈ Frame.Run.spine F.run) (site : x.start.pc = q)
    (named : (q, p, op) ∈ steps) :
    ∃ y ∈ Frame.Run.spine F.run, y.start.pc = p ∧
      NextOp.Run y.start.context y.start.state op x.start.state := by
  obtain ⟨nonzero, lookup, noJump, opcode⟩ :=
    of_decide_eq_true (List.all_eq_true.mp steps_checked _ named)
  obtain ⟨y, hy, next, pc, cy⟩ := spine_predecessor_of_table CallSites.code_startClosed
    predecessors_checked codeEq entry member site nonzero lookup noJump
  have decoded : y.start.context.code.getOp y.start.pc = some (.next op) := by
    rw [cy, pc]
    exact CallSites.op_next opcode
  exact ⟨y, hy, pc, (parentNext_nextOp decoded next).1.toNextOpRun⟩

private theorem descriptor_operand {F x : Frame.Run.Node}
    (codeEq : F.start.context.code = code) (entry : F.start.pc = 0)
    (member : x ∈ Frame.Run.spine F.run) (site : x.start.pc = 0x1fcd) :
    ∃ rest, x.start.state.stack =
      x.start.state.gasLeft.toU256 :: tokenDescriptor.toU256 :: rest := by
  obtain ⟨gas, hg, pg, gasRun⟩ := predecessor_step (p := 0x1fcc) codeEq entry member site
    (op := .plain .gas) (by decide)
  obtain ⟨mask, hm, pm, andRun⟩ := predecessor_step (p := 0x1fcb) codeEq entry hg pg
    (op := .plain .and) (by decide)
  obtain ⟨addr, ha, pa, addrRun⟩ := predecessor_step (p := 0x1faa) codeEq entry hm pm
    (op := .push descriptorBytes (by decide)) (by decide)
  obtain ⟨sub, hb, pb, subRun⟩ := predecessor_step (p := 0x1fa9) codeEq entry ha pa
    (op := .plain .sub) (by decide)
  obtain ⟨shl, hh, ph, shlRun⟩ := predecessor_step (p := 0x1fa8) codeEq entry hb pb
    (op := .plain .shl) (by decide)
  obtain ⟨exponent, he, pe, expRun⟩ := predecessor_step (p := 0x1fa6) codeEq entry hh ph
    (op := .push [0xa0] (by decide)) (by decide)
  obtain ⟨base, hbase, pbase, baseRun⟩ := predecessor_step (p := 0x1fa4) codeEq entry he pe
    (op := .push [1] (by decide)) (by decide)
  obtain ⟨one, _, _, oneRun⟩ := predecessor_step (p := 0x1fa2) codeEq entry hbase pbase
    (op := .push [1] (by decide)) (by decide)
  have first := (step_push oneRun).1
  have second := (step_push baseRun).1
  have third := (step_push expRun).1
  rw [first] at second
  rw [second] at third
  have shift := (step_binary_shift (op := .shl) rfl third shlRun).1
  have subtract := (step_binary (op := .sub) rfl shift subRun).1
  have push := (step_push addrRun).1
  rw [subtract] at push
  have masked := (step_binary (op := .and) rfl push andRun).1
  have target : gas.start.state.stack = tokenDescriptor.toU256 :: one.start.state.stack := masked
  have result := (step_gas gasRun).1
  rw [target] at result
  exact ⟨_, result⟩

/-- A child spawned at the descriptor instruction runs as the embedded descriptor and is static. -/
theorem tokenURI_spawn_recipient {F x : Frame.Run.Node} {s : Spawn}
    (codeEq : F.start.context.code = code) (entry : F.start.pc = 0)
    (noStateGas : F.start.context.block.rules.stateGas = none)
    (member : x ∈ Frame.Run.spine F.run) (site : x.start.pc = View.tokenURI.site)
    (opcode : x.start.context.code.getOp x.start.pc = some (.next (.message .staticcall)))
    (spawn : nodeSpawn x = some s) :
    s.child.message.context.recipient = tokenDescriptor ∧ s.child.message.context.isStatic = true := by
  obtain ⟨rest, operand⟩ := descriptor_operand codeEq entry member site
  obtain ⟨pending, actual⟩ := message_spawn_of_nodeSpawn opcode spawn
  have noStateGasHere : x.start.context.block.rules.stateGas = none := by
    rw [spine_context_of_mem member]
    exact noStateGas
  obtain ⟨gas, target, ii, il, oi, ol, tail, arguments⟩ :=
    staticcall_spawn_stack noStateGasHere actual
  have address : target = tokenDescriptor.toU256 :=
    (List.cons.inj (List.cons.inj (arguments.symm.trans operand)).2).1
  obtain ⟨_, static, _, recipient, _⟩ :=
    message_step_spawn_eq_of_staticcall arguments noStateGasHere actual
  rw [address] at recipient
  exact ⟨recipient, static⟩

end Blanc.Lift.UniswapV4.PositionManager.ExternalViewSites

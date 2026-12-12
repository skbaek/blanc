import Blanc.Lift.UniswapV4.PositionManager.PositionLiquidityJump
import Blanc.Lift.UniswapV4.PositionManager.PositionLiquidityPacket
import Blanc.Lift.WordBits
import Blanc.Uniswap.V4.Layout

/-! # The liquidity getter's actual static call to the pool manager -/

namespace Blanc.Lift.UniswapV4.PositionManager.ExternalViewSites

open Jaune Blanc.Chain Blanc.Lift

private def managerBytes : Bytes :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x04, 0x44, 0x4c,
   0x5d, 0xc7, 0x5c, 0xb3, 0x58, 0x38, 0x0d, 0x2e, 0x3d, 0xe0, 0x8a, 0x90]

private def steps : List ViewStep :=
  [(0x2f3d, 0x2f3c, .plain .gas),
   (0x2f3c, 0x2f3b, .plain .and),
   (0x2f3b, 0x2f1a, .push managerBytes (by decide)),
   (0x2f1a, 0x2f19, .plain .sub),
   (0x2f19, 0x2f18, .plain .shl),
   (0x2f18, 0x2f16, .push [0xa0] (by decide)),
   (0x2f16, 0x2f14, .push [1] (by decide)),
   (0x2f14, 0x2f12, .push [1] (by decide)),
   (0x2f12, 0x2f11, .plain (.dup 1)),
   (0x2f11, 0x2f10, .plain .sub)]

private theorem predecessors_checked :
    startsAllAt (tablePredecessorAt (predecessorTable steps)) 0 (starts code.data.toList 0)
      code.data.toList = true := by decide +kernel

private theorem steps_checked : checkViewSteps steps = true := by decide +kernel

private abbrev predecessor := @view_predecessor_step steps predecessors_checked steps_checked

private def markerTable : List (Nat × Nat) := [(0x2f10, 0x2f0f)]

private theorem marker_checked :
    startsAllAt (tablePredecessorAt markerTable) 0 (starts code.data.toList 0)
      code.data.toList = true := by decide +kernel

private theorem marker_not_jumpable : jumpable code 0x2f10 = false := by decide +kernel

private theorem marker_opcode : code.getOp 0x2f0f = some (.jump .jumpdest) :=
  CallSites.op_jump (by decide +kernel)

private theorem queryLength (ptr : U256) :
    ptr + Bytes.toU256 [4] + Bytes.toU256 [0x20] - ptr = Bytes.toU256 [0x24] := by
  rw [WordBits.U256.add_assoc]
  apply WordBits.U256.eq_of_encode
  rw [WordRepresentation.encode_sub, WordRepresentation.encode_add,
    BitVec.add_comm (WordRepresentation.encode ptr), BitVec.add_sub_cancel]
  rfl

private theorem liquidity_call_operands {F x : Frame.Run.Node}
    (codeEq : F.start.context.code = code) (entry : F.start.pc = 0)
    (member : x ∈ Frame.Run.spine F.run) (site : x.start.pc = 0x2f3d) :
    ∃ (ptr outSize arg : U256) (rest : List U256) (initial : Memory),
      x.start.state.stack =
        x.start.state.gasLeft.toU256 :: Blanc.V4.manager.toU256 :: ptr :: Bytes.toU256 [0x24] ::
          ptr :: outSize :: ptr :: rest ∧
      x.start.state.memory =
        (initial.write ptr.toNat liquidityQuerySelectorBytes.toU256.toBytes).write
          (ptr + Bytes.toU256 [4]).toNat arg.toBytes := by
  obtain ⟨gas, gasMem, gasPc, gasRun⟩ :=
    predecessor (p := 0x2f3c) (op := .plain .gas) codeEq entry member site (by decide)
  obtain ⟨mask, maskMem, maskPc, maskRun⟩ :=
    predecessor (p := 0x2f3b) (op := .plain .and) codeEq entry gasMem gasPc (by decide)
  obtain ⟨address, addressMem, addressPc, addressRun⟩ :=
    predecessor (p := 0x2f1a) (op := .push managerBytes (by decide)) codeEq entry maskMem maskPc (by decide)
  obtain ⟨subtract, subtractMem, subtractPc, subtractRun⟩ :=
    predecessor (p := 0x2f19) (op := .plain .sub) codeEq entry addressMem addressPc (by decide)
  obtain ⟨shift, shiftMem, shiftPc, shiftRun⟩ :=
    predecessor (p := 0x2f18) (op := .plain .shl) codeEq entry subtractMem subtractPc (by decide)
  obtain ⟨shiftCount, shiftCountMem, shiftCountPc, shiftCountRun⟩ :=
    predecessor (p := 0x2f16) (op := .push [0xa0] (by decide)) codeEq entry shiftMem shiftPc (by decide)
  obtain ⟨base, baseMem, basePc, baseRun⟩ :=
    predecessor (p := 0x2f14) (op := .push [1] (by decide)) codeEq entry shiftCountMem shiftCountPc (by decide)
  obtain ⟨one, oneMem, onePc, oneRun⟩ :=
    predecessor (p := 0x2f12) (op := .push [1] (by decide)) codeEq entry baseMem basePc (by decide)
  obtain ⟨pointer, pointerMem, pointerPc, pointerRun⟩ :=
    predecessor (p := 0x2f11) (op := .plain (.dup 1)) codeEq entry oneMem onePc (by decide)
  obtain ⟨length, lengthMem, lengthPc, lengthRun⟩ :=
    predecessor (p := 0x2f10) (op := .plain .sub) codeEq entry pointerMem pointerPc (by decide)
  obtain ⟨marker, markerMem, atMarker, markerPc, markerCode⟩ :=
    spine_predecessor_of_table CallSites.code_startClosed marker_checked (p := 0x2f0f)
      codeEq entry lengthMem lengthPc (by decide) (by decide) marker_not_jumpable
  obtain ⟨packet, packetMem, _, packetPc, _, jumpedStack, jumpedMemory⟩ :=
    liquidityQuery_pred codeEq entry markerMem markerPc
  obtain ⟨_, ptr, outSize, arg, rest, initial, packetStack, packetMemory⟩ :=
    liquidityPacket_at_jump codeEq entry packetMem packetPc
  have markerStack := (List.cons.inj (jumpedStack.symm.trans packetStack)).2
  have decoded : marker.start.context.code.getOp marker.start.pc = some (.jump .jumpdest) := by
    rw [markerCode, markerPc]
    exact marker_opcode
  obtain ⟨_, stepped, _, nextState⟩ := parentNext_jumpOp decoded atMarker
  obtain ⟨_, _, markerEffect⟩ := jumpdest_run stepped
  have startStack := markerEffect.stack_eq
  rw [nextState, markerStack] at startStack
  have startMemory := markerEffect.memory_eq
  rw [nextState, jumpedMemory, packetMemory] at startMemory
  have lengthComputed := step_binary (op := .sub) rfl startStack lengthRun
  rw [queryLength ptr] at lengthComputed
  have pointerCopied := step_dup (by rw [lengthComputed.1]; rfl) pointerRun
  rw [lengthComputed.1] at pointerCopied
  have onePushed := step_push oneRun
  rw [pointerCopied.1] at onePushed
  have basePushed := step_push baseRun
  rw [onePushed.1] at basePushed
  have countPushed := step_push shiftCountRun
  rw [basePushed.1] at countPushed
  have power := step_binary_shift (op := .shl) rfl countPushed.1 shiftRun
  have maskComputed := step_binary (op := .sub) rfl power.1 subtractRun
  have addressPushed := step_push addressRun
  rw [maskComputed.1] at addressPushed
  have targetMasked := step_binary (op := .and) rfl addressPushed.1 maskRun
  have targetWord : gas.start.state.stack =
      Blanc.V4.manager.toU256 :: ptr :: Bytes.toU256 [0x24] :: ptr :: outSize :: ptr :: rest :=
    targetMasked.1
  have gasPushed := step_gas gasRun
  rw [targetWord] at gasPushed
  refine ⟨ptr, outSize, arg, rest, initial, gasPushed.1, ?_⟩
  rw [gasPushed.2.1, targetMasked.2.1, addressPushed.2.1, maskComputed.2.1, power.2.1,
    countPushed.2.1, basePushed.2.1, onePushed.2.1, pointerCopied.2.1, lengthComputed.2.1, startMemory]

private theorem read_query_selector (initial : Memory) (ptr arg : U256) :
    calldataSelector (((initial.write ptr.toNat liquidityQuerySelectorBytes.toU256.toBytes).write
      (ptr + Bytes.toU256 [4]).toNat arg.toBytes).read ptr.toNat 36).1 =
      selector "extsload(bytes32)" := by
  let header := initial.write ptr.toNat liquidityQuerySelectorBytes.toU256.toBytes
  let offset := (ptr + Bytes.toU256 [4]).toNat
  -- Even if the word addition wraps, the second write misses the selector at the original pointer.
  have disjoint : offset + arg.toBytes.length ≤ ptr.toNat ∨ ptr.toNat + 4 ≤ offset := by
    have representable := U256.toNat_lt ptr
    unfold offset
    by_cases fits : ptr.toNat + 4 < 2 ^ 256
    · right
      rw [show Bytes.toU256 [4] = Nat.toU256 4 from rfl, U256.toNat_add_toU256_of_lt fits]
    · left
      rw [U256.length_toBytes, U256.toNat_add, show (Bytes.toU256 [4]).toNat = 4 from rfl, Nat.lowBits,
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  have headerKept := Memory.agreeOn_write_of_disjoint header offset ptr.toNat (ptr.toNat + 4)
    arg.toBytes disjoint
  have takeHeader : (((header.write offset arg.toBytes).read ptr.toNat 36).1.take 4) =
      (header.read ptr.toNat 4).1 := by
    rw [show (36 : Nat) = 4 + 32 from rfl, Memory.read_append,
      List.take_append_of_le_length (by rw [Memory.read_length]),
      List.take_of_length_le (by rw [Memory.read_length]), Memory.read_eq_of_agreeOn headerKept]
  have written := Memory.read_write_exact initial ptr.toNat liquidityQuerySelectorBytes.toU256.toBytes
  rw [U256.length_toBytes, show (32 : Nat) = 4 + 28 from rfl, Memory.read_append] at written
  change (header.read ptr.toNat 4).1 ++ (header.read (ptr.toNat + 4) 28).1 = _ at written
  have firstFour := congrArg (List.take 4) written
  rw [List.take_append_of_le_length (by rw [Memory.read_length]),
    List.take_of_length_le (by rw [Memory.read_length])] at firstFour
  change calldataSelector ((header.write offset arg.toBytes).read ptr.toNat 36).1 = _
  unfold calldataSelector
  rw [List.take_append_of_le_length (by rw [Memory.read_length]; decide), takeHeader, firstFour]
  decide +kernel

/-- The getter's spawned child is an `extsload(bytes32)` static call to the pool manager. -/
theorem positionLiquidity_spawn_query {F x : Frame.Run.Node} {s : Spawn}
    (codeEq : F.start.context.code = code) (entry : F.start.pc = 0)
    (noStateGas : F.start.context.block.rules.stateGas = none)
    (member : x ∈ Frame.Run.spine F.run) (site : x.start.pc = View.positionLiquidity.site)
    (opcode : x.start.context.code.getOp x.start.pc = some (.next (.message .staticcall)))
    (spawn : nodeSpawn x = some s) :
    s.child.message.context.recipient = Blanc.V4.manager ∧ s.child.message.context.isStatic = true ∧
      calldataSelector s.child.message.context.calldata = selector "extsload(bytes32)" := by
  obtain ⟨ptr, outSize, arg, rest, initial, operands, memory⟩ :=
    liquidity_call_operands codeEq entry member site
  obtain ⟨pending, actual⟩ := message_spawn_of_nodeSpawn opcode spawn
  have noStateGasHere : x.start.context.block.rules.stateGas = none := by
    rw [spine_context_of_mem member]
    exact noStateGas
  obtain ⟨_, static, _, recipient, data, _⟩ :=
    message_step_spawn_eq_of_staticcall operands noStateGasHere actual
  refine ⟨recipient, static, ?_⟩
  rw [data, memory]
  exact read_query_selector initial ptr arg

end Blanc.Lift.UniswapV4.PositionManager.ExternalViewSites

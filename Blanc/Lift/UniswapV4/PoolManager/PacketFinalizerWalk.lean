import Blanc.Lift.ShuffleInputs
import Blanc.Lift.WordInputs
import Blanc.Lift.UniswapV4.PoolManager.CallSites

/-! # The packet finalizer before the allocation call -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

private def sizeMask : Bytes :=
  [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
   0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0]

private def finalizerPreds : List (Nat × Nat) :=
  [(0x391a, 0x3917), (0x3917, 0x3916), (0x3916, 0x3915), (0x3915, 0x3914),
   (0x3914, 0x3913), (0x3913, 0x3912), (0x3912, 0x38f1), (0x38f1, 0x38f0),
   (0x38f0, 0x38ef)]

private theorem finalizerPreds_ok :
    startsAllAt (predOkT finalizerPreds) 0 (starts code.data.toList 0) code.data.toList = true := by
  decide +kernel

private theorem finalizerPreds_noJump :
    finalizerPreds.all (fun pair => jumpable code pair.1 == false) = true := by
  decide +kernel

private theorem finalizerBack {F x : Frame.Run.Node} (hcode : F.start.context.code = Blanc.V4.managerCode)
    (hpc : F.start.pc = 0) (hx : x ∈ Frame.Run.spine F.run) {q p : Nat} (target : x.start.pc = q)
    (nonzero : q ≠ 0) (named : finalizerPreds.lookup q = some p) :
    ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some x ∧ y.start.pc = p ∧
      y.start.context.code = Blanc.V4.managerCode := by
  obtain ⟨stem, tail, splitPreds, _⟩ := List.lookup_eq_some_iff.mp named
  have member : (q, p) ∈ finalizerPreds := by
    rw [splitPreds]
    exact List.mem_append.mpr (.inr (List.mem_cons_self ..))
  have noJump := beq_iff_eq.mp (List.all_eq_true.mp finalizerPreds_noJump (q, p) member)
  exact spine_backT finalizerPreds_ok hcode hpc hx target nonzero ⟨named, noJump⟩

private theorem finalizerStep {x y : Frame.Run.Node} {p : Nat}
    (next : x.parentNext = some y) (ctx : x.start.context.code = Blanc.V4.managerCode) (pc : x.start.pc = p)
    (op : NextOp) (checked : nextAtD decT p op = true) :
    NextOp.Run x.start.context x.start.state op y.start.state :=
  run_of_parentNext next ctx (by rw [pc]; exact checked)

/-- After the bytes encoder returns, the packet finalizer writes the size and
passes the packet pointer, allocation size and continuation to the allocator. -/
theorem packetFinalizer_allocation {F caller allocation : Frame.Run.Node}
    (hcode : F.start.context.code = Blanc.V4.managerCode) (hpc : F.start.pc = 0)
    (hc : caller ∈ Frame.Run.spine F.run) (callerPc : caller.start.pc = 0x391a)
    (entered : caller.parentNext = some allocation) :
    ∃ encoded ∈ Frame.Run.spine F.run, encoded.start.pc = 0x38ef ∧
      ∃ (finish base ret data : U256) (rest : List U256),
        encoded.start.state.stack = finish :: base :: ret :: data :: rest ∧
        allocation.start.state.stack = data :: (finish - base) :: ret :: data :: rest ∧
        allocation.start.state.memory = encoded.start.state.memory.write data.toNat
          (finish - base + Nat.toU256 (2 ^ 256 - 32)).toBytes := by
  obtain ⟨pushDest, destMem, destNext, destPc, destCode⟩ :=
    finalizerBack hcode hpc hc callerPc (p := 0x3917) (by decide) (by decide)
  obtain ⟨dupData, dataMem, dataNext, dataPc, dataCode⟩ :=
    finalizerBack hcode hpc destMem destPc (p := 0x3916) (by decide) (by decide)
  obtain ⟨store, storeMem, storeNext, storePc, storeCode⟩ :=
    finalizerBack hcode hpc dataMem dataPc (p := 0x3915) (by decide) (by decide)
  obtain ⟨dupPos, posMem, posNext, posPc, posCode⟩ :=
    finalizerBack hcode hpc storeMem storePc (p := 0x3914) (by decide) (by decide)
  obtain ⟨addSize, addMem, addNext, addPc, addCode⟩ :=
    finalizerBack hcode hpc posMem posPc (p := 0x3913) (by decide) (by decide)
  obtain ⟨dupSize, sizeMem, sizeNext, sizePc, sizeCode⟩ :=
    finalizerBack hcode hpc addMem addPc (p := 0x3912) (by decide) (by decide)
  obtain ⟨pushMask, maskMem, maskNext, maskPc, maskCode⟩ :=
    finalizerBack hcode hpc sizeMem sizePc (p := 0x38f1) (by decide) (by decide)
  obtain ⟨subBase, subMem, subNext, subPc, subCode⟩ :=
    finalizerBack hcode hpc maskMem maskPc (p := 0x38f0) (by decide) (by decide)
  obtain ⟨encoded, encMem, encNext, encPc, encCode⟩ :=
    finalizerBack hcode hpc subMem subPc (p := 0x38ef) (by decide) (by decide)
  refine ⟨encoded, encMem, encPc, ?_⟩
  obtain ⟨_, enter, _, encState⟩ := parentNext_jumpOp
    (by rw [encCode, encPc, ← code_eq_managerCode]; exact op_jump (j := .jumpdest) (by decide +kernel)) encNext
  have encEffect := (jumpdest_run enter).2.2
  have subEntry : subBase.start.state.stack = encoded.start.state.stack := by
    rw [← encState, encEffect.stack_eq]
  have subMemory : subBase.start.state.memory = encoded.start.state.memory := by
    rw [← encState, encEffect.memory_eq]
  have subRun := finalizerStep subNext subCode subPc (.plain .sub) (by decide +kernel)
  obtain ⟨finish, base, tail, subStack⟩ := step_binary_inputs (by rfl) subRun
  let sz := finish - base
  have subEffect := step_binary (by rfl) subStack subRun
  have maskStack : pushMask.start.state.stack = sz :: tail := subEffect.1
  have maskEffect := step_push
    (finalizerStep maskNext maskCode maskPc (.push sizeMask (by decide)) (by decide +kernel))
  have sizeStack : dupSize.start.state.stack = sizeMask.toU256 :: sz :: tail := by
    rw [maskEffect.1, maskStack]
  have sizeEffect := step_dup (by rw [sizeStack]; rfl)
    (finalizerStep sizeNext sizeCode sizePc (.plain (.dup 1)) (by decide +kernel))
  have addStack : addSize.start.state.stack = sz :: sizeMask.toU256 :: sz :: tail := by
    rw [sizeEffect.1, sizeStack]
  have addEffect := step_binary (by rfl) addStack
    (finalizerStep addNext addCode addPc (.plain .add) (by decide +kernel))
  have posStack : dupPos.start.state.stack = (sz + sizeMask.toU256) :: sz :: tail := addEffect.1
  have posRun := finalizerStep posNext posCode posPc (.plain (.dup 3)) (by decide +kernel)
  obtain ⟨data, readData⟩ := step_dup_input posRun
  rw [posStack] at readData
  change tail[1]? = some data at readData
  obtain ⟨ret, rest, rfl⟩ : ∃ ret rest, tail = ret :: data :: rest := by
    cases tail with
    | nil => simp only [List.getElem?_nil, reduceCtorEq] at readData
    | cons ret afterRet =>
      cases afterRet with
      | nil => simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at readData
      | cons word rest =>
        change some word = some data at readData
        cases readData
        exact ⟨ret, rest, rfl⟩
  have posEffect := step_dup (by rw [posStack]; rfl) posRun
  have storeStack : store.start.state.stack = data :: (sz + sizeMask.toU256) :: sz :: ret :: data :: rest := by
    rw [posEffect.1, posStack]
  have write := step_mstore storeStack
    (finalizerStep storeNext storeCode storePc (.plain .mstore) (by decide +kernel))
  have dupEffect := step_dup (by rw [write.1]; rfl)
    (finalizerStep dataNext dataCode dataPc (.plain (.dup 2)) (by decide +kernel))
  have allocatorArgs : pushDest.start.state.stack = data :: sz :: ret :: data :: rest := by
    rw [dupEffect.1, write.1]
  have push := step_push
    (finalizerStep destNext destCode destPc (.push [0x2e, 0x2e] (by decide)) (by decide +kernel))
  have callerStack : caller.start.state.stack =
      Bytes.toU256 [0x2e, 0x2e] :: data :: sz :: ret :: data :: rest := by
    rw [push.1, allocatorArgs]
  have callerCode := congrArg CallContext.code (spine_context_of_mem hc)
  obtain ⟨_, jump, _, state⟩ := parentNext_jumpOp
    (by rw [callerCode, hcode, callerPc, ← code_eq_managerCode]; exact op_jump (j := .jump) (by decide +kernel)) entered
  obtain ⟨_, _, call⟩ := jump_run callerStack jump
  have out := call.stack_eq
  rw [callerStack, state] at out
  refine ⟨finish, base, ret, data, rest, subEntry.symm.trans subStack, (List.cons.inj out).2.symm, ?_⟩
  rw [← state, call.memory_eq, push.2.1, dupEffect.2.1, write.2.1,
    posEffect.2.1, addEffect.2.1, sizeEffect.2.1, maskEffect.2.1, subEffect.2.1, subMemory]
  have mask : sizeMask.toU256 = Nat.toU256 (2 ^ 256 - 32) := by decide
  rw [mask]

end Blanc.Lift.UniswapV4.PoolManager

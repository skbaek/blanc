import Blanc.Lift.UniswapV4.PoolManager.BeforeSwapAllocatorIn
import Blanc.Lift.UniswapV4.PoolManager.BeforeSwapAllocatorWrite

/-! # The successful path of the PoolManager's packet allocator -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

private def roundMask : Bytes :=
  [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
   0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0]

private def maxAlloc : Bytes := [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]

private def allocatorPreds : List (Nat × Nat) :=
  [(0x2e6b, 0x2e6a),
   (0x2e6a, 0x2e67),
   (0x2e67, 0x2e66),
   (0x2e66, 0x2e65),
   (0x2e65, 0x2e64),
   (0x2e64, 0x2e5b),
   (0x2e5b, 0x2e5a),
   (0x2e5a, 0x2e59),
   (0x2e59, 0x2e58),
   (0x2e58, 0x2e57),
   (0x2e57, 0x2e56),
   (0x2e56, 0x2e55),
   (0x2e55, 0x2e54),
   (0x2e54, 0x2e53),
   (0x2e53, 0x2e32),
   (0x2e32, 0x2e30),
   (0x2e30, 0x2e2f),
   (0x2e2f, 0x2e2e)]

private theorem allocatorPreds_ok :
    startsAllAt (predOkT allocatorPreds) 0 (starts code.data.toList 0) code.data.toList = true := by
  decide +kernel

private theorem allocatorPreds_noJump :
    allocatorPreds.all (fun pair => jumpable code pair.1 == false) = true := by
  decide +kernel

private theorem allocatorBack {F x : Frame.Run.Node}
    (hcode : F.start.context.code = Blanc.V4.managerCode) (hpc : F.start.pc = 0)
    (hx : x ∈ Frame.Run.spine F.run) {q : Nat} (hq : x.start.pc = q)
    (p : Nat) (hne : q ≠ 0) (hlookup : allocatorPreds.lookup q = some p) :
    ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some x ∧ y.start.pc = p ∧
      y.start.context.code = Blanc.V4.managerCode := by
  obtain ⟨stem, tail, splitPreds, _⟩ := List.lookup_eq_some_iff.mp hlookup
  have member : (q, p) ∈ allocatorPreds := by
    rw [splitPreds]
    exact List.mem_append.mpr (.inr (List.mem_cons_self ..))
  have noJump := beq_iff_eq.mp (List.all_eq_true.mp allocatorPreds_noJump (q, p) member)
  exact spine_backT allocatorPreds_ok hcode hpc hx hq hne ⟨hlookup, noJump⟩

private theorem allocatorStep {x y : Frame.Run.Node} {p : Nat}
    (next : x.parentNext = some y) (ctx : x.start.context.code = Blanc.V4.managerCode) (pc : x.start.pc = p)
    (op : NextOp) (checked : nextAtD decT p op = true) :
    NextOp.Run x.start.context x.start.state op y.start.state :=
  run_of_parentNext next ctx (by rw [pc]; exact checked)

/-- The allocator's return consumes its allocation arguments and updates only the
free-memory word. The statement uses the actual prefix up to the return. -/
theorem packetAllocator_return_state {F returned : Frame.Run.Node}
    (hcode : F.start.context.code = Blanc.V4.managerCode) (hpc : F.start.pc = 0)
    (hr : returned ∈ Frame.Run.spine F.run) (hreturned : returned.start.pc = 0x2e6e) :
    ∃ entry ∈ Frame.Run.spine F.run, entry.start.pc = 0x2e2e ∧
      ∃ (ptr size : U256) (rest : List U256),
        entry.start.state.stack = ptr :: size :: rest ∧
        returned.start.state.stack = rest ∧
        returned.start.state.memory =
            entry.start.state.memory.write 64
              (ptr + ((size + 0x1f) &&& Nat.toU256 (2 ^ 256 - 32))).toBytes := by
  obtain ⟨before, beforeMem, beforePc, write⟩ := packetAllocator_return_write hcode hpc hr hreturned
  obtain ⟨branch, branchMem, branchNext, branchPc, branchCode⟩ :=
    allocatorBack hcode hpc beforeMem beforePc 0x2e6a (by decide) (by decide)
  obtain ⟨pushPanic, pushPanicMem, pushPanicNext, pushPanicPc, pushPanicCode⟩ :=
    allocatorBack hcode hpc branchMem branchPc 0x2e67 (by decide) (by decide)
  obtain ⟨combine, combineMem, combineNext, combinePc, combineCode⟩ :=
    allocatorBack hcode hpc pushPanicMem pushPanicPc 0x2e66 (by decide) (by decide)
  obtain ⟨checkMax, checkMaxMem, checkMaxNext, checkMaxPc, checkMaxCode⟩ :=
    allocatorBack hcode hpc combineMem combinePc 0x2e65 (by decide) (by decide)
  obtain ⟨dupCheck, dupCheckMem, dupCheckNext, dupCheckPc, dupCheckCode⟩ :=
    allocatorBack hcode hpc checkMaxMem checkMaxPc 0x2e64 (by decide) (by decide)
  obtain ⟨pushMax, pushMaxMem, pushMaxNext, pushMaxPc, pushMaxCode⟩ :=
    allocatorBack hcode hpc dupCheckMem dupCheckPc 0x2e5b (by decide) (by decide)
  obtain ⟨checkWrap, checkWrapMem, checkWrapNext, checkWrapPc, checkWrapCode⟩ :=
    allocatorBack hcode hpc pushMaxMem pushMaxPc 0x2e5a (by decide) (by decide)
  obtain ⟨dupNext, dupNextMem, dupNextNext, dupNextPc, dupNextCode⟩ :=
    allocatorBack hcode hpc checkWrapMem checkWrapPc 0x2e59 (by decide) (by decide)
  obtain ⟨swapStart, swapStartMem, swapStartNext, swapStartPc, swapStartCode⟩ :=
    allocatorBack hcode hpc dupNextMem dupNextPc 0x2e58 (by decide) (by decide)
  obtain ⟨advance, advanceMem, advanceNext, advancePc, advanceCode⟩ :=
    allocatorBack hcode hpc swapStartMem swapStartPc 0x2e57 (by decide) (by decide)
  obtain ⟨dupStart, dupStartMem, dupStartNext, dupStartPc, dupStartCode⟩ :=
    allocatorBack hcode hpc advanceMem advancePc 0x2e56 (by decide) (by decide)
  obtain ⟨roundSize, roundSizeMem, roundSizeNext, roundSizePc, roundSizeCode⟩ :=
    allocatorBack hcode hpc dupStartMem dupStartPc 0x2e55 (by decide) (by decide)
  obtain ⟨roundUp, roundUpMem, roundUpNext, roundUpPc, roundUpCode⟩ :=
    allocatorBack hcode hpc roundSizeMem roundSizePc 0x2e54 (by decide) (by decide)
  obtain ⟨swapRound, swapRoundMem, swapRoundNext, swapRoundPc, swapRoundCode⟩ :=
    allocatorBack hcode hpc roundUpMem roundUpPc 0x2e53 (by decide) (by decide)
  obtain ⟨pushMask, pushMaskMem, pushMaskNext, pushMaskPc, pushMaskCode⟩ :=
    allocatorBack hcode hpc swapRoundMem swapRoundPc 0x2e32 (by decide) (by decide)
  obtain ⟨pushRound, pushRoundMem, pushRoundNext, pushRoundPc, pushRoundCode⟩ :=
    allocatorBack hcode hpc pushMaskMem pushMaskPc 0x2e30 (by decide) (by decide)
  obtain ⟨swapSize, swapSizeMem, swapSizeNext, swapSizePc, swapSizeCode⟩ :=
    allocatorBack hcode hpc pushRoundMem pushRoundPc 0x2e2f (by decide) (by decide)
  obtain ⟨start, startMem, startNext, startPc, startCode⟩ :=
    allocatorBack hcode hpc swapSizeMem swapSizePc 0x2e2e (by decide) (by decide)
  refine ⟨start, startMem, startPc, ?_⟩
  obtain ⟨_, atStart, _, startState⟩ := parentNext_jumpOp
    (by rw [startCode, startPc, ← code_eq_managerCode]; exact op_jump (j := .jumpdest) (by decide +kernel)) startNext
  have startEffect := (jumpdest_run atStart).2.2
  have firstSwap := allocatorStep swapSizeNext swapSizeCode swapSizePc (.plain (.swap 0)) (by decide +kernel)
  obtain ⟨ptr, size, rest, startStack⟩ := step_swap0_inputs firstSwap
  have input : start.start.state.stack = ptr :: size :: rest := by
    rw [← startEffect.stack_eq, startState]
    exact startStack
  let rounded := (size + Bytes.toU256 [0x1f]) &&& roundMask.toU256
  let newPtr := ptr + rounded
  let wraps := newPtr.ltCheck ptr
  let tooLarge := newPtr.gtCheck maxAlloc.toU256
  have startMemory : swapSize.start.state.memory = start.start.state.memory := by
    rw [← startState, startEffect.memory_eq]
  have swapSizeEffect := step_swap startStack rfl firstSwap
  have swapSizeStack : pushRound.start.state.stack = size :: ptr :: rest := swapSizeEffect.1
  have pushRoundEffect := step_push
    (allocatorStep pushRoundNext pushRoundCode pushRoundPc (.push [0x1f] (by decide)) (by decide +kernel))
  have pushRoundStack : pushMask.start.state.stack = Bytes.toU256 [0x1f] :: size :: ptr :: rest := by rw [pushRoundEffect.1, swapSizeStack]
  have pushMaskEffect := step_push
    (allocatorStep pushMaskNext pushMaskCode pushMaskPc (.push roundMask (by decide)) (by decide +kernel))
  have pushMaskStack : swapRound.start.state.stack = roundMask.toU256 :: Bytes.toU256 [0x1f] :: size :: ptr :: rest := by rw [pushMaskEffect.1, pushRoundStack]
  have swapRoundEffect := step_swap pushMaskStack rfl
    (allocatorStep swapRoundNext swapRoundCode swapRoundPc (.plain (.swap 1)) (by decide +kernel))
  have swapRoundStack : roundUp.start.state.stack = size :: Bytes.toU256 [0x1f] :: roundMask.toU256 :: ptr :: rest := swapRoundEffect.1
  have roundUpEffect := step_binary (by rfl) swapRoundStack
    (allocatorStep roundUpNext roundUpCode roundUpPc (.plain .add) (by decide +kernel))
  have roundUpStack : roundSize.start.state.stack = (size + Bytes.toU256 [0x1f]) :: roundMask.toU256 :: ptr :: rest := roundUpEffect.1
  have roundSizeEffect := step_binary (by rfl) roundUpStack
    (allocatorStep roundSizeNext roundSizeCode roundSizePc (.plain .and) (by decide +kernel))
  have roundSizeStack : dupStart.start.state.stack = rounded :: ptr :: rest := roundSizeEffect.1
  have dupStartEffect := step_dup (by rw [roundSizeStack]; rfl)
    (allocatorStep dupStartNext dupStartCode dupStartPc (.plain (.dup 1)) (by decide +kernel))
  have dupStartStack : advance.start.state.stack = ptr :: rounded :: ptr :: rest := by rw [dupStartEffect.1, roundSizeStack]
  have advanceEffect := step_binary (by rfl) dupStartStack
    (allocatorStep advanceNext advanceCode advancePc (.plain .add) (by decide +kernel))
  have advanceStack : swapStart.start.state.stack = newPtr :: ptr :: rest := advanceEffect.1
  have swapStartEffect := step_swap advanceStack rfl
    (allocatorStep swapStartNext swapStartCode swapStartPc (.plain (.swap 0)) (by decide +kernel))
  have swapStartStack : dupNext.start.state.stack = ptr :: newPtr :: rest := swapStartEffect.1
  have dupNextEffect := step_dup (by rw [swapStartStack]; rfl)
    (allocatorStep dupNextNext dupNextCode dupNextPc (.plain (.dup 1)) (by decide +kernel))
  have dupNextStack : checkWrap.start.state.stack = newPtr :: ptr :: newPtr :: rest := by rw [dupNextEffect.1, swapStartStack]
  have checkWrapEffect := step_binary (by rfl) dupNextStack
    (allocatorStep checkWrapNext checkWrapCode checkWrapPc (.plain .lt) (by decide +kernel))
  have checkWrapStack : pushMax.start.state.stack = wraps :: newPtr :: rest := checkWrapEffect.1
  have pushMaxEffect := step_push
    (allocatorStep pushMaxNext pushMaxCode pushMaxPc (.push maxAlloc (by decide)) (by decide +kernel))
  have pushMaxStack : dupCheck.start.state.stack = maxAlloc.toU256 :: wraps :: newPtr :: rest := by rw [pushMaxEffect.1, checkWrapStack]
  have dupCheckEffect := step_dup (by rw [pushMaxStack]; rfl)
    (allocatorStep dupCheckNext dupCheckCode dupCheckPc (.plain (.dup 2)) (by decide +kernel))
  have dupCheckStack : checkMax.start.state.stack = newPtr :: maxAlloc.toU256 :: wraps :: newPtr :: rest := by rw [dupCheckEffect.1, pushMaxStack]
  have checkMaxEffect := step_binary (by rfl) dupCheckStack
    (allocatorStep checkMaxNext checkMaxCode checkMaxPc (.plain .gt) (by decide +kernel))
  have checkMaxStack : combine.start.state.stack = tooLarge :: wraps :: newPtr :: rest := checkMaxEffect.1
  have combineEffect := step_binary (by rfl) checkMaxStack
    (allocatorStep combineNext combineCode combinePc (.plain .or) (by decide +kernel))
  have combineStack : pushPanic.start.state.stack = (tooLarge ||| wraps) :: newPtr :: rest := combineEffect.1
  have pushPanicEffect := step_push
    (allocatorStep pushPanicNext pushPanicCode pushPanicPc (.push [0x1e, 0xb1] (by decide)) (by decide +kernel))
  have pushPanicStack : branch.start.state.stack = Bytes.toU256 [0x1e, 0xb1] :: (tooLarge ||| wraps) :: newPtr :: rest := by rw [pushPanicEffect.1, combineStack]
  obtain ⟨_, atBranch, _, branchState⟩ := parentNext_jumpOp
    (by rw [branchCode, branchPc, ← code_eq_managerCode]; exact op_jump (j := .jumpi) (by decide +kernel)) branchNext
  have branchEffect := (jumpi_run pushPanicStack atBranch).2.2
  have atWrite : before.start.state.stack = newPtr :: rest := by
    have top := branchEffect.stack_eq
    rw [pushPanicStack, branchState] at top
    exact (List.cons.inj (List.cons.inj top).2).2.symm
  have atWriteMemory : before.start.state.memory = start.start.state.memory := by
    rw [← branchState, branchEffect.memory_eq]
    rw [pushPanicEffect.2.1, combineEffect.2.1, checkMaxEffect.2.1, dupCheckEffect.2.1]
    rw [pushMaxEffect.2.1, checkWrapEffect.2.1, dupNextEffect.2.1, swapStartEffect.2.1]
    rw [advanceEffect.2.1, dupStartEffect.2.1, roundSizeEffect.2.1, roundUpEffect.2.1]
    rw [swapRoundEffect.2.1, pushMaskEffect.2.1, pushRoundEffect.2.1, swapSizeEffect.2.1, startMemory]
  obtain ⟨returnedStack, memory⟩ := write newPtr rest atWrite
  have offset : Bytes.toU256 [0x1f] = (0x1f : U256) := by decide
  have mask : roundMask.toU256 = Nat.toU256 (2 ^ 256 - 32) := by decide
  refine ⟨ptr, size, rest, input, returnedStack, ?_⟩
  rw [memory, atWriteMemory]
  dsimp only [newPtr, rounded]
  rw [offset, mask]

/-- At the beforeSwap hook helper, the allocator's packet remains intact apart
from the update to the free-memory word. -/
theorem beforeSwap_helper_fromAllocation {F caller entry : Frame.Run.Node}
    (hcode : F.start.context.code = Blanc.V4.managerCode) (hpc : F.start.pc = 0)
    (hc : caller ∈ Frame.Run.spine F.run) (hcaller : caller.start.pc = 0x3c65)
    (hentry : caller.parentNext = some entry) :
    ∃ allocation ∈ Frame.Run.spine F.run, allocation.start.pc = 0x2e2e ∧
      ∃ finalizer ∈ Frame.Run.spine F.run, finalizer.parentNext = some allocation ∧
        finalizer.start.pc = 0x391a ∧
        ∃ (ptr size allocRet data hookRet target : U256) (rest : List U256),
          allocation.start.state.stack = ptr :: size :: allocRet :: data :: hookRet :: target :: rest ∧
          allocRet.toNat = 0x3c60 ∧
          entry.start.state.stack = target :: data :: hookRet :: target :: rest ∧
          entry.start.state.memory = allocation.start.state.memory.write 64
            (ptr + ((size + 0x1f) &&& Nat.toU256 (2 ^ 256 - 32))).toBytes := by
  obtain ⟨returned, retMem, retPc, allocRet, data, hookRet, target, rest, stackRet, retWord, result, forwarded⟩ :=
    beforeSwap_helper_fromAllocator hcode hpc hc hcaller hentry
  obtain ⟨allocation, allocMem, allocPc, ptr, size, tail, allocInput, allocOutput, memory⟩ :=
    packetAllocator_return_state hcode hpc retMem retPc
  have input : allocation.start.state.stack = ptr :: size :: allocRet :: data :: hookRet :: target :: rest := by
    rw [allocInput, ← allocOutput, stackRet]
  have code' : F.start.context.code = code := by rw [hcode, code_eq_managerCode]
  obtain ⟨finalizer, finMem, finNext, finPc⟩ :=
    beforeSwap_allocator_fromFinalizer code' hpc allocMem allocPc input retWord
  exact ⟨allocation, allocMem, allocPc, finalizer, finMem, finNext, finPc,
    ptr, size, allocRet, data, hookRet, target, rest, input, retWord, result, forwarded.trans memory⟩

end Blanc.Lift.UniswapV4.PoolManager

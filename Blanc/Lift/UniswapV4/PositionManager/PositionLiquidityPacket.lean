import Blanc.Lift.UniswapV4.PositionManager.ExternalViewSites

/-! # The liquidity getter's ABI packet before the internal jump -/

namespace Blanc.Lift.UniswapV4.PositionManager.ExternalViewSites

open Jaune Blanc.Chain Blanc.Lift

/-- ABI selector word placed at the head of the pool manager's liquidity query. -/
def liquidityQuerySelectorBytes : Bytes := [0x1e, 0x2e, 0xae, 0xaf] ++ List.replicate 28 0

private def steps : List ViewStep :=
  [(0x2f0e, 0x2f0d, .plain .mstore),
   (0x2f0d, 0x2f0c, .plain (.swap 2)),
   (0x2f0c, 0x2f0b, .plain .add),
   (0x2f0b, 0x2f0a, .plain (.dup 3)),
   (0x2f0a, 0x2f08, .push [0x20] (by decide)),
   (0x2f08, 0x2f07, .plain (.swap 0)),
   (0x2f07, 0x2f06, .plain (.swap 1)),
   (0x2f06, 0x2f05, .plain .add),
   (0x2f05, 0x2f04, .plain (.dup 3)),
   (0x2f04, 0x2f02, .push [4] (by decide)),
   (0x2f02, 0x2f01, .plain .mstore),
   (0x2f01, 0x2f00, .plain (.dup 3)),
   (0x2f00, 0x2edf, .push liquidityQuerySelectorBytes (by decide)),
   (0x2edf, 0x2ede, .plain (.swap 2)),
   (0x2ede, 0x2edd, .plain (.dup 1)),
   (0x2edd, 0x2edc, .plain (.swap 3)),
   (0x2edc, 0x2edb, .plain (.dup 0))]

private theorem predecessors_checked :
    startsAllAt (tablePredecessorAt (predecessorTable steps)) 0 (starts code.data.toList 0)
      code.data.toList = true := by decide +kernel

private theorem steps_checked : checkViewSteps steps = true := by decide +kernel

private abbrev predecessor := @view_predecessor_step steps predecessors_checked steps_checked

/-- The two stores prepare a selector followed by an argument. The terminal jump leaves the
input pointer and its end on the stack. -/
theorem liquidityPacket_at_jump {F x : Frame.Run.Node}
    (codeEq : F.start.context.code = code) (entry : F.start.pc = 0)
    (member : x ∈ Frame.Run.spine F.run) (site : x.start.pc = 0x2f0e) :
    ∃ (target ptr outSize arg : U256) (rest : List U256) (initial : Memory),
      x.start.state.stack =
        target :: (ptr + Bytes.toU256 [4] + Bytes.toU256 [0x20]) :: ptr :: ptr :: outSize :: ptr :: rest ∧
      x.start.state.memory =
        (initial.write ptr.toNat liquidityQuerySelectorBytes.toU256.toBytes).write
          (ptr + Bytes.toU256 [4]).toNat arg.toBytes := by
  obtain ⟨argumentStore, argumentStoreMem, argumentStorePc, argumentStoreRun⟩ :=
    predecessor (p := 0x2f0d) (op := .plain .mstore) codeEq entry member site (by decide)
  obtain ⟨putEnd, putEndMem, putEndPc, putEndRun⟩ :=
    predecessor (p := 0x2f0c) (op := .plain (.swap 2)) codeEq entry argumentStoreMem argumentStorePc (by decide)
  obtain ⟨computeEnd, computeEndMem, computeEndPc, computeEndRun⟩ :=
    predecessor (p := 0x2f0b) (op := .plain .add) codeEq entry putEndMem putEndPc (by decide)
  obtain ⟨copyArgPtr, copyArgPtrMem, copyArgPtrPc, copyArgPtrRun⟩ :=
    predecessor (p := 0x2f0a) (op := .plain (.dup 3)) codeEq entry computeEndMem computeEndPc (by decide)
  obtain ⟨argumentWidth, argumentWidthMem, argumentWidthPc, argumentWidthRun⟩ :=
    predecessor (p := 0x2f08) (op := .push [0x20] (by decide)) codeEq entry copyArgPtrMem copyArgPtrPc (by decide)
  obtain ⟨restoreArg, restoreArgMem, restoreArgPc, restoreArgRun⟩ :=
    predecessor (p := 0x2f07) (op := .plain (.swap 0)) codeEq entry argumentWidthMem argumentWidthPc (by decide)
  obtain ⟨saveArgPtr, saveArgPtrMem, saveArgPtrPc, saveArgPtrRun⟩ :=
    predecessor (p := 0x2f06) (op := .plain (.swap 1)) codeEq entry restoreArgMem restoreArgPc (by decide)
  obtain ⟨computeArgPtr, computeArgPtrMem, computeArgPtrPc, computeArgPtrRun⟩ :=
    predecessor (p := 0x2f05) (op := .plain .add) codeEq entry saveArgPtrMem saveArgPtrPc (by decide)
  obtain ⟨copyPtr, copyPtrMem, copyPtrPc, copyPtrRun⟩ :=
    predecessor (p := 0x2f04) (op := .plain (.dup 3)) codeEq entry computeArgPtrMem computeArgPtrPc (by decide)
  obtain ⟨selectorWidth, selectorWidthMem, selectorWidthPc, selectorWidthRun⟩ :=
    predecessor (p := 0x2f02) (op := .push [4] (by decide)) codeEq entry copyPtrMem copyPtrPc (by decide)
  obtain ⟨selectorStore, selectorStoreMem, selectorStorePc, selectorStoreRun⟩ :=
    predecessor (p := 0x2f01) (op := .plain .mstore) codeEq entry selectorWidthMem selectorWidthPc (by decide)
  obtain ⟨selectorPtr, selectorPtrMem, selectorPtrPc, selectorPtrRun⟩ :=
    predecessor (p := 0x2f00) (op := .plain (.dup 3)) codeEq entry selectorStoreMem selectorStorePc (by decide)
  obtain ⟨selectorPush, selectorPushMem, selectorPushPc, selectorPushRun⟩ :=
    predecessor (p := 0x2edf) (op := .push liquidityQuerySelectorBytes (by decide)) codeEq entry selectorPtrMem selectorPtrPc (by decide)
  obtain ⟨putArg, putArgMem, putArgPc, putArgRun⟩ :=
    predecessor (p := 0x2ede) (op := .plain (.swap 2)) codeEq entry selectorPushMem selectorPushPc (by decide)
  obtain ⟨keepPtr, keepPtrMem, keepPtrPc, keepPtrRun⟩ :=
    predecessor (p := 0x2edd) (op := .plain (.dup 1)) codeEq entry putArgMem putArgPc (by decide)
  obtain ⟨takeReturn, takeReturnMem, takeReturnPc, takeReturnRun⟩ :=
    predecessor (p := 0x2edc) (op := .plain (.swap 3)) codeEq entry keepPtrMem keepPtrPc (by decide)
  obtain ⟨_, _, _, duplicatePtrRun⟩ :=
    predecessor (p := 0x2edb) (op := .plain (.dup 0)) codeEq entry takeReturnMem takeReturnPc (by decide)
  obtain ⟨ptr, onTop⟩ := dup_run_word duplicatePtrRun
  have duplicated := (step_dup onTop duplicatePtrRun).1
  obtain ⟨top, words, ret, beforeSwap, returnIndex⟩ := swap_run_words takeReturnRun
  have equal := List.cons.inj (beforeSwap.symm.trans duplicated)
  rw [← equal.2] at onTop
  have depth := (List.getElem?_eq_some_iff.mp returnIndex).1
  rcases words with _ | ⟨head, _ | ⟨arg, _ | ⟨outSize, _ | ⟨saved, tail⟩⟩⟩⟩
  all_goals try (simp only [List.length_nil, List.length_cons] at depth; omega)
  have headEq : head = ptr := Option.some.inj onTop
  have topEq := equal.1
  have savedEq : saved = ret := Option.some.inj returnIndex
  subst head
  subst top
  subst saved
  have returnTaken := step_swap beforeSwap (by rfl) takeReturnRun
  have ptrSaved := step_dup (by rw [returnTaken.1]; rfl) keepPtrRun
  rw [returnTaken.1] at ptrSaved
  have argumentReady := step_swap ptrSaved.1 (by rfl) putArgRun
  have selectorPushed := step_push selectorPushRun
  rw [argumentReady.1] at selectorPushed
  have selectorAddress := step_dup (by rw [selectorPushed.1]; rfl) selectorPtrRun
  rw [selectorPushed.1] at selectorAddress
  have writeSelector := step_mstore selectorAddress.1 selectorStoreRun
  have widthPushed := step_push selectorWidthRun
  rw [writeSelector.1] at widthPushed
  have ptrCopied := step_dup (by rw [widthPushed.1]; rfl) copyPtrRun
  rw [widthPushed.1] at ptrCopied
  have argumentAddress := step_binary (op := .add) rfl ptrCopied.1 computeArgPtrRun
  have addressSaved := step_swap argumentAddress.1 (by rfl) saveArgPtrRun
  have argumentRestored := step_swap addressSaved.1 (by rfl) restoreArgRun
  have argumentWidthPushed := step_push argumentWidthRun
  rw [argumentRestored.1] at argumentWidthPushed
  have addressCopied := step_dup (by rw [argumentWidthPushed.1]; rfl) copyArgPtrRun
  rw [argumentWidthPushed.1] at addressCopied
  have endComputed := step_binary (op := .add) rfl addressCopied.1 computeEndRun
  have endPlaced := step_swap endComputed.1 (by rfl) putEndRun
  have writeArgument := step_mstore endPlaced.1 argumentStoreRun
  refine ⟨ret, ptr, outSize, arg, tail, selectorStore.start.state.memory, ?_, ?_⟩
  · exact writeArgument.1
  · rw [writeArgument.2.1, endPlaced.2.1, endComputed.2.1, addressCopied.2.1,
      argumentWidthPushed.2.1, argumentRestored.2.1, addressSaved.2.1,
      argumentAddress.2.1, ptrCopied.2.1, widthPushed.2.1, writeSelector.2.1]

end Blanc.Lift.UniswapV4.PositionManager.ExternalViewSites

import Blanc.Lift.UniswapV4.PositionManager.ExternalViewSites

/-! # The masked Permit2 literal at the two forwarders' masking points

Both forwarders push the immutable Permit2 address and mask it to 160 bits. The instructions
before `0xdea` (single) and `0x3c5` (batch) are straight-line, so the masked word on top of the
stack there is the literal.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.Permit2

open Jaune Blanc.Lift Blanc.Chain
open ExternalViewSites (ViewStep predecessorTable checkViewSteps view_predecessor_step)

/-- The Permit2 address embedded in the deployed position manager. -/
def permit2Address : Address := 0x000000000022d473030f116ddee9f6b43ac78ba3

private def permit2Bytes : Bytes :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x22,
   0xd4, 0x73, 0x03, 0x0f, 0x11, 0x6d, 0xde, 0xe9, 0xf6, 0xb4, 0x3a, 0xc7, 0x8b, 0xa3]

private def steps : List ViewStep :=
  [(0xdea, 0xde9, .plain .and),
   (0xde9, 0xdc8, .push permit2Bytes (by decide)),
   (0xdc8, 0xdc7, .plain .sub),
   (0xdc7, 0xdc6, .plain .shl),
   (0xdc6, 0xdc4, .push [0xa0] (by decide)),
   (0xdc4, 0xdc2, .push [1] (by decide)),
   (0xdc2, 0xdc0, .push [1] (by decide)),
   (0x3c5, 0x3c4, .plain .and),
   (0x3c4, 0x3c3, .plain .sub),
   (0x3c3, 0x3c2, .plain .shl),
   (0x3c2, 0x3c0, .push [0xa0] (by decide)),
   (0x3c0, 0x3be, .push [1] (by decide)),
   (0x3be, 0x3bc, .push [1] (by decide)),
   (0x3bc, 0x39b, .push permit2Bytes (by decide))]

private theorem predecessors_checked :
    startsAllAt (tablePredecessorAt (predecessorTable steps)) 0 (starts code.data.toList 0)
      code.data.toList = true := by decide +kernel

private theorem steps_checked : checkViewSteps steps = true := by decide +kernel

private abbrev predecessor := @view_predecessor_step steps predecessors_checked steps_checked

/-- The permit instruction sequence puts the masked Permit2 literal on the stack. -/
theorem single_anchor {F x : Frame.Run.Node}
    (codeEq : F.start.context.code = code) (entry : F.start.pc = 0)
    (member : x ∈ Frame.Run.spine F.run) (site : x.start.pc = 0xdea) :
    ∃ rest, x.start.state.stack = permit2Address.toU256 :: rest := by
  obtain ⟨masked, maskedMem, maskedPc, maskedRun⟩ :=
    predecessor (p := 0xde9) (op := .plain .and) codeEq entry member site (by decide)
  obtain ⟨address, addressMem, addressPc, addressRun⟩ :=
    predecessor (p := 0xdc8) (op := .push permit2Bytes (by decide)) codeEq entry maskedMem maskedPc (by decide)
  obtain ⟨subtract, subtractMem, subtractPc, subtractRun⟩ :=
    predecessor (p := 0xdc7) (op := .plain .sub) codeEq entry addressMem addressPc (by decide)
  obtain ⟨shift, shiftMem, shiftPc, shiftRun⟩ :=
    predecessor (p := 0xdc6) (op := .plain .shl) codeEq entry subtractMem subtractPc (by decide)
  obtain ⟨count, countMem, countPc, countRun⟩ :=
    predecessor (p := 0xdc4) (op := .push [0xa0] (by decide)) codeEq entry shiftMem shiftPc (by decide)
  obtain ⟨base, baseMem, basePc, baseRun⟩ :=
    predecessor (p := 0xdc2) (op := .push [1] (by decide)) codeEq entry countMem countPc (by decide)
  obtain ⟨_, _, _, oneRun⟩ :=
    predecessor (p := 0xdc0) (op := .push [1] (by decide)) codeEq entry baseMem basePc (by decide)
  have onePushed := (step_push oneRun).1
  have basePushed := (step_push baseRun).1
  have countPushed := (step_push countRun).1
  rw [onePushed] at basePushed
  rw [basePushed] at countPushed
  have shifted := (step_binary_shift (op := .shl) rfl countPushed shiftRun).1
  have mask := (step_binary (op := .sub) rfl shifted subtractRun).1
  have addressPushed := (step_push addressRun).1
  rw [mask] at addressPushed
  exact ⟨_, (step_binary (op := .and) rfl addressPushed maskedRun).1⟩

/-- The permitBatch instruction sequence puts the masked Permit2 literal on the stack. -/
theorem batch_anchor {F x : Frame.Run.Node}
    (codeEq : F.start.context.code = code) (entry : F.start.pc = 0)
    (member : x ∈ Frame.Run.spine F.run) (site : x.start.pc = 0x3c5) :
    ∃ rest, x.start.state.stack = permit2Address.toU256 :: rest := by
  obtain ⟨masked, maskedMem, maskedPc, maskedRun⟩ :=
    predecessor (p := 0x3c4) (op := .plain .and) codeEq entry member site (by decide)
  obtain ⟨subtract, subtractMem, subtractPc, subtractRun⟩ :=
    predecessor (p := 0x3c3) (op := .plain .sub) codeEq entry maskedMem maskedPc (by decide)
  obtain ⟨shift, shiftMem, shiftPc, shiftRun⟩ :=
    predecessor (p := 0x3c2) (op := .plain .shl) codeEq entry subtractMem subtractPc (by decide)
  obtain ⟨count, countMem, countPc, countRun⟩ :=
    predecessor (p := 0x3c0) (op := .push [0xa0] (by decide)) codeEq entry shiftMem shiftPc (by decide)
  obtain ⟨base, baseMem, basePc, baseRun⟩ :=
    predecessor (p := 0x3be) (op := .push [1] (by decide)) codeEq entry countMem countPc (by decide)
  obtain ⟨one, oneMem, onePc, oneRun⟩ :=
    predecessor (p := 0x3bc) (op := .push [1] (by decide)) codeEq entry baseMem basePc (by decide)
  obtain ⟨_, _, _, addressRun⟩ :=
    predecessor (p := 0x39b) (op := .push permit2Bytes (by decide)) codeEq entry oneMem onePc (by decide)
  have onePushed := (step_push oneRun).1
  have basePushed := (step_push baseRun).1
  have countPushed := (step_push countRun).1
  rw [onePushed] at basePushed
  rw [basePushed] at countPushed
  have shifted := (step_binary_shift (op := .shl) rfl countPushed shiftRun).1
  have mask := (step_binary (op := .sub) rfl shifted subtractRun).1
  have addressPushed := (step_push addressRun).1
  rw [addressPushed] at mask
  exact ⟨_, (step_binary (op := .and) rfl mask maskedRun).1⟩

end Blanc.Lift.UniswapV4.PositionManager.Permit2

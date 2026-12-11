import Blanc.Lift.QuietCallStorage
import Blanc.Lift.SpineOps
import Blanc.Lift.Usdc.Impl.Cert
import Blanc.Lift.Usdc.ImplV1.Cert
import Blanc.Lift.Usdc.ImplV2.Cert
import Blanc.Lift.Usdc.ImplV2_1.Cert
import Blanc.Lift.Usdc.Lib.Cert

/-! # Code persistence for historical USDC implementations and the signature library -/

namespace Blanc.Lift.Usdc

open Jaune Blanc.Chain

private theorem historicalStartClosed {C : ByteArray}
    (known : C = ImplV1.code ∨ C = ImplV2.code ∨ C = ImplV2_1.code ∨ C = Lib.code) : StartClosed C := by
  rcases known with (rfl | rfl | rfl | rfl) <;> constructor <;> decide +kernel

/-- The three early FiatToken implementations and the V2.2 signature library execute no
instruction that can destroy their account or delegate its storage context to another runtime. -/
theorem historicalFrame_noDelegateOrDestruct {C : ByteArray}
    (known : C = ImplV1.code ∨ C = ImplV2.code ∨ C = ImplV2_1.code ∨ C = Lib.code)
    {F : Frame.Run.Node} (hcode : F.start.context.code = C) (hpc : F.start.pc = 0) :
    ∀ w ∈ Frame.Run.spine F.run, NoDelegateOrDestruct w := by
  have checked : startsAll startOk (starts C.data.toList 0) C.data.toList = true := by
    rcases known with (rfl | rfl | rfl | rfl) <;> decide +kernel
  intro w hw
  obtain ⟨hc, hs⟩ := frame_spine_startAt (historicalStartClosed known) hcode hpc w hw
  unfold NoDelegateOrDestruct
  rw [hc]
  exact (startOk_spec checked hs).1

/-- Message instructions in the three early implementations and the signature library only
call another account, either normally or statically. This also covers unfinished frames. -/
theorem historicalFrame_message {C : ByteArray}
    (known : C = ImplV1.code ∨ C = ImplV2.code ∨ C = ImplV2_1.code ∨ C = Lib.code)
    {F : Frame.Run.Node} (hcode : F.start.context.code = C) (hpc : F.start.pc = 0)
    {x : Frame.Run.Node} (hx : x ∈ Frame.Run.spine F.run) {m : MessageOp}
    (op : x.start.context.code.getOp x.start.pc = some (.next (.message m))) :
    m = .call ∨ m = .staticcall := by
  let allowed := fun (b : UInt8) (_ : Option UInt8) =>
    b.toMessageOp.all fun k => decide (k = .call ∨ k = .staticcall)
  have checked : startsAll allowed (starts C.data.toList 0) C.data.toList = true := by
    rcases known with (rfl | rfl | rfl | rfl) <;> decide +kernel
  obtain ⟨hc, hs⟩ := frame_spine_startAt (historicalStartClosed known) hcode hpc x hx
  rw [hc] at op
  rcases hs with past | atStart
  · rw [getOp_of_size_le past] at op
    cases op
  · obtain ⟨bound, _⟩ := starts_next _ 0 x.start.pc atStart
    have inside : x.start.pc < C.size := by rw [ByteArray.size_eq_length]; exact bound
    have value := startsAll_spec _ _ checked _ bound atStart
    rw [← ByteArray.getElem_eq_toList C _ inside] at value
    have opcode := (getOp_spec C _ inside).1 m op
    change C[x.start.pc].toMessageOp.all _ = true at value
    rw [opcode] at value
    exact of_decide_eq_true value

/-- FiatTokenV2_2 itself never executes SELFDESTRUCT. The signature library is covered above. -/
theorem v22Frame_not_selfdestruct {F : Frame.Run.Node}
    (hcode : F.start.context.code = Impl.code) (hpc : F.start.pc = 0) :
    ∀ w ∈ Frame.Run.spine F.run,
      w.start.context.code.getOp w.start.pc ≠ some (.halt .selfdestruct) :=
  frame_spine_not_selfdestruct (C := Impl.code) (by constructor <;> decide +kernel)
    (by decide +kernel) hcode hpc

end Blanc.Lift.Usdc

import Blanc.Lift.UniswapV4.PoolManager.BytesEncoderReturn
import Blanc.Lift.UniswapV4.PoolManager.UnknownSelectorQuiet

/-! # The before-swap bytes encoder's physical call and return arguments -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

private def encoderCallFrame : List AVal :=
  [.const (Nat.toU256 0x306c), .unk, .unk, .unk, .const (Nat.toU256 0x38ef),
   .unk, .const (Nat.toU256 0x3c60), .unk, .const (Nat.toU256 0x3c66)]

private def encoderCallCheck (pc : Nat) (a : List AVal) : Bool :=
  pc != 0x3c5f || decide (a.take 9 = encoderCallFrame)

private def encoderEntries : List Nat := List.range 238

private theorem encoderCallClosed :
    ScanClosed cert (fun pc a => encoderCallCheck pc a = true) encoderEntries :=
  scanClosedOnB_spec (by decide +kernel)

private theorem encoderCallStack {F caller : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hcaller : caller ∈ Frame.Run.spine F.run) (hsite : caller.start.pc = 0x3c5f) :
    ∃ off len dst base data tail, caller.start.state.stack =
      Nat.toU256 0x306c :: off :: len :: dst :: Nat.toU256 0x38ef ::
        base :: Nat.toU256 0x3c60 :: data :: Nat.toU256 0x3c66 :: tail := by
  obtain ⟨a, ρ, s, suffix, atSite, stack, matchedFrame⟩ :=
    frame_spine_scan cert_check encoderCallClosed (by decide) hcode hpc caller hcaller
  have head : a.take 9 = encoderCallFrame := by
    simpa only [encoderCallCheck, hsite, bne_self_eq_false, Bool.false_or, decide_eq_true_eq] using atSite
  have matched := List.forall₂_take 9 matchedFrame
  rw [head] at matched
  change List.Forall₂ (AVal.Matches ρ)
    [.const (Nat.toU256 0x306c), .unk, .unk, .unk, .const (Nat.toU256 0x38ef),
     .unk, .const (Nat.toU256 0x3c60), .unk, .const (Nat.toU256 0x3c66)]
    (s.take 9) at matched
  obtain ⟨dest, _, destEq, matched, out⟩ := List.forall₂_cons_left_iff.mp matched
  obtain ⟨off, _, _, matched, o1⟩ := List.forall₂_cons_left_iff.mp matched
  obtain ⟨len, _, _, matched, o2⟩ := List.forall₂_cons_left_iff.mp matched
  obtain ⟨dst, _, _, matched, o3⟩ := List.forall₂_cons_left_iff.mp matched
  obtain ⟨ret, _, retEq, matched, o4⟩ := List.forall₂_cons_left_iff.mp matched
  obtain ⟨base, _, _, matched, o5⟩ := List.forall₂_cons_left_iff.mp matched
  obtain ⟨allocRet, _, allocEq, matched, o6⟩ := List.forall₂_cons_left_iff.mp matched
  obtain ⟨data, _, _, matched, o7⟩ := List.forall₂_cons_left_iff.mp matched
  obtain ⟨hookRet, _, hookEq, empty, o8⟩ := List.forall₂_cons_left_iff.mp matched
  simp only [AVal.Matches] at destEq retEq allocEq hookEq
  simp only [List.forall₂_nil_left_iff] at empty
  have take : s.take 9 =
      [Nat.toU256 0x306c, off, len, dst, Nat.toU256 0x38ef,
       base, Nat.toU256 0x3c60, data, Nat.toU256 0x3c66] := by
    rw [out, o1, o2, o3, o4, o5, o6, o7, o8, empty, destEq, retEq, allocEq, hookEq]
  refine ⟨off, len, dst, base, data, s.drop 9 ++ suffix, ?_⟩
  calc
    caller.start.state.stack = (s.take 9 ++ s.drop 9) ++ suffix :=
      stack.trans (congrArg (· ++ suffix) (List.take_append_drop 9 s).symm)
    _ = _ := by rw [take, List.append_assoc]; rfl

/-- The physical before-swap call enters the checked bytes encoder with the
finalizer, allocator continuation and hook continuation on its actual stack. -/
theorem beforeSwap_encoder_of_call {F caller encoder : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hcaller : caller ∈ Frame.Run.spine F.run) (hsite : caller.start.pc = 0x3c5f)
    (enters : caller.parentNext = some encoder) :
    encoder.start.pc = 0x306c ∧
      ∃ off len dst base data tail, encoder.start.state.stack =
        off :: len :: dst :: Nat.toU256 0x38ef ::
          base :: Nat.toU256 0x3c60 :: data :: Nat.toU256 0x3c66 :: tail := by
  obtain ⟨off, len, dst, base, data, tail, stack⟩ := encoderCallStack hcode hpc hcaller hsite
  have hop : caller.start.context.code.getOp caller.start.pc = some (.jump .jump) := by
    rw [spine_context_of_mem hcaller, hcode, hsite]
    exact op_jump (by decide +kernel)
  obtain ⟨_, jumped, pc, state⟩ := parentNext_jumpOp hop enters
  obtain ⟨target, _, effect⟩ := jump_run stack jumped
  refine ⟨by rw [← pc, target]; decide, off, len, dst, base, data, tail, ?_⟩
  have kept := effect.stack_eq
  rw [stack, List.singleton_append] at kept
  rw [← state]
  exact (List.cons.inj kept).2.symm

end Blanc.Lift.UniswapV4.PoolManager

import Blanc.Lift.SpineJumpIn
import Blanc.Lift.UniswapV4.PoolManager.TransferBranchIn

/-! # Initialization hook origins and constants -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

def initHookStackSlot : Nat → Option (Nat × Nat)
  | 0x1203 => some (4, 0x20)
  | _ => none

def initHookStackOk (pc : Nat) (a : List AVal) : Bool :=
  match initHookStackSlot pc with
  | none => true
  | some (slot, expected) =>
    match a[slot]? with
    | some (.const x) => x.toNat == expected
    | _ => false

def initHookOriginOk (pc : Nat) (a : List AVal) : Bool :=
  initHookStackOk pc a &&
  jumpInAt decT 0x12e0 [0x10c3] pc a &&
  jumpInAt decT 0x11f4 [0x11e9] pc a

private theorem initHookOrigin_b0 :
    scanClosedOnB cert initHookOriginOk allEntries (List.range' 0 19) = true := by
  decide +kernel

private theorem initHookOrigin_b1 :
    scanClosedOnB cert initHookOriginOk allEntries (List.range' 19 48) = true := by
  decide +kernel

private theorem initHookOrigin_b2 :
    scanClosedOnB cert initHookOriginOk allEntries (List.range' 67 18) = true := by
  decide +kernel

private theorem initHookOrigin_b3 :
    scanClosedOnB cert initHookOriginOk allEntries (List.range' 85 2) = true := by
  decide +kernel

private theorem initHookOrigin_b4 :
    scanClosedOnB cert initHookOriginOk allEntries (List.range' 87 2) = true := by
  decide +kernel

private theorem initHookOrigin_b5 :
    scanClosedOnB cert initHookOriginOk allEntries (List.range' 89 3) = true := by
  decide +kernel

private theorem initHookOrigin_b6 :
    scanClosedOnB cert initHookOriginOk allEntries (List.range' 92 7) = true := by
  decide +kernel

private theorem initHookOrigin_b7 :
    scanClosedOnB cert initHookOriginOk allEntries (List.range' 99 55) = true := by
  decide +kernel

private theorem initHookOrigin_b8 :
    scanClosedOnB cert initHookOriginOk allEntries (List.range' 154 21) = true := by
  decide +kernel

private theorem initHookOrigin_b9 :
    scanClosedOnB cert initHookOriginOk allEntries (List.range' 175 15) = true := by
  decide +kernel

private theorem initHookOrigin_b10 :
    scanClosedOnB cert initHookOriginOk allEntries (List.range' 190 32) = true := by
  decide +kernel

private theorem initHookOrigin_b11 :
    scanClosedOnB cert initHookOriginOk allEntries (List.range' 222 16) = true := by
  decide +kernel

theorem initHookOrigin_closed :
    ScanClosed cert (fun p a => initHookOriginOk p a = true) allEntries := by
  refine scanClosed_of_batches _ allEntries_batches ?_
  intro batch member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · exact initHookOrigin_b0
  · exact initHookOrigin_b1
  · exact initHookOrigin_b2
  · exact initHookOrigin_b3
  · exact initHookOrigin_b4
  · exact initHookOrigin_b5
  · exact initHookOrigin_b6
  · exact initHookOrigin_b7
  · exact initHookOrigin_b8
  · exact initHookOrigin_b9
  · exact initHookOrigin_b10
  · exact initHookOrigin_b11

private theorem initHookOrigin_project {q : Nat → List AVal → Bool}
    (h : ∀ pc a, initHookOriginOk pc a = true → q pc a = true) :
    ScanClosed cert (fun pc a => q pc a = true) allEntries := by
  intro k hk e g he hg
  have pass := initHookOrigin_closed k hk e g he hg
  exact ⟨fun pair mem => h pair.1 pair.2 (pass.1 pair mem), pass.2⟩

/-- Read one of the checked stack constants on the actual manager frame. -/
theorem initHook_stack_const {F x : Frame.Run.Node} {slot expected : Nat}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hx : x ∈ Frame.Run.spine F.run) (checked : initHookStackSlot x.start.pc = some (slot, expected)) :
    ∃ w, x.start.state.stack[slot]? = some w ∧ w.toNat = expected := by
  obtain ⟨a, ρ, words, suffix, ok, stack, matched⟩ :=
    frame_spine_scan cert_check initHookOrigin_closed (by decide) hcode hpc x hx
  simp only [initHookOriginOk, Bool.and_eq_true, initHookStackOk, checked] at ok
  have slotOk := ok.1.1
  cases ha : a[slot]? with
  | none => rw [ha] at slotOk; cases slotOk
  | some v =>
    rw [ha] at slotOk
    cases v with
    | unk | ret | nonzero => cases slotOk
    | const saved =>
      obtain ⟨w, hw, hword⟩ := forall₂_getElem? matched ha
      have bound := (List.getElem?_eq_some_iff.mp hw).1
      change w = saved at hword
      exact ⟨w, by rw [stack, List.getElem?_append_left bound, hw],
        by rw [hword]; exact beq_iff_eq.mp slotOk⟩

/-- Each checked first guard is entered by its named earlier conditional jump. -/
theorem initHook_guard_origin {F guard : Frame.Run.Node} {destPc jumpPc : Nat}
    (routing : (destPc, jumpPc) = (0x12e0, 0x10c3) ∨ (destPc, jumpPc) = (0x11f4, 0x11e9))
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hguard : guard ∈ Frame.Run.spine F.run) (guardPc : guard.start.pc = destPc) :
    ∃ jump ∈ Frame.Run.spine F.run, jump.parentNext = some guard ∧ jump.start.pc = jumpPc := by
  have closure : ScanClosed cert (fun pc a => jumpInAt decT destPc [jumpPc] pc a = true) allEntries := by
    apply initHookOrigin_project
    intro pc a ok
    simp only [initHookOriginOk, Bool.and_eq_true] at ok
    rcases routing with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ok.1.2
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ok.2
  have nonzero : destPc ≠ 0 := by
    rcases routing with h | h <;> rw [(Prod.mk.inj h).1] <;> decide
  obtain ⟨jump, hjump, enters, site, _⟩ := spine_jumpIn cert_check decT_apply closure
    (by decide) hcode hpc hguard guardPc nonzero
  exact ⟨jump, hjump, enters, by simpa only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] using site⟩

end Blanc.Lift.UniswapV4.PoolManager

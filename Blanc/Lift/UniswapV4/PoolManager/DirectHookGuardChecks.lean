import Blanc.Lift.SpineIncoming
import Blanc.Lift.UniswapV4.PoolManager.HookOriginIn0
import Blanc.Lift.UniswapV4.PoolManager.TransferBranchIn

/-! # Checked incoming sites of the direct hook guards -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

def directHookGuardPcs : List Nat :=
  [0x2897, 0x2943, 0x1ede, 0x1eed, 0x1f6b, 0x1f73, 0x1fc8, 0x1fd6]

def directHookGuardSites : Nat → List Nat
  | 0x2897 => [0x288c]
  | 0x2943 => [0x27ce]
  | 0x1ede => [0x1586]
  | 0x1eed => [0x1eec, 0x1fe2]
  | 0x1f6b => [0x1ef2]
  | 0x1f73 => [0x1f72, 0x1fd5]
  | 0x1fc8 => [0x1f72]
  | 0x1fd6 => [0x1eec]
  | _ => []

def directHookStackDepth : Nat → Nat
  | 0x1567 => 7
  | 0x1ef3 => 9
  | 0x1f7f => 7
  | 0x286c => 4
  | 0x28a5 => 8
  | 0x2951 => 7
  | _ => 0

private def directHookGuardOk (pc : Nat) (frame : List AVal) : Bool :=
  (directHookGuardPcs.all fun p => incomingSiteOk decT p (directHookGuardSites p) pc frame) &&
    decide (directHookStackDepth pc ≤ frame.length)

private theorem directHookGuard_b0 :
    scanClosedOnB cert directHookGuardOk allEntries (List.range' 0 19) = true := by
  decide +kernel

private theorem directHookGuard_b1 :
    scanClosedOnB cert directHookGuardOk allEntries (List.range' 19 48) = true := by
  decide +kernel

private theorem directHookGuard_b2 :
    scanClosedOnB cert directHookGuardOk allEntries (List.range' 67 18) = true := by
  decide +kernel

private theorem directHookGuard_b3 :
    scanClosedOnB cert directHookGuardOk allEntries (List.range' 85 2) = true := by
  decide +kernel

private theorem directHookGuard_b4 :
    scanClosedOnB cert directHookGuardOk allEntries (List.range' 87 2) = true := by
  decide +kernel

private theorem directHookGuard_b5 :
    scanClosedOnB cert directHookGuardOk allEntries (List.range' 89 3) = true := by
  decide +kernel

private theorem directHookGuard_b6 :
    scanClosedOnB cert directHookGuardOk allEntries (List.range' 92 7) = true := by
  decide +kernel

private theorem directHookGuard_b7 :
    scanClosedOnB cert directHookGuardOk allEntries (List.range' 99 55) = true := by
  decide +kernel

private theorem directHookGuard_b8 :
    scanClosedOnB cert directHookGuardOk allEntries (List.range' 154 21) = true := by
  decide +kernel

private theorem directHookGuard_b9 :
    scanClosedOnB cert directHookGuardOk allEntries (List.range' 175 15) = true := by
  decide +kernel

private theorem directHookGuard_b10 :
    scanClosedOnB cert directHookGuardOk allEntries (List.range' 190 32) = true := by
  decide +kernel

private theorem directHookGuard_b11 :
    scanClosedOnB cert directHookGuardOk allEntries (List.range' 222 16) = true := by
  decide +kernel


private theorem directHookGuard_closed :
    ScanClosed cert (fun pc a => directHookGuardOk pc a = true) allEntries := by
  refine scanClosed_of_batches _ allEntries_batches ?_
  intro batch member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · exact directHookGuard_b0
  · exact directHookGuard_b1
  · exact directHookGuard_b2
  · exact directHookGuard_b3
  · exact directHookGuard_b4
  · exact directHookGuard_b5
  · exact directHookGuard_b6
  · exact directHookGuard_b7
  · exact directHookGuard_b8
  · exact directHookGuard_b9
  · exact directHookGuard_b10
  · exact directHookGuard_b11

/-- Recover the checked incoming guard site, including the two sign branches
where the actual edge can be either a jump or a fallthrough. -/
theorem directHookGuard_pred {F x : Frame.Run.Node} {pc : Nat} (named : pc ∈ directHookGuardPcs)
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hx : x ∈ Frame.Run.spine F.run) (hp : x.start.pc = pc) :
    ∃ prev ∈ Frame.Run.spine F.run, prev.parentNext = some x ∧
      prev.start.pc ∈ directHookGuardSites pc := by
  have closed :
      ScanClosed cert (fun q a => incomingSiteOk decT pc (directHookGuardSites pc) q a = true) allEntries := by
    intro k hk e g eAt gAt
    have metadata := directHookGuard_closed k hk e g eAt gAt
    refine ⟨fun pa member => ?_, metadata.2⟩
    have h := metadata.1 pa member
    simp only [directHookGuardOk, Bool.and_eq_true] at h
    exact List.all_eq_true.mp h.1 pc named
  have nonzero : pc ≠ 0 := by
    intro h
    rw [h] at named
    exact (by decide : 0 ∉ directHookGuardPcs) named
  obtain ⟨prev, hprev, next, site⟩ :=
    spine_incomingSite cert_check decT_apply closed (by decide) hcode hpc hx hp nonzero
  exact ⟨prev, hprev, next, List.contains_iff_mem.mp site⟩

/-- Recover the minimum stack depth used by the direct hook builder. -/
theorem directHookGuard_stackDepth {F x : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0) (hx : x ∈ Frame.Run.spine F.run) :
    directHookStackDepth x.start.pc ≤ x.start.state.stack.length := by
  obtain ⟨a, _, words, base, checked, stack, matched⟩ :=
    frame_spine_scan cert_check directHookGuard_closed (by decide) hcode hpc x hx
  simp only [directHookGuardOk, Bool.and_eq_true, decide_eq_true_eq] at checked
  have count := matched.length
  rw [stack, List.length_append]
  omega

end Blanc.Lift.UniswapV4.PoolManager

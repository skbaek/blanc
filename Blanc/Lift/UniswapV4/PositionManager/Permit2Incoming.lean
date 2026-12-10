import Blanc.Lift.UniswapV4.PositionManager.Permit2Census

/-! # Jump-destination and depth checks behind the shared Permit2 call -/

namespace Blanc.Lift.UniswapV4.PositionManager.Permit2

open Jaune Blanc.Lift

/-- The loop head `0x47c` is entered from the instruction before it or the loop's back jump. -/
def loopHeadOk : Nat → List AVal → Bool := incomingSiteOk CallSites.decT 0x47c [0x47b, 0x541]

/-- The loop body `0x51a` is entered only by the loop test's `JUMPI`. -/
def loopBodyOk : Nat → List AVal → Bool := incomingSiteOk CallSites.decT 0x51a [0x483]

/-- The batch encoder's continuation `0x4b3` is entered only by the jump at `0x4b2`. -/
def encoderJumpOk (pc : Nat) (words : List AVal) : Bool :=
  jumpInAtM CallSites.decT 0x4b3 [0x4b2] [] false pc words &&
    retModeOkAt cert CallSites.decT 0x4b3 [] pc words

/-- Every certified frame at the masking points holds enough words. -/
def depthOk (pc : Nat) (words : List AVal) : Bool :=
  (pc != 0x3c5 || decide (8 ≤ words.length)) && (pc != 0xdea || decide (6 ≤ words.length))

private def incomingOk (Ks : List Nat) : Bool :=
  scanClosedOnB cert loopHeadOk allEntries Ks && scanClosedOnB cert loopBodyOk allEntries Ks &&
    scanClosedOnB cert encoderJumpOk allEntries Ks && scanClosedOnB cert depthOk allEntries Ks

private theorem incoming0 : incomingOk (batch 0) = true := by decide +kernel
private theorem incoming1 : incomingOk (batch 1) = true := by decide +kernel
private theorem incoming2 : incomingOk (batch 2) = true := by decide +kernel
private theorem incoming3 : incomingOk (batch 3) = true := by decide +kernel
private theorem incoming4 : incomingOk (batch 4) = true := by decide +kernel
private theorem incoming5 : incomingOk (batch 5) = true := by decide +kernel
private theorem incoming6 : incomingOk (batch 6) = true := by decide +kernel
private theorem incoming7 : incomingOk (batch 7) = true := by decide +kernel
private theorem incoming8 : incomingOk (batch 8) = true := by decide +kernel

private theorem incoming_parts (Ks : List Nat) (member : Ks ∈ batches) :
    scanClosedOnB cert loopHeadOk allEntries Ks = true ∧
      scanClosedOnB cert loopBodyOk allEntries Ks = true ∧
      scanClosedOnB cert encoderJumpOk allEntries Ks = true ∧
      scanClosedOnB cert depthOk allEntries Ks = true := by
  have all : incomingOk Ks = true := by
    simp only [batches, List.range, List.range.loop, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at member
    rcases member with h | h | h | h | h | h | h | h | h <;> subst h
    · exact incoming0
    · exact incoming1
    · exact incoming2
    · exact incoming3
    · exact incoming4
    · exact incoming5
    · exact incoming6
    · exact incoming7
    · exact incoming8
  simp only [incomingOk, Bool.and_eq_true] at all
  exact ⟨all.1.1.1, all.1.1.2, all.1.2, all.2⟩

theorem loopHead_closed : ScanClosed cert (fun p a => loopHeadOk p a = true) allEntries :=
  scanClosed_of_batches batches batches_cover fun Ks h => (incoming_parts Ks h).1

theorem loopBody_closed : ScanClosed cert (fun p a => loopBodyOk p a = true) allEntries :=
  scanClosed_of_batches batches batches_cover fun Ks h => (incoming_parts Ks h).2.1

theorem encoderJump_closed : ScanClosed cert (fun p a => encoderJumpOk p a = true) allEntries :=
  scanClosed_of_batches batches batches_cover fun Ks h => (incoming_parts Ks h).2.2.1

theorem depth_closed : ScanClosed cert (fun p a => depthOk p a = true) allEntries :=
  scanClosed_of_batches batches batches_cover fun Ks h => (incoming_parts Ks h).2.2.2

end Blanc.Lift.UniswapV4.PositionManager.Permit2

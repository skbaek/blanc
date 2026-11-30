import Blanc.Lift.CallOriginCheck
import Blanc.Lift.UniswapV4.PoolManager.TransferBranchIn

/-! # Certificates for the beforeSwap allocator and copy origins

Compute the local return and caller stack checks in batches so the semantic
packet proof can use their verified results directly.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

theorem beforeSwapAllocator_return_closed :
    CallOriginClosed cert 0x3c60 [(0x391a, 138)] allEntries := by
  refine callOriginClosed_of_batches _ allEntries_batches ?_
  intro batch member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide +kernel

def packetFinalizerReturnSlot : Nat → Option (Nat × Nat)
  | 0x3c5f => some (6, 0x3c60)
  | 0x3efb => some (6, 0x3efc)
  | 0x38ee => some (11, 0x391b)
  | 0x399f => some (11, 0x39a0)
  | 0x3c15 => some (7, 0x3c60)
  | 0x3ee0 => some (7, 0x3efc)
  | _ => none

def packetFinalizerReturnOk (p : Nat) (a : List AVal) : Bool :=
  match packetFinalizerReturnSlot p with
  | none => true
  | some (i, expected) =>
    match a[i]? with
    | some (.const ret) => ret.toNat == expected
    | _ => false

private theorem packetFinalizerReturn_b0 :
    scanClosedOnB cert packetFinalizerReturnOk allEntries (List.range' 0 19) = true := by
  decide +kernel

private theorem packetFinalizerReturn_b1 :
    scanClosedOnB cert packetFinalizerReturnOk allEntries (List.range' 19 48) = true := by
  decide +kernel

private theorem packetFinalizerReturn_b2 :
    scanClosedOnB cert packetFinalizerReturnOk allEntries (List.range' 67 18) = true := by
  decide +kernel

private theorem packetFinalizerReturn_b3 :
    scanClosedOnB cert packetFinalizerReturnOk allEntries (List.range' 85 2) = true := by
  decide +kernel

private theorem packetFinalizerReturn_b4 :
    scanClosedOnB cert packetFinalizerReturnOk allEntries (List.range' 87 2) = true := by
  decide +kernel

private theorem packetFinalizerReturn_b5 :
    scanClosedOnB cert packetFinalizerReturnOk allEntries (List.range' 89 3) = true := by
  decide +kernel

private theorem packetFinalizerReturn_b6 :
    scanClosedOnB cert packetFinalizerReturnOk allEntries (List.range' 92 7) = true := by
  decide +kernel

private theorem packetFinalizerReturn_b7 :
    scanClosedOnB cert packetFinalizerReturnOk allEntries (List.range' 99 55) = true := by
  decide +kernel

private theorem packetFinalizerReturn_b8 :
    scanClosedOnB cert packetFinalizerReturnOk allEntries (List.range' 154 21) = true := by
  decide +kernel

private theorem packetFinalizerReturn_b9 :
    scanClosedOnB cert packetFinalizerReturnOk allEntries (List.range' 175 15) = true := by
  decide +kernel

private theorem packetFinalizerReturn_b10 :
    scanClosedOnB cert packetFinalizerReturnOk allEntries (List.range' 190 32) = true := by
  decide +kernel

private theorem packetFinalizerReturn_b11 :
    scanClosedOnB cert packetFinalizerReturnOk allEntries (List.range' 222 16) = true := by
  decide +kernel

theorem packetFinalizerReturn_closed :
    ScanClosed cert (fun p a => packetFinalizerReturnOk p a = true) allEntries := by
  refine scanClosed_of_batches _ allEntries_batches ?_
  intro batch member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · exact packetFinalizerReturn_b0
  · exact packetFinalizerReturn_b1
  · exact packetFinalizerReturn_b2
  · exact packetFinalizerReturn_b3
  · exact packetFinalizerReturn_b4
  · exact packetFinalizerReturn_b5
  · exact packetFinalizerReturn_b6
  · exact packetFinalizerReturn_b7
  · exact packetFinalizerReturn_b8
  · exact packetFinalizerReturn_b9
  · exact packetFinalizerReturn_b10
  · exact packetFinalizerReturn_b11

end Blanc.Lift.UniswapV4.PoolManager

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

def otherFinalizerReturnSlot : Nat → Option Nat
  | 0x3efb => some 6
  | 0x3ee0 => some 7
  | 0x38ee | 0x399f => some 11
  | _ => none

def otherFinalizerReturnOk (p : Nat) (a : List AVal) : Bool :=
  match otherFinalizerReturnSlot p with
  | none => true
  | some i =>
    match a[i]? with
    | some (.const ret) => ret.toNat != 0x3c60
    | _ => false

private theorem otherFinalizerReturn_b0 :
    scanClosedOnB cert otherFinalizerReturnOk allEntries (List.range' 0 19) = true := by
  decide +kernel

private theorem otherFinalizerReturn_b1 :
    scanClosedOnB cert otherFinalizerReturnOk allEntries (List.range' 19 48) = true := by
  decide +kernel

private theorem otherFinalizerReturn_b2 :
    scanClosedOnB cert otherFinalizerReturnOk allEntries (List.range' 67 18) = true := by
  decide +kernel

private theorem otherFinalizerReturn_b3 :
    scanClosedOnB cert otherFinalizerReturnOk allEntries (List.range' 85 2) = true := by
  decide +kernel

private theorem otherFinalizerReturn_b4 :
    scanClosedOnB cert otherFinalizerReturnOk allEntries (List.range' 87 2) = true := by
  decide +kernel

private theorem otherFinalizerReturn_b5 :
    scanClosedOnB cert otherFinalizerReturnOk allEntries (List.range' 89 3) = true := by
  decide +kernel

private theorem otherFinalizerReturn_b6 :
    scanClosedOnB cert otherFinalizerReturnOk allEntries (List.range' 92 7) = true := by
  decide +kernel

private theorem otherFinalizerReturn_b7 :
    scanClosedOnB cert otherFinalizerReturnOk allEntries (List.range' 99 55) = true := by
  decide +kernel

private theorem otherFinalizerReturn_b8 :
    scanClosedOnB cert otherFinalizerReturnOk allEntries (List.range' 154 21) = true := by
  decide +kernel

private theorem otherFinalizerReturn_b9 :
    scanClosedOnB cert otherFinalizerReturnOk allEntries (List.range' 175 15) = true := by
  decide +kernel

private theorem otherFinalizerReturn_b10 :
    scanClosedOnB cert otherFinalizerReturnOk allEntries (List.range' 190 32) = true := by
  decide +kernel

private theorem otherFinalizerReturn_b11 :
    scanClosedOnB cert otherFinalizerReturnOk allEntries (List.range' 222 16) = true := by
  decide +kernel

theorem otherFinalizerReturn_closed :
    ScanClosed cert (fun p a => otherFinalizerReturnOk p a = true) allEntries := by
  refine scanClosed_of_batches _ allEntries_batches ?_
  intro batch member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · exact otherFinalizerReturn_b0
  · exact otherFinalizerReturn_b1
  · exact otherFinalizerReturn_b2
  · exact otherFinalizerReturn_b3
  · exact otherFinalizerReturn_b4
  · exact otherFinalizerReturn_b5
  · exact otherFinalizerReturn_b6
  · exact otherFinalizerReturn_b7
  · exact otherFinalizerReturn_b8
  · exact otherFinalizerReturn_b9
  · exact otherFinalizerReturn_b10
  · exact otherFinalizerReturn_b11

end Blanc.Lift.UniswapV4.PoolManager

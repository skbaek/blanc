import Blanc.Lift.CallOriginCheck
import Blanc.Lift.UniswapV4.PoolManager.TransferBranchIn

/-! # Allocator return certificates for the return-delta hook packets -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

private theorem afterAddAllocator_b0 :
    callOriginClosedOnB cert 0x391b [(0x391a, 138)] allEntries (List.range' 0 19) = true := by
  decide +kernel

private theorem afterAddAllocator_b1 :
    callOriginClosedOnB cert 0x391b [(0x391a, 138)] allEntries (List.range' 19 48) = true := by
  decide +kernel

private theorem afterAddAllocator_b2 :
    callOriginClosedOnB cert 0x391b [(0x391a, 138)] allEntries (List.range' 67 18) = true := by
  decide +kernel

private theorem afterAddAllocator_b3 :
    callOriginClosedOnB cert 0x391b [(0x391a, 138)] allEntries (List.range' 85 2) = true := by
  decide +kernel

private theorem afterAddAllocator_b4 :
    callOriginClosedOnB cert 0x391b [(0x391a, 138)] allEntries (List.range' 87 2) = true := by
  decide +kernel

private theorem afterAddAllocator_b5 :
    callOriginClosedOnB cert 0x391b [(0x391a, 138)] allEntries (List.range' 89 3) = true := by
  decide +kernel

private theorem afterAddAllocator_b6 :
    callOriginClosedOnB cert 0x391b [(0x391a, 138)] allEntries (List.range' 92 7) = true := by
  decide +kernel

private theorem afterAddAllocator_b7 :
    callOriginClosedOnB cert 0x391b [(0x391a, 138)] allEntries (List.range' 99 55) = true := by
  decide +kernel

private theorem afterAddAllocator_b8 :
    callOriginClosedOnB cert 0x391b [(0x391a, 138)] allEntries (List.range' 154 21) = true := by
  decide +kernel

private theorem afterAddAllocator_b9 :
    callOriginClosedOnB cert 0x391b [(0x391a, 138)] allEntries (List.range' 175 15) = true := by
  decide +kernel

private theorem afterAddAllocator_b10 :
    callOriginClosedOnB cert 0x391b [(0x391a, 138)] allEntries (List.range' 190 32) = true := by
  decide +kernel

private theorem afterAddAllocator_b11 :
    callOriginClosedOnB cert 0x391b [(0x391a, 138)] allEntries (List.range' 222 16) = true := by
  decide +kernel

theorem afterAddAllocator_closed :
    CallOriginClosed cert 0x391b [(0x391a, 138)] allEntries := by
  refine callOriginClosed_of_batches _ allEntries_batches ?_
  intro batch member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · exact afterAddAllocator_b0
  · exact afterAddAllocator_b1
  · exact afterAddAllocator_b2
  · exact afterAddAllocator_b3
  · exact afterAddAllocator_b4
  · exact afterAddAllocator_b5
  · exact afterAddAllocator_b6
  · exact afterAddAllocator_b7
  · exact afterAddAllocator_b8
  · exact afterAddAllocator_b9
  · exact afterAddAllocator_b10
  · exact afterAddAllocator_b11

private theorem afterRemoveAllocator_b0 :
    callOriginClosedOnB cert 0x39a0 [(0x391a, 138)] allEntries (List.range' 0 19) = true := by
  decide +kernel

private theorem afterRemoveAllocator_b1 :
    callOriginClosedOnB cert 0x39a0 [(0x391a, 138)] allEntries (List.range' 19 48) = true := by
  decide +kernel

private theorem afterRemoveAllocator_b2 :
    callOriginClosedOnB cert 0x39a0 [(0x391a, 138)] allEntries (List.range' 67 18) = true := by
  decide +kernel

private theorem afterRemoveAllocator_b3 :
    callOriginClosedOnB cert 0x39a0 [(0x391a, 138)] allEntries (List.range' 85 2) = true := by
  decide +kernel

private theorem afterRemoveAllocator_b4 :
    callOriginClosedOnB cert 0x39a0 [(0x391a, 138)] allEntries (List.range' 87 2) = true := by
  decide +kernel

private theorem afterRemoveAllocator_b5 :
    callOriginClosedOnB cert 0x39a0 [(0x391a, 138)] allEntries (List.range' 89 3) = true := by
  decide +kernel

private theorem afterRemoveAllocator_b6 :
    callOriginClosedOnB cert 0x39a0 [(0x391a, 138)] allEntries (List.range' 92 7) = true := by
  decide +kernel

private theorem afterRemoveAllocator_b7 :
    callOriginClosedOnB cert 0x39a0 [(0x391a, 138)] allEntries (List.range' 99 55) = true := by
  decide +kernel

private theorem afterRemoveAllocator_b8 :
    callOriginClosedOnB cert 0x39a0 [(0x391a, 138)] allEntries (List.range' 154 21) = true := by
  decide +kernel

private theorem afterRemoveAllocator_b9 :
    callOriginClosedOnB cert 0x39a0 [(0x391a, 138)] allEntries (List.range' 175 15) = true := by
  decide +kernel

private theorem afterRemoveAllocator_b10 :
    callOriginClosedOnB cert 0x39a0 [(0x391a, 138)] allEntries (List.range' 190 32) = true := by
  decide +kernel

private theorem afterRemoveAllocator_b11 :
    callOriginClosedOnB cert 0x39a0 [(0x391a, 138)] allEntries (List.range' 222 16) = true := by
  decide +kernel

theorem afterRemoveAllocator_closed :
    CallOriginClosed cert 0x39a0 [(0x391a, 138)] allEntries := by
  refine callOriginClosed_of_batches _ allEntries_batches ?_
  intro batch member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · exact afterRemoveAllocator_b0
  · exact afterRemoveAllocator_b1
  · exact afterRemoveAllocator_b2
  · exact afterRemoveAllocator_b3
  · exact afterRemoveAllocator_b4
  · exact afterRemoveAllocator_b5
  · exact afterRemoveAllocator_b6
  · exact afterRemoveAllocator_b7
  · exact afterRemoveAllocator_b8
  · exact afterRemoveAllocator_b9
  · exact afterRemoveAllocator_b10
  · exact afterRemoveAllocator_b11

private theorem afterSwapAllocator_b0 :
    callOriginClosedOnB cert 0x3efc [(0x391a, 138)] allEntries (List.range' 0 19) = true := by
  decide +kernel

private theorem afterSwapAllocator_b1 :
    callOriginClosedOnB cert 0x3efc [(0x391a, 138)] allEntries (List.range' 19 48) = true := by
  decide +kernel

private theorem afterSwapAllocator_b2 :
    callOriginClosedOnB cert 0x3efc [(0x391a, 138)] allEntries (List.range' 67 18) = true := by
  decide +kernel

private theorem afterSwapAllocator_b3 :
    callOriginClosedOnB cert 0x3efc [(0x391a, 138)] allEntries (List.range' 85 2) = true := by
  decide +kernel

private theorem afterSwapAllocator_b4 :
    callOriginClosedOnB cert 0x3efc [(0x391a, 138)] allEntries (List.range' 87 2) = true := by
  decide +kernel

private theorem afterSwapAllocator_b5 :
    callOriginClosedOnB cert 0x3efc [(0x391a, 138)] allEntries (List.range' 89 3) = true := by
  decide +kernel

private theorem afterSwapAllocator_b6 :
    callOriginClosedOnB cert 0x3efc [(0x391a, 138)] allEntries (List.range' 92 7) = true := by
  decide +kernel

private theorem afterSwapAllocator_b7 :
    callOriginClosedOnB cert 0x3efc [(0x391a, 138)] allEntries (List.range' 99 55) = true := by
  decide +kernel

private theorem afterSwapAllocator_b8 :
    callOriginClosedOnB cert 0x3efc [(0x391a, 138)] allEntries (List.range' 154 21) = true := by
  decide +kernel

private theorem afterSwapAllocator_b9 :
    callOriginClosedOnB cert 0x3efc [(0x391a, 138)] allEntries (List.range' 175 15) = true := by
  decide +kernel

private theorem afterSwapAllocator_b10 :
    callOriginClosedOnB cert 0x3efc [(0x391a, 138)] allEntries (List.range' 190 32) = true := by
  decide +kernel

private theorem afterSwapAllocator_b11 :
    callOriginClosedOnB cert 0x3efc [(0x391a, 138)] allEntries (List.range' 222 16) = true := by
  decide +kernel

theorem afterSwapAllocator_closed :
    CallOriginClosed cert 0x3efc [(0x391a, 138)] allEntries := by
  refine callOriginClosed_of_batches _ allEntries_batches ?_
  intro batch member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · exact afterSwapAllocator_b0
  · exact afterSwapAllocator_b1
  · exact afterSwapAllocator_b2
  · exact afterSwapAllocator_b3
  · exact afterSwapAllocator_b4
  · exact afterSwapAllocator_b5
  · exact afterSwapAllocator_b6
  · exact afterSwapAllocator_b7
  · exact afterSwapAllocator_b8
  · exact afterSwapAllocator_b9
  · exact afterSwapAllocator_b10
  · exact afterSwapAllocator_b11

end Blanc.Lift.UniswapV4.PoolManager

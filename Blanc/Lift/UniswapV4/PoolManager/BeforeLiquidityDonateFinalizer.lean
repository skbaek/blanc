import Blanc.Lift.ShuffleInputs
import Blanc.Lift.WordInputs
import Blanc.Lift.UniswapV4.PoolManager.HookPacketRead
import Blanc.Lift.UniswapV4.PoolManager.HookPacketRuns
import Blanc.Lift.UniswapV4.PoolManager.InitHookPackets

/-! # Finalizer shared by the before-liquidity and donate packets -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

private def directFinalizerMask : Bytes := List.replicate 31 0xff ++ [0xe0]

private def directFinalizerPath : List (Nat × NextOp) :=
  [(0x1f37, .plain .sub), (0x1f38, .push directFinalizerMask (by decide)),
   (0x1f59, .plain (.dup 1)), (0x1f5a, .plain .add), (0x1f5b, .plain (.dup 4)),
   (0x1f5c, .plain .mstore), (0x1f5d, .plain (.dup 3)), (0x1f5e, .push [0x2e, 0x2e] (by decide))]

private def directFinalizerTable : List (Nat × Nat) :=
  (0x1f37, 0x1f36) :: hookTraceTable 0x1f61 directFinalizerPath

private theorem directFinalizerTable_ok :
    startsAllAt (hookTracePredWindowOk 0x1f37 0x1f61 directFinalizerTable) 0
      (starts code.data.toList 0) code.data.toList = true := by
  decide +kernel

private theorem directFinalizerPath_ok :
    nextTraceOk decT (hookTracePredWindow 0x1f37 0x1f61 directFinalizerTable)
      0x1f61 directFinalizerPath = true := by decide +kernel

private theorem directFinalizer_atAllocator {F call : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hcall : call ∈ Frame.Run.spine F.run) (hpCall : call.start.pc = 0x1f61)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63) :
    ∃ origin ∈ Frame.Run.spine F.run, origin.start.pc = 0x1f36 ∧
      ∃ endPtr startPtr ret target data rest,
        origin.start.state.stack = endPtr :: startPtr :: ret :: target :: data :: rest ∧
        call.start.state.stack = Nat.toU256 0x2e2e :: data :: (endPtr - startPtr) :: ret :: target :: data :: rest ∧
        call.start.state.memory = origin.start.state.memory.write data.toNat
          ((endPtr - startPtr) + Nat.toU256 (2 ^ 256 - 32)).toBytes ∧
        data.toNat + 32 < 2 ^ 63 ∧ call ∈ Frame.Run.spine origin.run := by
  obtain ⟨first, hf, hpFirst, trace⟩ :=
    hookNextTrace_back_window hcode hpc hcall hpCall directFinalizerTable_ok directFinalizerPath_ok
  obtain ⟨origin, ho, next, hpOrigin⟩ :=
    hookTrace_back_window directFinalizerTable_ok hcode hpc hf (p := 0x1f36) hpFirst (by decide +kernel)
  obtain ⟨firstStack, firstMem⟩ := hookPacket_dest_state hcode ho hpOrigin next (by decide +kernel)
  have callOn := spine_mem_spine_trans (hookPacketNext_mem next) trace.end_mem
  simp only [directFinalizerPath, List.map_cons, List.map_nil] at trace
  obtain ⟨n1, h1, _, sub, trace⟩ := trace
  obtain ⟨n2, h2, _, mask, trace⟩ := trace
  obtain ⟨n3, h3, _, dupExtent, trace⟩ := trace
  obtain ⟨n4, h4, _, len, trace⟩ := trace
  obtain ⟨n5, h5, _, dupPtr, trace⟩ := trace
  obtain ⟨n6, h6, _, store, trace⟩ := trace
  obtain ⟨n7, _, _, dupAlloc, trace⟩ := trace
  obtain ⟨last, _, _, pushAlloc, same⟩ := trace
  change last = call at same
  subst last
  obtain ⟨endPtr, startPtr, tail, subStack⟩ := step_binary_inputs (op := .sub) rfl sub
  have subEffect := step_binary (op := .sub) rfl subStack sub
  have maskEffect := step_push mask
  have dupEffect := step_dup (by rw [maskEffect.1, subEffect.1]; rfl) dupExtent
  let extent := endPtr - startPtr
  have lenStack : n3.start.state.stack = extent :: directFinalizerMask.toU256 :: extent :: tail := by
    rw [dupEffect.1, maskEffect.1, subEffect.1]
  have lenEffect := step_binary (op := .add) rfl lenStack len
  obtain ⟨data, atData⟩ := step_dup_input dupPtr
  rw [lenEffect.1] at atData
  change tail[2]? = some data at atData
  obtain ⟨ret, target, rest, rfl⟩ : ∃ ret target rest, tail = ret :: target :: data :: rest := by
    rcases tail with _ | ⟨ret, _ | ⟨target, _ | ⟨w, rest⟩⟩⟩ <;>
      simp only [List.getElem?_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, reduceCtorEq] at atData
    subst w
    exact ⟨ret, target, rest, rfl⟩
  have dataEffect := step_dup (by rw [lenEffect.1]; rfl) dupPtr
  have storeStack : n5.start.state.stack =
      data :: (extent + directFinalizerMask.toU256) :: extent :: ret :: target :: data :: rest := by
    rw [dataEffect.1, lenEffect.1]
  have stored := step_mstore storeStack store
  have dupAllocEffect := step_dup (by rw [stored.1]; rfl) dupAlloc
  have pushEffect := step_push pushAlloc
  have n6On := spine_mem_spine_trans hf (spine_mem_spine_trans (hookPacketNext_mem h1)
    (spine_mem_spine_trans (hookPacketNext_mem h2) (spine_mem_spine_trans (hookPacketNext_mem h3)
      (spine_mem_spine_trans (hookPacketNext_mem h4) (spine_mem_spine_trans (hookPacketNext_mem h5)
        (hookPacketNext_mem h6))))))
  refine ⟨origin, ho, hpOrigin, endPtr, startPtr, ret, target, data, rest, firstStack.symm.trans subStack, ?_, ?_,
    mstore_addr_lt_of_potential store storeStack (hpot n6 n6On), callOn⟩
  · rw [pushEffect.1, dupAllocEffect.1, stored.1]
    rfl
  · rw [pushEffect.2.1, dupAllocEffect.2.1, stored.2.1, dataEffect.2.1, lenEffect.2.1,
      dupEffect.2.1, maskEffect.2.1, subEffect.2.1, firstMem,
      show directFinalizerMask.toU256 = Nat.toU256 (2 ^ 256 - 32) by decide +kernel]

/-- On the shared direct route, the allocator call at `0x1f61` is preceded
by the dynamic packet length store and preserves the target and packet pointer. -/
theorem directHook_packet_of_allocator {F alloc entry : Frame.Run.Node}
    {ptr size saved dest newPtr : U256} {stack : List U256}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (ha : alloc ∈ Frame.Run.spine F.run) (hpAlloc : alloc.start.pc = 0x1f61)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63)
    (allocStack : alloc.start.state.stack = dest :: ptr :: size :: saved :: stack)
    (entryStack : entry.start.state.stack = stack)
    (allocMem : entry.start.state.memory.ByteEq (alloc.start.state.memory.write 64 newPtr.toBytes))
    (entryReach : entry ∈ Frame.Run.spine alloc.run) :
    ∃ origin ∈ Frame.Run.spine F.run, origin.start.pc = 0x1f36 ∧
      ∃ endPtr startPtr target data rest,
        origin.start.state.stack = endPtr :: startPtr :: saved :: target :: data :: rest ∧
        entry.start.state.stack = target :: data :: rest ∧ data.toNat + 32 < 2 ^ 63 ∧
        entry.start.state.memory.ByteEq ((origin.start.state.memory.write data.toNat
          ((endPtr - startPtr) + Nat.toU256 (2 ^ 256 - 32)).toBytes).write 64 newPtr.toBytes) ∧
        entry ∈ Frame.Run.spine origin.run := by
  obtain ⟨origin, ho, hpOrigin, endPtr, startPtr, ret, target, data, rest, before, after, bytes, bound, reaches⟩ :=
    directFinalizer_atAllocator hcode hpc ha hpAlloc hpot
  have fields := after.symm.trans allocStack
  simp only [List.cons.injEq] at fields
  obtain ⟨_, _, _, retEq, suffixEq⟩ := fields
  rw [retEq] at before
  refine ⟨origin, ho, hpOrigin, endPtr, startPtr, target, data, rest, before,
    entryStack.trans suffixEq.symm, bound, ?_, spine_mem_spine_trans reaches entryReach⟩
  rw [← bytes]
  exact allocMem

end Blanc.Lift.UniswapV4.PoolManager

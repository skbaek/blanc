import Blanc.Lift.UniswapV4.PoolManager.InitHookPackets
import Blanc.Lift.UniswapV4.PoolManager.InitHookTails

/-! # Observed fields of the fixed-length initialization packets -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

private theorem initAllocator_next {F alloc entry : Frame.Run.Node}
    {dest ptr size saved : U256} {rest : List U256}
    (hcode : F.start.context.code = code) (ha : alloc ∈ Frame.Run.spine F.run)
    (site : (alloc.start.pc, 138) ∈ hookAllocator12aaSites)
    (hpEntry : entry.start.pc = 0x3f25) (reaches : entry ∈ Frame.Run.spine alloc.run)
    (stack : alloc.start.state.stack = dest :: ptr :: size :: saved :: rest) :
    ∃ inner, alloc.parentNext = some inner ∧ inner.start.state.stack = ptr :: size :: saved :: rest ∧
      inner.start.state.memory = alloc.start.state.memory := by
  have sites := site
  simp only [hookAllocator12aaSites, List.mem_cons, List.not_mem_nil, or_false] at sites
  have hpCases : alloc.start.pc = 0x12a9 ∨ alloc.start.pc = 0x138f ∨ alloc.start.pc = 0x1f61 := by
    rcases sites with h | h | h
    · exact .inl (Prod.mk.inj h).1
    · exact .inr (.inl (Prod.mk.inj h).1)
    · exact .inr (.inr (Prod.mk.inj h).1)
  have notSame : entry ≠ alloc := by
    intro same
    rw [same] at hpEntry
    rcases hpCases with h | h | h <;> omega
  obtain ⟨inner, hn⟩ : ∃ inner, alloc.parentNext = some inner := by
    cases next : alloc.parentNext with
    | none =>
      rw [spine_of_parentNext_none next, List.mem_singleton] at reaches
      exact False.elim (notSame reaches)
    | some inner => exact ⟨inner, rfl⟩
  have op : alloc.start.context.code.getOp alloc.start.pc = some (.jump .jump) := by
    rw [spine_context_of_mem ha, hcode]
    rcases hpCases with h | h | h <;> (rw [h]; exact op_jump (by decide +kernel))
  obtain ⟨_, run, _, state⟩ := parentNext_jumpOp op hn
  have burn := (jump_run stack run).2.2
  have post := burn.stack_eq
  rw [state, List.singleton_append, stack] at post
  exact ⟨inner, hn, (List.cons.inj post).2.symm, by rw [← state]; exact burn.memory_eq⟩

/-- Match the observed beforeInit builder suffix to the allocator inputs. -/
theorem beforeInit_tail_fields {F alloc entry : Frame.Run.Node} {dest ptr size saved : U256} {rest : List U256}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (halloc : alloc ∈ Frame.Run.spine F.run) (hpAlloc : alloc.start.pc = 0x138f)
    (hpEntry : entry.start.pc = 0x3f25) (reach : entry ∈ Frame.Run.spine alloc.run)
    (allocStack : alloc.start.state.stack = dest :: ptr :: size :: saved :: rest) :
    ∃ packetHead ∈ Frame.Run.spine F.run, packetHead.start.pc = 0x137a ∧
      entry ∈ Frame.Run.spine packetHead.run ∧
      ∃ (target ret rawPrice currency1Ptr feePtr hookPtr keyPtr price : U256) (tail : List U256),
        packetHead.start.state.stack = target :: ptr :: ret :: rawPrice :: currency1Ptr :: feePtr :: hookPtr :: keyPtr :: price :: tail ∧
        rest = target :: ptr :: ret :: rawPrice :: currency1Ptr :: feePtr :: hookPtr :: keyPtr :: price :: tail ∧
        alloc.start.state.memory.ByteEq ((packetHead.start.state.memory.write
          (ptr + Bytes.toU256 [0xe4]).toNat price.toBytes).write ptr.toNat (Bytes.toU256 [0xe4]).toBytes) := by
  have site : (alloc.start.pc, 138) ∈ hookAllocator12aaSites := by rw [hpAlloc]; decide
  obtain ⟨inner, hinner, innerStack, innerMem⟩ := initAllocator_next hcode halloc site hpEntry reach allocStack
  obtain ⟨packetHead, hh, hpHead, walk, _, beforeAlloc⟩ :=
    beforeInit_tail_trace hcode hpc halloc hpAlloc hinner allocStack
  have depth := beforeInit_tail_length walk
  generalize stackEq : packetHead.start.state.stack = words at depth
  rcases words with _ | ⟨target, _ | ⟨data, _ | ⟨ret, _ | ⟨rawPrice, _ | ⟨currency1Ptr, _ | ⟨feePtr, _ | ⟨hookPtr, _ | ⟨keyPtr, _ | ⟨price, tail⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at depth <;> try omega
  obtain ⟨built, memory⟩ := beforeInit_tail_effect walk stackEq
  have fields := innerStack.symm.trans built
  simp only [List.cons.injEq] at fields
  obtain ⟨dataEq, _, _, restEq⟩ := fields
  subst data
  refine ⟨packetHead, hh, hpHead, spine_mem_spine_trans beforeAlloc reach,
    target, ret, rawPrice, currency1Ptr, feePtr, hookPtr, keyPtr, price, tail, stackEq, restEq, ?_⟩
  rw [← innerMem]
  exact memory

/-- Match the observed afterInit builder suffix to the allocator inputs. -/
theorem afterInit_tail_fields {F alloc entry : Frame.Run.Node} {dest ptr size saved : U256} {rest : List U256}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (halloc : alloc ∈ Frame.Run.spine F.run) (hpAlloc : alloc.start.pc = 0x12a9)
    (hpEntry : entry.start.pc = 0x3f25) (reach : entry ∈ Frame.Run.spine alloc.run)
    (allocStack : alloc.start.state.stack = dest :: ptr :: size :: saved :: rest) :
    ∃ packetHead ∈ Frame.Run.spine F.run, packetHead.start.pc = 0x128d ∧
      entry ∈ Frame.Run.spine packetHead.run ∧
      ∃ (tick target ret price : U256) (tail : List U256),
        packetHead.start.state.stack = tick :: target :: ptr :: ret :: price :: tail ∧
        rest = target :: ptr :: ret :: price :: tail ∧
        alloc.start.state.memory.ByteEq (((packetHead.start.state.memory.write
          (ptr + Bytes.toU256 [0xe4]).toNat tick.toBytes).write
          (ptr + Bytes.toU256 [0x01, 0x04]).toNat price.toBytes).write
          ptr.toNat (Bytes.toU256 [0x01, 0x04]).toBytes) := by
  have site : (alloc.start.pc, 138) ∈ hookAllocator12aaSites := by rw [hpAlloc]; decide
  obtain ⟨inner, hinner, innerStack, innerMem⟩ := initAllocator_next hcode halloc site hpEntry reach allocStack
  obtain ⟨packetHead, hh, hpHead, walk, _, beforeAlloc⟩ :=
    afterInit_tail_trace hcode hpc halloc hpAlloc hinner allocStack
  have depth := afterInit_tail_length walk
  generalize stackEq : packetHead.start.state.stack = words at depth
  rcases words with _ | ⟨tick, _ | ⟨target, _ | ⟨data, _ | ⟨ret, _ | ⟨price, tail⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at depth <;> try omega
  obtain ⟨built, memory⟩ := afterInit_tail_effect walk stackEq
  have fields := innerStack.symm.trans built
  simp only [List.cons.injEq] at fields
  obtain ⟨dataEq, _, _, restEq⟩ := fields
  subst data
  refine ⟨packetHead, hh, hpHead, spine_mem_spine_trans beforeAlloc reach,
    tick, target, ret, price, tail, stackEq, restEq, ?_⟩
  rw [← innerMem]
  exact memory

end Blanc.Lift.UniswapV4.PoolManager

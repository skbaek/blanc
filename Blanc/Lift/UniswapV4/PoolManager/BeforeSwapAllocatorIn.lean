import Blanc.Lift.ShuffleInputs
import Blanc.Lift.UniswapV4.PoolManager.BeforeSwapAllocatorIn3
import Blanc.Lift.UniswapV4.PoolManager.TransferBranchIn
import Blanc.Lift.UniswapV4.PoolManager.CallSites

/-!
# The allocator's return into beforeSwap

The node at `0x3c60` comes from the packet allocator's return at `0x2e6e`.
The census also identifies the physical callers of the shared allocator.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

private def allocatorK (mode : Bool) : List Nat := if mode then [138] else allEntries

private theorem beforeSwapAllocator_false :
    ScanClosed cert (fun pc stack => beforeSwapAllocatorIn false pc stack = true) allEntries := by
  refine scanClosed_of_batches _ allEntries_batches ?_
  intro entries member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · exact beforeSwapAllocator_b0
  · exact beforeSwapAllocator_b1
  · exact beforeSwapAllocator_b2
  · exact beforeSwapAllocator_b3
  · exact beforeSwapAllocator_b4
  · exact beforeSwapAllocator_b5
  · exact beforeSwapAllocator_b6
  · exact beforeSwapAllocator_b7
  · exact beforeSwapAllocator_b8
  · exact beforeSwapAllocator_b9
  · exact beforeSwapAllocator_b10
  · exact beforeSwapAllocator_b11

private theorem beforeSwapAllocator_closed (mode : Bool) :
    ScanClosed cert (fun pc stack => beforeSwapAllocatorIn mode pc stack = true) (allocatorK mode) := by
  cases mode
  · exact beforeSwapAllocator_false
  · exact scanClosed_of_batches [[138]] (fun k hk => ⟨[138], List.mem_singleton_self _, hk⟩)
      (fun entries h => by rw [List.mem_singleton.mp h]; exact beforeSwapAllocator_true)

private theorem soleAllocatorEntry :
    (List.range cert.entries.length).all (fun k => match cert.entries[k]? with
      | some e => !(e.pc == 0x2e2e) || k == 138
      | none => true) = true := by
  decide +kernel

private theorem allocator_entries_length : cert.entries.length = 238 := by decide +kernel

private theorem beforeSwapAllocator_calls :
    CallsIn code cert (fun m pc stack => beforeSwapAllocatorIn m pc stack = true)
      allocatorK (fun ρ => decide (ρ.toNat = 0x3c60)) := by
  refine callsIn_retModeAt (dec := decT) (tpcs := [0x2e2e]) decT_apply ?_ ?_ ?_
  · intro m pc stack h
    simp only [beforeSwapAllocatorIn, Bool.and_eq_true] at h
    exact h.1.2
  · intro k e he
    have hk : k < cert.entries.length := (List.getElem?_eq_some_iff.mp he).1
    simp only [allocatorK, ite_false, Bool.false_eq_true, allEntries, List.mem_range]
    rw [← allocator_entries_length]
    exact hk
  · intro k e he hpc
    have hk : k < cert.entries.length := (List.getElem?_eq_some_iff.mp he).1
    have h := List.all_eq_true.mp soleAllocatorEntry k (List.mem_range.mpr hk)
    simp only [he] at h
    simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at hpc
    simp only [hpc, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at h
    simp only [allocatorK, ite_true, List.mem_singleton]
    exact h

/-- A node at the beforeSwap continuation follows the allocator's return jump. -/
theorem beforeSwap_allocator_ret_pred {F x : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hx : x ∈ Frame.Run.spine F.run) (hp : x.start.pc = 0x3c60) :
    ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some x ∧ y.start.pc = 0x2e6e ∧
      ∃ ret rest, y.start.state.stack = ret :: rest ∧ ret.toNat = 0x3c60 := by
  obtain ⟨y, hy, hnext, hsite, hjump⟩ := spine_jumpIn_mode (p := 0x3c60) (sites := []) (retSites := [0x2e6e])
    (R := fun _ => True)
    cert_check decT_apply beforeSwapAllocator_closed
    (by intro m pc tv stack i ret hq hret; trivial) beforeSwapAllocator_calls
    (fun _ _ _ h => by simp only [beforeSwapAllocatorIn, Bool.and_eq_true] at h; exact h.1.1.1)
    (by decide +kernel) hcode hpc hx hp (by decide)
  have hyp : y.start.pc = 0x2e6e := by
    simpa only [List.nil_append, List.contains_cons, List.contains_nil, Bool.or_false,
      beq_iff_eq] using hsite
  refine ⟨y, hy, hnext, hyp, ?_⟩
  rcases hjump with ⟨-, h⟩ | ⟨hop, _⟩
  · exact h
  · have named : code.getOp 0x2e6e = some (.jump .jump) := op_jump (by decide +kernel)
    rw [hyp, named] at hop
    cases hop

private theorem packetAllocatorSites_jump :
    ∀ p ∈ packetAllocatorSites, code.getOp p = some (.jump .jump) := by
  intro p hp
  simp only [packetAllocatorSites, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact op_jump (by decide +kernel)

/-- A packet allocator entry follows one of its physical caller jumps. -/
theorem packetAllocator_entry_pred {F x : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hx : x ∈ Frame.Run.spine F.run) (hp : x.start.pc = 0x2e2e) :
    ∃ caller ∈ Frame.Run.spine F.run, caller.parentNext = some x ∧
      packetAllocatorSites.contains caller.start.pc = true ∧
      ∃ dest rest, caller.start.state.stack = dest :: rest ∧ dest.toNat = 0x2e2e := by
  have closed : ScanClosed cert (fun pc stack => jumpInAt decT 0x2e2e packetAllocatorSites pc stack = true)
      allEntries := fun k hk e g he hg => by
    have scan := beforeSwapAllocator_false k hk e g he hg
    refine ⟨fun pa h => ?_, scan.2⟩
    have atPair := scan.1 pa h
    simp only [beforeSwapAllocatorIn, Bool.and_eq_true] at atPair
    exact atPair.1.1.2
  obtain ⟨caller, hc, hnext, hsite, hjump⟩ := spine_jumpIn cert_check decT_apply closed
    (by decide +kernel) hcode hpc hx hp (by decide)
  refine ⟨caller, hc, hnext, hsite, ?_⟩
  rcases hjump with ⟨-, h⟩ | ⟨hop, _⟩
  · exact h
  · rw [packetAllocatorSites_jump _ (List.contains_iff_mem.mp hsite)] at hop
    cases hop

/-- The allocator invocation whose return word is the beforeSwap continuation
comes from the shared packet finalizer. -/
theorem beforeSwap_allocator_fromFinalizer {F allocation : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (ha : allocation ∈ Frame.Run.spine F.run) (allocPc : allocation.start.pc = 0x2e2e)
    {ptr size ret : U256} {rest : List U256}
    (allocationStack : allocation.start.state.stack = ptr :: size :: ret :: rest)
    (retPc : ret.toNat = 0x3c60) :
    ∃ caller ∈ Frame.Run.spine F.run, caller.parentNext = some allocation ∧
      caller.start.pc = 0x391a := by
  obtain ⟨caller, hc, next, site, dest, args, stack, _⟩ :=
    packetAllocator_entry_pred hcode hpc ha allocPc
  have jump : caller.start.context.code.getOp caller.start.pc = some (.jump .jump) := by
    rw [spine_context_of_mem hc, hcode]
    exact packetAllocatorSites_jump _ (List.contains_iff_mem.mp site)
  obtain ⟨_, run, _, state⟩ := parentNext_jumpOp jump next
  obtain ⟨_, _, effect⟩ := jump_run stack run
  have concrete : caller.start.state.stack = dest :: ptr :: size :: ret :: rest := by
    rw [← allocationStack, ← state]
    exact effect.stack_eq
  have closed : ScanClosed cert (fun pc a => packetAllocatorOriginOk pc a = true) allEntries :=
    fun k hk e g he hg => by
      have scan := beforeSwapAllocator_false k hk e g he hg
      refine ⟨fun pa member => ?_, scan.2⟩
      have checked := scan.1 pa member
      simp only [beforeSwapAllocatorIn, Bool.and_eq_true] at checked
      exact checked.2
  obtain ⟨a, ρ, words, base, checked, concreteWords, matched⟩ :=
    frame_spine_scan cert_check closed (by decide +kernel) hcode hpc caller hc
  refine ⟨caller, hc, next, ?_⟩
  simp only [packetAllocatorOriginOk, site, ite_true] at checked
  split at checked
  · rename_i saved savedAt
    have hs : List.Forall₂ (AVal.Matches ρ) a words := matched
    obtain ⟨abstractBound, abstractWord⟩ := List.getElem?_eq_some_iff.mp savedAt
    have concreteBound : 3 < words.length := hs.length_eq ▸ abstractBound
    have concreteAt : words[3]? = some ret := by
      rw [← List.getElem?_append_left (l₂ := base) concreteBound, ← concreteWords, concrete]
      rfl
    have concreteWord := (List.getElem?_eq_some_iff.mp concreteAt).2
    have word := hs.get abstractBound concreteBound
    change AVal.Matches ρ a[3] words[3] at word
    rw [abstractWord, concreteWord] at word
    change ret = saved at word
    rw [← word, retPc] at checked
    simpa only [bne_self_eq_false, Bool.false_or, beq_iff_eq] using checked
  · simp only [Bool.false_eq_true] at checked

private def beforeSwapTailPreds : List (Nat × Nat) :=
  [(0x3c65, 0x3c62), (0x3c62, 0x3c61), (0x3c61, 0x3c60)]

private theorem beforeSwapTailPreds_ok :
    startsAllAt (predOkT beforeSwapTailPreds) 0 (starts code.data.toList 0) code.data.toList = true := by
  decide +kernel

/-- The beforeSwap caller copies the hook address from the continuation's
stack and preserves its packet memory until the shared helper. -/
theorem beforeSwap_helper_fromContinuation {F caller entry : Frame.Run.Node}
    (hcode : F.start.context.code = Blanc.V4.managerCode) (hpc : F.start.pc = 0)
    (hc : caller ∈ Frame.Run.spine F.run) (hcaller : caller.start.pc = 0x3c65)
    (hentry : caller.parentNext = some entry) :
    ∃ cont ∈ Frame.Run.spine F.run, cont.start.pc = 0x3c60 ∧
      ∃ (data hookRet target : U256) (rest : List U256),
        cont.start.state.stack = data :: hookRet :: target :: rest ∧
        entry.start.state.stack = target :: data :: hookRet :: target :: rest ∧
        entry.start.state.memory = cont.start.state.memory ∧
        entry ∈ Frame.Run.spine cont.run := by
  obtain ⟨push, hpush, pnext, pp, pc⟩ := spine_backT beforeSwapTailPreds_ok hcode hpc hc hcaller
    (by decide) (p0 := 0x3c62) ⟨by decide, by decide +kernel⟩
  obtain ⟨dup, hdup, dnext, dp, dc⟩ := spine_backT beforeSwapTailPreds_ok hcode hpc hpush pp
    (by decide) (p0 := 0x3c61) ⟨by decide, by decide +kernel⟩
  obtain ⟨cont, hcont, cnext, cp, cc⟩ := spine_backT beforeSwapTailPreds_ok hcode hpc hdup dp
    (by decide) (p0 := 0x3c60) ⟨by decide, by decide +kernel⟩
  have code' : F.start.context.code = code := by rw [hcode, code_eq_managerCode]
  have opDest : cont.start.context.code.getOp cont.start.pc = some (.jump .jumpdest) := by
    rw [cc, cp, ← code_eq_managerCode]
    exact op_jump (by decide +kernel)
  obtain ⟨_, crun, _, cstate⟩ := parentNext_jumpOp opDest cnext
  have destStep := (jumpdest_run crun).2.2
  have dupStack : dup.start.state.stack = cont.start.state.stack := by
    rw [← cstate, destStep.stack_eq]
  have dRun := run_of_parentNext dnext dc (n := .plain (.dup 2)) (by rw [dp]; decide +kernel)
  obtain ⟨target, readTarget⟩ := step_dup_input dRun
  rw [dupStack] at readTarget
  generalize htail : cont.start.state.stack = tail at readTarget
  change tail[2]? = some target at readTarget
  obtain ⟨data, hookRet, rest, hshape⟩ : ∃ data hookRet rest, tail = data :: hookRet :: target :: rest := by
    cases tail with
    | nil => simp only [List.getElem?_nil, reduceCtorEq] at readTarget
    | cons data afterData =>
      cases afterData with
      | nil => simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at readTarget
      | cons hookRet afterRet =>
        cases afterRet with
        | nil => simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at readTarget
        | cons word rest =>
          change some word = some target at readTarget
          cases readTarget
          exact ⟨data, hookRet, rest, rfl⟩
  have contStack := htail.trans hshape
  have dupStep := step_dup (by rw [dupStack, contStack]; rfl) dRun
  have pRun := run_of_parentNext pnext pc (n := .push [0x3f, 0x25] (by decide)) (by rw [pp]; decide +kernel)
  have pushStep := step_push pRun
  have callerStack : caller.start.state.stack = Bytes.toU256 [0x3f, 0x25] ::
      target :: data :: hookRet :: target :: rest := by
    rw [pushStep.1, dupStep.1, dupStack, contStack]
  have opCall : caller.start.context.code.getOp caller.start.pc = some (.jump .jump) := by
    rw [spine_context_of_mem hc, code', hcaller]
    exact op_jump (by decide +kernel)
  obtain ⟨_, hrun, _, hstate⟩ := parentNext_jumpOp opCall hentry
  obtain ⟨_, _, callStep⟩ := jump_run callerStack hrun
  have pushed := callStep.stack_eq
  rw [hstate, callerStack] at pushed
  refine ⟨cont, hcont, cp, data, hookRet, target, rest, contStack, (List.cons.inj pushed).2.symm, ?_, ?_⟩
  · rw [← hstate, callStep.memory_eq, pushStep.2.1, dupStep.2.1, ← cstate, destStep.memory_eq]
  · rw [spine_of_parentNext_some cnext, spine_of_parentNext_some dnext,
      spine_of_parentNext_some pnext, spine_of_parentNext_some hentry]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (spine_self_mem entry))))

/-- The beforeSwap hook caller copies the hook address from the allocator's
returned stack and forwards the packet memory to the shared helper. -/
theorem beforeSwap_helper_fromAllocator {F caller entry : Frame.Run.Node}
    (hcode : F.start.context.code = Blanc.V4.managerCode) (hpc : F.start.pc = 0)
    (hc : caller ∈ Frame.Run.spine F.run) (hcaller : caller.start.pc = 0x3c65)
    (hentry : caller.parentNext = some entry) :
    ∃ returned ∈ Frame.Run.spine F.run, returned.start.pc = 0x2e6e ∧
      ∃ (ret data hookRet target : U256) (rest : List U256),
        returned.start.state.stack = ret :: data :: hookRet :: target :: rest ∧
        ret.toNat = 0x3c60 ∧
        entry.start.state.stack = target :: data :: hookRet :: target :: rest ∧
        entry.start.state.memory = returned.start.state.memory := by
  obtain ⟨cont, hcont, cp, data, hookRet, target, rest, contStack, entryStack, entryMemory, _⟩ :=
    beforeSwap_helper_fromContinuation hcode hpc hc hcaller hentry
  have code' : F.start.context.code = code := by rw [hcode, code_eq_managerCode]
  obtain ⟨returned, hreturned, rnext, rp, ret, tail, stack, retPc⟩ :=
    beforeSwap_allocator_ret_pred code' hpc hcont cp
  have opReturn : returned.start.context.code.getOp returned.start.pc = some (.jump .jump) := by
    rw [spine_context_of_mem hreturned, code', rp]
    exact op_jump (by decide +kernel)
  obtain ⟨_, rrun, _, rstate⟩ := parentNext_jumpOp opReturn rnext
  obtain ⟨_, _, returnedStep⟩ := jump_run stack rrun
  have returnedStack := returnedStep.stack_eq
  rw [rstate, contStack] at returnedStack
  have returnedMemory : cont.start.state.memory = returned.start.state.memory := by
    rw [← rstate]
    exact returnedStep.memory_eq
  exact ⟨returned, hreturned, rp, ret, data, hookRet, target, rest,
    returnedStack, retPc, entryStack, entryMemory.trans returnedMemory⟩

end Blanc.Lift.UniswapV4.PoolManager

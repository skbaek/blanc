import Blanc.Lift.UniswapV4.PositionManager.ViewSites
import Blanc.Lift.WordBits

/-! # The position-manager receive and unknown-selector path -/

namespace Blanc.Lift.UniswapV4.PositionManager.FallbackDispatch

open Jaune Blanc.Chain Blanc.Lift

private def quietAt (pc : Nat) := ViewSites.quiet (CallSites.decT pc)

private structure Comparison where
  selectorBytes : Bytes
  selectorFits : selectorBytes.length ≤ 32
  jumpBytes : Bytes
  jumpFits : jumpBytes.length ≤ 32

private def Comparison.selPush (c : Comparison) : NextOp :=
  .push c.selectorBytes c.selectorFits

private def Comparison.jumpPush (c : Comparison) : NextOp :=
  .push c.jumpBytes c.jumpFits

private def Comparison.afterSelector (c : Comparison) (pc : Nat) := pc + 1 + c.selPush.size
private def Comparison.afterJumpPush (c : Comparison) (pc : Nat) := c.afterSelector pc + 1 + c.jumpPush.size
private def Comparison.next (c : Comparison) (pc : Nat) := c.afterJumpPush pc + 1

private def Comparison.check (c : Comparison) (pc : Nat) : Bool :=
  let afterSel := c.afterSelector pc
  nextAtD CallSites.decT pc (.plain (.dup 0)) &&
    nextAtD CallSites.decT (pc + 1) c.selPush &&
    nextAtD CallSites.decT afterSel (.plain .eq) &&
    nextAtD CallSites.decT (afterSel + 1) c.jumpPush &&
    jumpAtD CallSites.decT (c.afterJumpPush pc) .jumpi &&
    [pc, pc + 1, afterSel, afterSel + 1, c.afterJumpPush pc].all quietAt

private def comparisons : List Comparison :=
  [⟨[0x2a, 0x3e, 0x3a], by decide, [0x02, 0x90], by decide⟩,
   ⟨[0x01, 0xff, 0xc9, 0xa7], by decide, [0x02, 0x8b], by decide⟩,
   ⟨[0x05, 0xc1, 0xee, 0x20], by decide, [0x02, 0x86], by decide⟩,
   ⟨[0x06, 0xfd, 0xde, 0x03], by decide, [0x02, 0x81], by decide⟩,
   ⟨[0x08, 0x18, 0x12, 0xfc], by decide, [0x02, 0x7c], by decide⟩,
   ⟨[0x09, 0x5e, 0xa7, 0xb3], by decide, [0x02, 0x77], by decide⟩,
   ⟨[0x0f, 0x57, 0x30, 0xf1], by decide, [0x02, 0x72], by decide⟩,
   ⟨[0x12, 0x26, 0x1e, 0xe7], by decide, [0x02, 0x6d], by decide⟩,
   ⟨[0x16, 0xa2, 0x41, 0x31], by decide, [0x02, 0x68], by decide⟩,
   ⟨[0x1e, 0xfe, 0xed, 0x33], by decide, [0x02, 0x63], by decide⟩,
   ⟨[0x23, 0xb8, 0x72, 0xdd], by decide, [0x02, 0x5e], by decide⟩,
   ⟨[0x2b, 0x67, 0xb5, 0x70], by decide, [0x02, 0x59], by decide⟩,
   ⟨[0x2b, 0x92, 0x61, 0xde], by decide, [0x02, 0x54], by decide⟩,
   ⟨[0x36, 0x44, 0xe5, 0x15], by decide, [0x02, 0x4f], by decide⟩,
   ⟨[0x3a, 0xea, 0x60, 0xf0], by decide, [0x02, 0x4a], by decide⟩,
   ⟨[0x42, 0x84, 0x2e, 0x0e], by decide, [0x02, 0x45], by decide⟩,
   ⟨[0x47, 0x67, 0x56, 0x5f], by decide, [0x02, 0x40], by decide⟩,
   ⟨[0x4a, 0xa4, 0xa4, 0xfc], by decide, [0x02, 0x3b], by decide⟩,
   ⟨[0x4a, 0xfe, 0x39, 0x3c], by decide, [0x02, 0x36], by decide⟩,
   ⟨[0x50, 0x2e, 0x1a, 0x16], by decide, [0x02, 0x31], by decide⟩,
   ⟨[0x5a, 0x9d, 0x7a, 0x68], by decide, [0x02, 0x2c], by decide⟩,
   ⟨[0x63, 0x52, 0x21, 0x1e], by decide, [0x02, 0x27], by decide⟩,
   ⟨[0x70, 0xa0, 0x82, 0x31], by decide, [0x02, 0x22], by decide⟩,
   ⟨[0x75, 0x79, 0x4a, 0x3c], by decide, [0x02, 0x1d], by decide⟩,
   ⟨[0x7b, 0xa0, 0x3a, 0xad], by decide, [0x02, 0x18], by decide⟩,
   ⟨[0x86, 0xb6, 0xbe, 0x7d], by decide, [0x02, 0x13], by decide⟩,
   ⟨[0x89, 0x09, 0x7a, 0x6a], by decide, [0x02, 0x0e], by decide⟩,
   ⟨[0x91, 0xdd, 0x73, 0x46], by decide, [0x02, 0x09], by decide⟩,
   ⟨[0x95, 0xd8, 0x9b, 0x41], by decide, [0x02, 0x04], by decide⟩,
   ⟨[0xa2, 0x2c, 0xb4, 0x65], by decide, [0x01, 0xff], by decide⟩,
   ⟨[0xac, 0x96, 0x50, 0xd8], by decide, [0x01, 0xfa], by decide⟩,
   ⟨[0xad, 0x0b, 0x27, 0xfb], by decide, [0x01, 0xf5], by decide⟩,
   ⟨[0xb8, 0x8d, 0x4f, 0xde], by decide, [0x01, 0xf0], by decide⟩,
   ⟨[0xc8, 0x7b, 0x56, 0xdd], by decide, [0x01, 0xeb], by decide⟩,
   ⟨[0xd7, 0x37, 0xd0, 0xc7], by decide, [0x01, 0xe6], by decide⟩,
   ⟨[0xdc, 0x4c, 0x90, 0xd3], by decide, [0x01, 0xe1], by decide⟩,
   ⟨[0xdd, 0x46, 0x50, 0x8f], by decide, [0x01, 0xdc], by decide⟩,
   ⟨[0xe9, 0x85, 0xe9, 0xc5], by decide, [0x01, 0xd7], by decide⟩]

private def chainCheck (pc : Nat) : List Comparison → Bool
  | [] => pc == 0x1c9
  | test :: rest => test.check pc && chainCheck (test.next pc) rest

private theorem compiled_comparisons : chainCheck 0x28 comparisons = true := by decide +kernel

private theorem miss_step {test : Comparison} {pc : Nat} {nd : Frame.Run.Node} {word : U256}
    {base : List U256} (checked : test.check pc = true) (notFound : word ≠ test.selectorBytes.toU256)
    (hc : nd.start.context.code = code) (hp : nd.start.pc = pc)
    (hs : nd.start.state.stack = word :: base)
    (suffix : ∀ next : Frame.Run.Node, next.start.context.code = code →
      next.start.pc = test.next pc → next.start.state.stack = word :: base →
      ∀ x ∈ Frame.Run.spine next.run, quietAt x.start.pc = true) :
    ∀ x ∈ Frame.Run.spine nd.run, quietAt x.start.pc = true := by
  simp only [Comparison.check, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨⟨dup, selPush⟩, compare⟩, destPush⟩, branch⟩, quiet⟩ := checked
  generalize hctx : nd.start.context = ctx at hc
  have quietAtPc := List.all_eq_true.mp quiet
  apply walk_next (Q := fun p => quietAt p = true) (n := .plain (.dup 0)) hctx hp
    (by rw [hc]; exact CallSites.op_next dup) (quietAtPc _ List.mem_cons_self)
  intro n1 hc1 hp1 run1
  have stack1 : n1.start.state.stack = word :: word :: base := by
    have effect := (step_dup (by rw [hs]; rfl) run1).1
    rwa [hs] at effect
  apply walk_next (Q := fun p => quietAt p = true) hc1 hp1
    (by rw [hc]; exact CallSites.op_next selPush)
    (quietAtPc _ (List.mem_cons_of_mem _ List.mem_cons_self))
  intro n2 hc2 hp2 run2
  have stack2 := (step_push run2).1
  rw [stack1] at stack2
  apply walk_next (Q := fun p => quietAt p = true) hc2 hp2
    (by rw [hc]; exact CallSites.op_next compare)
    (quietAtPc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  intro n3 hc3 hp3 run3
  have stack3 := (step_binary (op := .eq) rfl stack2 run3).1
  rw [U256.eqCheck_eq_zero_iff.mpr (Ne.symm notFound)] at stack3
  apply walk_next (Q := fun p => quietAt p = true) hc3 hp3
    (by rw [hc]; exact CallSites.op_next destPush)
    (quietAtPc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  intro n4 hc4 hp4 run4
  have stack4 := (step_push run4).1
  rw [stack3] at stack4
  apply walk_jump (Q := fun p => quietAt p = true) hc4 hp4
    (by rw [hc]; exact CallSites.op_jump branch)
    (quietAtPc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  intro next r hc5 branched pcEq stateEq
  obtain ⟨pcStep, _, popped⟩ := jumpi_run stack4 branched
  have nextPc : next.start.pc = test.next pc := by
    rw [← pcEq, pcStep, hp4, ite_eq_left rfl]
    rfl
  apply suffix next (hc5 ▸ hc) nextPc
  rw [← stateEq]
  simpa only [List.append_nil] using
    (tail2_stack (S0 := word :: base) (base := []) (by simpa only [List.append_nil] using stack4) popped)

private theorem walk_comparisons {tests : List Comparison} {nd : Frame.Run.Node} {pc : Nat}
    {word : U256} {base : List U256} (checked : chainCheck pc tests = true)
    (absent : word ∉ tests.map (fun c => c.selectorBytes.toU256))
    (hc : nd.start.context.code = code) (hp : nd.start.pc = pc)
    (hs : nd.start.state.stack = word :: base)
    (last : ∀ next : Frame.Run.Node, next.start.context.code = code →
      next.start.pc = 0x1c9 → next.start.state.stack = word :: base →
      ∀ x ∈ Frame.Run.spine next.run, quietAt x.start.pc = true) :
    ∀ x ∈ Frame.Run.spine nd.run, quietAt x.start.pc = true := by
  induction tests generalizing nd pc with
  | nil =>
    simp only [chainCheck, beq_iff_eq] at checked
    exact last nd hc (hp.trans checked) hs
  | cons test rest ih =>
    simp only [chainCheck, Bool.and_eq_true] at checked
    apply miss_step checked.1 (fun eq => absent (List.mem_cons.mpr (.inl eq))) hc hp hs
    intro next hcode nextPc nextStack
    exact ih checked.2 (fun h => absent (List.mem_cons_of_mem _ h)) hcode nextPc nextStack

private def lastSelector : Bytes := [0xf7, 0x02, 0x04, 0x05]

/-- All selectors matched by the deployed dispatcher, in bytecode order. -/
def dispatchedSelectors : List Nat :=
  comparisons.map (fun c => c.selectorBytes.toU256.toNat) ++ [lastSelector.toU256.toNat]

private theorem short_checked : scanInB (fun p _ => quietAt p) CallSites.shortK
    (treeScan cert.entries 0x0e [] t_000e_c1) = true := by decide +kernel

private theorem short_closed : scanClosedB cert (fun p _ => quietAt p) CallSites.shortK = true :=
  by decide +kernel

private theorem miss_last {nd : Frame.Run.Node} {word : U256} {base : List U256}
    (absent : word ≠ lastSelector.toU256)
    (hc : nd.start.context.code = code) (hp : nd.start.pc = 0x1c9)
    (hs : nd.start.state.stack = word :: base) :
    ∀ x ∈ Frame.Run.spine nd.run, quietAt x.start.pc = true := by
  generalize hctx : nd.start.context = ctx at hc
  apply walk_next (Q := fun p => quietAt p = true) (n := .push lastSelector (by decide)) hctx hp
    (by rw [hc]; exact CallSites.op_next (by decide +kernel)) (by decide +kernel)
  intro n1 hc1 hp1 run1
  have stack1 := (step_push run1).1
  rw [hs] at stack1
  apply walk_next (Q := fun p => quietAt p = true) (n := .plain .sub) hc1 hp1
    (by rw [hc]; exact CallSites.op_next (by decide +kernel)) (by decide +kernel)
  intro n2 hc2 hp2 run2
  have stack2 := (step_binary (op := .sub) rfl stack1 run2).1
  apply walk_next (Q := fun p => quietAt p = true) (n := .push [0x00, 0x0e] (by decide)) hc2 hp2
    (by rw [hc]; exact CallSites.op_next (by decide +kernel)) (by decide +kernel)
  intro n3 hc3 hp3 run3
  have stack3 := (step_push run3).1
  rw [stack2] at stack3
  apply walk_jump (Q := fun p => quietAt p = true) (j := .jumpi) hc3 hp3
    (by rw [hc]; exact CallSites.op_jump (by decide +kernel)) (by decide +kernel)
  intro next r hc4 jumped pcEq _
  have nonzero : lastSelector.toU256 - word ≠ 0 :=
    fun h => absent (WordBits.U256.sub_eq_zero_iff'.mp h).symm
  obtain ⟨pcStep, _, _⟩ := jumpi_run stack3 jumped
  have atShort : next.start.pc = 0x0e := by
    rw [← pcEq, pcStep, ite_eq_right nonzero]
    rfl
  exact CallSites.short_scan short_checked short_closed (hc4 ▸ hc) atShort

/-- An unknown selector reaches only the comparison chain and the quiet revert/receive arm. -/
theorem fallback_spine {F x : Frame.Run.Node} {sel : Nat} (absent : sel ∉ dispatchedSelectors)
    (small : sel < 2 ^ 32) (hc : F.start.context.code = code)
    (hp : F.start.pc = 0) (hs : F.start.state.stack = [])
    (selected : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>>
      (Bytes.toU256 [0xe0]).toNat = sel.toU256)
    (hx : x ∈ Frame.Run.spine F.run) :
    ViewSites.quiet (x.start.context.code.getOp x.start.pc) = true := by
  have readBack : sel.toU256.toNat = sel := U256.toNat_toU256_of_lt (by omega)
  have absentTests : sel.toU256 ∉ comparisons.map (fun c => c.selectorBytes.toU256) := by
    intro member
    obtain ⟨c, hc, eq⟩ := List.mem_map.mp member
    have val := (congrArg U256.toNat eq).trans readBack
    exact absent (List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, val⟩))
  have absentLast : sel.toU256 ≠ lastSelector.toU256 := by
    intro eq
    have val := readBack.symm.trans (congrArg U256.toNat eq)
    exact absent (List.mem_append_right _ (List.mem_singleton.mpr val))
  rw [spine_context_of_mem hx, hc, ← CallSites.decT_apply]
  apply CallSites.selector_spine (Q := fun p => quietAt p = true)
    (List.all_eq_true.mp (show CallSites.selectorPrologue.all quietAt = true by decide +kernel))
    _ _ hc hp hs selected x hx
  · exact fun _ => CallSites.short_scan short_checked short_closed
  · intro _ hcode hpc _ stack
    exact walk_comparisons compiled_comparisons absentTests hcode hpc stack
      (fun _ => miss_last absentLast)

end Blanc.Lift.UniswapV4.PositionManager.FallbackDispatch

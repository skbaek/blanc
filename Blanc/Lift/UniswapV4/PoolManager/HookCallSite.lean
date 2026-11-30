import Blanc.Lift.UniswapV4.PoolManager.TransferSite

/-!
# The shared PoolManager hook call

The hook call at `0x3f37` reads the ABI packet prepared by the caller of the
helper at `0x3f25`. The helper adjusts the input pointer past the size word
and leaves the packet bytes intact. This walk applies as soon as the child
spawns, including when the child or the enclosing frame later fails.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

private def hookPreds : List (Nat × Nat) :=
  [(0x3f37, 0x3f36),
   (0x3f36, 0x3f35),
   (0x3f35, 0x3f34),
   (0x3f34, 0x3f33),
   (0x3f33, 0x3f32),
   (0x3f32, 0x3f31),
   (0x3f31, 0x3f30),
   (0x3f30, 0x3f2e),
   (0x3f2e, 0x3f2d),
   (0x3f2d, 0x3f2c),
   (0x3f2c, 0x3f2b),
   (0x3f2b, 0x3f2a),
   (0x3f2a, 0x3f29),
   (0x3f29, 0x3f28),
   (0x3f28, 0x3f27),
   (0x3f27, 0x3f26),
   (0x3f26, 0x3f25)]

private theorem hookPreds_ok :
    startsAllAt (predOkT hookPreds) 0 (starts code.data.toList 0) code.data.toList = true := by
  decide +kernel

private theorem hookPreds_noJump :
    hookPreds.all (fun pair => jumpable code pair.1 == false) = true := by
  decide +kernel

private theorem hookBack {F x : Frame.Run.Node} (hcode : F.start.context.code = Blanc.V4.managerCode)
    (hpc : F.start.pc = 0) (hx : x ∈ Frame.Run.spine F.run) {q : Nat} (hq : x.start.pc = q)
    (p : Nat) (hne : q ≠ 0) (hlookup : hookPreds.lookup q = some p) :
    ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some x ∧ y.start.pc = p ∧
      y.start.context.code = Blanc.V4.managerCode := by
  obtain ⟨before, after, splitPreds, _⟩ := List.lookup_eq_some_iff.mp hlookup
  have member : (q, p) ∈ hookPreds := by
    rw [splitPreds]
    exact List.mem_append.mpr (.inr (List.mem_cons_self ..))
  have noJump : jumpable code q = false :=
    beq_iff_eq.mp (List.all_eq_true.mp hookPreds_noJump (q, p) member)
  exact spine_backT hookPreds_ok hcode hpc hx hq hne ⟨hlookup, noJump⟩

private theorem hookStep {x y : Frame.Run.Node} {p : Nat}
    (h : x.parentNext = some y) (hc : x.start.context.code = Blanc.V4.managerCode) (hp : x.start.pc = p)
    (op : NextOp) (hop : nextAtD decT p op = true) :
    NextOp.Run x.start.context x.start.state op y.start.state :=
  run_of_parentNext h hc (by rw [hp]; exact hop)

/-- At the hook call, the stack and input memory come from the shared helper's entry. -/
theorem hookCall_entry_input {F x : Frame.Run.Node} (hcode : F.start.context.code = Blanc.V4.managerCode)
    (hpc : F.start.pc = 0) (hx : x ∈ Frame.Run.spine F.run) (hp : x.start.pc = 0x3f37) :
    ∃ entry ∈ Frame.Run.spine F.run, entry.start.pc = 0x3f25 ∧
      ∀ (target data ret : U256) (rest : List U256), entry.start.state.stack = target :: data :: ret :: rest →
        (∃ gas, x.start.state.stack = gas :: target :: 0 :: (data + Bytes.toU256 [0x20]) ::
          entry.start.state.memory.wordAt data.toNat :: 0 :: 0 :: data :: target :: ret ::
          (data + Bytes.toU256 [0x20]) :: rest) ∧ x.start.state.memory.ByteEq entry.start.state.memory := by
  obtain ⟨n16, nextMem16, h16, p16, hc16⟩ :=
    hookBack hcode hpc hx hp 0x3f36 (by decide) (by decide)
  obtain ⟨n15, nextMem15, h15, p15, hc15⟩ :=
    hookBack hcode hpc nextMem16 p16 0x3f35 (by decide) (by decide)
  obtain ⟨n14, nextMem14, h14, p14, hc14⟩ :=
    hookBack hcode hpc nextMem15 p15 0x3f34 (by decide) (by decide)
  obtain ⟨n13, nextMem13, h13, p13, hc13⟩ :=
    hookBack hcode hpc nextMem14 p14 0x3f33 (by decide) (by decide)
  obtain ⟨n12, nextMem12, h12, p12, hc12⟩ :=
    hookBack hcode hpc nextMem13 p13 0x3f32 (by decide) (by decide)
  obtain ⟨n11, nextMem11, h11, p11, hc11⟩ :=
    hookBack hcode hpc nextMem12 p12 0x3f31 (by decide) (by decide)
  obtain ⟨n10, nextMem10, h10, p10, hc10⟩ :=
    hookBack hcode hpc nextMem11 p11 0x3f30 (by decide) (by decide)
  obtain ⟨n9, nextMem9, h9, p9, hc9⟩ :=
    hookBack hcode hpc nextMem10 p10 0x3f2e (by decide) (by decide)
  obtain ⟨n8, nextMem8, h8, p8, hc8⟩ :=
    hookBack hcode hpc nextMem9 p9 0x3f2d (by decide) (by decide)
  obtain ⟨n7, nextMem7, h7, p7, hc7⟩ :=
    hookBack hcode hpc nextMem8 p8 0x3f2c (by decide) (by decide)
  obtain ⟨n6, nextMem6, h6, p6, hc6⟩ :=
    hookBack hcode hpc nextMem7 p7 0x3f2b (by decide) (by decide)
  obtain ⟨n5, nextMem5, h5, p5, hc5⟩ :=
    hookBack hcode hpc nextMem6 p6 0x3f2a (by decide) (by decide)
  obtain ⟨n4, nextMem4, h4, p4, hc4⟩ :=
    hookBack hcode hpc nextMem5 p5 0x3f29 (by decide) (by decide)
  obtain ⟨n3, nextMem3, h3, p3, hc3⟩ :=
    hookBack hcode hpc nextMem4 p4 0x3f28 (by decide) (by decide)
  obtain ⟨n2, nextMem2, h2, p2, hc2⟩ :=
    hookBack hcode hpc nextMem3 p3 0x3f27 (by decide) (by decide)
  obtain ⟨n1, nextMem1, h1, p1, hc1⟩ :=
    hookBack hcode hpc nextMem2 p2 0x3f26 (by decide) (by decide)
  obtain ⟨n0, entryMem, h0, p0, hc0⟩ :=
    hookBack hcode hpc nextMem1 p1 0x3f25 (by decide) (by decide)
  refine ⟨n0, entryMem, p0, ?_⟩
  intro target data ret rest entryStack
  let size := n0.start.state.memory.wordAt data.toNat
  let input := data + Bytes.toU256 [0x20]
  obtain ⟨_, jump, _, state⟩ := parentNext_jumpOp
    (by rw [hc0, p0]; exact getOp_managerCode_jump (j := .jumpdest) (by decide +kernel)) h0
  obtain ⟨_, _, first⟩ := jumpdest_run jump
  have stack1 : n1.start.state.stack = target :: data :: ret :: rest := by
    rw [← state, first.stack_eq, entryStack]
  have firstMemory : n1.start.state.memory = n0.start.state.memory := by
    rw [← state, first.memory_eq]
  have step1 := hookStep h1 hc1 p1 (.plain (.swap 1)) (by decide +kernel)
  have fact1 := step_swap stack1 rfl step1
  have stack2 : n2.start.state.stack =
      ret :: data :: target :: rest := fact1.1
  have step2 := hookStep h2 hc2 p2 (.plain (.swap 0)) (by decide +kernel)
  have fact2 := step_swap stack2 rfl step2
  have stack3 : n3.start.state.stack =
      data :: ret :: target :: rest := fact2.1
  have step3 := hookStep h3 hc3 p3 (.plain (.swap 1)) (by decide +kernel)
  have fact3 := step_swap stack3 rfl step3
  have stack4 : n4.start.state.stack =
      target :: ret :: data :: rest := fact3.1
  have step4 := hookStep h4 hc4 p4 (.plain (.dup 2)) (by decide +kernel)
  have fact4 := step_dup (by rw [stack4]; rfl) step4
  have stack5 : n5.start.state.stack =
      data :: target :: ret :: data :: rest := by rw [fact4.1, stack4]
  have step5 := hookStep h5 hc5 p5 (.plain .mload) (by decide +kernel)
  have fact5 := step_mload stack5 step5
  have beforeLoad : n5.start.state.memory = n0.start.state.memory := by
    rw [fact4.2.1, fact3.2.1, fact2.2.1, fact1.2.1, firstMemory]
  have stack6 : n6.start.state.stack =
      size :: target :: ret :: data :: rest := by rw [fact5.1, beforeLoad]
  have step6 := hookStep h6 hc6 p6 (.plain (.swap 2)) (by decide +kernel)
  have fact6 := step_swap stack6 rfl step6
  have stack7 : n7.start.state.stack =
      data :: target :: ret :: size :: rest := fact6.1
  have step7 := hookStep h7 hc7 p7 (.push [] (by decide)) (by decide +kernel)
  have fact7 := step_push step7
  have stack8 : n8.start.state.stack =
      0 :: data :: target :: ret :: size :: rest := by
    rw [fact7.1, stack7, show Bytes.toU256 [] = (0 : U256) by decide]
  have step8 := hookStep h8 hc8 p8 (.plain (.dup 0)) (by decide +kernel)
  have fact8 := step_dup (by rw [stack8]; rfl) step8
  have stack9 : n9.start.state.stack =
      0 :: 0 :: data :: target :: ret :: size :: rest := by rw [fact8.1, stack8]
  have step9 := hookStep h9 hc9 p9 (.push [0x20] (by decide)) (by decide +kernel)
  have fact9 := step_push step9
  have stack10 : n10.start.state.stack =
      Bytes.toU256 [0x20] :: 0 :: 0 :: data :: target :: ret :: size :: rest := by rw [fact9.1, stack9]
  have step10 := hookStep h10 hc10 p10 (.plain (.dup 3)) (by decide +kernel)
  have fact10 := step_dup (by rw [stack10]; rfl) step10
  have stack11 : n11.start.state.stack =
      data :: Bytes.toU256 [0x20] :: 0 :: 0 :: data :: target :: ret :: size :: rest := by rw [fact10.1, stack10]
  have step11 := hookStep h11 hc11 p11 (.plain .add) (by decide +kernel)
  have fact11 := step_binary (op := .add) rfl stack11 step11
  have stack12 : n12.start.state.stack =
      input :: 0 :: 0 :: data :: target :: ret :: size :: rest := fact11.1
  have step12 := hookStep h12 hc12 p12 (.plain (.swap 5)) (by decide +kernel)
  have fact12 := step_swap stack12 rfl step12
  have stack13 : n13.start.state.stack =
      size :: 0 :: 0 :: data :: target :: ret :: input :: rest := fact12.1
  have step13 := hookStep h13 hc13 p13 (.plain (.dup 6)) (by decide +kernel)
  have fact13 := step_dup (by rw [stack13]; rfl) step13
  have stack14 : n14.start.state.stack =
      input :: size :: 0 :: 0 :: data :: target :: ret :: input :: rest := by rw [fact13.1, stack13]
  have step14 := hookStep h14 hc14 p14 (.plain (.dup 2)) (by decide +kernel)
  have fact14 := step_dup (by rw [stack14]; rfl) step14
  have stack15 : n15.start.state.stack =
      0 :: input :: size :: 0 :: 0 :: data :: target :: ret :: input :: rest := by rw [fact14.1, stack14]
  have step15 := hookStep h15 hc15 p15 (.plain (.dup 6)) (by decide +kernel)
  have fact15 := step_dup (by rw [stack15]; rfl) step15
  have stack16 : n16.start.state.stack =
      target :: 0 :: input :: size :: 0 :: 0 :: data :: target :: ret :: input :: rest := by rw [fact15.1, stack15]
  have step16 := hookStep h16 hc16 p16 (.plain .gas) (by decide +kernel)
  have fact16 := step_gas step16
  have stack17 : x.start.state.stack =
      x.start.state.gasLeft.toU256 :: target :: 0 :: input :: size :: 0 :: 0 :: data :: target :: ret :: input :: rest := by rw [fact16.1, stack16]
  have afterLoad : x.start.state.memory = n6.start.state.memory := by
    rw [fact16.2.1, fact15.2.1, fact14.2.1, fact13.2.1, fact12.2.1,
      fact11.2.1, fact10.2.1, fact9.2.1, fact8.2.1, fact7.2.1, fact6.2.1]
  refine ⟨⟨_, stack17⟩, ?_⟩
  rw [afterLoad, ← beforeLoad]
  exact fact5.2.1

/-- A child spawned there reads the same packet, in every outcome of the enclosing frame. -/
theorem managerFrame_hook_input_from_entry {F x : Frame.Run.Node} {sp : Spawn}
    (hcode : F.start.context.code = Blanc.V4.managerCode) (hpc : F.start.pc = 0)
    (hx : x ∈ Frame.Run.spine F.run) (hp : x.start.pc = 0x3f37)
    (hn : x.start.context.block.rules.stateGas = none) (hsp : nodeSpawn x = some sp) :
    ∃ entry ∈ Frame.Run.spine F.run, entry.start.pc = 0x3f25 ∧
      ∀ (target data ret : U256) (rest : List U256), entry.start.state.stack = target :: data :: ret :: rest →
        sp.child.message.kind = .call ∧ sp.child.message.target = some target.toAddress ∧
        sp.child.message.context.recipient = target.toAddress ∧
        sp.child.message.context.caller = x.start.context.recipient ∧
        sp.child.message.context.value = 0 ∧
        sp.child.message.context.calldata =
          (entry.start.state.memory.read (data + Bytes.toU256 [0x20]).toNat
            (entry.start.state.memory.wordAt data.toNat).toNat).1 := by
  obtain ⟨entry, he, hepc, walk⟩ := hookCall_entry_input hcode hpc hx hp
  refine ⟨entry, he, hepc, ?_⟩
  intro target data ret rest hs
  obtain ⟨⟨_, stack⟩, memory⟩ := walk target data ret rest hs
  have hop : x.start.context.code.getOp x.start.pc = some (.next (.message .call)) := by
    rw [spine_context_of_mem hx, hcode, hp]
    exact op_3f37
  obtain ⟨g, t, v, i, sz, o, os, tail, hs', hk, ht, hr, hc, hv, _, hd⟩ :=
    call_site_message hop hn hsp
  rw [stack] at hs'
  simp only [List.cons.injEq] at hs'
  obtain ⟨-, rfl, rfl, rfl, rfl, -⟩ := hs'
  exact ⟨hk, ht, hr, hc, hv, hd.trans (Memory.read_eq_of_byteEq' memory _ _)⟩

/-- An ABI packet at entry to the shared helper, whose hook address is the
target word on the helper's stack. -/
def HookPacketAtEntry (entry : Frame.Run.Node) : Prop :=
  ∃ (callback : Blanc.V4.HookCallback) (target data ret : U256) (rest : List U256),
    entry.start.state.stack = target :: data :: ret :: rest ∧
      let cd := (entry.start.state.memory.read (data + Bytes.toU256 [0x20]).toNat
        (entry.start.state.memory.wordAt data.toNat).toNat).1
      calldataSelector cd = callback.selector ∧ (Blanc.V4.calldataKey cd 1).hooks = target.toAddress

end Blanc.Lift.UniswapV4.PoolManager

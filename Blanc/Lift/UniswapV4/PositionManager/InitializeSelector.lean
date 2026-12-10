import Blanc.Chain.Slots
import Blanc.Lift.CallOrigin
import Blanc.Lift.Store
import Blanc.Lift.UniswapV4.PositionManager.InitializeCensus
import Blanc.Lift.UniswapV4.PositionManager.InitializeJump
import Blanc.Lift.UniswapV4.PositionManager.InitializeSteps
import Blanc.Lift.UniswapV4.PositionManager.Permit2Chains

/-! # The pool initializer's call sends `initialize`

In every frame of the deployed position manager entered at pc `0`, the `CALL` at `0x297a` sends
calldata whose selector is `0x6276cbbe`, `initialize((address,address,uint24,int24,address),uint160)`.

The proof walks back from the call along the packet builder: straight-line segments (each by a
predecessor table checked over every instruction start), the five argument validators (each
return follows only its own call, and a validator writes no memory), and the jump into
`0x2941`. Then it runs the segments forward: the selector word is stored at the free-memory
pointer `a`, the later stores write at `a + 0x04`, …, `a + 0xa4`, and the call reads its input
at `a`.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.InitializePool

open Jaune Blanc.Lift Blanc.Chain
open Permit2 (allEntries tableWithinAt_eq)

/-! ### Walking back -/

/-- Predecessor pairs of a segment that ends at `last`. -/
def traceTable (last : Nat) : List (Nat × NextOp) → List (Nat × Nat)
  | [] => []
  | (pc, _) :: path => (((path.head?.map Prod.fst).getD last), pc) :: traceTable last path

/-- The packet builder's predecessor table: each validator return's successor, then the
segments. -/
def packetTable : List (Nat × Nat) :=
  [(0x28e0, 0x28df), (0x28f3, 0x28f2), (0x2909, 0x2908), (0x291b, 0x291a), (0x2932, 0x2931),
    (0x2942, 0x2941)] ++
    traceTable 0x28de pathA ++ traceTable 0x28f1 pathB ++ traceTable 0x2907 pathC ++
    traceTable 0x2919 pathD ++ traceTable 0x2930 pathE ++ traceTable 0x2940 pathF ++
    traceTable 0x297a pathG

theorem packetTable_checked : startsAllAt (tablePredecessorAt packetTable) 0
    (starts code.data.toList 0) code.data.toList = true := by
  rw [← tableWithinAt_eq (lo := 0x28b0) (hi := 0x297a) (by decide)]
  decide +kernel

/-- A tabled predecessor at a successor that is not a jump destination. -/
def packetPred (q p : Nat) : Bool :=
  packetTable.lookup q == some p && q != 0 && !(jumpable code q)

theorem packet_back {F y : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hy : y ∈ Frame.Run.spine F.run) {q p : Nat} (hq : y.start.pc = q)
    (pred : packetPred q p = true) :
    ∃ nd ∈ Frame.Run.spine F.run, nd.parentNext = some y ∧ nd.start.pc = p := by
  simp only [packetPred, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_true']
    at pred
  obtain ⟨nd, hnd, next, pc, _⟩ := spine_predecessor_of_table CallSites.code_startClosed
    packetTable_checked hcode hpc hy hq pred.1.2 pred.1.1 pred.2
  exact ⟨nd, hnd, next, pc⟩

theorem segment_back {F x : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hx : x ∈ Frame.Run.spine F.run) {last head : Nat}
    (hxp : x.start.pc = last) {path : List (Nat × NextOp)}
    (ok : nextTraceOk CallSites.decT packetPred last path = true)
    (headed : (path.head?.map Prod.fst).getD last = head) :
    ∃ first ∈ Frame.Run.spine F.run, first.start.pc = head ∧
      NextTrace (path.map Prod.snd) first x := by
  obtain ⟨first, hfirst, pc, trace⟩ := nextTrace_back CallSites.decT_apply hcode hx hxp
    (fun _ hy _ _ hq pred => packet_back hcode hpc hy hq pred) ok
  exact ⟨first, hfirst, pc.trans headed, trace⟩

private theorem pathA_ok : nextTraceOk CallSites.decT packetPred 0x28de pathA = true := by
  decide +kernel
private theorem pathB_ok : nextTraceOk CallSites.decT packetPred 0x28f1 pathB = true := by
  decide +kernel
private theorem pathC_ok : nextTraceOk CallSites.decT packetPred 0x2907 pathC = true := by
  decide +kernel
private theorem pathD_ok : nextTraceOk CallSites.decT packetPred 0x2919 pathD = true := by
  decide +kernel
private theorem pathE_ok : nextTraceOk CallSites.decT packetPred 0x2930 pathE = true := by
  decide +kernel
private theorem pathF_ok : nextTraceOk CallSites.decT packetPred 0x2940 pathF = true := by
  decide +kernel
private theorem pathG_ok : nextTraceOk CallSites.decT packetPred 0x297a pathG = true := by
  decide +kernel

/-- A node after a jump destination has that destination's stack and memory. -/
theorem after_jumpdest {F n : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hn : n ∈ Frame.Run.spine F.run) {q p : Nat} (hq : n.start.pc = q)
    (pred : packetPred q p = true) (dest : jumpAtD CallSites.decT p .jumpdest = true) :
    ∃ d ∈ Frame.Run.spine F.run, d.start.pc = p ∧
      n.start.state.stack = d.start.state.stack ∧ n.start.state.memory = d.start.state.memory := by
  obtain ⟨d, hd, next, dpc⟩ := packet_back hcode hpc hn hq pred
  have opcode : d.start.context.code.getOp d.start.pc = some (.jump .jumpdest) := by
    rw [spine_context_of_mem hd, hcode, dpc]
    exact CallSites.op_jump dest
  obtain ⟨_, stepped, _, state⟩ := parentNext_jumpOp opcode next
  obtain ⟨_, _, burn⟩ := jumpdest_run stepped
  refine ⟨d, hd, dpc, ?_, ?_⟩
  · rw [← state]
    exact burn.stack_eq
  · rw [← state]
    exact burn.memory_eq

/-- The validators the packet builder calls. -/
def validatorMask : List Bool := (List.range 369).map fun k => [155, 248, 249].contains k

private theorem validators_noMemWrite : entriesNoMemWrite cert.prog validatorMask = true := by
  decide +kernel

private theorem validator_shape (k : Nat) (member : k ∈ [155, 248, 249]) :
    validatorMask.getD k false = true ∧
      ∃ e, cert.entries[k]? = some e ∧ e.frame.length = 2 ∧ e.rets = 0 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  all_goals exact ⟨by decide +kernel, _, rfl, by decide +kernel, by decide +kernel⟩

/-- A validator's return point follows its call: the call's stack is the return's under the
jump target, the argument and the return address, and the validator wrote no memory. -/
theorem over_validator {F d : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hd : d ∈ Frame.Run.spine F.run) {p site k : Nat}
    (hp : d.start.pc = p) (closed : CallOriginClosed cert p [(site, k)] allEntries)
    (validator : k ∈ [155, 248, 249]) :
    ∃ c ∈ Frame.Run.spine F.run, c.start.pc = site ∧
      (∃ t z r, c.start.state.stack = t :: z :: r :: d.start.state.stack) ∧
      d.start.state.memory.ByteEq c.start.state.memory := by
  obtain ⟨call, hcall, k', sub, g, hsite, hsub, hg, hrun,
      ⟨e, tv, he, _, _, _, hpb, ρ, frame, base, _, hsubStack, hmatch, result, hlen, hdStack⟩, _⟩ :=
    spine_callNext_origin_callee cert_check closed (List.mem_range.mpr (by decide)) hcode hpc hd hp
  simp only [List.mem_singleton, Prod.mk.injEq] at hsite
  obtain ⟨callPc, rfl⟩ := hsite
  obtain ⟨mask, e', he', frameLength, rets⟩ := validator_shape k' validator
  obtain rfl : e = e' := Option.some.inj (he.symm.trans he')
  have frameTwo : frame.length = 2 := by rw [← hmatch.length]; exact frameLength
  obtain ⟨z, r, rfl⟩ := List.length_eq_two.mp frameTwo
  have empty : result = [] := List.eq_nil_of_length_eq_zero (hlen.trans rets)
  subst empty
  refine ⟨call, hcall, callPc, ⟨tv, z, r, ?_⟩, ?_⟩
  · rw [hpb.stack_eq, hsubStack, hdStack]
    rfl
  · have kept := SFunc.RunSpine.noMemWrite_of_entry validators_noMemWrite mask hg hrun
    rw [hpb.memory_eq] at kept
    exact kept

/-- Return to the first node of a segment after a validator: the call's stack and memory. -/
theorem resume {F n : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hn : n ∈ Frame.Run.spine F.run) {q p site k : Nat}
    (hq : n.start.pc = q) (pred : packetPred q p = true)
    (dest : jumpAtD CallSites.decT p .jumpdest = true)
    (closed : CallOriginClosed cert p [(site, k)] allEntries) (validator : k ∈ [155, 248, 249]) :
    ∃ c ∈ Frame.Run.spine F.run, c.start.pc = site ∧
      (∃ t z r, c.start.state.stack = t :: z :: r :: n.start.state.stack) ∧
      n.start.state.memory.ByteEq c.start.state.memory := by
  obtain ⟨d, hd, dpc, stack, memory⟩ := after_jumpdest hcode hpc hn hq pred dest
  obtain ⟨c, hc, cpc, words, kept⟩ := over_validator hcode hpc hd dpc closed validator
  rw [← stack] at words
  rw [← memory] at kept
  exact ⟨c, hc, cpc, words, kept⟩

/-! ### The selector -/

private theorem agree_of_byteEq {m m' M0 : Memory} {lo hi : Nat} (same : m.ByteEq m')
    (keep : m'.AgreeOn lo hi M0) : m.AgreeOn lo hi M0 :=
  (same.agreeOn lo hi).trans keep

private theorem packet_selector {m M : Memory} {P : Nat}
    (keep : m.AgreeOn P (P + 4) (M.write P (Bytes.toU256 initializeSelectorBytes).toBytes)) :
    calldataSelector (m.read P (Bytes.toU256 [0xc4]).toNat).1 = 0x6276cbbe := by
  let M0 := M.write P (Bytes.toU256 initializeSelectorBytes).toBytes
  have head : ((m.read P (Bytes.toU256 [0xc4]).toNat).1.take 4) = (M0.read P 4).1 := by
    rw [show (Bytes.toU256 [0xc4]).toNat = 4 + 0xc0 from rfl, Memory.read_append,
      List.take_append_of_le_length (by rw [Memory.read_length]),
      List.take_of_length_le (by rw [Memory.read_length]), Memory.read_eq_of_agreeOn keep]
  have written := Memory.read_write_exact M P (Bytes.toU256 initializeSelectorBytes).toBytes
  rw [U256.length_toBytes, show (32 : Nat) = 4 + 28 from rfl, Memory.read_append] at written
  change (M0.read P 4).1 ++ (M0.read (P + 4) 28).1 = _ at written
  have firstFour := congrArg (List.take 4) written
  rw [List.take_append_of_le_length (by rw [Memory.read_length]),
    List.take_of_length_le (by rw [Memory.read_length])] at firstFour
  unfold calldataSelector
  rw [List.take_append_of_le_length (by rw [Memory.read_length]; decide), head, firstFour]
  decide +kernel

/-- **The initializer's call**: in every frame of the deployed position manager entered at
pc `0`, the child spawned by the `CALL` at `0x297a` receives calldata whose selector is
`initialize`'s, `0x6276cbbe`. -/
theorem initialize_spawn_selector {F x : Frame.Run.Node} {s : Spawn}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (noStateGas : F.start.context.block.rules.stateGas = none)
    (member : x ∈ Frame.Run.spine F.run) (site : x.start.pc = 0x297a)
    (spawn : nodeSpawn x = some s) :
    calldataSelector s.child.message.context.calldata = 0x6276cbbe := by
  -- Back from the call to the pointer load.
  obtain ⟨g0, hg0, g0pc, traceG⟩ := segment_back hcode hpc member site pathG_ok rfl
  obtain ⟨d41, hd41, d41pc, gStack, gMemory⟩ :=
    after_jumpdest (p := 0x2941) hcode hpc hg0 g0pc (by decide +kernel) (by decide +kernel)
  obtain ⟨jumper, hjumper, _, jumperPc, target, jumperStack, jumperMemory⟩ :=
    callBlock_pred hcode hpc hd41 d41pc
  obtain ⟨f0, hf0, f0pc, traceF⟩ := segment_back hcode hpc hjumper jumperPc pathF_ok rfl
  obtain ⟨c5, hc5, c5pc, ⟨t5, z5, r5, c5Stack⟩, f0Memory⟩ :=
    resume hcode hpc hf0 f0pc (by decide +kernel) (by decide +kernel) origin2931_closed
      (by decide)
  obtain ⟨e0, he0, e0pc, traceE⟩ := segment_back hcode hpc hc5 c5pc pathE_ok rfl
  obtain ⟨c4, hc4, c4pc, ⟨t4, z4, r4, c4Stack⟩, e0Memory⟩ :=
    resume hcode hpc he0 e0pc (by decide +kernel) (by decide +kernel) origin291a_closed
      (by decide)
  obtain ⟨d0, hd0, d0pc, traceD⟩ := segment_back hcode hpc hc4 c4pc pathD_ok rfl
  obtain ⟨c3, hc3, c3pc, ⟨t3, z3, r3, c3Stack⟩, d0Memory⟩ :=
    resume hcode hpc hd0 d0pc (by decide +kernel) (by decide +kernel) origin2908_closed
      (by decide)
  obtain ⟨b1, hb1, b1pc, traceC⟩ := segment_back hcode hpc hc3 c3pc pathC_ok rfl
  obtain ⟨c2, hc2, c2pc, ⟨t2, z2, r2, c2Stack⟩, b1Memory⟩ :=
    resume hcode hpc hb1 b1pc (by decide +kernel) (by decide +kernel) origin28f2_closed
      (by decide)
  obtain ⟨b0, hb0, b0pc, traceB⟩ := segment_back hcode hpc hc2 c2pc pathB_ok rfl
  obtain ⟨c1, hc1, c1pc, ⟨t1, z1, r1, c1Stack⟩, b0Memory⟩ :=
    resume hcode hpc hb0 b0pc (by decide +kernel) (by decide +kernel) origin28df_closed
      (by decide)
  obtain ⟨a0, _, _, traceA⟩ := segment_back hcode hpc hc1 c1pc pathA_ok rfl
  -- Forward through the packet.
  obtain ⟨a, _, _, _, L, x1, x2, x3, R, aStack, aMemory⟩ := pathA_effect traceA
  rw [c1Stack] at aStack
  have bStack := (List.cons.inj (List.cons.inj (List.cons.inj aStack).2).2).2
  obtain ⟨_, _, _, _, _, _, _, cStack, cMemory⟩ :=
    pathB_effect traceB bStack (agree_of_byteEq b0Memory aMemory)
  rw [c2Stack] at cStack
  obtain ⟨_, _, _, _, _, _, _, dStack, dMemory⟩ :=
    pathC_effect traceC (List.cons.inj (List.cons.inj (List.cons.inj cStack).2).2).2
      (agree_of_byteEq b1Memory cMemory)
  rw [c3Stack] at dStack
  obtain ⟨_, _, _, _, _, _, eStack, eMemory⟩ :=
    pathD_effect traceD (List.cons.inj (List.cons.inj (List.cons.inj dStack).2).2).2
      (agree_of_byteEq d0Memory dMemory)
  rw [c4Stack] at eStack
  obtain ⟨_, _, _, _, _, _, _, fStack, fMemory⟩ :=
    pathE_effect traceE (List.cons.inj (List.cons.inj (List.cons.inj eStack).2).2).2
      (agree_of_byteEq e0Memory eMemory)
  rw [c5Stack] at fStack
  obtain ⟨_, _, _, jStack, jMemory⟩ :=
    pathF_effect traceF (List.cons.inj (List.cons.inj (List.cons.inj fStack).2).2).2
      (agree_of_byteEq f0Memory fMemory)
  rw [jumperStack] at jStack
  rw [← jumperMemory, ← gMemory] at jMemory
  obtain ⟨_, _, _, _, _, _, xStack, xMemory⟩ :=
    pathG_effect traceG (gStack.trans (List.cons.inj jStack).2) jMemory
  -- The call reads its input at `a`.
  have opcode : x.start.context.code.getOp x.start.pc = some (.next (.message .call)) := by
    rw [spine_context_of_mem member, hcode, site]
    exact CallSites.op_next (by decide +kernel)
  obtain ⟨_, called⟩ := message_spawn_of_nodeSpawn opcode spawn
  have noStateGasHere : x.start.context.block.rules.stateGas = none := by
    rwa [spine_context_of_mem member]
  have data := (call_spawn_message xStack noStateGasHere called).2.2.2.2.2.2
  rw [data]
  exact packet_selector xMemory

end Blanc.Lift.UniswapV4.PositionManager.InitializePool

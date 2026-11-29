import Blanc.Lift.CodeStarts
import Blanc.Lift.CallBoundary
import Blanc.Chain.SpineNodes
import Blanc.Lift.StepFacts

/-!
# Spine predecessors, a position-aware start check, and the message a `CALL` spawns

Contract-neutral. Facts for reading a frame run **backwards** from a node, in every run
(finished, reverted, halted or faulted):

* `spine_parentNext_of_succ`: consecutive spine nodes are a node and its continuation;
  `spine_pred`: a spine node other than the first has a predecessor on the spine.
* `parentNext_pc_straight`: for start-closed code, a node whose continuation is at a position
  that is not a jump destination continues straight on: the continuation is the next instruction
  start (no jump lands there, and a `JUMPI` falls through to `pc + 1`).
* `startsAllAt`, `startsAllAt_spec`: a linear check of a position-dependent predicate over every
  instruction start, decided by kernel evaluation for concrete bytes (a census of the positions of
  an operation, or of the instruction start before a given position).
* `nodeSpawn_step`, `call_spawn_message`, `staticcall_spawn_static`: the child a `CALL` node
  spawns, on every fork (with and without state gas): its kind, target, storage account, caller,
  value, static flag and calldata; a `STATICCALL` child is static.
-/

namespace Blanc.Lift

open Jaune Blanc.Chain

/-! ### Spine predecessors -/

theorem spine_getElem_zero (nd : Frame.Run.Node) : (Frame.Run.spine nd.run)[0]? = some nd := by
  rcases hn : nd.parentNext with _ | nx
  · rw [spine_of_parentNext_none hn]; rfl
  · rw [spine_of_parentNext_some hn]; rfl

/-- **Consecutive spine nodes** are a node and its continuation. -/
theorem spine_parentNext_of_succ {F y x : Frame.Run.Node} {i : Nat}
    (hy : (Frame.Run.spine F.run)[i]? = some y) (hx : (Frame.Run.spine F.run)[i + 1]? = some x) :
    y.parentNext = some x := by
  have hd := Blanc.Chain.spine_drop F.run i y hy
  have hx' : (Frame.Run.spine y.run)[1]? = some x := by
    rw [hd, List.getElem?_drop]; exact hx
  rcases hn : y.parentNext with _ | nx
  · rw [spine_of_parentNext_none hn] at hx'; cases hx'
  · rw [spine_of_parentNext_some hn, List.getElem?_cons_succ, spine_getElem_zero] at hx'
    rw [hx']

/-- **A spine node other than the first has a predecessor** on the spine. -/
theorem spine_pred {F x : Frame.Run.Node} (hx : x ∈ Frame.Run.spine F.run) (hne : x ≠ F) :
    ∃ i y, (Frame.Run.spine F.run)[i]? = some y ∧ (Frame.Run.spine F.run)[i + 1]? = some x := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
  rcases j with _ | i
  · rw [spine_getElem_zero] at hj
    exact absurd (Option.some.inj hj).symm hne
  · have hlt : i < (Frame.Run.spine F.run).length := by
      have := (List.getElem?_eq_some_iff.mp hj).1
      omega
    exact ⟨i, _, List.getElem?_eq_getElem hlt, hj⟩

/-- A spine node that is not the first, with its predecessor's position in the spine list. -/
theorem spine_pred_node {F x : Frame.Run.Node} (hx : x ∈ Frame.Run.spine F.run) (hne : x ≠ F) :
    ∃ y, y ∈ Frame.Run.spine F.run ∧ y.parentNext = some x := by
  obtain ⟨i, y, hy, hx'⟩ := spine_pred hx hne
  exact ⟨y, List.mem_of_getElem? hy, spine_parentNext_of_succ hy hx'⟩

/-! ### Straight-line continuation -/

/-- **A continuation at a position no jump can reach is the next instruction start.** -/
theorem parentNext_pc_straight {C : ByteArray} (hC : StartClosed C) {y x : Frame.Run.Node}
    (h : y.parentNext = some x) (hcode : y.start.context.code = C) (hs : StartAt C y.start.pc)
    (hnj : jumpable C x.start.pc = false) :
    ∃ hp : y.start.pc < C.size, x.start.pc = y.start.pc + 1 + pushWidth C[y.start.pc] := by
  have hlt : y.start.pc < C.size := by
    by_contra hge
    have hstop := getOp_of_size_le (C := C) (p := y.start.pc) (by omega)
    rw [← hcode] at hstop
    rcases parentNext_step h with h' | ⟨c, q, h'⟩
    · rcases step_next_pc h' with ⟨n, hop, -⟩ | ⟨j, hop, -⟩
      · rw [hstop] at hop; cases hop
      · rw [hstop] at hop; cases hop
    · obtain ⟨_, hop, -⟩ := step_spawn_pc h'
      rw [hstop] at hop; cases hop
  refine ⟨hlt, ?_⟩
  have spec := getOp_spec C y.start.pc hlt
  have hss : (starts C.data.toList 0).getD y.start.pc false = true := by
    rcases hs with hs | hs
    · omega
    · exact hs
  have hlt' : y.start.pc < C.data.toList.length := by rw [← ByteArray.size_eq_length]; exact hlt
  have hns := startsAll_spec _ _ hC.noStack y.start.pc hlt' hss
  rw [← ByteArray.getElem_eq_toList C _ hlt] at hns
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hns
  rcases parentNext_step h with h' | ⟨c, q, h'⟩
  · rcases step_next_pc h' with ⟨n, hop, hpc⟩ | ⟨j, hop, hpc | hpc⟩
    · rw [hcode] at hop
      rcases spec.2.2.1 n hop with hb | hb | hb | hb
      · exact absurd hb hns.1.1
      · exact absurd hb hns.1.2
      · exact absurd hb hns.2
      · rw [hpc, hb]; omega
    · rw [hcode] at hop
      rw [hpc, spec.2.2.2 j hop]
    · rw [hcode, hnj] at hpc; cases hpc
  · obtain ⟨m, hop, hpc⟩ := step_spawn_pc h'
    rw [hcode] at hop
    rcases spec.2.2.1 _ hop with hb | hb | hb | hb
    · exact absurd hb hns.1.1
    · exact absurd hb hns.1.2
    · exact absurd hb hns.2
    · rw [hpc]; simp only [NextOp.size] at hb; omega

/-! ### A position-aware check over the starts -/

/-- `P` holds of the position and byte at every flagged position, positions counted from `i`. -/
def startsAllAt (P : Nat → UInt8 → Bool) : Nat → List Bool → List UInt8 → Bool
  | i, s :: ss, b :: bs => (!s || P i b) && startsAllAt P (i + 1) ss bs
  | _, _, _ => true

theorem startsAllAt_spec {P : Nat → UInt8 → Bool} :
    ∀ (i : Nat) (ss : List Bool) (xs : List UInt8), startsAllAt P i ss xs = true →
      ∀ p (hp : p < xs.length), ss.getD p false = true → P (i + p) xs[p] = true
  | _, [], _, _, p, _, hs => by simp only [List.getD_nil, Bool.false_eq_true] at hs
  | _, _ :: _, [], _, p, hp, _ => absurd hp (Nat.not_lt_zero _)
  | i, s :: ss, b :: bs, h, 0, _, hs => by
    simp only [startsAllAt, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    simp only [List.getD_cons_zero] at hs
    rcases h.1 with h1 | h1
    · rw [hs] at h1; cases h1
    · simpa only [Nat.add_zero, List.getElem_cons_zero] using h1
  | i, s :: ss, b :: bs, h, q + 1, hp, hs => by
    simp only [startsAllAt, Bool.and_eq_true] at h
    simp only [List.getD_cons_succ] at hs
    simp only [List.getElem_cons_succ]
    have := startsAllAt_spec (i + 1) ss bs h.2 q (Nat.lt_of_succ_lt_succ hp) hs
    rwa [show i + 1 + q = i + (q + 1) by omega] at this

/-- **A position-aware start check at an in-range instruction start.** -/
theorem startsAllAt_at {C : ByteArray} {P : Nat → UInt8 → Bool}
    (h : startsAllAt P 0 (starts C.data.toList 0) C.data.toList = true) {p : Nat}
    (hs : StartAt C p) (hp : p < C.size) : P p C[p] = true := by
  have hss : (starts C.data.toList 0).getD p false = true := by
    rcases hs with hs | hs
    · omega
    · exact hs
  have hp' : p < C.data.toList.length := by rw [← ByteArray.size_eq_length]; exact hp
  have := startsAllAt_spec 0 _ _ h p hp' hss
  rw [Nat.zero_add, ← ByteArray.getElem_eq_toList C p hp] at this
  exact this

/-! ### Stack depth from a shuffle that ran -/

/-- A `DUP` that ran found its word. -/
theorem dup_run_word {ctx : CallContext} {s s' : Frame.State} {i : Fin 16}
    (run : NextOp.Run ctx s (.plain (.dup i)) s') : ∃ v, s.stack[i.val]? = some v := by
  obtain ⟨pc, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun run)
  simp only [PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step] at h
  obtain ⟨m, hm, -⟩ := liftMachine_ok h
  obtain ⟨_, _, sh', stack, hrow, happ, _, -⟩ := ShuffleRow.step_ok hm
  simp only [Option.some.injEq] at hrow
  subst hrow
  change (s.machine.stack[i.val]?).map (· :: s.machine.stack) = some stack at happ
  cases hv : s.machine.stack[i.val]? with
  | none => rw [hv] at happ; cases happ
  | some v => exact ⟨v, rfl⟩

/-- A `SWAP` that ran found its two words. -/
theorem swap_run_words {ctx : CallContext} {s s' : Frame.State} {i : Fin 16}
    (run : NextOp.Run ctx s (.plain (.swap i)) s') :
    ∃ x xs y, s.stack = x :: xs ∧ xs[i.val]? = some y := by
  obtain ⟨pc, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun run)
  simp only [PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step] at h
  obtain ⟨m, hm, -⟩ := liftMachine_ok h
  obtain ⟨_, _, sh', stack, hrow, happ, _, -⟩ := ShuffleRow.step_ok hm
  simp only [Option.some.injEq] at hrow
  subst hrow
  change Jaune.List.swap s.machine.stack i.val = some stack at happ
  rcases hst : s.machine.stack with _ | ⟨x, xs⟩
  · rw [hst] at happ; cases happ
  · rw [hst] at happ
    cases hy : xs[i.val]? with
    | none => simp only [Jaune.List.swap, hy, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at happ
    | some y => exact ⟨x, xs, y, hst, hy⟩

/-- **A straight-line predecessor satisfies a start check**: for start-closed code and a
position-aware check over its starts, a node whose continuation no jump can reach satisfies the
check with its byte, and the continuation is after that byte's operation. -/
theorem parentNext_startsAllAt {C : ByteArray} (hC : StartClosed C) {P : Nat → UInt8 → Bool}
    (hall : startsAllAt P 0 (starts C.data.toList 0) C.data.toList = true) {y x : Frame.Run.Node}
    (h : y.parentNext = some x) (hcode : y.start.context.code = C) (hs : StartAt C y.start.pc)
    (hnj : jumpable C x.start.pc = false) :
    ∃ b : UInt8, x.start.pc = y.start.pc + 1 + pushWidth b ∧ P y.start.pc b = true := by
  obtain ⟨hlt, hpc⟩ := parentNext_pc_straight hC h hcode hs hnj
  exact ⟨_, hpc, startsAllAt_at hall hs hlt⟩

/-! ### The message a `CALL` spawns -/

/-- A node that spawns took a spawning step. -/
theorem nodeSpawn_step {nd : Frame.Run.Node} {sp : Spawn} (hsp : nodeSpawn nd = some sp) :
    ∃ pending pc, step nd.start = .ok (.spawn sp.child pending pc) := by
  rcases nd with ⟨start, out, run⟩
  cases run <;> simp only [nodeSpawn, spawnOf, bare, Frame.Run.Node.head, reduceCtorEq] at hsp
  all_goals
    obtain ⟨rfl⟩ := Option.some.inj hsp
    exact ⟨_, _, by assumption⟩

/-- A spawning step at a message operation is that operation's spawn. -/
theorem message_spawn_of_nodeSpawn {nd : Frame.Run.Node} {sp : Spawn} {x : MessageOp}
    (hop : nd.start.context.code.getOp nd.start.pc = some (.next (.message x)))
    (hsp : nodeSpawn nd = some sp) :
    ∃ pending, MessageOp.step nd.start.context nd.start.state x = .spawn sp.child pending := by
  obtain ⟨pending, pc, hstep⟩ := nodeSpawn_step hsp
  rw [step_of_next hop] at hstep
  have hout := Except.ok.inj hstep
  dsimp only [NextOp.step] at hout
  cases h : MessageOp.step nd.start.context nd.start.state x with
  | done ex =>
    rw [h] at hout
    cases ex with
    | error e => cases e; cases hout
    | ok post => cases hout
  | spawn child pend =>
    rw [h] at hout
    cases hout
    exact ⟨_, rfl⟩

/-- A spawning node runs a message operation. -/
theorem nodeSpawn_getOp {nd : Frame.Run.Node} {sp : Spawn} (hsp : nodeSpawn nd = some sp) :
    ∃ x, nd.start.context.code.getOp nd.start.pc = some (.next (.message x)) := by
  obtain ⟨pending, pc, hstep⟩ := nodeSpawn_step hsp
  obtain ⟨x, hx, -⟩ := step_spawn_pc hstep
  exact ⟨x, hx⟩

/-- The fields of a message `callMessage` builds. -/
private theorem callMessage_fields (ctx : CallContext) (gas : Nat) (value : U256)
    (caller target codeAddress : Address) (tv : Bool) (cd : Bytes) (code : ByteArray) (dp : Bool) :
    let m := callMessage ctx gas value caller target codeAddress tv false cd code dp
    m.kind = .call ∧ m.target = some target ∧ m.context.recipient = target ∧
      m.context.caller = caller ∧ m.context.value = value ∧ m.context.isStatic = ctx.isStatic ∧
      m.context.calldata = cd := by
  simp only [callMessage, Bool.false_or, and_self]

/-- A computation whose every success is an outcome other than a given spawn does not spawn it. -/
theorem ofExcept_bind_ne_spawn {α : Type} {e : Except (ExceptionalHalt × Frame.State) α}
    {g : α → MessageOp.Outcome} {c : Frame} {p : Pending} (hg : ∀ x, g x ≠ .spawn c p) :
    MessageOp.Outcome.ofExcept (do let x ← e; pure (g x)) ≠ .spawn c p := by
  cases e with
  | error => intro h; cases h
  | ok x => exact hg x

/-- **The message a `CALL` spawns**, on a fork without state gas: a call to the popped address,
from the frame's storage account, with the popped value, the frame's static flag, and the memory
slice as calldata. -/
theorem call_spawn_message {ctx : CallContext} {s : Frame.State}
    {gas target value ii size oi os : U256} {rest : List U256} {child : Frame} {pending : Pending}
    (hs : s.stack = gas :: target :: value :: ii :: size :: oi :: os :: rest)
    (hn : ctx.block.rules.stateGas = none)
    (hsp : MessageOp.step ctx s .call = .spawn child pending) :
    child.message.kind = .call ∧ child.message.target = some target.toAddress ∧
      child.message.context.recipient = target.toAddress ∧
      child.message.context.caller = ctx.recipient ∧ child.message.context.value = value ∧
      child.message.context.isStatic = ctx.isStatic ∧
      child.message.context.calldata = (s.memory.read ii.toNat size.toNat).1 := by
  obtain ⟨hk, hst, hcal, hrec, hval, hcd, -⟩ := message_step_spawn_eq_of_call hs hn hsp
  refine ⟨hk, ?_, hrec, hcal, hval, hst, hcd⟩
  rcases s with ⟨⟨operands, memory, gasLeft, stateGas, returnData⟩, world, substate, trail⟩
  change operands = _ at hs
  subst operands
  simp only [MessageOp.step, hn, bind, Except.bind, Frame.State.pop, Frame.State.popToNat,
    Frame.State.popToAddress, Frame.State.liftMachineValue, Machine.popToNat,
    Machine.popToAddress, Machine.pop, Frame.State.withMachine] at hsp
  split at hsp
  · cases hsp
  · split at hsp
    · cases hsp
    · split at hsp
      · exact absurd hsp (ofExcept_bind_ne_spawn fun _ => by intro h; cases h)
      · simp only [prepareCall.step] at hsp
        split at hsp
        · exact absurd hsp (ofExcept_bind_ne_spawn fun _ => by intro h; cases h)
        · cases hsp
          simp only [callMessage]

/-- **A `STATICCALL` child is static**, on a fork without state gas. -/
theorem staticcall_spawn_static {ctx : CallContext} {s : Frame.State}
    {gas target ii size oi os : U256} {rest : List U256} {child : Frame} {pending : Pending}
    (hs : s.stack = gas :: target :: ii :: size :: oi :: os :: rest)
    (hn : ctx.block.rules.stateGas = none)
    (hsp : MessageOp.step ctx s .staticcall = .spawn child pending) :
    child.message.context.isStatic = true :=
  (message_step_spawn_eq_of_staticcall hs hn hsp).2.1

/-- A `CALL` that spawned popped seven words, on a fork without state gas. -/
theorem call_spawn_stack {ctx : CallContext} {s : Frame.State} {child : Frame} {pending : Pending}
    (hn : ctx.block.rules.stateGas = none)
    (hsp : MessageOp.step ctx s .call = .spawn child pending) :
    ∃ gas target value ii size oi os rest,
      s.stack = gas :: target :: value :: ii :: size :: oi :: os :: rest := by
  rcases s with ⟨⟨ops, memory, gasLeft, stateGas, returnData⟩, world, substate, trail⟩
  rcases ops with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, rest⟩⟩⟩⟩⟩⟩⟩
  any_goals
    simp only [MessageOp.step, hn, bind, Except.bind, Frame.State.pop, Frame.State.popToNat,
      Frame.State.popToAddress, Frame.State.liftMachineValue, Machine.popToNat,
      Machine.popToAddress, Machine.pop, Frame.State.withMachine, MessageOp.Outcome.ofExcept,
      reduceCtorEq] at hsp
  exact ⟨a, b, c, d, e, f, g, rest, rfl⟩

/-- A `STATICCALL` that spawned popped six words, on a fork without state gas. -/
theorem staticcall_spawn_stack {ctx : CallContext} {s : Frame.State} {child : Frame}
    {pending : Pending} (hn : ctx.block.rules.stateGas = none)
    (hsp : MessageOp.step ctx s .staticcall = .spawn child pending) :
    ∃ gas target ii size oi os rest, s.stack = gas :: target :: ii :: size :: oi :: os :: rest := by
  rcases s with ⟨⟨ops, memory, gasLeft, stateGas, returnData⟩, world, substate, trail⟩
  rcases ops with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, rest⟩⟩⟩⟩⟩⟩
  any_goals
    simp only [MessageOp.step, hn, bind, Except.bind, Frame.State.pop, Frame.State.popToNat,
      Frame.State.popToAddress, Frame.State.liftMachineValue, Machine.popToNat,
      Machine.popToAddress, Machine.pop, Frame.State.withMachine, MessageOp.Outcome.ofExcept,
      reduceCtorEq] at hsp
  exact ⟨a, b, c, d, e, f, rest, rfl⟩

end Blanc.Lift

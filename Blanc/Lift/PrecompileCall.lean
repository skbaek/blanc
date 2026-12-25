import Blanc.Chain.ModexpResult
import Blanc.Chain.PointEvaluationResult
import Blanc.Chain.PrecompileEntry
import Blanc.Chain.Sha256Result
import Blanc.Lift.SpineCall
import Blanc.Lift.StaticCallRoute
import Blanc.Lift.StaticCallStep

/-! # A STATICCALL to a precompile, as one step of the caller

Two directions. Reading a finished run, `precompileNode_effects` gives what a
static call at a spine node did: flag 0 or flag 1 with the precompile's output,
the caller's world unchanged either way. Building a run, `PrecompileCallReady`
collects what the caller must have ready, and `.ok` and `.halt` take the walk
past the call with its exact gas. SHA2-256, three-word MODEXP and point
evaluation then get their own rules in both directions. -/

namespace Blanc.Lift

open Jaune Blanc.Chain

/-! ## Reading a finished run -/

/-- A child recorded at a spine node either finished at entry with the recorded
result or entered code. -/
theorem nodeSpawn_entered {site : Frame.Run.Node} {sp : Spawn} (spawn : nodeSpawn site = some sp) :
    enter sp.child = .done sp.result ∨ ∃ running, enter sp.child = .run running := by
  rcases site with ⟨r, out, run⟩
  cases run <;> cases spawn
  all_goals first | exact .inl ‹_› | exact .inr ⟨_, ‹_›⟩

/-- **What a static call to a precompile did**, at a spine node whose caller goes
on. Delegation may be enabled: the premise is that the precompile's account
holds no delegation designator. With flag 0 the call was refused for depth or the
precompile halted; only the stack and the world are stated then. -/
theorem precompileNode_effects {site nx : Frame.Run.Node} {gas target ii size oi os : U256}
    {rest : List U256} (hop : site.start.getOp = some (.next (.message .staticcall)))
    (next : site.parentNext = some nx) (rules : site.start.context.block.rules.stateGas = none)
    (args : site.start.state.stack = gas :: target :: ii :: size :: oi :: os :: rest)
    (native : site.start.context.block.rules.isPrecompile target.toAddress)
    (direct : getDelegatedCodeAddress (site.start.state.code target.toAddress) = none) :
    nx.start.state.world = site.start.state.world ∧
      (nx.start.state.stack = 0 :: rest ∨
        nx.start.state.stack = 1 :: rest ∧
        nx.start.state.memory =
          (site.start.state.memory.extends [(ii.toNat, size.toNat), (oi.toNat, os.toNat)]).write
            oi.toNat (nx.start.state.machine.returnData.take os.toNat) ∧
        ∃ given cost, Precompile.run
          { calldata := (site.start.state.memory.read ii.toNat size.toNat).1, gasLeft := given,
            fork := site.start.context.block.fork } target.toAddress =
              .ok cost nx.start.state.machine.returnData) := by
  rcases staticCallNode_effects hop next rules args with
    ⟨stack, world⟩ | ⟨sp, spawn, kind, _, value, dest, data, entered, stack, memory, g, meter, sub,
      trail, result⟩
  · exact ⟨world, .inl stack⟩
  obtain ⟨pending, call⟩ := message_spawn_of_nodeSpawn hop spawn
  have direct' := delegatedCodeAddress_of_none site.start.context.block.rules direct
  obtain ⟨code, _, enabled, block⟩ := staticcall_direct rules (by rw [dest]; exact direct') call
  rw [dest] at code
  have dispatch : (!sp.child.message.disablePrecompiles &&
      sp.child.message.context.block.rules.isPrecompile target.toAddress) = true := by
    rw [enabled, block, Bool.not_false, Bool.true_and, decide_eq_true_eq]
    exact native
  rcases nodeSpawn_entered spawn with done | ⟨running, ran⟩
  · rw [result] at done
    obtain ⟨world, cost, _, output⟩ := enter_precompile_output kind value code dispatch done
    refine ⟨?_, .inr ⟨stack, memory, sp.child.message.gas, cost, ?_⟩⟩
    · rw [world, ← entered, Frame.enteredWorld, kind]
    · rw [precompileInputOf, data, block] at output
      exact output
  · exact (MessageOp.step_staticcall_not_run_of_precompile args rules (decide_eq_true native) direct'
      call ran).elim

section Nodes

variable {site nx : Frame.Run.Node} {gas target ii size oi os : U256} {rest : List U256}

/-- SHA2-256 at a spine node: a set flag means the reply is the FIPS 180-4 digest
of the bytes in the input window. -/
theorem sha256Node_effects (hop : site.start.getOp = some (.next (.message .staticcall)))
    (next : site.parentNext = some nx) (rules : site.start.context.block.rules.stateGas = none)
    (args : site.start.state.stack = gas :: target :: ii :: size :: oi :: os :: rest)
    (at2 : target.toAddress = 2) (native : site.start.context.block.rules.isPrecompile 2)
    (direct : getDelegatedCodeAddress (site.start.state.code 2) = none) :
    nx.start.state.world = site.start.state.world ∧
      (nx.start.state.stack = 0 :: rest ∨
        nx.start.state.stack = 1 :: rest ∧
        nx.start.state.machine.returnData =
          (Bytes.sha256 (site.start.state.memory.read ii.toNat size.toNat).1).toBytes ∧
        nx.start.state.memory =
          (site.start.state.memory.extends [(ii.toNat, size.toNat), (oi.toNat, os.toNat)]).write
            oi.toNat ((Bytes.sha256 (site.start.state.memory.read ii.toNat size.toNat).1).toBytes.take
              os.toNat)) := by
  obtain ⟨world, failed | ⟨stack, memory, _, _, result⟩⟩ := precompileNode_effects hop next rules args
    (by rw [at2]; exact native) (by rw [at2]; exact direct)
  · exact ⟨world, .inl failed⟩
  rw [at2] at result
  have reply := (sha256_ok result).2.2.1
  rw [reply] at memory
  exact ⟨world, .inr ⟨stack, reply, memory⟩⟩

/-- MODEXP at a spine node whose input window holds `abi.encode(32, 32, 32, b, e, m)`:
a set flag means the reply is the word `modexpWord b e m`. -/
theorem modexpNode_effects {b e m : U256}
    (hop : site.start.getOp = some (.next (.message .staticcall)))
    (next : site.parentNext = some nx) (rules : site.start.context.block.rules.stateGas = none)
    (args : site.start.state.stack = gas :: target :: ii :: size :: oi :: os :: rest)
    (at5 : target.toAddress = 5) (native : site.start.context.block.rules.isPrecompile 5)
    (direct : getDelegatedCodeAddress (site.start.state.code 5) = none)
    (data : (site.start.state.memory.read ii.toNat size.toNat).1 = modexpInput b e m) :
    nx.start.state.world = site.start.state.world ∧
      (nx.start.state.stack = 0 :: rest ∨
        nx.start.state.stack = 1 :: rest ∧
        nx.start.state.machine.returnData = (modexpWord b e m).toBytes ∧
        nx.start.state.memory =
          (site.start.state.memory.extends [(ii.toNat, size.toNat), (oi.toNat, os.toNat)]).write
            oi.toNat ((modexpWord b e m).toBytes.take os.toNat)) := by
  obtain ⟨world, failed | ⟨stack, memory, _, _, result⟩⟩ := precompileNode_effects hop next rules args
    (by rw [at5]; exact native) (by rw [at5]; exact direct)
  · exact ⟨world, .inl failed⟩
  rw [at5] at result
  have reply := (modexp_words_ok data result).2.2
  rw [reply] at memory
  exact ⟨world, .inr ⟨stack, reply, memory⟩⟩

/-- Point evaluation at a spine node: a set flag means the input window held an
accepted input, and the reply is the two constants. -/
theorem pointEvaluationNode_effects
    (hop : site.start.getOp = some (.next (.message .staticcall)))
    (next : site.parentNext = some nx) (rules : site.start.context.block.rules.stateGas = none)
    (args : site.start.state.stack = gas :: target :: ii :: size :: oi :: os :: rest)
    (at10 : target.toAddress = 10) (native : site.start.context.block.rules.isPrecompile 10)
    (direct : getDelegatedCodeAddress (site.start.state.code 10) = none) :
    nx.start.state.world = site.start.state.world ∧
      (nx.start.state.stack = 0 :: rest ∨
        nx.start.state.stack = 1 :: rest ∧
        PointEvaluationAccepted (site.start.state.memory.read ii.toNat size.toNat).1 ∧
        nx.start.state.machine.returnData = PointEvaluation.output ∧
        nx.start.state.memory =
          (site.start.state.memory.extends [(ii.toNat, size.toNat), (oi.toNat, os.toNat)]).write
            oi.toNat (PointEvaluation.output.take os.toNat)) := by
  obtain ⟨world, failed | ⟨stack, memory, _, _, result⟩⟩ := precompileNode_effects hop next rules args
    (by rw [at10]; exact native) (by rw [at10]; exact direct)
  · exact ⟨world, .inl failed⟩
  rw [at10] at result
  obtain ⟨⟨_, accepted⟩, _, reply⟩ := pointEvaluation_ok_iff.mp result
  rw [reply] at memory
  exact ⟨world, .inr ⟨stack, accepted, reply, memory⟩⟩

end Nodes

/-! ## Building a run -/

/-- Cancun through BPO2 activate SHA2-256, MODEXP and point evaluation. -/
theorem native_of_cancun_to_bpo2 {f : Fork} (fork : f ∈ [Fork.cancun, .prague, .osaka, .bpo1, .bpo2]) :
    (Fork.ruleSet f).isPrecompile 2 ∧ (Fork.ruleSet f).isPrecompile 5 ∧
      (Fork.ruleSet f).isPrecompile 10 := by
  have native : ∀ f ∈ [Fork.cancun, .prague, .osaka, .bpo1, .bpo2],
      (Fork.ruleSet f).isPrecompile 2 ∧ (Fork.ruleSet f).isPrecompile 5 ∧
        (Fork.ruleSet f).isPrecompile 10 := by
    decide +kernel
  exact native f fork

/-- A walk stands at a `STATICCALL` to the precompile at `a`, able to pay for the
access (`acc`) and for the memory the two windows add (`ext`). -/
structure PrecompileCallReady (W : World) (ctx : CallContext) (pc : Nat) (s : Frame.State) (a : Address)
    (gas callee inI inS outI outS : U256) (S : List U256) (m : Memory) (G c acc ext : Nat) : Prop where
  shape : Sh W s (gas :: callee :: inI :: inS :: outI :: outS :: S) m G c
  op : NextOp.At ctx.code pc (.message .staticcall)
  fork : WalkRules ctx.block.fork
  target : callee.toAddress = a
  native : ctx.block.rules.isPrecompile a
  direct : getDelegatedCodeAddress (W.state.get a).code = none
  depth : ctx.depthLeft ≠ 0
  room : S.length < 1024
  memory : calculateMemoryGasCost (memorySizeAfterAccesses m.size
    [(inI.toNat, inS.toNat), (outI.toNat, outS.toNat)]) - calculateMemoryGasCost m.size = ext
  access : pragueGasSchedule.accessCost a s.accessedAddresses = acc
  pays : c + acc + ext ≤ G

namespace PrecompileCallReady

variable {W : World} {ctx : CallContext} {pc : Nat} {s : Frame.State} {a : Address}
  {gas callee inI inS outI outS : U256} {S : List U256} {m : Memory} {G c acc ext : Nat}
  {P : Frame.Running → Prop}

/-- What the precompile is run on. -/
def input (ctx : CallContext) (m : Memory) (gas inI inS : U256) (left : Nat) : PrecompileInput :=
  { calldata := Array.sliceD m.data inI.toNat inS.toNat 0, gasLeft := childGrant gas left,
    fork := ctx.block.fork }

/-- The child frame of such a call, with its caller's checkpoint. -/
private abbrev childFrame (W : World) (ctx : CallContext) (s : Frame.State)
    (gas callee inI inS outI outS : U256) (S : List U256) (m : Memory) (left acc ext : Nat) : Frame :=
  ⟨callMessage ctx (childGrant gas left) 0 ctx.recipient callee.toAddress callee.toAddress true true
      (Array.sliceD m.data inI.toNat inS.toNat 0) (W.state.get callee.toAddress).code false,
    callCheckpoint s callee.toAddress S (childGrant gas left + acc + ext)
      [(inI.toNat, inS.toNat), (outI.toNat, outS.toNat)]⟩

/-- **The precompile succeeds.** The call costs the access, the memory and the
precompile's price; flag 1, output in the window, all of it as return data. -/
theorem ok (ready : PrecompileCallReady W ctx pc s a gas callee inI inS outI outS S m G c acc ext)
    {cost : Nat} {out : Bytes}
    (result : Precompile.run (input ctx m gas inI inS (G - (c + acc + ext))) a = .ok cost out)
    (covered : cost ≤ childGrant gas (G - (c + acc + ext))) :
    ∃ child r t, CallDone ⟨pc, ctx, s⟩ child r t ∧
      Sh W t (1 :: S) ((m.extends [(inI.toNat, inS.toNat), (outI.toNat, outS.toNat)]).write outI.toNat
        (out.take outS.toNat)) G (c + acc + ext + cost) ∧
      t.machine.returnData = out ∧ CallQuiet s t a := by
  obtain ⟨shape, op, fork, rfl, native, direct, depth, room, memory, access, pays⟩ := ready
  have legacy : ctx.block.rules.stateGas = none := (forks_gas _ fork).2
  have grant := childGrant_le gas (G - (c + acc + ext))
  have spawn := shape.staticcall_step op fork direct depth memory access pays
  have waiting := shape.checkpoint (S := S) callee.toAddress
    (paid := childGrant gas (G - (c + acc + ext)) + acc + ext) (by omega)
    [(inI.toNat, inS.toNat), (outI.toNat, outS.toNat)]
  obtain ⟨meter, sub, trail, entered, logs, refund, addresses, keys⟩ := enter_precompile_ok
    (f := childFrame W ctx s gas callee inI inS outI outS S m (G - (c + acc + ext)) acc ext)
    legacy rfl rfl rfl (decide_eq_true native) result
  obtain ⟨t, resumed, after, reply, substate⟩ :=
    Sh.resume_success
    (child := childFrame W ctx s gas callee inI inS outI outS S m (G - (c + acc + ext)) acc ext) (oi := outI.toNat)
    (os := outS.toNat) (left := childGrant gas (G - (c + acc + ext)) - cost) (out := out)
    (meter := meter) (V := s.world) (sub := sub) (trail := trail) legacy waiting room (by omega)
  refine ⟨_, _, t, ⟨_, spawn, entered, resumed⟩, ?_, reply, ?_⟩
  · rw [shape.world, show c + (childGrant gas (G - (c + acc + ext)) + acc + ext) -
      (childGrant gas (G - (c + acc + ext)) - cost) = c + acc + ext + cost by omega] at after
    exact after
  · refine ⟨after.world, ?_, ?_, fun x => ?_, fun k => ?_⟩
    · rw [substate]
      change s.substate.logs ++ sub.logs = _
      rw [logs, List.append_nil]
    · rw [substate]
      change s.substate.refund + sub.refund = _
      rw [refund]
      exact add_zero _
    · unfold Frame.State.accessedAddresses
      rw [substate]
      refine Std.HashSet.mem_union_iff.trans ?_
      rw [addresses]
      exact (or_self_iff).trans mem_callCheckpoint
    · unfold Frame.State.accessedStorageKeys
      rw [substate]
      refine Std.HashSet.mem_union_iff.trans ?_
      rw [keys]
      exact or_self_iff

/-- **The precompile halts.** The call costs the access, the memory and all the
gas the child was given; flag 0, empty return data, no output written. -/
theorem halt (ready : PrecompileCallReady W ctx pc s a gas callee inI inS outI outS S m G c acc ext)
    {reason : ExceptionalHalt} {cost : Nat}
    (result : Precompile.run (input ctx m gas inI inS (G - (c + acc + ext))) a =
      .error (.halt reason) cost) :
    ∃ child r t, CallDone ⟨pc, ctx, s⟩ child r t ∧
      Sh W t (0 :: S) (m.extends [(inI.toNat, inS.toNat), (outI.toNat, outS.toNat)]) G
        (c + acc + ext + childGrant gas (G - (c + acc + ext))) ∧
      t.machine.returnData = [] ∧ CallQuiet s t a := by
  obtain ⟨shape, op, fork, rfl, native, direct, depth, room, memory, access, pays⟩ := ready
  have legacy : ctx.block.rules.stateGas = none := (forks_gas _ fork).2
  have grant := childGrant_le gas (G - (c + acc + ext))
  have spawn := shape.staticcall_step op fork direct depth memory access pays
  have waiting := shape.checkpoint (S := S) callee.toAddress
    (paid := childGrant gas (G - (c + acc + ext)) + acc + ext) (by omega)
    [(inI.toNat, inS.toNat), (outI.toNat, outS.toNat)]
  obtain ⟨meter, trail, entered⟩ := enter_precompile_halt
    (f := childFrame W ctx s gas callee inI inS outI outS S m (G - (c + acc + ext)) acc ext)
    rfl rfl rfl (decide_eq_true native) result
  obtain ⟨t, resumed, after, reply, substate⟩ :=
    Sh.resume_halt
    (child := childFrame W ctx s gas callee inI inS outI outS S m (G - (c + acc + ext)) acc ext) (oi := outI.toNat)
    (os := outS.toNat) (reason := reason) (meter := meter) (trail := trail) legacy waiting room
  refine ⟨_, _, t, ⟨_, spawn, entered, resumed⟩, ?_, reply, ?_⟩
  · rw [show c + (childGrant gas (G - (c + acc + ext)) + acc + ext) =
      c + acc + ext + childGrant gas (G - (c + acc + ext)) by omega] at after
    exact after
  · refine ⟨after.world.trans shape.world.symm, ?_, ?_, fun x => ?_, fun k => ?_⟩
    · rw [substate]
      rfl
    · rw [substate]
      rfl
    · unfold Frame.State.accessedAddresses
      rw [substate]
      exact mem_callCheckpoint (rest := S) (cost := 0) (ranges := [])
    · unfold Frame.State.accessedStorageKeys
      rw [substate]
      exact Iff.rfl

/-! ### The three precompiles as walk rules -/

/-- **A walk across a SHA2-256 call.** -/
theorem sha256
    (ready : PrecompileCallReady W ctx pc s 2 gas callee inI inS outI outS S m G c acc ext)
    (covered : sha256Cost inS.toNat ≤ childGrant gas (G - (c + acc + ext)))
    (go : ∀ t, Sh W t (1 :: S)
        ((m.extends [(inI.toNat, inS.toNat), (outI.toNat, outS.toNat)]).write outI.toNat
          ((Bytes.sha256 (Array.sliceD m.data inI.toNat inS.toNat 0)).toBytes.take outS.toNat)) G
        (c + acc + ext + sha256Cost inS.toNat) →
      t.machine.returnData = (Bytes.sha256 (Array.sliceD m.data inI.toNat inS.toNat 0)).toBytes →
      CallQuiet s t 2 → ReachAny ⟨pc + 1, ctx, t⟩ P) :
    ReachAny ⟨pc, ctx, s⟩ P := by
  have size : (Array.sliceD m.data inI.toNat inS.toNat 0).length = inS.toNat :=
    Memory.read_length m inI.toNat inS.toNat
  obtain ⟨_, _, t, done, shape, reply, quiet⟩ := ready.ok (cost := sha256Cost inS.toNat)
    (out := (Bytes.sha256 (Array.sliceD m.data inI.toNat inS.toNat 0)).toBytes) (by
      have price := sha256_result (input ctx m gas inI inS (G - (c + acc + ext)))
      unfold input at price ⊢
      dsimp only at price
      rw [size, ite_eq_left covered] at price
      exact price) covered
  exact done.reach (go t shape reply quiet)

/-- **A walk across a MODEXP call on three words.** Its price is
`modexpWordCost`: closed forms, bounds and the small-exponent value are in
`Blanc.Chain.ModexpResult`. -/
theorem modexp {b e n : U256}
    (ready : PrecompileCallReady W ctx pc s 5 gas callee inI inS outI outS S m G c acc ext)
    (data : Array.sliceD m.data inI.toNat inS.toNat 0 = modexpInput b e n)
    (covered : modexpWordCost ctx.block.rules e.toNat ≤ childGrant gas (G - (c + acc + ext)))
    (go : ∀ t, Sh W t (1 :: S)
        ((m.extends [(inI.toNat, inS.toNat), (outI.toNat, outS.toNat)]).write outI.toNat
          ((modexpWord b e n).toBytes.take outS.toNat)) G
        (c + acc + ext + modexpWordCost ctx.block.rules e.toNat) →
      t.machine.returnData = (modexpWord b e n).toBytes →
      CallQuiet s t 5 → ReachAny ⟨pc + 1, ctx, t⟩ P) :
    ReachAny ⟨pc, ctx, s⟩ P := by
  obtain ⟨_, _, t, done, shape, reply, quiet⟩ := ready.ok
    (cost := modexpWordCost ctx.block.rules e.toNat) (out := (modexpWord b e n).toBytes)
    ((modexp_words (input := input ctx m gas inI inS (G - (c + acc + ext))) data).trans
      (ite_eq_left covered)) covered
  exact done.reach (go t shape reply quiet)

/-- **A walk across an accepted point evaluation.** -/
theorem pointEvaluation
    (ready : PrecompileCallReady W ctx pc s 10 gas callee inI inS outI outS S m G c acc ext)
    (accepted : PointEvaluationAccepted (Array.sliceD m.data inI.toNat inS.toNat 0))
    (covered : 50000 ≤ childGrant gas (G - (c + acc + ext)))
    (go : ∀ t, Sh W t (1 :: S)
        ((m.extends [(inI.toNat, inS.toNat), (outI.toNat, outS.toNat)]).write outI.toNat
          (PointEvaluation.output.take outS.toNat)) G (c + acc + ext + 50000) →
      t.machine.returnData = PointEvaluation.output →
      CallQuiet s t 10 → ReachAny ⟨pc + 1, ctx, t⟩ P) :
    ReachAny ⟨pc, ctx, s⟩ P := by
  obtain ⟨_, _, t, done, shape, reply, quiet⟩ := ready.ok (cost := 50000)
    (out := PointEvaluation.output)
    (pointEvaluation_accepted (input := input ctx m gas inI inS (G - (c + acc + ext))) covered accepted)
    covered
  exact done.reach (go t shape reply quiet)

/-- A walk goes on across a precompile call that halts. -/
theorem halt_reach
    (ready : PrecompileCallReady W ctx pc s a gas callee inI inS outI outS S m G c acc ext)
    (result : ∃ reason cost, Precompile.run (input ctx m gas inI inS (G - (c + acc + ext))) a =
      .error (.halt reason) cost)
    (go : ∀ t, Sh W t (0 :: S) (m.extends [(inI.toNat, inS.toNat), (outI.toNat, outS.toNat)]) G
        (c + acc + ext + childGrant gas (G - (c + acc + ext))) →
      t.machine.returnData = [] → CallQuiet s t a → ReachAny ⟨pc + 1, ctx, t⟩ P) :
    ReachAny ⟨pc, ctx, s⟩ P := by
  obtain ⟨_, _, result⟩ := result
  obtain ⟨_, _, t, done, shape, reply, quiet⟩ := ready.halt result
  exact done.reach (go t shape reply quiet)

/-- SHA2-256 given less than its price: flag 0 and the given gas gone. -/
theorem sha256_short
    (ready : PrecompileCallReady W ctx pc s 2 gas callee inI inS outI outS S m G c acc ext)
    (short : childGrant gas (G - (c + acc + ext)) < sha256Cost inS.toNat)
    (go : ∀ t, Sh W t (0 :: S) (m.extends [(inI.toNat, inS.toNat), (outI.toNat, outS.toNat)]) G
        (c + acc + ext + childGrant gas (G - (c + acc + ext))) →
      t.machine.returnData = [] → CallQuiet s t 2 → ReachAny ⟨pc + 1, ctx, t⟩ P) :
    ReachAny ⟨pc, ctx, s⟩ P := by
  have size : (Array.sliceD m.data inI.toNat inS.toNat 0).length = inS.toNat :=
    Memory.read_length m inI.toNat inS.toNat
  have price := sha256_result (input ctx m gas inI inS (G - (c + acc + ext)))
  unfold input at price
  dsimp only at price
  rw [size, ite_eq_right (Nat.not_le_of_lt short)] at price
  exact ready.halt_reach ⟨.outOfGas .none, 0, price⟩ go

/-- Three-word MODEXP given less than its price: flag 0 and the given gas gone. -/
theorem modexp_short {b e n : U256}
    (ready : PrecompileCallReady W ctx pc s 5 gas callee inI inS outI outS S m G c acc ext)
    (data : Array.sliceD m.data inI.toNat inS.toNat 0 = modexpInput b e n)
    (short : childGrant gas (G - (c + acc + ext)) < modexpWordCost ctx.block.rules e.toNat)
    (go : ∀ t, Sh W t (0 :: S) (m.extends [(inI.toNat, inS.toNat), (outI.toNat, outS.toNat)]) G
        (c + acc + ext + childGrant gas (G - (c + acc + ext))) →
      t.machine.returnData = [] → CallQuiet s t 5 → ReachAny ⟨pc + 1, ctx, t⟩ P) :
    ReachAny ⟨pc, ctx, s⟩ P :=
  ready.halt_reach ⟨.outOfGas .none, 0,
    (modexp_words (input := input ctx m gas inI inS (G - (c + acc + ext))) data).trans
      (ite_eq_right (Nat.not_le_of_lt short))⟩ go

/-- Point evaluation of an input it does not accept, or with under 50,000 gas:
flag 0 and the given gas gone. -/
theorem pointEvaluation_rejected
    (ready : PrecompileCallReady W ctx pc s 10 gas callee inI inS outI outS S m G c acc ext)
    (rejected : ¬ (50000 ≤ childGrant gas (G - (c + acc + ext)) ∧
      PointEvaluationAccepted (Array.sliceD m.data inI.toNat inS.toNat 0)))
    (go : ∀ t, Sh W t (0 :: S) (m.extends [(inI.toNat, inS.toNat), (outI.toNat, outS.toNat)]) G
        (c + acc + ext + childGrant gas (G - (c + acc + ext))) →
      t.machine.returnData = [] → CallQuiet s t 10 → ReachAny ⟨pc + 1, ctx, t⟩ P) :
    ReachAny ⟨pc, ctx, s⟩ P :=
  ready.halt_reach (Blanc.Chain.pointEvaluation_rejected
    (input := input ctx m gas inI inS (G - (c + acc + ext))) rejected) go

end PrecompileCallReady

end Blanc.Lift

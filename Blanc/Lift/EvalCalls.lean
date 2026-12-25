import Blanc.Lift.PrecompileCall
import Blanc.Lift.SiteIn

/-!
# Call rules: the precompiles, and a contract with a known evaluation

A `CallRule` says what `GAS; STATICCALL` answers from a given core. Here are the rules for SHA2-256,
three-word MODEXP and point evaluation; `CallRule.contract` for a callee whose frames are evaluated
by a relation `E` (a lifted or a native program: `CalleeSound`); and `CallRule.oracle` for a callee
whose code is unknown but whose replies are. Each lists its call among the acts, `contract` also
what the callee did. Each has its `SoundIn`, in the run `T` whose steps `lift_sites` places.

All of them take their operands by `Core.Asks a target input` and their price by `callCost`, which
covers a cold account and the sixty-fourth the caller keeps, so the callee can be given its price.
-/

namespace Blanc.Lift

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry

/-! ## The caller -/

/-- `a` is about to run `GAS; STATICCALL` to `target` on the bytes `input`, with room for the word
`GAS` pushes. -/
def Core.Asks (a : Core) (target : Address) (input : Bytes) : Prop :=
  ∃ callee ii size oi os rest, a.stack = callee :: ii :: size :: oi :: os :: rest ∧
    callee.toAddress = target ∧ (a.memory.read ii.toNat size.toNat).1 = input ∧ rest.length < 1019

theorem Core.Asks.unique {a : Core} {target target' : Address} {input input' : Bytes}
    (asks : a.Asks target input) (asks' : a.Asks target' input') :
    target = target' ∧ input = input' := by
  obtain ⟨_, _, _, _, _, _, stack, rfl, rfl, _⟩ := asks
  obtain ⟨_, _, _, _, _, _, stack', rfl, rfl, _⟩ := asks'
  cases stack.symm.trans stack'
  exact ⟨rfl, rfl⟩

/-- `GAS`, a cold account, and enough that the callee can be given `price` of what is left. -/
def callCost (price : Nat) : Nat := Gas.base + Gas.coldAccountAccessCost + price + price / 63 + 1

private theorem gas_ran {W : World} {ctx : CallContext} {a : Core} {s t : Frame.State}
    (at_ : a.At W s) (run : NextOp.Run ctx s (.plain .gas) t) :
    ∃ g, Core.At W { a with stack := g :: a.stack } t := by
  cases NodeRun.of_nextOpRun run with
  | next pc h =>
    obtain ⟨m, ok, rfl⟩ := liftMachine_ok (ofHalt_next h).1
    obtain ⟨_, args, rest, stack, _, pushed, memory, _, data⟩ := WordRow.step_ok ok
    exact ⟨_, pushed.trans (congrArg (_ :: ·) (stack.symm.trans at_.stack)), memory.trans at_.memory,
      data.trans at_.returnData, at_.world⟩
  | callDone pc h => exact absurd h ofHalt_ne_spawn
  | callRan pc h => exact absurd h ofHalt_ne_spawn

private theorem push_shape {w : U256} {s t : Frame.State} (h : Frame.State.push w s = .ok t) :
    t.machine.memory = s.machine.memory ∧ t.machine.returnData = s.machine.returnData := by
  unfold Frame.State.push at h
  obtain ⟨m, room, rfl⟩ := liftMachine_ok h
  unfold Machine.push at room
  split at room <;> cases room
  exact ⟨rfl, rfl⟩

/-- A static call that pushed 0 still copied its return data into the output window: none when the
call was refused, the callee's when it reverted or halted. -/
theorem staticcall_failed_memory {ctx : CallContext} {s t : Frame.State}
    {gas target ii size oi os : U256} {rest : List U256}
    (args : s.stack = gas :: target :: ii :: size :: oi :: os :: rest)
    (rules : ctx.block.rules.stateGas = none) (run : NextOp.Run ctx s (.message .staticcall) t)
    (failed : t.stack = 0 :: rest) :
    t.memory = (s.memory.extends [(ii.toNat, size.toNat), (oi.toNat, os.toNat)]).write oi.toNat
      (t.machine.returnData.take os.toNat) := by
  obtain ⟨pc, pc', h | ⟨child, pending, r, h, _, resumed⟩⟩ := run
  · dsimp only [NextOp.step] at h
    cases done : MessageOp.step ctx s .staticcall with
    | spawn child pending => rw [done] at h; cases h
    | done out =>
      rw [done] at h
      cases out with
      | error e => cases h
      | ok t' =>
        cases h
        rcases s with ⟨⟨operands, memory, gasLeft, stateGas, returnData⟩, world, substate, trail⟩
        change operands = _ at args
        subst operands
        simp only [MessageOp.step, rules, bind, Except.bind, Frame.State.pop, Frame.State.popToNat,
          Frame.State.popToAddress, Frame.State.liftMachineValue, Machine.popToNat,
          Machine.popToAddress, Machine.pop, Frame.State.withMachine] at done
        split at done
        · cases done
        rename_i v charge
        have kept : v.machine.memory = memory := by
          unfold Frame.State.chargeGas at charge
          obtain ⟨m, paid, rfl⟩ := liftMachine_ok charge
          unfold Machine.chargeGas at paid
          split at paid
          · cases paid
          cases paid
          change (ForkRules.accessDelegation ctx.block.rules _ _).2.2.2.2.machine.memory = _
          unfold ForkRules.accessDelegation GasSchedule.accessDelegation
          cases ctx.block.rules.access <;> dsimp only <;> repeat' split
          all_goals rfl
        simp only [prepareCall.step] at done
        split at done
        · simp only [MessageOp.Outcome.ofExcept, bind, Except.bind] at done
          generalize pushed : Frame.State.push 0 _ = p at done
          cases p with
          | error => cases done
          | ok x =>
            cases done
            obtain ⟨same, data⟩ := push_shape pushed
            change t.machine.memory = _
            rw [same, data]
            change v.machine.memory.extends _ = Memory.write _ _ (List.take _ [])
            rw [kept, List.take_nil]
            rfl
        · cases done
  · have spawn : MessageOp.step ctx s .staticcall = .spawn child pending := by
      dsimp only [NextOp.step] at h
      cases out : MessageOp.step ctx s .staticcall with
      | done ex => rw [out] at h; cases ex <;> cases h
      | spawn child' pending' => rw [out] at h; cases h; rfl
    obtain ⟨_, _, _, _, _, _, _, _, memory, target⟩ :=
      message_step_spawn_eq_of_staticcall args rules spawn
    rcases resume_call_result rules target resumed with
      ⟨bad, _⟩ | ⟨_, _, _, _, _, _, _, one, _⟩
    · unfold resume at resumed
      simp only [rules, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, pure, Except.pure] at resumed
      split at resumed
      · cases resumed
        simp only [Frame.State.memory, absorbMeters, rules, finishTarget, target]
        exact congrArg (Memory.write · _ _) memory
      · cases resumed
    · rw [failed] at one
      cases (List.cons.inj one).1

/-- The context in which `ctx` runs the code of `target` when it calls it statically on `input`. -/
def staticContext (W : World) (ctx : CallContext) (target : Address) (input : Bytes) : CallContext :=
  (callMessage ctx 0 0 ctx.recipient target target true true input (W.state.get target).code
    false).context

/-- The frame opened by a static call to an account without a delegate. -/
private theorem staticcall_message {ctx : CallContext} {s : Frame.State} {child : Frame} {p : Pending}
    {g callee ii size oi os : U256} {rest : List U256}
    (args : s.stack = g :: callee :: ii :: size :: oi :: os :: rest)
    (rules : ctx.block.rules.stateGas = none)
    (direct : getDelegatedCodeAddress (s.code callee.toAddress) = none)
    (spawn : MessageOp.step ctx s .staticcall = .spawn child p) :
    child.message.context = staticContext s.world ctx callee.toAddress
      (s.memory.read ii.toNat size.toNat).1 := by
  obtain ⟨_, _, _, recipient, data, _⟩ := message_step_spawn_eq_of_staticcall args rules spawn
  have direct' := delegatedCodeAddress_of_none ctx.block.rules direct
  obtain ⟨_, code, _, _⟩ := staticcall_direct rules (by rw [recipient]; exact direct') spawn
  rw [recipient] at code
  rcases s with ⟨⟨operands, memory, gasLeft, stateGas, returnData⟩, world, substate, trail⟩
  change operands = _ at args
  subst operands
  simp only [MessageOp.step, rules, bind, Except.bind, Frame.State.pop, Frame.State.popToNat,
    Frame.State.popToAddress, Frame.State.liftMachineValue, Machine.popToNat,
    Machine.popToAddress, Machine.pop, Frame.State.withMachine] at spawn
  split at spawn
  · cases spawn
  simp only [prepareCall.step] at spawn
  split at spawn
  · simp only [bind, Except.bind] at spawn
    split at spawn <;> cases spawn
  · cases spawn
    simp only [callMessage] at code data
    simp only [callMessage, staticContext, code, data]

/-- What a node's step spawned is tried there, and a callee that ran code is a frame of the run. -/
theorem spawned {T site : Frame.Run.Node} {sp : Spawn} (visit : VisitOf T site)
    (spawn : nodeSpawn site = some sp) :
    (∃ made inside after, .call made inside after ∈ everywhere (tried T.run) ∧
      made.message = sp.child.message ∧ made.result = sp.result) ∧
    (enter sp.child = .done sp.result ∨ ∃ n, VisitOf T n ∧ enter sp.child = .run n.start ∧
      sp.result = n.exit >>= settle sp.child) := by
  obtain ⟨v, visited, rfl⟩ := visit
  have inside := everywhere_tried_of_visit visited
  obtain ⟨pending, pc, stepped⟩ := nodeSpawn_step spawn
  constructor
  · rcases v with ⟨⟨r, out, run⟩, path, kept, first, enclosing⟩
    cases run <;> cases spawn
    all_goals
      suffices here : ∃ made within after, .call made within after ∈ everywhere (tried _) ∧ _ from
        let ⟨made, within, after, listed, same⟩ := here
        ⟨made, within, after, inside listed, same⟩
      rw [tried, everywhere, everywhere]
      exact ⟨_, _, _, List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl⟩
  · obtain ⟨_, ran⟩ := spawnOf_valid (v := bare v.node) spawn
    rcases ran with done | ⟨cr, raw, ⟨run⟩, entered, result⟩
    · exact .inl done
    refine .inr ⟨⟨cr, raw, run⟩, ?_, entered, result⟩
    obtain ⟨c, listed, _, same⟩ := Frame.Run.calls_of_visit_spawn visited stepped
    obtain ⟨_, valid⟩ := Frame.Run.calls_valid listed
    cases child : c.ran with
    | none =>
      rw [child, same] at valid
      cases valid.symm.trans entered
    | some n =>
      rw [child, same] at valid
      have start : n.start = cr := by
        have := valid.1.symm.trans entered
        injection this
      rcases n with ⟨r', raw', run'⟩
      cases start
      cases Frame.Run.exit_unique run' run
      cases Subsingleton.elim run' run
      obtain ⟨u, member, node⟩ := List.mem_map.mp (Frame.Run.calls_ran_mem_rawNodes listed child)
      exact ⟨u, member, node⟩

/-- **A static call that succeeded with the reply `out`**, in the run `T`: it is listed in `T`, it
opened the frame `f`, which runs the code of `target` on `input`, and `f` finished at entry or is a
frame of `T`. -/
structure Replied (T : Frame.Run.Node) (W : World) (ctx : CallContext) (target : Address)
    (input out : Bytes) (f : Frame) : Prop where
  kind : f.message.kind = .call
  context : f.message.context = staticContext W ctx target input
  codeAddress : f.message.codeAddress = some target
  enabled : f.message.disablePrecompiles = false
  world : WorldKept W f.checkpoint.world
  listed : ∃ made inside after, .call made inside after ∈ everywhere (tried T.run) ∧
    made.message = f.message ∧ replyBytes? made.result = some out ∧ succeeded made.result = true
  ran : ∃ gas meter w sub trail,
    enter f = .done (.ok (.success out gas meter w sub trail)) ∨ ∃ n, VisitOf T n ∧
      enter f = .run n.start ∧ n.exit >>= settle f = .ok (.success out gas meter w sub trail)

theorem Replied.act {T : Frame.Run.Node} {W : World} {ctx : CallContext} {target : Address}
    {input out : Bytes} {f : Frame} (replied : Replied T W ctx target input out f) :
    Act.In T (.call target input) := by
  obtain ⟨made, inside, after, listed, message, _, success⟩ := replied.listed
  refine ⟨made, inside, after, listed, ?_, ?_, ?_, success⟩
  · rw [message, replied.codeAddress]
  · rw [message, replied.context]
    rfl
  · rw [message, replied.context]
    rfl

/-- **What a static call did, on cores**, at whatever gas: it failed, with some return data, or it
got a reply. The target designates no delegate. -/
theorem staticcall_back {W : World} {ctx : CallContext} {T : Frame.Run.Node} {a : Core}
    {target : Address} {input : Bytes} {s s' t : Frame.State} (asks : a.Asks target input)
    (rules : ctx.block.rules.stateGas = none)
    (direct : getDelegatedCodeAddress (W.state.get target).code = none) (at_ : a.At W s)
    (gas : SiteIn T ctx s (.plain .gas) s') (call : SiteIn T ctx s' (.message .staticcall) t) :
    (∃ out, (a.callDone 0 out).At W t) ∨
      ∃ out f, (a.callDone 1 out).At W t ∧ Replied T W ctx target input out f ∧
        ∃ p, MessageOp.step ctx s' .staticcall = .spawn f p := by
  obtain ⟨callee, ii, size, oi, os, rest, stack, rfl, rfl, _⟩ := asks
  obtain ⟨g, here⟩ := gas_ran at_ gas.run
  have args : s'.stack = g :: callee :: ii :: size :: oi :: os :: rest :=
    here.stack.trans (congrArg (g :: ·) stack)
  have memory : s'.memory = a.memory := here.memory
  have run := call.run
  obtain ⟨_, site, nx, visit, rfl, rfl, op, next, rfl⟩ := call
  rcases staticCallNode_effects op next rules args with
    ⟨failed, world⟩ | ⟨sp, spawn, kind, static, _, recipient, _, entered, one, wrote, gasLeft, meter,
      sub, trail, result⟩
  · refine .inl ⟨nx.start.state.machine.returnData, ?_⟩
    have wrote := staticcall_failed_memory args rules run failed
    rw [memory] at wrote
    unfold Core.callDone
    rw [stack]
    exact ⟨failed, wrote, rfl, world ▸ here.world⟩
  · obtain ⟨pending, pc, stepped⟩ := nodeSpawn_step spawn
    obtain ⟨_, message⟩ := message_spawn_of_nodeSpawn op spawn
    obtain ⟨⟨made, inside, after, listed, same, reply⟩, ran⟩ := spawned visit spawn
    have code := here.world.code callee.toAddress
    have direct' : getDelegatedCodeAddress (site.start.state.code callee.toAddress) = none := by
      change getDelegatedCodeAddress (site.start.state.world.state.get _).code = none
      rw [code]
      exact direct
    have context := staticcall_message args rules direct' message
    obtain ⟨codeAddress, _, enabled, _⟩ := staticcall_direct rules (by
      rw [recipient]
      exact delegatedCodeAddress_of_none _ direct') message
    have entry : sp.child.checkpoint.world = site.start.state.world := by
      rw [← entered, Frame.enteredWorld, kind]
    have kept := static_child_worldKept stepped static (ran.imp id fun ⟨n, _, start, settles⟩ =>
      ⟨n.start, n.exit, ⟨n.run⟩, start, settles⟩) result
    refine .inr ⟨nx.start.state.machine.returnData, sp.child, ?_, ⟨kind, ?_, ?_, enabled, ?_,
      ⟨made, inside, after, listed, same, by rw [reply, result]; rfl, by rw [reply, result]; rfl⟩,
      gasLeft, meter, nx.start.state.world, sub, trail, ?_⟩, _, message⟩
    · rw [memory] at wrote
      unfold Core.callDone
      rw [stack]
      exact ⟨one, wrote, rfl, here.world.trans (entered ▸ kept)⟩
    · rw [context, memory]
      simp only [staticContext, callMessage, code]
    · rw [codeAddress, recipient]
    · rw [entry]
      exact here.world
    · rw [← result]
      exact ran.imp id fun ⟨n, visit, start, settles⟩ => ⟨n, visit, start, settles.symm⟩

/-! ## The precompiles -/

/-- A successful static call to a precompile ran it. -/
theorem Replied.precompile {T : Frame.Run.Node} {W : World} {ctx : CallContext}
    {target : Address} {input out : Bytes} {f : Frame} (replied : Replied T W ctx target input out f)
    (native : ctx.block.rules.isPrecompile target) :
    ∃ given cost, Precompile.run
      { calldata := input, gasLeft := given, fork := ctx.block.fork } target = .ok cost out := by
  have dispatch : (!f.message.disablePrecompiles &&
      f.message.context.block.rules.isPrecompile target) = true := by
    rw [replied.enabled, replied.context, Bool.not_false, Bool.true_and, decide_eq_true_eq]
    exact native
  have value : f.message.context.value = 0 := by
    rw [replied.context]
    rfl
  obtain ⟨gas, meter, w, sub, trail, done | ⟨n, _, entered, _⟩⟩ := replied.ran
  · obtain ⟨_, cost, _, output⟩ :=
      enter_precompile_output replied.kind value replied.codeAddress dispatch done
    rw [precompileInputOf, replied.context] at output
    exact ⟨_, cost, output⟩
  · rw [enter_precompile replied.kind value replied.codeAddress dispatch] at entered
    cases entered

/-- SHA2-256. -/
def CallRule.sha256 : CallRule where
  answers a out c H := ∃ input, a.Asks 2 input ∧ out = (Bytes.sha256 input).toBytes ∧
    c = callCost (sha256Cost input.length) ∧ H = [.call 2 input]
  refuses _ := False

/-- MODEXP on three words, priced by the fork's `rules`. -/
def CallRule.modexp (rules : ForkRules) : CallRule where
  answers a out c H := ∃ b e m, a.Asks 5 (modexpInput b e m) ∧ out = (modexpWord b e m).toBytes ∧
    c = callCost (modexpWordCost rules e.toNat) ∧ H = [.call 5 (modexpInput b e m)]
  refuses _ := False

/-- Point evaluation (EIP-4844): the two constants for an accepted input, a failure for any other. -/
def CallRule.pointEvaluation : CallRule where
  answers a out c H := ∃ input, a.Asks 10 input ∧ PointEvaluationAccepted input ∧
    out = PointEvaluation.output ∧ c = callCost 50000 ∧ H = [.call 10 input]
  refuses a := ∃ input, a.Asks 10 input ∧ ¬ PointEvaluationAccepted input

section Precompiles

variable {W : World} {ctx : CallContext} {T : Frame.Run.Node}

theorem CallRule.sha256_sound (rules : ctx.block.rules.stateGas = .none)
    (native : ctx.block.rules.isPrecompile 2)
    (direct : getDelegatedCodeAddress (W.state.get 2).code = .none) :
    CallRule.sha256.SoundIn (SiteIn T) (Act.In T) W ctx := by
  refine ⟨?_, fun no => no.elim⟩
  rintro a out c H ⟨input, asks, rfl, rfl, rfl⟩ s s' t at_ gas call
  rcases staticcall_back asks rules direct at_ gas call with failed | ⟨_, f, done, replied, _⟩
  · exact .inr failed
  · obtain ⟨_, _, result⟩ := replied.precompile native
    rw [(sha256_ok result).2.2.1] at done
    exact .inl ⟨done, List.forall_mem_singleton.mpr replied.act⟩

theorem CallRule.modexp_sound {prices : ForkRules} (rules : ctx.block.rules.stateGas = .none)
    (native : ctx.block.rules.isPrecompile 5)
    (direct : getDelegatedCodeAddress (W.state.get 5).code = .none) :
    (CallRule.modexp prices).SoundIn (SiteIn T) (Act.In T) W ctx := by
  refine ⟨?_, fun no => no.elim⟩
  rintro a out c H ⟨b, e, m, asks, rfl, rfl, rfl⟩ s s' t at_ gas call
  rcases staticcall_back asks rules direct at_ gas call with failed | ⟨_, f, done, replied, _⟩
  · exact .inr failed
  · obtain ⟨_, _, result⟩ := replied.precompile native
    rw [(modexp_words_ok rfl result).2.2] at done
    exact .inl ⟨done, List.forall_mem_singleton.mpr replied.act⟩

theorem CallRule.pointEvaluation_sound (rules : ctx.block.rules.stateGas = .none)
    (native : ctx.block.rules.isPrecompile 10)
    (direct : getDelegatedCodeAddress (W.state.get 10).code = .none) :
    CallRule.pointEvaluation.SoundIn (SiteIn T) (Act.In T) W ctx := by
  constructor
  · rintro a out c H ⟨input, asks, accepted, rfl, rfl, rfl⟩ s s' t at_ gas call
    rcases staticcall_back asks rules direct at_ gas call with failed | ⟨_, f, done, replied, _⟩
    · exact .inr failed
    · obtain ⟨_, _, result⟩ := replied.precompile native
      rw [(pointEvaluation_ok_iff.mp result).2.2] at done
      exact .inl ⟨done, List.forall_mem_singleton.mpr replied.act⟩
  · rintro a ⟨input, asks, rejected⟩ s s' t at_ gas call
    rcases staticcall_back asks rules direct at_ gas call with failed | ⟨_, f, done, replied, _⟩
    · exact failed
    · obtain ⟨_, _, result⟩ := replied.precompile native
      exact (rejected (pointEvaluation_ok_iff.mp result).1.2).elim

end Precompiles

theorem CallRule.none_sound {P : CallContext → Frame.State → NextOp → Frame.State → Prop}
    {Did : Act → Prop} {W : World} {ctx : CallContext} : CallRule.none.SoundIn P Did W ctx :=
  ⟨fun no => no.elim, fun no => no.elim⟩

theorem CallRule.SoundIn.or {R R' : CallRule}
    {P : CallContext → Frame.State → NextOp → Frame.State → Prop} {Did : Act → Prop}
    {W : World} {ctx : CallContext} (left : R.SoundIn P Did W ctx)
    (right : R'.SoundIn P Did W ctx) : (R.or R').SoundIn P Did W ctx := by
  constructor
  · rintro a out c H (h | h)
    exacts [left.answers h, right.answers h]
  · rintro a (h | h)
    exacts [left.refuses h, right.refuses h]

/-! ## A contract with known replies -/

/-- **A callee whose code is unknown and whose replies are not**: to `input` it answers `reply input`
if it answers at all, and `price` gas is enough for it. -/
def CallRule.oracle (target : Address) (reply : Bytes → Option Bytes) (price : Nat) : CallRule where
  answers a out c H := ∃ input, a.Asks target input ∧ reply input = some out ∧
    c = callCost price ∧ H = [.call target input]
  refuses _ := False

/-- The premise `truthful` speaks of the calls listed in `T` that ran the code of `target` as
`target`, and that this frame made, without value. -/
theorem CallRule.oracle_sound {W : World} {ctx : CallContext} {T : Frame.Run.Node} {target : Address}
    {reply : Bytes → Option Bytes} {price : Nat} (rules : ctx.block.rules.stateGas = .none)
    (direct : getDelegatedCodeAddress (W.state.get target).code = .none)
    (truthful : ∀ made inside after, .call made inside after ∈ everywhere (tried T.run) →
      made.message.codeAddress = some target ∧ made.message.context.recipient = target →
      made.message.context.caller = ctx.recipient ∧ made.message.context.value = 0 →
      ∀ out, reply made.message.context.calldata = some out →
        ∀ out', replyBytes? made.result = some out' → out' = out) :
    (CallRule.oracle target reply price).SoundIn (SiteIn T) (Act.In T) W ctx := by
  refine ⟨?_, fun no => no.elim⟩
  rintro a out c H ⟨input, asks, known, rfl, rfl⟩ s s' t at_ gas call
  rcases staticcall_back asks rules direct at_ gas call with failed | ⟨out', f, done, replied, _⟩
  · exact .inr failed
  · obtain ⟨made, inside, after, listed, message, result, _⟩ := replied.listed
    have same : out' = out := truthful made inside after listed
      (by rw [message, replied.codeAddress, replied.context]; exact ⟨rfl, rfl⟩)
      (by rw [message, replied.context]; exact ⟨rfl, rfl⟩) out
      (by rw [message, replied.context]; exact known) out' result
    rw [same] at done
    exact .inl ⟨done, List.forall_mem_singleton.mpr replied.act⟩

/-! ## A contract with known code -/

/-- **A callee with a known evaluation.** `E cctx e c H`: a frame in the context `cctx`, from an
empty machine, evaluates to `e`, for at most `c` besides its memory, and does the acts of `H`. An
end that is not a finish is a refusal. -/
def CallRule.contract (W : World) (ctx : CallContext) (target : Address)
    (E : CallContext → End → Nat → List Act → Prop) : CallRule where
  answers a out c H := ∃ input size k K, a.Asks target input ∧
    E (staticContext W ctx target input) (.finished out size) k K ∧
    c = callCost (k + calculateMemoryGasCost size) ∧ H = .call target input :: K
  refuses a := ∃ input e k K, a.Asks target input ∧ E (staticContext W ctx target input) e k K ∧
    ∀ out size, e ≠ .finished out size

/-- `E` is right about the frames of `T` in the context `cctx`: one that starts from an empty machine
in a world that keeps `W` and finishes, at whatever gas, finishes as `E` says, in a world that keeps
`W`, and did what `E` lists. For a lifted program this is `Cert.eval_back`. -/
def CalleeSound (E : CallContext → End → Nat → List Act → Prop) (T : Frame.Run.Node) (W : World)
    (cctx : CallContext) : Prop :=
  ∀ {e : End} {c : Nat} {H : List Act}, E cctx e c H →
    ∀ {r : Frame.Running} {out : Bytes} {t : Frame.State}
      (run : Frame.Run r (.exit (.ok (.finished out t)))), r.context = cctx → r.pc = 0 →
      Core.At W ⟨[], .empty, []⟩ r.state → VisitOf T ⟨r, _, run⟩ →
      (∃ size, e = .finished out size) ∧ WorldKept W t.world ∧ ∀ x ∈ H, x.In T

/-- A successful static call to code ran it from an empty machine to a finish. -/
theorem Replied.finished {T : Frame.Run.Node} {W : World} {ctx : CallContext}
    {target : Address} {input out : Bytes} {f : Frame} (replied : Replied T W ctx target input out f)
    (code : ¬ ctx.block.rules.isPrecompile target) :
    ∃ (r : Frame.Running) (t : Frame.State) (run : Frame.Run r (.exit (.ok (.finished out t)))),
      enter f = .run r ∧ r.context = staticContext W ctx target input ∧ r.pc = 0 ∧
      Core.At W ⟨[], .empty, []⟩ r.state ∧ VisitOf T ⟨r, _, run⟩ := by
  have dispatch : (!f.message.disablePrecompiles &&
      f.message.context.block.rules.isPrecompile target) = false := by
    rw [replied.context, Bool.and_eq_false_iff]
    exact .inr (decide_eq_false code)
  have value : f.message.context.value = 0 := by
    rw [replied.context]
    rfl
  have start : enter f = .run (Frame.entered f f.startState f.checkpoint.world) := by
    simp only [enter, enterWith, Message.transfer, value, ne_eq, not_true_eq_false, and_false,
      ↓reduceIte, replied.codeAddress, dispatch, Bool.false_eq_true, Frame.enteredWorld, replied.kind]
  obtain ⟨gas, meter, w, sub, trail, done | ⟨⟨r, raw, run⟩, visit, entered, settles⟩⟩ := replied.ran
  · cases start.symm.trans done
  · cases start.symm.trans entered
    obtain ⟨x, rfl, settles⟩ := Except.bind_eq_ok settles
    cases x with
    | reverted o t => cases settles
    | halted reason t => cases settles
    | finished o t =>
      change settle f (.finished o t) = _ at settles
      rw [MessageExecution.settle_ok_call _ _ _ replied.kind] at settles
      have same : o = out := by
        simp only [Frame.Result.ofSuccess, Except.ok.injEq, Frame.Result.success.injEq] at settles
        exact settles.1
      subst same
      exact ⟨_, t, run, start, replied.context, rfl, ⟨rfl, rfl, rfl, replied.world⟩, visit⟩

/-- **Soundness of a contract's rule.** `target` designates no delegate and is no precompile. -/
theorem CallRule.contract_sound {W : World} {ctx : CallContext} {T : Frame.Run.Node}
    {target : Address} {E : CallContext → End → Nat → List Act → Prop}
    (rules : ctx.block.rules.stateGas = .none) (code : ¬ ctx.block.rules.isPrecompile target)
    (direct : getDelegatedCodeAddress (W.state.get target).code = .none)
    (sound : ∀ input, CalleeSound E T W (staticContext W ctx target input)) :
    (CallRule.contract W ctx target E).SoundIn (SiteIn T) (Act.In T) W ctx := by
  constructor
  · rintro a out c H ⟨input, size, k, K, asks, ev, rfl, rfl⟩ s s' t at_ gas call
    rcases staticcall_back asks rules direct at_ gas call with failed | ⟨out', f, done, replied, _⟩
    · exact .inr failed
    · obtain ⟨r, t', run, _, context, pc, start, visit⟩ := replied.finished code
      obtain ⟨⟨_, same⟩, _, acts⟩ := sound input ev run context pc start visit
      cases same
      exact .inl ⟨done, List.forall_mem_cons.mpr ⟨replied.act, acts⟩⟩
  · rintro a ⟨input, e, k, K, asks, ev, no⟩ s s' t at_ gas call
    rcases staticcall_back asks rules direct at_ gas call with failed | ⟨out', f, done, replied, _⟩
    · exact failed
    · obtain ⟨r, t', run, _, context, pc, start, visit⟩ := replied.finished code
      obtain ⟨⟨size, same⟩, _⟩ := sound input ev run context pc start visit
      exact (no _ _ same).elim

end Blanc.Lift

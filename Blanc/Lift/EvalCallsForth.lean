import Blanc.Lift.EvalCalls
import Blanc.Lift.EvalForth

/-!
# The call rules, running forward

`CallRule.Live` for the rules of `Blanc/Lift/EvalCalls.lean`. One theorem does the caller's side:
`staticcall_forth` runs `GAS; STATICCALL` when the callee is `Served`, that is, when a frame opened
with at least the price answers. A precompile is served by its own function, a contract with a known
evaluation by `CalleeLive`, which for a lifted program is `Cert.eval_forth`, and a callee of
unknown code by a premise.

The caller needs one level of call depth left and the walks' fork rules (`WalkRules`).
-/

namespace Blanc.Lift

open Jaune Blanc.Chain

/-! ## The caller's side -/

/-- The message of a static call from `ctx` to `target`, given `gas`. -/
abbrev staticMessage (W : World) (ctx : CallContext) (target : Address) (input : Bytes)
    (gas : Nat) : Message :=
  callMessage ctx gas 0 ctx.recipient target target true true input (W.state.get target).code false

/-- **`target` answers `out` to `input` for at most `price`.** A frame opened by a static call from
`ctx`, in any world that keeps `W` and with at least `price` gas, succeeds with `out`, at entry or by
running, leaves a world that keeps `W`, and spends at most `price`. -/
def Served (W : World) (ctx : CallContext) (target : Address) (input out : Bytes) (price : Nat) :
    Prop :=
  ∀ (gas : Nat) (saved : Frame.State), price ≤ gas → gas < 2 ^ 256 → WorldKept W saved.world →
    let f : Frame := ⟨staticMessage W ctx target input gas, saved⟩
    ∃ left meter V sub trail,
      (enter f = .done (.ok (.success out left meter V sub trail)) ∨
        ∃ r x, enter f = .run r ∧ Frame.run r = .ok x ∧
          settle f x = .ok (.success out left meter V sub trail)) ∧
      WorldKept W V ∧ left ≤ gas ∧ gas ≤ left + price

private theorem gas_step {ctx : CallContext} {s : Frame.State} (enough : 2 ≤ s.machine.gasLeft)
    (room : s.machine.stack.length < 1024) (pc : Nat) :
    NextOp.step ⟨pc, ctx, s⟩ (.plain .gas) = .next (pc + 1) (gasPushed s) := by
  have family : PlainOp.family .gas =
      .word (WordRow.context 2 fun v => v.gasLeft.toU256) := rfl
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, family, Family.step, WordRow.step,
    WordRow.context, Frame.State.liftMachine, NextOp.size, ite_true, Machine.popWords, bind,
    Except.bind, Machine.chargeGas, safeSub, Step.ofHalt, enough, Machine.push, room]
  rfl

private theorem staticcall_at : NextOp.At ⟨#[0xfa]⟩ 0 (.message .staticcall) :=
  getOp_of_nextAt (by decide +kernel)

/-- The code that makes a call does not matter to the call. -/
private theorem staticcall_anyCode (ctx : CallContext) (code : ByteArray) (s : Frame.State) (pc : Nat) :
    NextOp.step ⟨pc, { ctx with code := code }, s⟩ (.message .staticcall) =
      NextOp.step ⟨pc, ctx, s⟩ (.message .staticcall) := rfl

/-- **`GAS; STATICCALL` to a callee that is served**, on cores. -/
theorem staticcall_forth {W : World} {ctx : CallContext} {a : Core} {target : Address}
    {input out : Bytes} {price : Nat} {s : Frame.State} (asks : a.Asks target input)
    (fork : WalkRules ctx.block.fork) (depth : ctx.depthLeft ≠ 0)
    (direct : getDelegatedCodeAddress (W.state.get target).code = none)
    (served : Served W ctx target input out price) (at_ : a.At W s)
    (word : s.machine.gasLeft < 2 ^ 256)
    (enough : callCost price + (a.callDone 1 out).memGas ≤ s.machine.gasLeft + a.memGas) :
    (∀ pc, NextOp.step ⟨pc, ctx, s⟩ (.plain .gas) = .next (pc + 1) (gasPushed s)) ∧
    ∃ t, NextOp.Run ctx (gasPushed s) (.message .staticcall) t ∧ (a.callDone 1 out).At W t ∧
      s.machine.gasLeft + a.memGas ≤
        t.machine.gasLeft + (a.callDone 1 out).memGas + callCost price ∧
      t.machine.gasLeft ≤ s.machine.gasLeft := by
  obtain ⟨callee, ii, size, oi, os, rest, stack, rfl, rfl, room⟩ := asks
  have reply : a.callDone 1 out = ⟨1 :: rest, (a.memory.extends
      [(ii.toNat, size.toNat), (oi.toNat, os.toNat)]).write oi.toNat (out.take os.toNat), out⟩ := by
    unfold Core.callDone
    rw [stack]
  rw [reply] at enough ⊢
  have more₁ : a.memGas ≤ calculateMemoryGasCost (memorySizeAfterAccesses a.memory.size
      [(ii.toNat, size.toNat), (oi.toNat, os.toNat)]) :=
    calculateMemoryGasCost_mono (memorySizeAfterAccesses_ge _ _)
  have more₂ : calculateMemoryGasCost (memorySizeAfterAccesses a.memory.size
      [(ii.toNat, size.toNat), (oi.toNat, os.toNat)]) ≤ Core.memGas ⟨1 :: rest,
        (a.memory.extends [(ii.toNat, size.toNat), (oi.toNat, os.toNat)]).write oi.toNat
          (out.take os.toNat), out⟩ :=
    calculateMemoryGasCost_mono
      (memSize_write (a.memory.extends [(ii.toNat, size.toNat), (oi.toNat, os.toNat)]) _ _)
  generalize Core.memGas ⟨1 :: rest, _, out⟩ = after at enough more₂ ⊢
  generalize ext_eq : calculateMemoryGasCost (memorySizeAfterAccesses a.memory.size
    [(ii.toNat, size.toNat), (oi.toNat, os.toNat)]) = mid at more₁ more₂
  have unfolded : callCost price = 2 + 2600 + price + price / 63 + 1 := rfl
  rw [unfolded] at enough ⊢
  have cheap := accessCost_le_cold callee.toAddress (gasPushed s).accessedAddresses
  generalize access : pragueGasSchedule.accessCost callee.toAddress
    (gasPushed s).accessedAddresses = acc at cheap
  refine ⟨gas_step (by omega) (by
    rw [at_.stack, stack]
    simp only [List.length_cons]
    omega), ?_⟩
  -- The state after `GAS`, and what the child is given.
  let G := s.machine.gasLeft - 2
  have shape : Sh s.world (gasPushed s) (G.toU256 :: callee :: ii :: size :: oi :: os :: rest)
      a.memory G 0 := by
    refine ⟨congrArg (G.toU256 :: ·) (at_.stack.trans stack), at_.memory, rfl, Nat.zero_le _, rfl⟩
  have code := at_.world.code callee.toAddress
  have ext_of : calculateMemoryGasCost (memorySizeAfterAccesses a.memory.size
      [(ii.toNat, size.toNat), (oi.toNat, os.toNat)]) - calculateMemoryGasCost a.memory.size =
        mid - a.memGas := by rw [ext_eq]; rfl
  have G_eq : G = s.machine.gasLeft - 2 := rfl
  have pays : 0 + acc + (mid - a.memGas) ≤ G := by omega
  have spawn := shape.staticcall_step (ctx := { ctx with code := ⟨#[0xfa]⟩ }) (pc := 0) staticcall_at fork
    (by rw [code]; exact direct) depth ext_of access pays
  rw [step_of_next (r := ⟨0, { ctx with code := ⟨#[0xfa]⟩ }, gasPushed s⟩) staticcall_at,
    staticcall_anyCode] at spawn
  have spawn := Except.ok.inj spawn
  have asked : G.toU256.toNat = G := U256.toNat_toU256_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) word)
  generalize given : childGrant G.toU256 (G - (0 + acc + (mid - a.memGas))) = grant at spawn
  have covered : price ≤ grant := by
    rw [← given, childGrant, asked]
    unfold except64th
    exact Nat.le_min.mpr ⟨by omega, by omega⟩
  have granted : grant ≤ G - (0 + acc + (mid - a.memGas)) := by
    rw [← given]
    exact childGrant_le _ _
  have waiting := shape.checkpoint (S := rest) callee.toAddress
    (paid := grant + acc + (mid - a.memGas)) (by omega)
    [(ii.toNat, size.toNat), (oi.toNat, os.toNat)]
  obtain ⟨left, meter, V, sub, trail, answered, kept, less, spent⟩ := served grant
    (callCheckpoint (gasPushed s) callee.toAddress rest (grant + acc + (mid - a.memGas))
      [(ii.toNat, size.toNat), (oi.toNat, os.toNat)]) covered (by omega) at_.world
  rw [code] at spawn
  obtain ⟨t, resumed, final, data, -⟩ := Sh.resume_success (ctx := ctx)
    (child := ⟨staticMessage W ctx callee.toAddress (a.memory.read ii.toNat size.toNat).1 grant,
      callCheckpoint (gasPushed s) callee.toAddress rest (grant + acc + (mid - a.memGas))
        [(ii.toNat, size.toNat), (oi.toNat, os.toNat)]⟩) (oi := oi.toNat) (os := os.toNat)
    (left := left) (out := out) (meter := meter) (V := V) (sub := sub) (trail := trail)
    (forks_gas _ fork).2 waiting (by omega) (by omega)
  refine ⟨t, ?_, ⟨final.stack, final.memory, data, final.world ▸ kept⟩, ?_, ?_⟩
  · rcases answered with done | ⟨r, x, entered, ran, settles⟩
    · exact (NodeRun.callDone 0 spawn done resumed).toNextOpRun
    · refine (NodeRun.callRan 0 spawn entered ((Frame.run_iff _ _).mpr ran) ?_).toNextOpRun
      exact (congrArg (resumeCaller ctx.block.rules _ _) settles).trans resumed
  · rw [final.gas]
    omega
  · rw [final.gas]
    omega

/-- A rule whose every answer is a served call is live. -/
theorem CallRule.live_of_served {R : CallRule} {W : World} {ctx : CallContext}
    (fork : WalkRules ctx.block.fork) (depth : ctx.depthLeft ≠ 0)
    (served : ∀ {a out c H}, R.answers a out c H → ∃ target input price, a.Asks target input ∧
      c = callCost price ∧ getDelegatedCodeAddress (W.state.get target).code = .none ∧
      Served W ctx target input out price) : R.Live W ctx := by
  intro a out c H answer s at_ word enough
  obtain ⟨target, input, price, asks, rfl, direct, served⟩ := served answer
  exact staticcall_forth asks fork depth direct served at_ word enough

theorem CallRule.none_live {W : World} {ctx : CallContext} : CallRule.none.Live W ctx :=
  fun no => no.elim

theorem CallRule.Live.or {R R' : CallRule} {W : World} {ctx : CallContext} (left : R.Live W ctx)
    (right : R'.Live W ctx) : (R.or R').Live W ctx := by
  rintro a out c H (h | h)
  exacts [left h, right h]

/-! ## The precompiles -/

section Precompiles

variable {W : World} {ctx : CallContext}

/-- What a precompile called by `ctx` on `input` is run on. -/
private abbrev given (ctx : CallContext) (input : Bytes) (gas : Nat) : PrecompileInput :=
  { calldata := input, gasLeft := gas, fork := ctx.block.fork }

private theorem served_precompile {target : Address} {input out : Bytes} {price : Nat}
    (fork : WalkRules ctx.block.fork) (native : ctx.block.rules.isPrecompile target)
    (result : ∀ gas, price ≤ gas → Precompile.run (given ctx input gas) target = .ok price out) :
    Served W ctx target input out price := by
  intro gas saved enough _ kept
  obtain ⟨meter, sub, trail, entered, -⟩ := enter_precompile_ok
    (f := ⟨staticMessage W ctx target input gas, saved⟩) (forks_gas _ fork).2 rfl rfl rfl
    (decide_eq_true native) (result gas enough)
  refine ⟨gas - price, meter, _, sub, trail, .inl entered, kept, Nat.sub_le _ _, ?_⟩
  omega

variable (fork : WalkRules ctx.block.fork) (depth : ctx.depthLeft ≠ 0)
include fork depth

theorem CallRule.sha256_live (native : ctx.block.rules.isPrecompile 2)
    (direct : getDelegatedCodeAddress (W.state.get 2).code = .none) :
    CallRule.sha256.Live W ctx := by
  refine live_of_served fork depth ?_
  rintro a out c H ⟨input, asks, rfl, rfl, rfl⟩
  exact ⟨2, input, _, asks, rfl, direct, served_precompile fork native fun gas enough =>
    (sha256_result (given ctx input gas)).trans
      (ite_eq_left enough)⟩

theorem CallRule.modexp_live (native : ctx.block.rules.isPrecompile 5)
    (direct : getDelegatedCodeAddress (W.state.get 5).code = .none) :
    (CallRule.modexp ctx.block.rules).Live W ctx := by
  refine live_of_served fork depth ?_
  rintro a out c H ⟨b, e, m, asks, rfl, rfl, rfl⟩
  exact ⟨5, _, _, asks, rfl, direct, served_precompile fork native fun gas enough =>
    (modexp_words (input := given ctx (modexpInput b e m) gas) rfl).trans (ite_eq_left enough)⟩

theorem CallRule.pointEvaluation_live (native : ctx.block.rules.isPrecompile 10)
    (direct : getDelegatedCodeAddress (W.state.get 10).code = .none) :
    CallRule.pointEvaluation.Live W ctx := by
  refine live_of_served fork depth ?_
  rintro a out c H ⟨input, asks, accepted, rfl, rfl, rfl⟩
  exact ⟨10, input, _, asks, rfl, direct, served_precompile fork native fun gas enough =>
    pointEvaluation_accepted (input := given ctx input gas) enough accepted⟩

/-! ## The other two rules -/

/-- `served` is the premise that the callee answers its known replies for `price`. -/
theorem CallRule.oracle_live {target : Address} {reply : Bytes → Option Bytes} {price : Nat}
    (direct : getDelegatedCodeAddress (W.state.get target).code = .none)
    (served : ∀ input out, reply input = some out → Served W ctx target input out price) :
    (CallRule.oracle target reply price).Live W ctx := by
  refine live_of_served fork depth ?_
  rintro a out c H ⟨input, asks, known, rfl, rfl⟩
  exact ⟨target, input, price, asks, rfl, direct, served input out known⟩

/-- `E` runs forward in the context `cctx`: from an empty machine in any world that keeps `W`, with
gas for the bound and the memory, a frame that evaluates to a finish finishes so. For a lifted
program this is `Cert.eval_forth`. -/
def CalleeLive (E : CallContext → End → Nat → List Act → Prop) (W : World) (cctx : CallContext) :
    Prop :=
  ∀ {out : Bytes} {size k : Nat} {K : List Act}, E cctx (.finished out size) k K →
    ∀ {s : Frame.State}, Core.At W ⟨[], .empty, []⟩ s → s.machine.gasLeft < 2 ^ 256 →
      k + calculateMemoryGasCost size ≤ s.machine.gasLeft →
      ∃ x, Frame.run ⟨0, cctx, s⟩ = .ok x ∧ (End.finished out size).Exits W x ∧
        s.machine.gasLeft ≤ x.state.machine.gasLeft + calculateMemoryGasCost size + k

theorem CallRule.contract_live {target : Address}
    {E : CallContext → End → Nat → List Act → Prop} (code : ¬ ctx.block.rules.isPrecompile target)
    (direct : getDelegatedCodeAddress (W.state.get target).code = .none)
    (live : ∀ input, CalleeLive E W (staticContext W ctx target input)) :
    (CallRule.contract W ctx target E).Live W ctx := by
  refine live_of_served fork depth ?_
  rintro a out c H ⟨input, size, k, K, asks, ev, rfl, rfl⟩
  refine ⟨target, input, _, asks, rfl, direct, ?_⟩
  intro gas saved enough word kept f
  have dispatch : (!f.message.disablePrecompiles &&
      f.message.context.block.rules.isPrecompile target) = false :=
    Bool.and_eq_false_iff.mpr (.inr (decide_eq_false code))
  have value : f.message.context.value = 0 := rfl
  have entered : enter f = .run (Frame.entered f f.startState f.checkpoint.world) := by
    simp only [enter, enterWith, Message.transfer, value, ne_eq, not_true_eq_false, and_false,
      ↓reduceIte, show f.message.codeAddress = some target from rfl, dispatch, Bool.false_eq_true,
      Frame.enteredWorld, show f.message.kind = .call from rfl]
  obtain ⟨x, ran, exits, spent⟩ := live input ev
    (s := (Frame.entered f f.startState f.checkpoint.world).state) ⟨rfl, rfl, rfl, kept⟩ word enough
  cases x with
  | reverted => exact exits.elim
  | halted => exact exits.elim
  | finished out' t =>
    obtain ⟨rfl, world⟩ := exits
    obtain ⟨run⟩ := (Frame.run_iff _ _).mpr ran
    have less : t.machine.gasMeasure ≤ gas := run.settledGasLe
    have settles := MessageExecution.settle_ok_call f out' t rfl
    refine ⟨t.machine.gasLeft, _, t.world, _, _, .inr ⟨_, _, entered, ran, settles⟩, world, ?_, ?_⟩
    · unfold Machine.gasMeasure at less
      omega
    · change gas ≤ t.machine.gasLeft + _ + k at spent
      omega

end Precompiles

/-! ## A certified callee -/

/-- **A certified program as a callee**: the relation for `CallRule.contract`, with the call rule
`R cctx` for its own calls. -/
def Cert.evaluates (q : Cert) (R : CallContext → CallRule) (W : World) (cctx : CallContext)
    (e : End) (c : Nat) (H : List Act) : Prop :=
  ∃ f, q.prog[0]? = some f ∧ SFunc.Eval (R cctx) q.prog W cctx ⟨[], .empty, []⟩ f e c H

variable {code : ByteArray} {q : Cert} {R : CallContext → CallRule} {W : World} {cctx : CallContext}

/-- Every act a certified callee's evaluation lists, its own calls' included, is found in `T`. -/
theorem Cert.calleeSound (check : Cert.check code q = true) {T : Frame.Run.Node}
    (hcode : cctx.code = code) (sound : (R cctx).SoundIn (SiteIn T) (Act.In T) W cctx) :
    CalleeSound (q.evaluates R W) T W cctx := by
  rintro e c H ⟨f, entry, ev⟩ r out t run rfl hpc at_ visit
  exact Cert.eval_back check sound hcode hpc at_ entry ev run visit

theorem Cert.calleeLive (check : Cert.check code q = true) {ok : Nat → Bool}
    (jumps : q.jumpsBy ok = true) (okJumps : ∀ k, ok k = true → jumpable code k = true)
    (hcode : cctx.code = code) (live : (R cctx).Live W cctx) :
    CalleeLive (q.evaluates R W) W cctx := by
  rintro out size k K ⟨f, entry, ev⟩ s at_ word enough
  exact Cert.eval_forth check jumps okJumps hcode live entry ev at_ word enough
    (.inl ⟨out, size, rfl⟩)

end Blanc.Lift

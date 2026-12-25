import Blanc.Chain.CallOutcome
import Blanc.Lift.EvalCallsForth
import Blanc.Lift.GasWalkFinish

/-!
# From a plain call to a run of its code, and back

`IsPlain.enters`: a plain call runs the code of the account from an empty machine, with the gas of
the message and in the world of the call. `finished_of_reply` reads the run off what the call
returned. `returnsWithin_of_exit` gives what the call returns from the end of the run. Between them
stand `Cert.eval_back` and `Cert.eval_forth`, or their like for a compiled program; `Cert.returned`
and `Cert.returns` have all of it together for a certified program.
Contract-neutral.
-/

namespace Blanc.Lift

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry

variable {call : Frame}

/-- The first state of a plain call. -/
structure StartsPlain (call : Frame) (start : Frame.Running) : Prop where
  enters : enter call = .run start
  pc : start.pc = 0
  context : start.context = call.message.context
  /-- Nothing is on the stack, in memory or in the return data. -/
  empty : Core.At call.checkpoint.world ⟨[], .empty, []⟩ start.state
  gas : start.state.machine.gasLeft = call.message.gas

theorem _root_.Blanc.Chain.IsPlain.enters (plain : IsPlain call) : ∃ start, StartsPlain call start := by
  have world : call.message.transfer call.enteredWorld = .ok call.checkpoint.world := by
    unfold Message.transfer Frame.enteredWorld
    rw [plain.kind]
    exact ite_eq_right fun both => both.2 plain.value
  have entered := MessageExecution.enterWith_eq_run_of_notPrecompile call call.startState _ _ world
    plain.target plain.ordinary
  obtain ⟨pc, context, machine⟩ := Frame.enterWith_run entered
  exact ⟨_, entered, pc, context, ⟨by rw [machine]; rfl, by rw [machine]; rfl, by rw [machine]; rfl,
    WorldKept.refl _⟩, by rw [machine]; rfl⟩

/-- A call that returned something finished with it. -/
theorem finished_of_reply {start : Frame.Running} {output : Bytes}
    (kind : call.message.kind = .call) (entered : enter call = .run start) (reply : replyBytes? (outcome call) = some output) :
    ∃ last, Frame.run start = .ok (.finished output last) := by
  unfold outcome at reply
  rw [entered] at reply
  dsimp only at reply
  cases ended : Frame.run start with
  | error fault => rw [ended] at reply; cases reply
  | ok last =>
    rw [ended] at reply
    change replyBytes? (settle call last) = _ at reply
    cases settled : settle call last with
    | error fault => rw [settled] at reply; cases reply
    | ok final =>
      rw [settled] at reply
      cases final with
      | success out gasLeft meter after substate trail =>
        cases reply
        obtain ⟨o, rfl, _⟩ := settled_success kind settled
        exact ⟨_, rfl⟩
      | revert => cases reply
      | halt => cases reply

/-- A run that finishes with enough gas left makes the call return within the limit. -/
theorem returnsWithin_of_exit {start : Frame.Running} {world : World} {output : Bytes}
    {size limit : Nat} {last : Frame.Exit} (kind : call.message.kind = .call)
    (entered : enter call = .run start) (ran : Frame.run start = .ok last)
    (exits : (End.finished output size).Exits world last)
    (spent : call.message.gas ≤ last.state.machine.gasLeft + limit) :
    ReturnsWithin limit call.message (outcome call) output := by
  unfold outcome
  rw [entered]
  dsimp only
  rw [ran]
  cases last with
  | finished out state =>
    obtain ⟨rfl, -⟩ := exits
    exact ⟨_, _, _, _, _, MessageExecution.settle_ok_call call _ state kind, spent⟩
  | reverted => exact exits.elim
  | halted => exact exits.elim

/-! ## Certified programs -/

variable {code : ByteArray} {q : Cert} {R : CallContext → CallRule} {e : End} {c : Nat}
  {H : List Act} {start : Frame.Running}

/-- The run of a call. -/
noncomputable abbrev runOf (start : Frame.Running) : Frame.Run.Node :=
  ⟨start, Frame.run start, Frame.Run.canonical start⟩

theorem activity_eq (entered : enter call = .run start) :
    activity call = everywhere (tried (runOf start).run) := by
  unfold activity
  rw [entered]

/-- **What a plain call to a certified program returned** is what the program evaluates to, and
what the evaluation lists was done in the call. -/
theorem Cert.returned (check : Cert.check code q = true) (plain : IsPlain call)
    (entered : enter call = .run start) (hcode : call.message.context.code = code)
    (sound : (R call.message.context).SoundIn (SiteIn (runOf start)) (Act.In (runOf start))
      call.checkpoint.world call.message.context)
    (ev : q.evaluates R call.checkpoint.world call.message.context e c H) {output : Bytes}
    (reply : replyBytes? (outcome call) = some output) :
    (∃ size, e = .finished output size) ∧ ∀ act ∈ H, act.In (runOf start) := by
  obtain ⟨start', starts⟩ := plain.enters
  cases starts.enters.symm.trans entered
  obtain ⟨last, ended⟩ := finished_of_reply plain.kind entered reply
  have node : runOf start = ⟨start, _, (ended ▸ Frame.Run.canonical start :
      Frame.Run start (.exit (.ok (.finished output last))))⟩ :=
    node_eq (runOf start) _
  obtain ⟨finished, _, acts⟩ := Cert.calleeSound check hcode sound ev
    (ended ▸ Frame.Run.canonical start) starts.context starts.pc starts.empty
    (node ▸ VisitOf.self _)
  exact ⟨finished, acts⟩

/-- **What a plain call to a certified program returns** is what the program evaluates to, if there
is gas for it. -/
theorem Cert.returns (runs : Cert.Runs code q) (plain : IsPlain call)
    (entered : enter call = .run start) (hcode : call.message.context.code = code)
    (live : (R call.message.context).LiveAt (Visited (runOf start)) call.checkpoint.world
      call.message.context) {output : Bytes} {size limit : Nat}
    (ev : q.evaluates R call.checkpoint.world call.message.context (.finished output size) c H)
    (cost : c + calculateMemoryGasCost size ≤ limit) (gas : limit ≤ call.message.gas)
    (word : call.message.gas < 2 ^ 256) :
    ReturnsWithin limit call.message (outcome call) output := by
  obtain ⟨start', starts⟩ := plain.enters
  cases starts.enters.symm.trans entered
  have there := Visited.start (runOf start)
  rcases start with ⟨pc, ctx, state⟩
  cases starts.pc
  cases starts.context
  obtain ⟨last, ran, exits, spent⟩ := Cert.calleeLive runs hcode (Place.visited _) live ev there
    starts.empty (starts.gas ▸ word) (by rw [starts.gas]; exact Nat.le_trans cost gas)
  refine returnsWithin_of_exit plain.kind entered ran exits ?_
  rw [starts.gas] at spent
  omega

/-- `Cert.returns` where the program makes no call. It takes any gas. -/
theorem Cert.returns_alone (runs : Cert.Runs code q) (plain : IsPlain call)
    (hcode : call.message.context.code = code) {output : Bytes} {size limit : Nat}
    (ev : q.evaluates (fun _ => .none) call.checkpoint.world call.message.context
      (.finished output size) c H)
    (cost : c + calculateMemoryGasCost size ≤ limit) (gas : limit ≤ call.message.gas) :
    ReturnsWithin limit call.message (outcome call) output := by
  obtain ⟨start, starts⟩ := plain.enters
  have entered := starts.enters
  rcases start with ⟨pc, ctx, state⟩
  cases starts.pc
  cases starts.context
  obtain ⟨f, entry, ev⟩ := ev
  have left := starts.gas
  change state.machine.gasLeft = _ at left
  have none : (⟨[], .empty, []⟩ : Core).memGas = 0 := rfl
  have memory : (End.finished output size).memGas = calculateMemoryGasCost size := rfl
  have enough : c + (End.finished output size).memGas ≤
      state.machine.gasLeft + (⟨[], .empty, []⟩ : Core).memGas := by omega
  obtain ⟨last, ran, exits, spent⟩ := Cert.eval_forth_alone runs hcode entry ev starts.empty enough
    (.inl ⟨_, _, rfl⟩)
  change state.machine.gasLeft + _ ≤ _ at spent
  exact returnsWithin_of_exit plain.kind entered ran exits (by omega)

end Blanc.Lift

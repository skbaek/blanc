import Blanc.Lift.EvalCalls

/-!
# Where a forward run is

Running an evaluation forward needs that its calls answer. For a callee whose code is not known that
is a premise, and the premise may speak only of the calls that a given run makes. So the forward
theorems take a predicate `V` on running states, true at the start and kept as the run goes on
(`Place V`), and ask of a call only what holds where `V` does (`CallRule.LiveAt V`).

`V := fun _ => True` asks it of every call. `V := Visited T` asks it of the calls of the run `T`.
-/

namespace Blanc.Lift

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry

/-- `V` is kept when a frame goes on and when it opens a frame that runs code. -/
structure Place (V : Frame.Running → Prop) : Prop where
  goes : ∀ {r r'}, Nonempty (Frame.Run.Prefix r r') → V r → V r'
  enters : ∀ {r f p pc cr}, V r → step r = .ok (.spawn f p pc) → enter f = .run cr → V cr

theorem Place.anywhere : Place fun _ => True := ⟨fun _ _ => trivial, fun _ _ _ => trivial⟩

/-- The run `T` comes through `r`, at any depth. -/
def Visited (T : Frame.Run.Node) (r : Frame.Running) : Prop := ∃ nd, VisitOf T nd ∧ nd.start = r

theorem Visited.start (T : Frame.Run.Node) : Visited T T.start := ⟨T, VisitOf.self T.run, rfl⟩

/-- There is one run from a state. -/
private theorem node_eq (nd : Frame.Run.Node) {out : Except Fault Frame.Exit}
    (t : Frame.Run nd.start (.exit out)) : nd = ⟨nd.start, out, t⟩ := by
  rcases nd with ⟨r, out', run⟩
  cases Frame.Run.exit_unique run t
  cases Subsingleton.elim run t
  rfl

private theorem Visited.goes {T : Frame.Run.Node} {r : Frame.Running} {e : Frame.Run.End}
    (p : Frame.Run r e) : ∀ {r'}, e = .at r' → Visited T r → Visited T r' := by
  induction p with
  | stop => rintro _ ⟨⟩ here; exact here
  | halt | callDoneEnd | callRanEnd => rintro _ ⟨⟩
  | @next r pc state e stepped _ ih =>
    rintro r' rfl ⟨nd, visit, rfl⟩
    refine ih rfl ⟨_, visit.next (nx := ⟨_, _, Frame.Run.canonical _⟩) ?_, rfl⟩
    rw [node_eq nd (.next stepped (Frame.Run.canonical _))]
    rfl
  | @callDone r child pending pc result state e stepped entered resumed _ ih =>
    rintro r' rfl ⟨nd, visit, rfl⟩
    refine ih rfl ⟨_, visit.next (nx := ⟨_, _, Frame.Run.canonical _⟩) ?_, rfl⟩
    rw [node_eq nd (.callDone stepped entered resumed (Frame.Run.canonical _))]
    rfl
  | @callRan r child pending pc cr raw state e stepped entered inner resumed _ _ ih =>
    rintro r' rfl ⟨nd, visit, rfl⟩
    refine ih rfl ⟨_, visit.next (nx := ⟨_, _, Frame.Run.canonical _⟩) ?_, rfl⟩
    rw [node_eq nd (.callRan stepped entered inner resumed (Frame.Run.canonical _))]
    rfl

/-- A call made where `T` comes through is listed in `T` with its result, and the frame it opened,
if it ran code, is a frame of `T`. -/
theorem Visited.call {T : Frame.Run.Node} {r : Frame.Running} {f : Frame} {p : Pending} {pc : Nat}
    (here : Visited T r) (stepped : step r = .ok (.spawn f p pc)) :
    ∃ result, (∃ made inside after, .call made inside after ∈ everywhere (tried T.run) ∧
      made.message = f.message ∧ made.result = result) ∧
      (enter f = .done result ∨ ∃ n, VisitOf T n ∧ enter f = .run n.start ∧
        result = n.exit >>= settle f) := by
  obtain ⟨nd, visit, rfl⟩ := here
  have spawns : ∃ sp, nodeSpawn nd = some sp ∧ sp.child = f := by
    rcases nd with ⟨r, out, run⟩
    cases run with
    | @halt _ out h =>
      dsimp only at stepped
      cases out <;> cases h.symm.trans stepped
    | next h => cases h.symm.trans stepped
    | callDone h | callRan h | callDoneEnd h | callRanEnd h =>
      cases h.symm.trans stepped
      exact ⟨_, rfl, rfl⟩
  obtain ⟨sp, spawn, rfl⟩ := spawns
  exact ⟨sp.result, spawned visit spawn⟩

/-- The states that a run comes through are such a place. -/
theorem Place.visited (T : Frame.Run.Node) : Place (Visited T) where
  goes := fun ⟨p⟩ => Visited.goes p rfl
  enters := fun here stepped entered => by
    obtain ⟨_, _, done | ⟨n, visit, start, _⟩⟩ := here.call stepped
    · cases done.symm.trans entered
    · cases start.symm.trans entered
      exact ⟨n, visit, rfl⟩

/-- **What running forward needs of a call rule at the calls made where `V` holds.** `CallRule.Live`
is the same for every state and every place in the code. -/
def CallRule.LiveAt (R : CallRule) (V : Frame.Running → Prop) (W : World) (ctx : CallContext) :
    Prop :=
  ∀ {a out c H}, R.answers a out c H → ∀ {s pc}, V ⟨pc, ctx, s⟩ →
    NextOp.At ctx.code pc (.plain .gas) → NextOp.At ctx.code (pc + 1) (.message .staticcall) →
    a.At W s → s.machine.gasLeft < 2 ^ 256 →
    c + (a.callDone 1 out).memGas ≤ s.machine.gasLeft + a.memGas →
    NextOp.step ⟨pc, ctx, s⟩ (.plain .gas) = .next (pc + 1) (gasPushed s) ∧
    ∃ t, NextOp.Run ctx (gasPushed s) (.message .staticcall) t ∧ (a.callDone 1 out).At W t ∧
      s.machine.gasLeft + a.memGas ≤ t.machine.gasLeft + (a.callDone 1 out).memGas + c ∧
      t.machine.gasLeft ≤ s.machine.gasLeft

theorem CallRule.Live.at {R : CallRule} {W : World} {ctx : CallContext} (live : R.Live W ctx)
    {V : Frame.Running → Prop} : R.LiveAt V W ctx := by
  intro a out c H answer s pc _ _ _ at_ word enough
  obtain ⟨step, rest⟩ := live answer at_ word enough
  exact ⟨step pc, rest⟩

theorem CallRule.LiveAt.or {R R' : CallRule} {V : Frame.Running → Prop} {W : World}
    {ctx : CallContext} (left : R.LiveAt V W ctx) (right : R'.LiveAt V W ctx) :
    (R.or R').LiveAt V W ctx := by
  rintro a out c H (h | h)
  exacts [left h, right h]

end Blanc.Lift

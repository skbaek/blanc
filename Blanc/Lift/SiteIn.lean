import Blanc.Chain.VisitNodes
import Blanc.Lift.EvalBack
import Blanc.Lift.StepFacts

/-!
# Reading a lifted run back, with what it did

`StepIn T` places a lifted step in the run `T` but does not say which instruction the bytes hold
there. `SiteIn T` does, and `lift_sites` lifts a run to it. So a `KECCAK256` step of the lifted run
is a hash that the real run made, and a `STATICCALL` step is a node to which the call theorems
apply. `Act.In T` says that the run `T` did an act, in terms of `everywhere (tried T.run)`: all that
was tried in `T`, at any depth, kept or not. `Cert.eval_back` reads a frame of `T` back.
-/

namespace Blanc.Lift

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry

/-- **The run `T` did this**, in some frame, whether or not the frame succeeded. A call ran the code
of its target as its target. -/
def Act.In (T : Frame.Run.Node) : Act → Prop
  | .hash x => ∃ before off size S, .step before ∈ everywhere (tried T.run) ∧
      before.getOp = some (.next (.plain .keccak256)) ∧
      before.state.machine.stack = off :: size :: S ∧
      (before.state.machine.memory.read off.toNat size.toNat).1 = x
  | .call target input => ∃ made inside after, .call made inside after ∈ everywhere (tried T.run) ∧
      made.message.codeAddress = some target ∧ made.message.context.recipient = target ∧
      made.message.context.calldata = input ∧ succeeded made.result = true

/-- A node is the first thing tried from itself on. -/
theorem step_mem_tried (nd : Frame.Run.Node) :
    .step nd.start ∈ everywhere (tried nd.run) := by
  rcases nd with ⟨r, out, run⟩
  cases run <;> rw [tried, everywhere] <;> exact List.mem_cons_self

/-- **A step at a node of `T` whose bytes hold that instruction**: some visit of `T` runs in `ctx`
from `s`, its instruction is `n`, and its frame goes on from `s'`. -/
def SiteIn (T : Frame.Run.Node) (ctx : CallContext) (s : Frame.State) (n : NextOp)
    (s' : Frame.State) : Prop :=
  NextOp.Run ctx s n s' ∧ ∃ nd nx : Frame.Run.Node, VisitOf T nd ∧ nd.start.context = ctx ∧
    nd.start.state = s ∧ NextOp.At ctx.code nd.start.pc n ∧ nd.parentNext = some nx ∧
    nx.start.state = s'

theorem SiteIn.run {T : Frame.Run.Node} {ctx : CallContext} {s s' : Frame.State} {n : NextOp}
    (h : SiteIn T ctx s n s') : NextOp.Run ctx s n s' := h.1

theorem SiteIn.stepIn {T : Frame.Run.Node} {ctx : CallContext} {s s' : Frame.State} {n : NextOp}
    (h : SiteIn T ctx s n s') : StepIn T ctx s n s' := by
  obtain ⟨run, nd, nx, here, rfl, rfl, code, next, rfl⟩ := h
  exact ⟨run, nd, here, rfl, rfl, step_of_next code, nx, next, rfl⟩

/-- A `KECCAK256` step of `T` hashed its operand range. -/
theorem SiteIn.hashed {T : Frame.Run.Node} {ctx : CallContext} {s t : Frame.State}
    {off size : U256} {S : List U256} (stack : s.machine.stack = off :: size :: S)
    (h : SiteIn T ctx s (.plain .keccak256) t) :
    Act.In T (.hash (s.machine.memory.read off.toNat size.toNat).1) := by
  obtain ⟨_, _, _, ⟨v, visited, rfl⟩, rfl, rfl, code, _⟩ := h
  exact ⟨_, off, size, S, everywhere_tried_of_visit visited (step_mem_tried v.node), code, stack, rfl⟩

/-- The outcome of a spine that ends the frame with `ex`, or stops at a node. -/
def endOf (ex : Frame.Exit) : Option Frame.Run.Node → Outcome
  | none => .halted ex
  | some nx => .returned nx.start.state

/-- A spine of the certified tree, inside `T`, is a run whose steps are nodes of `T`. -/
theorem sites_of_spine {c : Cert} {T nd : Frame.Run.Node} {f : SFunc}
    {endN : Option Frame.Run.Node} {ex : Frame.Exit} (spine : SFunc.RunSpine c nd f endN)
    (here : VisitOf T nd) (exit : endN = none → nd.exit = .ok ex) :
    SFunc.RunP (SiteIn T) c.prog nd.start.context nd.start.state f (endOf ex endN) := by
  -- The continuation, in the context of the node before it.
  have on : ∀ {nd nx : Frame.Run.Node} {g : SFunc} {o : Outcome}, nd.parentNext = some nx →
      SFunc.RunP (SiteIn T) c.prog nx.start.context nx.start.state g o →
      SFunc.RunP (SiteIn T) c.prog nd.start.context nx.start.state g o := fun next run =>
    (parentNext_context next).1 ▸ run
  have out : ∀ {nd nx : Frame.Run.Node} {endN : Option Frame.Run.Node}, nd.parentNext = some nx →
      (endN = none → nd.exit = .ok ex) → endN = none → nx.exit = .ok ex := fun next exit h =>
    (parentNext_context next).2.trans (exit h)
  induction spine with
  | zero d _ next pop _ ih => exact .zero d pop (on next (ih (here.next next) (out next exit)))
  | succ d w nz _ next pop _ ih =>
    exact .succ d w nz pop (on next (ih (here.next next) (out next exit)))
  | toZero d _ next pop _ ih =>
    exact .toZero d pop (on next (ih (here.next next) (out next exit)))
  | toSucc d w nz lookup _ next pop _ ih =>
    exact .toSucc d w nz lookup pop (on next (ih (here.next next) (out next exit)))
  | last _ halt _ same =>
    cases same.symm.trans (exit rfl)
    exact .last halt
  | next code run next _ _ ih =>
    exact .next ⟨run, _, _, here, rfl, rfl, code, next, rfl⟩
      (on next (ih (here.next next) (out next exit)))
  | dest _ next burn _ ih => exact .dest burn (on next (ih (here.next next) (out next exit)))
  | jump d lookup _ next pop _ ih =>
    exact .jump d lookup pop (on next (ih (here.next next) (out next exit)))
  | ret d _ _ pop => exact .ret d pop
  | callHalt d lookup _ next pop _ ih =>
    exact .callHalt d lookup pop (on next (ih (here.next next) (out next exit)))
  | callRet d _ lookup _ next pop callee _ _ ih rest =>
    obtain ⟨context, same⟩ := callee.end_context
    have after := rest (callee.visitOf (here.next next)) fun h => same.trans (out next exit h)
    rw [context, (parentNext_context next).1] at after
    exact .callRet d lookup pop (on next (ih (here.next next) fun h => by cases h)) after
  | pcAt code run next _ at_ _ ih =>
    exact .pcAt ⟨run, _, _, here, rfl, rfl, code, next, rfl⟩ at_
      (on next (ih (here.next next) (out next exit)))

/-- **The lifting theorem with instructions placed.** A frame of `T` that runs certified code from
pc `0` and stops is a run of the certified program whose steps are nodes of `T`. -/
theorem lift_sites {code : ByteArray} {q : Cert} (check : Cert.check code q = true)
    {T : Frame.Run.Node} {r : Frame.Running} {ex : Frame.Exit} (hcode : r.context.code = code)
    (hpc : r.pc = 0) (stops : Stops ex) (t : Frame.Run r (.exit (.ok ex)))
    (here : VisitOf T ⟨r, .ok ex, t⟩) :
    SProg.RunP (SiteIn T) q.prog r.context r.state ex := by
  obtain ⟨f, entry, spine⟩ := lift_sound_spine check ProgMessageLaw.of_all hcode hpc stops t
  exact ⟨f, entry, sites_of_spine spine here fun _ => rfl⟩

/-- **A frame of `T` read back into the evaluation of its program.** A frame that runs certified
code from pc `0` and finishes, at whatever gas, ends as the evaluation from its first state says,
and every act the evaluation lists was done in `T`. -/
theorem Cert.eval_back {code : ByteArray} {q : Cert} (check : Cert.check code q = true)
    {R : CallRule} {W : World} {T : Frame.Run.Node} {r : Frame.Running} {out : Bytes}
    {t : Frame.State} (sound : R.SoundIn (SiteIn T) (Act.In T) W r.context)
    (hcode : r.context.code = code) (hpc : r.pc = 0) {a : Core} (at_ : a.At W r.state)
    {f : SFunc} (entry : q.prog[0]? = some f) {e : End} {c : Nat} {H : List Act}
    (ev : SFunc.Eval R q.prog W r.context a f e c H)
    (run : Frame.Run r (.exit (.ok (.finished out t)))) (here : VisitOf T ⟨r, _, run⟩) :
    (∃ size, e = .finished out size) ∧ WorldKept W t.world ∧ ∀ x ∈ H, x.In T := by
  obtain ⟨g, entry', tree⟩ := lift_sites (ex := .finished out t) check hcode hpc trivial run here
  obtain rfl := Option.some.inj (entry.symm.trans entry')
  obtain ⟨ends, hashed⟩ := ev.back sound SiteIn.run SiteIn.hashed at_ tree trivial
  cases e with
  | finished out' size =>
    obtain ⟨rfl, world⟩ := ends
    exact ⟨⟨size, rfl⟩, world, hashed⟩
  | _ => exact ends.elim

end Blanc.Lift

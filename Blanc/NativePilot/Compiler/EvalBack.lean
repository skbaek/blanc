import Blanc.Chain.HashPremise
import Blanc.Lift.EvalBack
import Blanc.NativePilot.Compiler.Eval
import Blanc.NativePilot.Compiler.EvalLayout

/-!
# Reading a run of native bytes back into the evaluation

`ProgOpt.eval_back`: a run of the compiled bytes that finishes, whatever gas it had, ends as the
evaluation of the program says, and hashed every string the evaluation lists.
-/

namespace Blanc.Lift

open Jaune Blanc.Chain

/-- The run `T`, or a call inside it, hashed the string `x`. -/
def HashedIn (T : Frame.Run.Node) (x : Bytes) : Prop :=
  ∃ v ∈ Frame.Run.visits T.run, hashedAt? v = some x

end Blanc.Lift

namespace Blanc.NativePilot.Compiler

open Jaune Blanc.Lift Blanc.Chain

variable {T : Frame.Run.Node} {W : World} {ctx : CallContext} {out : Bytes} {end_ : Frame.State}

/-- The run `T` comes to the node `n`, in the frame with context `ctx`, at `pc`. The frame goes on
to finish with the output `out`. -/
private structure Comes (T : Frame.Run.Node) (ctx : CallContext) (out : Bytes)
    (end_ : Frame.State) (n : Frame.Run.Node) (pc : Nat) : Prop where
  visit : VisitOf T n
  start : n.start = ⟨pc, ctx, n.start.state⟩
  exit : n.exit = .ok (.finished out end_)

variable {n : Frame.Run.Node} {a : Core} {pc : Nat} {S : List U256}

private theorem Comes.next {m : NextOp} (here : Comes T ctx out end_ n pc)
    (at_ : NextOp.At ctx.code pc m) :
    ∃ n', StepIn T ctx n.start.state m n'.start.state ∧ Comes T ctx out end_ n' (pc + m.size) := by
  rcases n with ⟨⟨_, _, s⟩, _, run⟩
  obtain ⟨visit, start, exit⟩ := here
  cases start
  cases exit
  have step := step_of_next (r := ⟨pc, ctx, s⟩) at_
  obtain ⟨s', moves, -, rest, -, next⟩ := run_of_nextOp (ex := .finished out end_) trivial run step
  exact ⟨⟨_, _, rest⟩, ⟨moves.toNextOpRun, _, visit, rfl, rfl, step, _, next, rfl⟩,
    visit.next next, rfl, rfl⟩

private theorem Comes.jump_ {j : JumpOp} (here : Comes T ctx out end_ n pc)
    (at_ : JumpAt ctx.code pc j) :
    ∃ r', JumpOp.step ⟨pc, ctx, n.start.state⟩ j = .ok r' ∧ ∃ n', n'.start.state = r'.state ∧
      Comes T ctx out end_ n' r'.pc := by
  rcases n with ⟨⟨_, _, s⟩, _, run⟩
  obtain ⟨visit, start, exit⟩ := here
  cases start
  cases exit
  obtain ⟨r', jumps, rest, -, next⟩ := run_of_jump (ex := .finished out end_) trivial run
    (step_of_jumpOp (r := ⟨pc, ctx, s⟩) at_)
  exact ⟨r', jumps, ⟨_, _, rest⟩, rfl, visit.next next, rfl, rfl⟩

private theorem Comes.halt {l : HaltOp} (here : Comes T ctx out end_ n pc)
    (at_ : HaltOp.At ctx.code pc l) :
    HaltOp.step ctx n.start.state l = .ok (.finished out end_) := by
  rcases n with ⟨⟨_, _, s⟩, _, run⟩
  obtain ⟨-, start, exit⟩ := here
  cases start
  cases exit
  exact (run_of_halt run (step_of_halt (r := ⟨pc, ctx, s⟩) at_)).1

private theorem Comes.dest (here : Comes T ctx out end_ n pc) (core : a.At W n.start.state)
    (at_ : JumpAt ctx.code pc .jumpdest) :
    ∃ n', Comes T ctx out end_ n' (pc + 1) ∧ a.At W n'.start.state := by
  obtain ⟨r', jumps, n', same, here⟩ := here.jump_ at_
  obtain ⟨place, -, burn⟩ := jumpdest_run jumps
  rw [place] at here
  exact ⟨n', here, same ▸ core.burn burn⟩

private theorem Comes.pushed {loc after : Nat} (here : Comes T ctx out end_ n pc)
    (core : a.At W n.start.state) (at_ : PushedAt ctx.code pc loc after) :
    ∃ n' d, d.toNat = loc ∧ Comes T ctx out end_ n' after ∧
      Core.At W { a with stack := d :: a.stack } n'.start.state := by
  obtain ⟨bs, short, at_, value, rfl⟩ := at_
  obtain ⟨n', step, here⟩ := here.next at_
  obtain ⟨_, moves⟩ := Abs.nextOp_run_push step.run
  obtain ⟨m, moves, same⟩ := liftMachine_ok moves
  obtain ⟨_, _, rest, stack, _, pushed, memory, _, data⟩ := WordRow.step_ok moves
  refine ⟨n', bs.toU256, value, here, ?_⟩
  rw [same]
  refine ⟨?_, memory.trans core.memory, data.trans core.returnData, core.world⟩
  rw [← core.stack, show n.start.state.machine.stack = rest from stack]
  exact pushed

private theorem Comes.jumped {loc after : Nat} (here : Comes T ctx out end_ n pc)
    (core : a.At W n.start.state) (push : PushedAt ctx.code pc loc after)
    (jump : JumpAt ctx.code after .jump) (target : JumpAt ctx.code loc .jumpdest) :
    ∃ n', Comes T ctx out end_ n' (loc + 1) ∧ a.At W n'.start.state := by
  obtain ⟨n', d, value, here, core⟩ := here.pushed core push
  obtain ⟨r', jumps, n'', same, here⟩ := here.jump_ jump
  obtain ⟨place, -, pop⟩ := jump_run (r := ⟨after, ctx, n'.start.state⟩) core.stack jumps
  rw [place, value] at here
  exact here.dest (same ▸ core.pop1 rfl pop) target

private theorem Comes.branched {loc after : Nat} {w : U256} (here : Comes T ctx out end_ n pc)
    (core : a.At W n.start.state) (stack : a.stack = w :: S)
    (push : PushedAt ctx.code pc loc after) (jump : JumpAt ctx.code after .jumpi) :
    ∃ n', Comes T ctx out end_ n' (if w = 0 then after + 1 else loc) ∧
      Core.At W { a with stack := S } n'.start.state := by
  obtain ⟨n', d, value, here, core⟩ := here.pushed core push
  obtain ⟨r', jumps, n'', same, here⟩ := here.jump_ jump
  rw [stack] at core
  obtain ⟨place, -, pop⟩ := jumpi_run (r := ⟨after, ctx, n'.start.state⟩) core.stack jumps
  rw [place, value] at here
  exact ⟨n'', here, same ▸ (core.pop2 rfl pop).2⟩

private theorem Comes.hashed {off size : U256} (here : Comes T ctx out end_ n pc)
    (core : a.At W n.start.state) (at_ : NextOp.At ctx.code pc (.plain .keccak256))
    (stack : a.stack = off :: size :: S) :
    HashedIn T (a.memory.read off.toNat size.toNat).1 := by
  obtain ⟨v, mem, rfl⟩ := here.visit
  refine ⟨v, mem, ?_⟩
  have op : v.node.start.getOp = some (.next (.plain .keccak256)) := by
    rw [here.start]
    exact at_
  have words : v.node.start.state.machine.stack = off :: size :: S := core.stack.trans stack
  unfold hashedAt?
  rw [op, words, core.memory]

private theorem back_core {p : ProgOpt} {bs : Bytes} (hprog : p.compile = some bs)
    (hcode : ctx.code = ByteArray.mk bs.toArray) {R : CallRule}
    (sound : R.SoundIn (StepIn T) (HashedIn T) W ctx) {i : Nat} {f : FuncOpt} {e : End} {c : Nat}
    {H : List Bytes} (ev : FuncOpt.Eval R p.routines W ctx i a f e c H) {n : Frame.Run.Node}
    {pc : Nat} (placed : Placed p ctx.code i f pc) (here : Comes T ctx out end_ n pc)
    (core : a.At W n.start.state) :
    e.Exits W (.finished out end_) ∧ ∀ x ∈ H, HashedIn T x := by
  have none : ∀ x ∈ ([] : List Bytes), HashedIn T x := fun _ hx => (List.not_mem_nil hx).elim
  induction ev generalizing n pc with
  | next quiet _ ih =>
    obtain ⟨at_, placed⟩ := placed.next
    obtain ⟨n', step, here⟩ := here.next at_
    exact ih placed here (quiet.back _ _ core step.run)
  | keccak stack quiet _ ih =>
    obtain ⟨at_, placed⟩ := placed.next
    obtain ⟨n', step, here'⟩ := here.next at_
    obtain ⟨ends, hashed⟩ := ih placed here' (quiet.back _ _ core step.run)
    exact ⟨ends, List.forall_mem_cons.mpr ⟨here.hashed core at_ stack, hashed⟩⟩
  | call answer _ _ failed ih =>
    obtain ⟨at_, placed⟩ := placed.next
    obtain ⟨at', placed⟩ := placed.next
    obtain ⟨n', gas, here⟩ := here.next at_
    obtain ⟨n'', call, here⟩ := here.next at'
    rcases sound.answers answer core gas call with ⟨reply, hashed⟩ | ⟨out', flag0⟩
    · obtain ⟨ends, hashed'⟩ := ih placed here reply
      exact ⟨ends, fun x hx => (List.mem_append.mp hx).elim (hashed x) (hashed' x)⟩
    · exact (failed out' placed here flag0).1.elim
  | refused refuses _ failed =>
    obtain ⟨at_, placed⟩ := placed.next
    obtain ⟨at', placed⟩ := placed.next
    obtain ⟨n', gas, here⟩ := here.next at_
    obtain ⟨n'', call, here⟩ := here.next at'
    obtain ⟨out', flag0⟩ := sound.refuses refuses core gas call
    exact failed out' placed here flag0
  | branchZero stack _ _ ih =>
    obtain ⟨loc, after, push, jump, placed, -, -⟩ := placed.branch
    obtain ⟨n', here, core⟩ := here.branched core stack push jump
    exact ih placed here core
  | branchSucc nonzero stack _ _ ih =>
    obtain ⟨loc, after, push, jump, -, target, placed⟩ := placed.branch
    obtain ⟨n', here, core⟩ := here.branched core stack push jump
    rw [ite_eq_right nonzero] at here
    obtain ⟨n', here, core⟩ := here.dest core target
    exact ih placed here core
  | jumpIfZero stack _ _ ih =>
    obtain ⟨loc, after, push, jump, placed, -⟩ := placed.jumpIf
    obtain ⟨n', here, core⟩ := here.branched core stack push jump
    exact ih placed here core
  | jumpIfSucc nonzero stack _ lookup header _ ih =>
    obtain ⟨loc, after, push, jump, -, taken⟩ := placed.jumpIf
    obtain ⟨target, placed⟩ := taken hprog hcode lookup header
    obtain ⟨n', here, core⟩ := here.branched core stack push jump
    rw [ite_eq_right nonzero] at here
    obtain ⟨n', here, core⟩ := here.dest core target
    exact ih placed here core
  | call_ lookup header _ _ ih =>
    obtain ⟨loc, after, push, jump, target, placed⟩ := placed.call hprog hcode lookup header
    obtain ⟨n', here, core⟩ := here.jumped core push jump target
    exact ih placed here core
  | fallthrough lookup _ ih =>
    have placed := placed.fallthrough lookup
    split at placed
    · obtain ⟨n', here, core⟩ := here.dest core placed.1
      exact ih placed.2 here core
    · exact ih placed here core
  | stop =>
    have halt := here.halt placed.last
    cases halt
    exact ⟨⟨rfl, core.world⟩, none⟩
  | return_ stack =>
    obtain ⟨rfl, world, -⟩ :=
      Abs.halt_return (core.stack.trans stack) (here.halt placed.last) out end_ rfl
    exact ⟨⟨congrArg (fun m : Memory => (m.read _ _).1) core.memory, world.trans core.world⟩, none⟩
  | revert | revertStuck => exact (Abs.halt_revert (here.halt placed.last) out end_ rfl).elim
  | weaken _ _ fewer ih =>
    obtain ⟨ends, hashed⟩ := ih placed here core
    exact ⟨ends, fun x hx => hashed x (fewer hx)⟩
  | @forget _ _ _ e _ _ _ fails ih =>
    have impossible := (ih placed here core).1
    cases e with
    | finished | returned => exact fails.elim
    | reverted | stuck => exact impossible.elim

/-- **A run of the compiled bytes read back into the evaluation.** The run may have had any gas, and
may be anywhere inside a larger run `T`. If it finished, the evaluation ends the same way, and every
string of `H` was hashed. -/
theorem ProgOpt.eval_back {p : ProgOpt} {bs : Bytes} (hprog : p.compile = some bs)
    (hcode : ctx.code = ByteArray.mk bs.toArray) {R : CallRule}
    (sound : R.SoundIn (StepIn T) (HashedIn T) W ctx) {r : RoutineOpt}
    (entry : p.routines[0]? = some r) {e : End} {c : Nat} {H : List Bytes}
    (ev : FuncOpt.Eval R p.routines W ctx 0 a r.body e c H) {s : Frame.State} (core : a.At W s)
    (run : Frame.Run ⟨0, ctx, s⟩ (.exit (.ok (.finished out end_))))
    (here : VisitOf T ⟨_, _, run⟩) :
    e.Exits W (.finished out end_) ∧ ∀ x ∈ H, HashedIn T x := by
  have comes : Comes T ctx out end_ ⟨_, _, run⟩ 0 := ⟨here, rfl, rfl⟩
  have placed := placed_entry hprog hcode entry
  split at placed
  · obtain ⟨n', comes, core⟩ := comes.dest core placed.1
    exact back_core hprog hcode sound ev placed.2 comes core
  · exact back_core hprog hcode sound ev placed comes core

end Blanc.NativePilot.Compiler

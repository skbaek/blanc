import Blanc.Lift.AbsSound
import Blanc.Lift.Eval

/-!
# Reading a run of a lifted tree back into its evaluation

`SFunc.Eval.back`: a run that finishes the frame or returns, whatever gas it had, ends as the
evaluation says and hashed every string the evaluation lists. It holds for any step relation that
refines Jaune's.
-/

namespace Blanc.Lift

open Jaune

variable {P : CallContext → Frame.State → NextOp → Frame.State → Prop} {Hashed : Bytes → Prop}
  {W : World} {ctx : CallContext} {R : CallRule} {fs : List SFunc}

private theorem world_eq {v w : World} (same : World.Related {} v w) : v = w := by
  rcases v with ⟨_, _, _⟩
  rcases w with ⟨_, _, _⟩
  rcases same with ⟨rfl, rfl, rfl⟩
  rfl

/-- A step that only burns gas keeps the core. -/
theorem Core.At.burn {a : Core} {s t : Frame.State} (at_ : a.At W s) (burn : Burn s t) :
    a.At W t :=
  ⟨burn.machine.stack.symm.trans at_.stack, burn.machine.memory.symm.trans at_.memory,
    burn.machine.returnData.symm.trans at_.returnData, (world_eq burn.world).symm.trans at_.world⟩

/-- A step that pops one word off a known stack. -/
theorem Core.At.pop1 {a : Core} {s t : Frame.State} {d x : U256} {S : List U256} (at_ : a.At W s)
    (stack : a.stack = d :: S) (pop : PopBurn [x] s t) : Core.At W { a with stack := S } t := by
  have split : d :: S = x :: t.machine.stack :=
    stack.symm.trans (at_.stack.symm.trans pop.machine.stack)
  exact ⟨(List.cons.inj split).2.symm, pop.machine.memory.symm.trans at_.memory,
    pop.machine.returnData.symm.trans at_.returnData, (world_eq pop.world).symm.trans at_.world⟩

/-- A step that pops two words off a known stack; the second is a condition. -/
theorem Core.At.pop2 {a : Core} {s t : Frame.State} {d w x y : U256} {S : List U256}
    (at_ : a.At W s) (stack : a.stack = d :: w :: S) (pop : PopBurn [x, y] s t) :
    w = y ∧ Core.At W { a with stack := S } t := by
  have split : d :: w :: S = x :: y :: t.machine.stack :=
    stack.symm.trans (at_.stack.symm.trans pop.machine.stack)
  obtain ⟨same, tail⟩ := List.cons.inj (List.cons.inj split).2
  exact ⟨same, tail.symm, pop.machine.memory.symm.trans at_.memory,
    pop.machine.returnData.symm.trans at_.returnData, (world_eq pop.world).symm.trans at_.world⟩

/-- `PC` at a known place. -/
private theorem pc_back {a : Core} {s t : Frame.State} {p : Nat} (at_ : a.At W s)
    (step : NextOp.step ⟨p, ctx, s⟩ (.plain .pc) = .next (p + 1) t) :
    Core.At W { a with stack := p.toU256 :: a.stack } t := by
  obtain ⟨m, hm, rfl⟩ := liftMachine_ok (ofHalt_next step).1
  obtain ⟨_, args, rest, stack, _, out, memory, _, data⟩ := WordRow.step_ok hm
  refine ⟨?_, memory.trans at_.memory, data.trans at_.returnData, at_.world⟩
  have same : s.machine.stack = rest := stack
  rw [← at_.stack, same]
  exact out

/-- **A run read back into its evaluation.** The run may have had any gas. If it finished the frame
or returned to its caller, it ended as the evaluation says, and it hashed every string of `H`. -/
theorem SFunc.Eval.back {a : Core} {f : SFunc} {e : End} {c : Nat} {H : List Bytes}
    (ev : SFunc.Eval R fs W ctx a f e c H) (sound : R.SoundIn P Hashed W ctx)
    (steps : ∀ {s n t}, P ctx s n t → NextOp.Run ctx s n t)
    (hashes : ∀ {s t : Frame.State} {off size : U256} {S : List U256},
      s.machine.stack = off :: size :: S → P ctx s (.plain .keccak256) t →
      Hashed (s.machine.memory.read off.toNat size.toNat).1)
    {s : Frame.State} {o : Outcome} (at_ : a.At W s) (run : SFunc.RunP P fs ctx s f o)
    (goes : o.Goes) : e.Matches W o ∧ ∀ x ∈ H, Hashed x := by
  induction ev generalizing s o with
  | next quiet _ ih =>
    cases run with
    | next step rest => exact ih (quiet.back _ _ at_ (steps step)) rest goes
  | keccak stack quiet _ ih =>
    cases run with
    | next step rest =>
      obtain ⟨ends, hashed⟩ := ih (quiet.back _ _ at_ (steps step)) rest goes
      refine ⟨ends, List.forall_mem_cons.mpr ⟨?_, hashed⟩⟩
      rw [← at_.memory]
      exact hashes (at_.stack.trans stack) step
  | call answer _ _ failed ih =>
    cases run with
    | next gas rest =>
      cases rest with
      | next call rest =>
        rcases sound.answers answer at_ gas call with ⟨reply, hashed⟩ | ⟨out', flag0⟩
        · obtain ⟨ends, hashed'⟩ := ih reply rest goes
          exact ⟨ends, fun x hx => (List.mem_append.mp hx).elim (hashed x) (hashed' x)⟩
        · have impossible := (failed out' flag0 rest goes).1
          cases o <;> exact impossible.elim
  | refused refuses _ failed =>
    cases run with
    | next gas rest =>
      cases rest with
      | next call rest =>
        obtain ⟨out', flag0⟩ := sound.refuses refuses at_ gas call
        exact failed out' flag0 rest goes
  | pcAt _ _ ih =>
    cases run with
    | pcAt _ step rest => exact ih (pc_back at_ step) rest goes
  | dest _ ih =>
    cases run with
    | dest burn rest => exact ih (at_.burn burn) rest goes
  | zero stack _ ih =>
    cases run with
    | zero d pop rest => exact ih (at_.pop2 stack pop).2 rest goes
    | succ d w hw pop rest =>
      exact (hw (at_.pop2 stack pop).1.symm).elim
  | succ hw stack _ ih =>
    cases run with
    | succ d w _ pop rest => exact ih (at_.pop2 stack pop).2 rest goes
    | zero d pop rest =>
      exact (hw (at_.pop2 stack pop).1).elim
  | toZero stack _ ih =>
    cases run with
    | toZero d pop rest => exact ih (at_.pop2 stack pop).2 rest goes
    | toSucc d w hw _ pop rest =>
      exact (hw (at_.pop2 stack pop).1.symm).elim
  | toSucc hw lookup stack _ ih =>
    cases run with
    | toSucc d w _ lookup' pop rest =>
      obtain rfl := Option.some.inj (lookup.symm.trans lookup')
      exact ih (at_.pop2 stack pop).2 rest goes
    | toZero d pop rest =>
      exact (hw (at_.pop2 stack pop).1).elim
  | jump lookup stack _ ih =>
    cases run with
    | jump d lookup' pop rest =>
      obtain rfl := Option.some.inj (lookup.symm.trans lookup')
      exact ih (at_.pop1 stack pop) rest goes
  | ret stack =>
    cases run with
    | ret d pop =>
      exact ⟨(at_.pop1 stack pop), fun _ hx => (List.not_mem_nil hx).elim⟩
  | callRet lookup stack _ _ callee ih =>
    cases run with
    | callHalt d lookup' pop inner =>
      obtain rfl := Option.some.inj (lookup.symm.trans lookup')
      have impossible := (callee (at_.pop1 stack pop) inner goes).1
      exact impossible.elim
    | callRet d lookup' pop inner rest =>
      obtain rfl := Option.some.inj (lookup.symm.trans lookup')
      obtain ⟨back, hashed⟩ := callee (at_.pop1 stack pop) inner trivial
      obtain ⟨ends, hashed'⟩ := ih back rest goes
      exact ⟨ends, fun x hx => (List.mem_append.mp hx).elim (hashed x) (hashed' x)⟩
  | callHalt lookup stack halts _ ih =>
    cases run with
    | callHalt d lookup' pop inner =>
      obtain rfl := Option.some.inj (lookup.symm.trans lookup')
      exact ih (at_.pop1 stack pop) inner goes
    | callRet d lookup' pop inner rest =>
      obtain rfl := Option.some.inj (lookup.symm.trans lookup')
      have back := (ih (at_.pop1 stack pop) inner trivial).1
      rename_i e _ _ _ _ _
      cases e
      case returned => exact halts.elim
      all_goals exact back.elim
  | stop =>
    cases run with
    | last halt =>
      cases halt
      exact ⟨⟨rfl, at_.world⟩, fun _ hx => (List.not_mem_nil hx).elim⟩
  | return_ stack =>
    cases run with
    | @last _ _ x halt =>
      refine ⟨?_, fun _ hx => (List.not_mem_nil hx).elim⟩
      cases x with
      | finished out t =>
        obtain ⟨rfl, world, _⟩ := Abs.halt_return (at_.stack.trans stack) halt out t rfl
        exact ⟨congrArg (fun m : Memory => (m.read _ _).1) at_.memory, world.trans at_.world⟩
      | reverted | halted => exact goes.elim
  | revert | revertStuck =>
    cases run with
    | @last _ _ x halt =>
      cases x with
      | finished out t => exact (Abs.halt_revert halt out t rfl).elim
      | reverted | halted => exact goes.elim
  | undefined => cases run
  | weaken _ _ fewer ih =>
    obtain ⟨ends, hashed⟩ := ih at_ run goes
    exact ⟨ends, fun x hx => hashed x (fewer hx)⟩
  | @forget _ _ e _ _ _ fails ih =>
    have impossible := (ih at_ run goes).1
    cases e with
    | finished | returned => exact fails.elim
    | reverted | stuck =>
      cases o with
      | returned => exact impossible.elim
      | halted x => cases x <;> first | exact impossible.elim | exact goes.elim

end Blanc.Lift

import Blanc.NativePilot.Compiler.EvalBack
import Blanc.NativePilot.Compiler.EvalForth
import Blanc.NativePilot.Nitro.CodeCheck
import Blanc.NativePilot.Nitro.Table

/-!
# From the trees to the bytes of the native verifier

An evaluation of `Tree.«entry»`, from the start of a call, is a fact about every run of the 6,215
bytes (`program_back`), and with its gas there is such a run (`program_forth`).
-/

namespace Blanc.NativePilot.Nitro

open Jaune Blanc.Lift Blanc.NativePilot.Compiler

variable {R : CallRule} {W : World} {ctx : CallContext} {a : Core} {e : End} {c : Nat} {H : List Act}
  {s : Frame.State}

private theorem entry_routine : linked.routines[0]? = some ⟨Code.«entry», false⟩ := by
  rw [linked_routines]
  rfl

private theorem evaluates (s₀ : Frame.State) (ev : SFunc.Eval R trees W ctx a Tree.«entry» e c H) :
    FuncOpt.Eval R linked.routines W ctx 0 a Code.«entry» e c H := by
  rw [linked_routines]
  exact trees_fit.evaluates s₀ (r := ⟨Code.«entry», false⟩) rfl rfl ev

private theorem bytes (is : ctx.code = code) : ctx.code = ByteArray.mk code.data.toList.toArray := is

/-- A run of the program that finished, at any gas and at any depth of a run `T`, ended as the
evaluation says, and every act of `H` was done in `T`. -/
theorem program_back {T : Frame.Run.Node} {out : Bytes} {last : Frame.State} (is : ctx.code = code)
    (sound : R.SoundIn (SiteIn T) (Act.In T) W ctx)
    (ev : SFunc.Eval R trees W ctx a Tree.«entry» e c H) (core : a.At W s)
    (run : Frame.Run ⟨0, ctx, s⟩ (.exit (.ok (.finished out last)))) (here : VisitOf T ⟨_, _, run⟩) :
    e.Exits W (.finished out last) ∧ ∀ x ∈ H, Act.In T x :=
  ProgOpt.eval_back compile_linked (bytes is) sound entry_routine (evaluates s ev) core run here

/-- With enough gas the program ends as the evaluation says. -/
theorem program_forth {V : Frame.Running → Prop} (is : ctx.code = code) (place : Place V)
    (live : R.LiveAt V W ctx) (ev : SFunc.Eval R trees W ctx a Tree.«entry» e c H)
    (stops : Stopping e) (on : V ⟨0, ctx, s⟩) (core : a.At W s)
    (word : s.machine.gasLeft < 2 ^ 256) (gas : 1 + c + e.memGas ≤ s.machine.gasLeft + a.memGas) :
    ∃ x, Frame.run ⟨0, ctx, s⟩ = .ok x ∧ e.Exits W x ∧
      s.machine.gasLeft + a.memGas ≤ x.state.machine.gasLeft + e.memGas + (1 + c) :=
  ProgOpt.eval_forth compile_linked (bytes is) place live entry_routine (evaluates s ev) stops on core
    word gas

/-- `program_forth` where the program makes no call. It takes any gas. -/
theorem program_forth_alone (is : ctx.code = code)
    (ev : SFunc.Eval .none trees W ctx a Tree.«entry» e c H) (stops : Stopping e) (core : a.At W s)
    (gas : 1 + c + e.memGas ≤ s.machine.gasLeft + a.memGas) :
    ∃ x, Frame.run ⟨0, ctx, s⟩ = .ok x ∧ e.Exits W x ∧
      s.machine.gasLeft + a.memGas ≤ x.state.machine.gasLeft + e.memGas + (1 + c) :=
  ProgOpt.eval_forth_alone compile_linked (bytes is) entry_routine (evaluates s ev) stops core gas

end Blanc.NativePilot.Nitro

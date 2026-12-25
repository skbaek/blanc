import Blanc.Lift.Quiet
import Blanc.NativePilot.Compiler.Eval
import Blanc.NativePilot.Compiler.StepTactic

/-!
# Running a native program forward

`FuncOpt.Eval.forth`: with the gas that the evaluation asks for, the program runs and ends as the
evaluation says. `ProgOpt.eval_forth` is the same on the compiled bytes, for Jaune's `Frame.run`.
-/

namespace Blanc.NativePilot.Compiler

open Jaune Blanc.Lift

variable {R : CallRule} {rs : List RoutineOpt} {W : World} {ctx : CallContext} {i : Nat}
  {a : Core} {f : FuncOpt} {e : End} {c : Nat} {H : List Bytes}

/-- The end stops the frame with an output. -/
def Stopping : End → Prop
  | .finished .. | .reverted .. => True
  | _ => False

private theorem Core.memGas_le {a b : Core} (le : a.memory.size ≤ b.memory.size) :
    a.memGas ≤ b.memGas := calculateMemoryGasCost_mono le

private theorem callDone_grows (a : Core) (flag : U256) (out : Bytes) :
    a.memory.size ≤ (a.callDone flag out).memory.size := by
  unfold Core.callDone
  split
  · exact Nat.le_trans (m := (a.memory.extends _).size) (memorySizeAfterAccesses_ge ..)
      (memSize_write ..)
  · exact Nat.le_refl _

/-- Memory only grows, so it has cost no more at the start than at the end. -/
theorem FuncOpt.Eval.memGas_le (ev : FuncOpt.Eval R rs W ctx i a f e c H) (stops : Stopping e) :
    a.memGas ≤ e.memGas := by
  induction ev with
  | next quiet _ ih | keccak _ quiet _ ih =>
    exact Nat.le_trans (Core.memGas_le quiet.grows) (ih stops)
  | call _ _ _ _ ih => exact Nat.le_trans (Core.memGas_le (callDone_grows ..)) (ih stops)
  | branchZero _ _ _ ih | branchSucc _ _ _ _ ih | jumpIfZero _ _ _ ih
  | jumpIfSucc _ _ _ _ _ _ ih | call_ _ _ _ _ ih | fallthrough _ _ ih | weaken _ _ _ ih =>
    exact ih stops
  | stop le => exact calculateMemoryGasCost_mono le
  | return_ _ le | revert _ le =>
    exact calculateMemoryGasCost_mono (Nat.le_trans (memorySizeAfterAccess_ge ..) le)
  | refused | revertStuck | forget => exact stops.elim

/-- The state after a jump, which pops `S` down to `rest` and burns `g`. -/
private theorem at_wordPost {s : Frame.State} {S : List U256} {g : Nat} (core : a.At W s) :
    Core.At W { a with stack := S } (wordPost s S g) :=
  ⟨rfl, core.memory, core.returnData, core.world⟩

/-- The state after a jump that only burns `g`. -/
private theorem at_burned {s : Frame.State} {g : Nat} (core : a.At W s) :
    a.At W (wordPost s s.machine.stack g) :=
  ⟨core.stack, core.memory, core.returnData, core.world⟩

/-- An instruction that ran at some place runs at every place. -/
private theorem runExact_message {s t : Frame.State} {x : MessageOp} {o : Frame.Run.End}
    (run : NextOp.Run ctx s (.message x) t) (rest : FuncOpt.RunExact rs ctx i t f o) :
    FuncOpt.RunExact rs ctx i s (.next (.message x) f) o := by
  have moved : ∀ {pc pc' : Nat} {child : Frame} {pending : Pending},
      NextOp.step ⟨pc, ctx, s⟩ (.message x) = .spawn child pending (pc + (NextOp.message x).size) →
      NextOp.step ⟨pc', ctx, s⟩ (.message x) =
        .spawn child pending (pc' + (NextOp.message x).size) := by
    intro pc pc' child pending step
    simp only [NextOp.step] at step ⊢
    cases outcome : MessageOp.step ctx s x with
    | done r =>
      rw [outcome] at step
      exact absurd step ofHalt_ne_spawn
    | spawn child' pending' =>
      rw [outcome] at step
      cases step
      rfl
  cases NodeRun.of_nextOpRun run with
  | next pc step =>
    refine .nextStep (fun pc' => ?_) rest
    simp only [NextOp.step] at step ⊢
    cases outcome : MessageOp.step ctx s x with
    | done r =>
      rw [outcome] at step
      simp only [MessageOp.Outcome.toStep] at step ⊢
      rw [(ofHalt_next step).1]
      rfl
    | spawn child' pending' =>
      rw [outcome] at step
      cases step
  | callDone pc step enters resumes =>
    exact .nextSpawnDone (fun _ => moved step) enters resumes rest
  | callRan pc step enters child resumes =>
    exact .nextSpawnRan (fun _ => moved step) enters child resumes rest

/-- **The program runs as evaluated**, if the gas covers the bound. -/
theorem FuncOpt.Eval.forth (ev : FuncOpt.Eval R rs W ctx i a f e c H) (live : R.Live W ctx)
    (stops : Stopping e) {s : Frame.State} (core : a.At W s)
    (word : s.machine.gasLeft < 2 ^ 256)
    (gas : c + e.memGas ≤ s.machine.gasLeft + a.memGas) :
    ∃ x, FuncOpt.RunExact rs ctx i s f (.exit (.ok x)) ∧ e.Exits W x ∧
      s.machine.gasLeft + a.memGas ≤ x.state.machine.gasLeft + e.memGas + c := by
  induction ev generalizing s with
  | next quiet rest ih | keccak _ quiet rest ih =>
    have grows := rest.memGas_le stops
    obtain ⟨t, step, core', left, no_more⟩ := quiet.forth s core (by omega)
    obtain ⟨x, run, exits, left'⟩ := ih stops core' (by omega) (by omega)
    exact ⟨x, .nextStep step run, exits, by omega⟩
  | call answer _ rest _ ih =>
    have grows := rest.memGas_le stops
    obtain ⟨step, t, run, core', left, no_more⟩ := live answer core word (by omega)
    obtain ⟨x, run', exits, left'⟩ := ih stops core' (by omega) (by omega)
    exact ⟨x, .nextStep step (runExact_message run run'), exits, by omega⟩
  | branchZero stack room rest ih =>
    have grows := rest.memGas_le stops
    change _ ≤ _ at grows
    obtain ⟨x, run, exits, left⟩ := ih stops (at_wordPost (g := 13) core) (by
      simp only [wordPost]; omega) (by
      simp only [wordPost, Core.memGas] at *; omega)
    exact ⟨x, .branchZero (core.stack.trans stack) (by simp only [Core.memGas] at *; omega) room run,
      exits, by simp only [wordPost, Core.memGas] at *; omega⟩
  | branchSucc nonzero stack room rest ih =>
    have grows := rest.memGas_le stops
    obtain ⟨x, run, exits, left⟩ := ih stops (at_wordPost (g := 14) core) (by
      simp only [wordPost]; omega) (by
      simp only [wordPost, Core.memGas] at *; omega)
    exact ⟨x, .branchSucc nonzero (core.stack.trans stack) (by simp only [Core.memGas] at *; omega)
      room run, exits, by simp only [wordPost, Core.memGas] at *; omega⟩
  | jumpIfZero stack room rest ih =>
    have grows := rest.memGas_le stops
    obtain ⟨x, run, exits, left⟩ := ih stops (at_wordPost (g := 13) core) (by
      simp only [wordPost]; omega) (by
      simp only [wordPost, Core.memGas] at *; omega)
    exact ⟨x, .jumpIfZero (core.stack.trans stack) (by simp only [Core.memGas] at *; omega) room run,
      exits, by simp only [wordPost, Core.memGas] at *; omega⟩
  | jumpIfSucc nonzero stack room lookup header rest ih =>
    have grows := rest.memGas_le stops
    obtain ⟨x, run, exits, left⟩ := ih stops (at_wordPost (g := 14) core) (by
      simp only [wordPost]; omega) (by
      simp only [wordPost, Core.memGas] at *; omega)
    exact ⟨x, .jumpIfSucc nonzero (core.stack.trans stack) lookup header
      (by simp only [Core.memGas] at *; omega) room run, exits,
      by simp only [wordPost, Core.memGas] at *; omega⟩
  | call_ lookup header room rest ih =>
    have grows := rest.memGas_le stops
    rw [← core.stack] at room
    obtain ⟨x, run, exits, left⟩ := ih stops (at_burned (g := 12) core) (by
      simp only [wordPost]; omega) (by
      simp only [wordPost] at *; omega)
    exact ⟨x, .call lookup header (by omega) room run, exits, by simp only [wordPost] at *; omega⟩
  | @fallthrough _ _ r _ _ _ lookup rest ih =>
    have grows := rest.memGas_le stops
    cases header : r.entryDest with
    | false =>
      obtain ⟨x, run, exits, left⟩ := ih stops core word (by omega)
      exact ⟨x, .fallthroughNoDest lookup header run, exits, by omega⟩
    | true =>
      obtain ⟨x, run, exits, left⟩ := ih stops (at_burned (g := 1) core) (by
      simp only [wordPost]; omega) (by
        simp only [wordPost] at *; omega)
      exact ⟨x, .fallthroughWithDest lookup header (by omega) run, exits,
        by simp only [wordPost] at *; omega⟩
  | stop le =>
    refine ⟨_, opt_stop, ⟨rfl, core.world⟩, ?_⟩
    have := calculateMemoryGasCost_mono le
    simp only [Core.memGas, End.memGas, Frame.Exit.state] at *
    omega
  | @return_ i a off n S size stack le =>
    have before : a.memGas = calculateMemoryGasCost s.machine.memory.size := by
      rw [core.memory]; rfl
    have price : calculateMemoryGasCost (memorySizeAfterAccesses s.machine.memory.size
        [(off.toNat, n.toNat)]) ≤ calculateMemoryGasCost size := by
      rw [core.memory]
      exact calculateMemoryGasCost_mono le
    have grows := calculateMemoryGasCost_mono
      (memorySizeAfterAccesses_ge s.machine.memory.size [(off.toNat, n.toNat)])
    simp only [End.memGas] at gas ⊢
    refine ⟨_, opt_return (core.stack.trans stack) rfl (by omega),
      ⟨congrArg (fun m : Memory => (m.read off.toNat n.toNat).1) core.memory, core.world⟩, ?_⟩
    simp only [Frame.Exit.state]
    omega
  | @revert i a off n S size stack le =>
    have before : a.memGas = calculateMemoryGasCost s.machine.memory.size := by
      rw [core.memory]; rfl
    have price : calculateMemoryGasCost (memorySizeAfterAccesses s.machine.memory.size
        [(off.toNat, n.toNat)]) ≤ calculateMemoryGasCost size := by
      rw [core.memory]
      exact calculateMemoryGasCost_mono le
    have grows := calculateMemoryGasCost_mono
      (memorySizeAfterAccesses_ge s.machine.memory.size [(off.toNat, n.toNat)])
    simp only [End.memGas] at gas ⊢
    refine ⟨_, opt_revert (core.stack.trans stack) rfl (by omega),
      congrArg (fun m : Memory => (m.read off.toNat n.toNat).1) core.memory, ?_⟩
    simp only [Frame.Exit.state]
    omega
  | refused | revertStuck | forget => exact stops.elim
  | weaken _ more _ ih =>
    obtain ⟨x, run, exits, left⟩ := ih stops core word (by omega)
    exact ⟨x, run, exits, by omega⟩

/-- **An evaluated program runs on its bytes.** With the gas that the evaluation asks for, and one
more for the `JUMPDEST` at the entry, Jaune's `Frame.run` on the compiled bytes ends as the
evaluation says. -/
theorem ProgOpt.eval_forth {p : ProgOpt} {bs : Bytes} (hprog : p.compile = some bs)
    (hcode : ctx.code = ByteArray.mk bs.toArray) {r : RoutineOpt}
    (entry : p.routines[0]? = some r) (ev : FuncOpt.Eval R p.routines W ctx 0 a r.body e c H)
    (live : R.Live W ctx) (stops : Stopping e) {s : Frame.State} (core : a.At W s)
    (word : s.machine.gasLeft < 2 ^ 256)
    (gas : 1 + c + e.memGas ≤ s.machine.gasLeft + a.memGas) :
    ∃ x, Frame.run ⟨0, ctx, s⟩ = .ok x ∧ e.Exits W x ∧
      s.machine.gasLeft + a.memGas ≤ x.state.machine.gasLeft + e.memGas + (1 + c) := by
  have grows := ev.memGas_le stops
  cases dest : r.entryDest with
  | false =>
    obtain ⟨x, run, exits, left⟩ := ev.forth live stops core word (by omega)
    refine ⟨x, ProgOpt.compile_run_eq hprog hcode ⟨r, entry, ?_⟩, exits, by omega⟩
    rw [dest]
    exact run
  | true =>
    have post : (wordPost s s.machine.stack 1).machine.gasLeft = s.machine.gasLeft - 1 := rfl
    obtain ⟨x, run, exits, left⟩ := ev.forth live stops (at_burned (g := 1) core)
      (by omega) (by omega)
    refine ⟨x, ProgOpt.compile_run_eq hprog hcode ⟨r, entry, ?_⟩, exits, by omega⟩
    rw [dest]
    exact ⟨by omega, run⟩

end Blanc.NativePilot.Compiler

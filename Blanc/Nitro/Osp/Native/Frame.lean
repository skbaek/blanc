import Blanc.NativePilot.Nitro.Proof.Program
import Blanc.Nitro.Osp.Calls

/-!
# From the trees of the native program to the verifier

Internal. `StepChecks` is what is left to prove about the program: asked to prove a step, its entry
evaluates to what the shared model gives. Nothing in it speaks of a run, of gas that is left or of the
premises about the Bridge. `StepChecks.onlyChecked` and `StepChecks.returnsChecked` give the two
facts from which the headlines follow.
-/

namespace Blanc.Nitro.Native

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.Lift Check

/-- The program is called with this input. -/
structure Asks (ctx : CallContext) (input : Bytes) : Prop where
  fork : ctx.block.fork ∈ Verifier.native.forks
  value : ctx.value = 0
  input : ctx.calldata = input

/-- What the program evaluates to when it is called. -/
abbrev entry (setting : Setting) (bridge : Address) (W : World) (ctx : CallContext)
    (questions : List (Inbox × BitVec 64)) : End → Nat → List Act → Prop :=
  SFunc.Eval (stepRule setting questions bridge ctx) NativePilot.Nitro.trees W ctx ⟨[], .empty, []⟩
    NativePilot.Nitro.Tree.«entry»

/-- What is to be proved of the program. Its first instruction costs one gas more. -/
def StepChecks : Prop :=
  ∀ {W : World} {ctx : CallContext} {setting : Setting} {bridge : Address} {step : Nat}
    {machine : Machine} {proof : Bytes},
    Asks ctx (proveOneStepInput setting bridge step machine proof) → step ≤ lastStep →
      ∃ read, (proof.length < 2 ^ 64 → read = proof) ∧
        Follows (entry setting bridge W ctx) (Verifier.native.context setting)
          (Verifier.native.stepGas read.length - 1) step machine.commitment.digest read

variable {call : Jaune.Frame} {input : Bytes}

theorem StepChecks.onlyChecked (checks : StepChecks) : Verifier.native.OnlyChecked := by
  intro call setting bridge step machine proof output asked bounded truthful reply
  obtain ⟨start, starts⟩ := asked.plain.enters
  obtain ⟨read, -, follows⟩ :=
    checks (W := call.checkpoint.world) ⟨asked.fork, asked.plain.value, asked.input⟩ bounded
  have is : call.message.context.code = NativePilot.Nitro.code := asked.plain.code.trans asked.entry
  have back : ∀ {questions e c H}, entry setting bridge call.checkpoint.world call.message.context
      questions e c H →
        (∃ size, e = .finished output size) ∧ ∀ act ∈ H, act.In (runOf start) := by
    intro questions e c H ev
    obtain ⟨last, ended⟩ := finished_of_reply asked.plain.kind starts.enters reply
    have sound := stepRule_sound (questions := questions) asked truthful starts.enters
      (ctx := call.message.context) asked.fork rfl
    have empty := starts.empty
    rcases start with ⟨pc, ctx, state⟩
    cases starts.pc
    cases starts.context
    have run : Frame.Run ⟨0, call.message.context, state⟩ (.exit (.ok (.finished output last))) :=
      ended ▸ Frame.Run.canonical _
    have node : runOf ⟨0, call.message.context, state⟩ = ⟨_, _, run⟩ := node_eq (runOf _) _
    obtain ⟨exits, acts⟩ :=
      NativePilot.Nitro.program_back is sound ev empty run (node ▸ VisitOf.self run)
    refine ⟨?_, acts⟩
    cases e with
    | finished out size => exact ⟨size, by rw [exits.1]⟩
    | _ => exact exits.elim
  unfold Follows at follows
  split at follows
  · rename_i checked found
    obtain ⟨size, c, H, ev, lists, -⟩ := follows
    obtain ⟨⟨_, same⟩, done⟩ := back ev
    cases same
    exact ⟨read, checked, found, rfl, lists.found starts.enters done⟩
  · obtain ⟨_, e, c, H, ev, refuses⟩ := follows
    obtain ⟨⟨size, same⟩, -⟩ := back ev
    exact (refuses _ _ same).elim

theorem StepChecks.returnsChecked (checks : StepChecks) : Verifier.native.ReturnsChecked := by
  intro call setting bridge step machine proof checked asked bounded answers found short gas word
    depth
  obtain ⟨start, starts⟩ := asked.plain.enters
  obtain ⟨read, same, follows⟩ :=
    checks (W := call.checkpoint.world) ⟨asked.fork, asked.plain.value, asked.input⟩ bounded
  have is : call.message.context.code = NativePilot.Nitro.code := asked.plain.code.trans asked.entry
  have small : proof.length < 2 ^ 64 := by
    unfold Verifier.stepGas at gas
    dsimp only at gas
    omega
  have positive : 1 ≤ Verifier.native.stepGas proof.length := by
    unfold Verifier.stepGas
    dsimp only
    omega
  cases same small
  unfold Follows at follows
  rw [found] at follows
  obtain ⟨size, c, H, ev, -, cost⟩ := follows
  have cost := cost short
  have live : (stepRule setting checked.questions bridge call.message.context).LiveAt
      (Visited (runOf start)) call.checkpoint.world call.message.context :=
    stepRule_live asked answers (fun inbox index member => ⟨_, member, rfl, rfl⟩) starts.enters
      asked.fork rfl (Nat.le_of_succ_le depth)
  have empty := starts.empty
  have left := starts.gas
  have enters := starts.enters
  have there := Visited.start (runOf start)
  rcases start with ⟨pc, ctx, state⟩
  cases starts.pc
  cases starts.context
  have none : (⟨[], .empty, []⟩ : Core).memGas = 0 := rfl
  have memory : (End.finished checked.after.toBytes size).memGas = calculateMemoryGasCost size := rfl
  change state.machine.gasLeft = _ at left
  obtain ⟨last, ran, exits, spent⟩ := NativePilot.Nitro.program_forth is (Place.visited _) live ev
    trivial there empty (by rw [left]; exact Nat.lt_trans word (by decide)) (by omega)
  exact returnsWithin_of_exit asked.plain.kind enters ran exits (by omega)

end Blanc.Nitro.Native

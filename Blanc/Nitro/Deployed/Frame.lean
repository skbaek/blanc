import Blanc.Nitro.Deployed.Calls
import Blanc.Nitro.Osp.Acts

/-!
# From the code of the entry to the deployed verifier

Internal. `EntryChecks` is what is left to prove about the code of the five contracts: asked to
prove a step, the entry evaluates to what the shared model gives. Nothing in it speaks of a run, of gas
that is left or of the premises about the Bridge. `EntryChecks.onlyChecked` and
`EntryChecks.returnsChecked` give the two facts from which the headlines follow.
-/

namespace Blanc.Nitro.Deployed

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.NitroOsp Check

/-- An evaluation that does not finish. -/
def _root_.Blanc.Lift.End.Refuses (e : End) : Prop := ∀ out size, e ≠ .finished out size

/-- The entry is called with this input. -/
structure Asks (W : World) (ctx : CallContext) (input : Bytes) : Prop where
  fork : ctx.block.fork ∈ Verifier.deployed.forks
  provers : Verifier.deployed.ProversInPlace W
  recipient : ctx.recipient = entryAddress
  value : ctx.value = 0
  input : ctx.calldata = input

/-- What the entry evaluates to is what the check gives, for the proof bytes `read`. -/
def Follows (setting : Setting) (bridge : Address) (W : World) (ctx : CallContext) (step : Nat)
    (before : Hash32) (read : Bytes) : Prop :=
  match check (Verifier.deployed.context setting) step before read with
  | some checked => ∃ size c H,
      entry setting checked.questions bridge W ctx (.finished checked.after.toBytes size) c H ∧
      Lists H checked ∧
        (checked.Short → c + calculateMemoryGasCost size ≤ Verifier.deployed.stepGas read.length)
  | none => ∃ questions e c H, entry setting questions bridge W ctx e c H ∧ e.Refuses

/-- What is to be proved of the code of the five contracts. -/
def EntryChecks : Prop :=
  ∀ {W : World} {ctx : CallContext} {setting : Setting} {bridge : Address} {step : Nat}
    {machine : Machine} {proof : Bytes},
    Asks W ctx (proveOneStepInput setting bridge step machine proof) → step ≤ lastStep →
      ∃ read, (proof.length < 2 ^ 64 → read = proof) ∧
        Follows setting bridge W ctx step machine.commitment.digest read

variable {call : Jaune.Frame} {input : Bytes}

theorem _root_.Blanc.Nitro.Verifier.AskedForStep.asks
    (asked : Verifier.deployed.AskedForStep call input) :
    Asks call.checkpoint.world call.message.context input :=
  ⟨asked.fork, asked.provers, asked.entry.1, asked.plain.value, asked.input⟩

private theorem code (asked : Verifier.deployed.AskedForStep call input) :
    call.message.context.code = Entry.code := asked.plain.code.trans asked.entry.2

theorem EntryChecks.onlyChecked (checks : EntryChecks) : Verifier.deployed.OnlyChecked := by
  intro call setting bridge step machine proof output asked bounded truthful reply
  obtain ⟨start, starts⟩ := asked.plain.enters
  obtain ⟨read, -, follows⟩ := checks asked.asks bounded
  have back := fun {questions e c H} ev => Cert.returned (e := e) (c := c) (H := H)
    (R := entryRule setting questions bridge call.checkpoint.world) Entry.cert_check asked.plain
    starts.enters (code asked) (entrySound asked truthful starts.enters ⟨asked.fork⟩) ev reply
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

theorem EntryChecks.returnsChecked (checks : EntryChecks) : Verifier.deployed.ReturnsChecked := by
  intro call setting bridge step machine proof checked asked bounded answers found short gas word
    depth
  obtain ⟨start, starts⟩ := asked.plain.enters
  obtain ⟨read, same, follows⟩ := checks asked.asks bounded
  have small : proof.length < 2 ^ 64 := by
    unfold Verifier.stepGas at gas
    dsimp only at gas
    omega
  cases same small
  unfold Follows at follows
  rw [found] at follows
  obtain ⟨size, c, H, ev, -, cost⟩ := follows
  exact Cert.returns (R := entryRule setting checked.questions bridge call.checkpoint.world)
    Entry.runs asked.plain starts.enters (code asked)
    (entryLive asked answers (fun inbox index member => ⟨_, member, rfl, rfl⟩) starts.enters
      ⟨asked.fork⟩ depth) ev
    (cost short) gas (Nat.lt_trans word (by decide))

end Blanc.Nitro.Deployed

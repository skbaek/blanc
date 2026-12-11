import Blanc.Chain.EtherMoves

/-! # A frame run never faults, given its entries never do

On a fork without state gas, the driver `Frame.runFueled` produces a fault only from:

* `step`: only `SELFDESTRUCT`'s debit of the donor's whole balance (`insufficientBalanceFault`),
  which cannot fail, since it subtracts exactly the balance it read;
* a spawned child's entry: the value transfer (`Message.transfer`) and a precompile's result;
* `settle`: never;
* `resume`: only its two state-gas invariant checks.

This file takes the two entry facts as premises (`SpawnFunded`, `PrecompilesBenign`) and proves,
by induction on the fuel as `Frame.runFueled_bound` does, that a run at sufficient fuel answers
with an exit and never a fault. `Blanc.Chain.NoFault` discharges both premises. -/

namespace Blanc.Chain

open Jaune

/-! ### `step` -/

theorem chargeGas_world {s s' : Frame.State} {c : Nat} (h : s.chargeGas c = .ok s') :
    s'.world = s.world := by
  unfold Frame.State.chargeGas Frame.State.liftMachine at h
  split at h
  · cases h
  · cases h; rfl

theorem catchHalt_ne_error {x : Except (ExceptionalHalt × Frame.State) (Except Fault Frame.Exit)}
    (h : ∀ y, x = .ok y → ∀ fault, y ≠ .error fault) (fault : Fault) :
    Frame.Exit.catchHalt x ≠ .error fault := by
  cases x with
  | error e => intro hc; cases hc
  | ok y => exact h y rfl fault

/-- `SELFDESTRUCT` without state gas never faults. -/
theorem selfdestruct_ne_error {ctx : CallContext} {s : Frame.State}
    (hn : ctx.block.rules.stateGas = none) (fault : Fault) :
    HaltOp.step ctx s .selfdestruct ≠ .error fault := by
  unfold HaltOp.step
  simp only [hn]
  apply catchHalt_ne_error
  intro y hy
  obtain ⟨x, -, hy⟩ := Except.bind_eq_ok hy
  obtain ⟨s1, hs1, hy⟩ := Except.bind_eq_ok hy
  obtain ⟨u, -, hy⟩ := Except.bind_eq_ok hy
  have hw : s1.world = x.2.world := by
    rw [chargeGas_world hs1]
    split
    · split <;> rfl
    · rfl
  split at hy
  · rename_i heq
    exfalso
    revert heq
    unfold Frame.State.subtractBalance World.subtractBalance State.subtractBalance
    rw [hw]
    split
    · exact absurd ‹_› (U256.lt_irrefl _)
    · intro h
      cases h
  · split at hy <;> (cases hy; intro f hf; cases hf)

theorem revert_ne_error (ctx : CallContext) (s : Frame.State) (fault : Fault) :
    HaltOp.step ctx s .revert ≠ .error fault := by
  unfold HaltOp.step
  apply catchHalt_ne_error
  intro y hy
  obtain ⟨_, -, hy⟩ := Except.bind_eq_ok hy
  obtain ⟨_, -, hy⟩ := Except.bind_eq_ok hy
  obtain ⟨_, -, hy⟩ := Except.bind_eq_ok hy
  cases hy
  intro f hf
  cases hf

theorem return_ne_error (ctx : CallContext) (s : Frame.State) (fault : Fault) :
    HaltOp.step ctx s .return_ ≠ .error fault := by
  unfold HaltOp.step
  apply catchHalt_ne_error
  intro y hy
  obtain ⟨_, -, hy⟩ := Except.bind_eq_ok hy
  obtain ⟨_, -, hy⟩ := Except.bind_eq_ok hy
  obtain ⟨_, -, hy⟩ := Except.bind_eq_ok hy
  cases hy
  intro f hf
  cases hf

/-- **`step` never faults** on a fork without state gas. -/
theorem step_ne_error {r : Frame.Running} (hn : r.context.block.rules.stateGas = none)
    (fault : Fault) : step r ≠ .error fault := by
  unfold step
  split
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · rename_i l _
    intro h
    cases hh : HaltOp.step r.context r.state l with
    | ok e => rw [hh] at h; cases h
    | error f =>
      cases l with
      | stop => cases hh
      | revert => exact revert_ne_error _ _ f hh
      | return_ => exact return_ne_error _ _ f hh
      | selfdestruct => exact selfdestruct_ne_error hn f hh

/-! ### `settle` and `resume` -/

/-- **`settle` never faults.** -/
theorem settle_ne_error (f : Frame) (e : Frame.Exit) (fault : Fault) :
    settle f e ≠ .error fault := by
  unfold settle
  dsimp only
  repeat' split
  all_goals intro h; cases h

/-- **`resume` never faults** on a fork without state gas. -/
theorem resume_ne_error {rules : ForkRules} (hn : rules.stateGas = none) (p : Pending)
    (saved : Frame.State) (res : Frame.Result) (fault : Fault) :
    resume rules p saved res ≠ .error fault := by
  unfold resume
  rw [hn]
  dsimp only [Option.isSome]
  repeat' split
  all_goals first | contradiction | (intro h; cases h)

/-! ### Entry -/

/-- Every precompile the rules dispatch returns a result, not a fault (discharged by
`Blanc.Chain.benign_run`). -/
def PrecompilesBenign : Prop :=
  ∀ (r : Frame.Running) (a : Address), r.context.block.rules.isPrecompile a →
    ∀ fault, runPrecompile r a ≠ .error fault

/-- A child that `step` spawns on a fork without state gas has a funded value transfer
(discharged by `Blanc.Chain.step_spawn_transfer_ok`). -/
def SpawnFunded : Prop :=
  ∀ (r : Frame.Running) (child : Frame) (p : Pending) (pc : Nat),
    r.context.block.rules.stateGas = none → step r = .ok (.spawn child p pc) →
      ∃ w, child.message.transfer child.enteredWorld = .ok w

/-- A funded frame that finishes at its entry (a precompile) finishes with a result. -/
theorem enter_done_ne_error (HP : PrecompilesBenign) {f : Frame}
    (ht : ∃ w, f.message.transfer f.enteredWorld = .ok w) {x : Except Fault Frame.Result}
    (he : enter f = .done x) (fault : Fault) : x ≠ .error fault := by
  obtain ⟨w, hw⟩ := ht
  unfold enter enterWith at he
  dsimp only at he
  rw [hw] at he
  dsimp only at he
  split at he
  · rename_i a ha
    split at he
    · rename_i hp
      cases he
      have hpre : f.message.context.block.rules.isPrecompile a :=
        of_decide_eq_true ((Bool.and_eq_true _ _).mp hp).2
      cases hr : runPrecompile (Frame.entered f f.startState w) a with
      | error e => exact absurd hr (HP _ a hpre e)
      | ok e => exact settle_ne_error f e fault
    · cases he
  · cases he

/-! ### The run -/

/-- **The fueled driver never faults**, on a fork without state gas, given funded spawns and
benign precompiles: whatever the fuel, its answer is exhaustion or an exit. The induction is
`Frame.runFueled_bound`'s. -/
theorem runFueled_ne_error (HP : PrecompilesBenign) (HS : SpawnFunded) (fuel : Nat) :
    ∀ (r : Frame.Running), r.context.block.rules.stateGas = none →
      ∀ fault, (Frame.runFueled r fuel).run ≠ some (.error fault) := by
  induction fuel with
  | zero => intro r _ fault h; cases h
  | succ fuel ih =>
    intro r hn fault
    rw [Frame.runFueled]
    rcases hs : step r with f | e | ⟨pc, s⟩ | ⟨child, p, pc⟩
    · exact absurd hs (step_ne_error hn f)
    · intro h; cases h
    · exact ih ⟨pc, r.context, s⟩ hn fault
    · have hb : child.message.context.block = r.context.block := by
        obtain ⟨x, hx⟩ := step_spawn_message hs
        exact (MessageOp.step_spawn_context hx).1
      have ht := HS r child p pc hn hs
      dsimp only
      cases he : enter child with
      | done result =>
        dsimp only
        cases result with
        | error f => exact absurd rfl (enter_done_ne_error HP ht he f)
        | ok res =>
          dsimp only
          rcases hr : resume r.context.block.rules p child.checkpoint res with f | ⟨reason, s⟩ | s
          · exact absurd hr (resume_ne_error hn p _ res f)
          · intro h; cases h
          · exact ih ⟨pc, r.context, s⟩ hn fault
      | run cr =>
        have hcr : cr.context.block.rules.stateGas = none := by
          rw [Frame.enter_run_context he, hb]
          exact hn
        dsimp only
        cases hc : (Frame.runFueled cr fuel).run with
        | none => intro h; cases h
        | some raw =>
          cases raw with
          | error f => exact absurd hc (ih cr hcr f)
          | ok e =>
            dsimp only [Option.map]
            cases hst : settle child e with
            | error f => exact absurd hst (settle_ne_error child e f)
            | ok res =>
              dsimp only [bind, Except.bind]
              rw [hst]
              dsimp only
              rcases hr : resume r.context.block.rules p child.checkpoint res with
                f | ⟨reason, s⟩ | s
              · exact absurd hr (resume_ne_error hn p _ res f)
              · intro h; cases h
              · exact ih ⟨pc, r.context, s⟩ hn fault

/-- **The total interpreter never faults** on a fork without state gas, given funded spawns and
benign precompiles. -/
theorem run_ne_error (HP : PrecompilesBenign) (HS : SpawnFunded) {r : Frame.Running}
    (hn : r.context.block.rules.stateGas = none) (fault : Fault) : Frame.run r ≠ .error fault := by
  intro h
  apply runFueled_ne_error HP HS _ r hn fault
  rw [Frame.runFueled_run_sufficientFuel, h]

/-- **A spawned child returns**, given funded spawns and benign precompiles: the child result
the caller receives is a result, never a fault. -/
theorem spawnedChild_returns_of (HP : PrecompilesBenign) (HS : SpawnFunded) {r : Frame.Running}
    {child : Frame} {p : Pending} {pc : Nat} {x : Except Fault Frame.Result}
    (hs : step r = .ok (.spawn child p pc)) (hn : r.context.block.rules.stateGas = none)
    (hc : Frame.ChildResult child x) : ∃ res, x = .ok res := by
  have ht := HS r child p pc hn hs
  cases hc with
  | done he =>
    cases x with
    | error f => exact absurd rfl (enter_done_ne_error HP ht he f)
    | ok res => exact ⟨res, rfl⟩
  | @ran cr he =>
    have hcr : cr.context.block.rules.stateGas = none := by
      obtain ⟨y, hy⟩ := step_spawn_message hs
      rw [Frame.enter_run_context he, (MessageOp.step_spawn_context hy).1]
      exact hn
    cases hrun : Frame.run cr with
    | error f => exact absurd hrun (run_ne_error HP HS hcr f)
    | ok e =>
      cases hst : settle child e with
      | error f => exact absurd hst (settle_ne_error child e f)
      | ok res =>
        exact ⟨res, hst⟩

end Blanc.Chain

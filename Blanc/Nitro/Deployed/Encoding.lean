import Blanc.Nitro.Check.Shows

/-!
# What the entry and a prover send each other

Internal. `proverInput` is the input with which `OneStepProofEntry` calls `executeOneStep` of a
prover, and `proverOutput` is what a prover returns, in the encoding of the Solidity ABI. Both are
lists of words, but for the rest of the proof. A struct with an array in it is a word that says
where the struct is, counted in bytes from the start of the part that the word is in.
-/

namespace Blanc.Nitro.Deployed

open Jaune Blanc.Nitro.Check

/-- The words of `struct Value`. -/
def valueWords (value : RawValue) : List U256 := [value.type.toNat.toU256, value.content]

/-- The words of `struct ValueStack`. The value on top is the last one. -/
def windowWords (window : Window) : List U256 :=
  [0x40, window.below, 0x20, window.shown.length.toU256] ++
    window.shown.reverse.flatMap valueWords

/-- The words of `struct StackFrame`. -/
def frameWords (frame : RawFrame) : List U256 :=
  valueWords frame.returnTo ++
    [frame.locals, frame.callerModule.toNat.toU256, frame.callerInternals.toNat.toU256]

/-- When `InitFrame` pushes a frame, Solidity keeps the previously shown frame in the array.
The model includes it in the hash below the new top. -/
structure Prior where
  frame : RawFrame
  below : Hash32

/-- The extra frame present after `InitFrame`, if the proof showed one. -/
def priorOf (frames : Frames) : Option Prior :=
  frames.top.map fun frame => ⟨frame, frames.below⟩

/-- The model's hash below the top accounts for the extra frame. -/
def ShowsPrior (frames : Frames) (prior : Option Prior) : Prop :=
  ∀ old, prior = some old →
    frames.top.isSome ∧ frames.below = (Frames.mk (some old.frame) old.below).commitment.digest

theorem priorOf_shows (frames : Frames) (entered : RawFrame) :
    ShowsPrior ⟨some entered, frames.commitment.digest⟩ (priorOf frames) := by
  obtain ⟨_ | top, below⟩ := frames
  · intro old h
    cases h
  · intro old h
    cases h
    exact ⟨rfl, rfl⟩

/-- The hash at the bottom of the actual array. -/
def frameBase (frames : Frames) (prior : Option Prior) : Hash32 :=
  (prior.map Prior.below).getD frames.below

/-- In array order, innermost last. -/
def frameItems (frames : Frames) (prior : Option Prior) : List RawFrame :=
  prior.toList.map Prior.frame ++ frames.top.toList

/-- Hashing all the frames retained in the array gives the model's commitment. -/
theorem ShowsPrior.commitment {frames : Frames} {prior : Option Prior} (h : ShowsPrior frames prior) :
    (stackOn "Stack frame stack:" (word (frameBase frames prior))
      ((frameItems frames prior).reverse.map RawFrame.commitment)).bytes = frames.commitment.bytes := by
  cases prior with
  | none => obtain ⟨_ | _, _⟩ := frames <;> rfl
  | some old =>
    obtain ⟨present, same⟩ := h old rfl
    obtain ⟨_ | top, below⟩ := frames
    · cases present
    let rest := Frames.mk (some old.frame) old.below
    have equal : rest.commitment.bytes = (word below).bytes :=
      (Commitment.toBytes_digest rest.length_commitment).symm.trans (congrArg U256.toBytes same.symm)
    change (Commitment.keccak ("Stack frame stack:" ++ top.commitment ++ rest.commitment)).bytes =
      (Commitment.keccak ("Stack frame stack:" ++ top.commitment ++ word below)).bytes
    exact keccak_congr (append_congr rfl equal)

/-- The words of `struct StackFrameWindow`. -/
def framesWords (frames : Frames) (prior : Option Prior) : List U256 :=
  let items := frameItems frames prior
  [0x40, frameBase frames prior, items.length.toU256] ++ items.flatMap frameWords

/-- The words of `struct Machine`. The status is 0 for a machine that runs, 1 for one that has
finished and 2 for one that has failed. -/
def machineWords (status : Nat) (view : View) (prior : Option Prior) : List U256 :=
  let values := windowWords view.values
  let internal := windowWords view.internal
  let frames := framesWords view.frames prior
  [status.toU256, (0x1c0 : Nat).toU256, view.otherValues.inactive, view.otherValues.rest,
    (0x1c0 + 32 * values.length).toU256, (0x1c0 + 32 * (values.length + internal.length)).toU256,
    view.otherFrames.inactive, view.otherFrames.rest, view.globalState,
    view.pc.module.toNat.toU256, view.pc.function.toNat.toU256, view.pc.instruction.toNat.toU256,
    view.recovery, view.modules] ++ values ++ internal ++ frames

/-- The words of `struct Module`. -/
def moduleWords (module : ModuleView) : List U256 :=
  [module.globals, module.size.toNat.toU256, module.maxPages.toNat.toU256, module.memory,
    module.tables, module.functions, module.extra, module.internals.toNat.toU256]

/-- The words of `struct ExecutionContext`. -/
def contextWords (setting : Setting) (bridge : Address) : List U256 :=
  [setting.maxInboxMessagesRead, bridge.toU256, (modulesRoot setting.program).digest]

/-- The input of a prover. `rest` is what the entry has not read of the proof. -/
def proverInput (setting : Setting) (bridge : Address) (view : View) (module : ModuleView)
    (instruction : RawInstruction) (rest : Bytes) : Bytes :=
  let machine := machineWords 0 view none
  [0xa9, 0x2c, 0xb5, 0x01] ++
    (contextWords setting bridge ++ [(0x1e0 : Nat).toU256] ++ moduleWords module ++
      [instruction.opcode.toU256, instruction.argument, (0x1e0 + 32 * machine.length).toU256] ++
      machine ++ [rest.length.toU256]).flatMap U256.toBytes ++
    rest ++ List.replicate ((32 - rest.length % 32) % 32) 0

/-- What a prover returns. The caller supplies the machine as it is before the entry recomputes
the module root. Only `InitFrame` may return an additional frame. -/
def proverOutput (status : Nat) (view : View) (module : ModuleView) (prior : Option Prior) : Bytes :=
  ([(0x120 : Nat).toU256] ++ moduleWords module ++ machineWords status view prior).flatMap U256.toBytes

end Blanc.Nitro.Deployed

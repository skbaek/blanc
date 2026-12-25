import Blanc.Lift.HeapCells
import Blanc.Nitro.Deployed.Encoding

/-!
# The machine and the module in the memory of a deployed contract

Internal. `Places` says where the structs of the machine and of its module are, and `Machinery` that
they are there and show the values of the model. The eleven blocks of `Part` are apart from
everything else. A stack update builds a new array of pointers. Values can be shared, as in `dup`.
For the arithmetic operations that change a popped value, `Places.TopApart` records the extra
separation available just after decoding.

The words of a block are computed from the view (`Places.own`, `Places.fixed`), so that a change of
the view is a change of one or two blocks, and `Heap.step` gives the relation again.
-/

namespace Blanc.Nitro.Deployed

open Jaune Blanc.Lift Blanc.Nitro.Check

/-- What the contracts write to in place. -/
inductive Part
  /-- `struct Machine`. -/
  | machine
  /-- `mach.valueStack` and `mach.valueStack.proved`. -/
  | values | valueArray
  /-- `mach.valueMultiStack`. -/
  | otherValues
  /-- `mach.internalStack` and `mach.internalStack.proved`. -/
  | internal | internalArray
  /-- `mach.frameStack`, and the frame that is shown, if there is one. -/
  | frames | frame
  /-- `mach.frameMultiStack`. -/
  | otherFrames
  /-- `struct Module` and `mod.moduleMemory`. -/
  | module | memory
  deriving DecidableEq

/-- A value with its place in the memory. -/
abbrev Held := U256 × RawValue

/-- The block of a value. -/
def Held.cells (held : Held) : Cells := ⟨held.1, [held.2.type.toNat.toU256, held.2.content]⟩

/-- An array of pointers to these, the first one last. -/
def pointers (start : U256) (held : List Held) : Cells :=
  ⟨start, held.length.toU256 :: (held.map Prod.fst).reverse⟩

/-- The previous frame kept by `InitFrame`, with addresses of the frame and return value. -/
structure Saved where
  place : U256
  returnTo : U256
  prior : Prior

/-- The words of a frame and its return value. -/
def Saved.cells (s : Saved) : List Cells :=
  [⟨s.place, [s.returnTo, s.prior.frame.locals, s.prior.frame.callerModule.toNat.toU256,
      s.prior.frame.callerInternals.toNat.toU256]⟩,
    Held.cells (s.returnTo, s.prior.frame.returnTo)]

/-- Where everything is. -/
structure Places where
  machine : U256
  values : U256
  valueArray : U256
  /-- The array of pointers, `proved.inner`. -/
  valueInner : U256
  /-- The values shown, the top first. -/
  valueItems : List Held
  otherValues : U256
  internal : U256
  internalArray : U256
  internalInner : U256
  internalItems : List Held
  frames : U256
  /-- The array of frames, `proved`. -/
  framesInner : U256
  /-- The frame that is shown, and its field `returnPc`. -/
  frame : Option (U256 × Held)
  older : Option Saved
  otherFrames : U256
  module : U256
  memory : U256

namespace Places

/-- The frame below the top that is still in the deployed array, if any. -/
def prior (P : Places) : Option Prior := P.older.map Saved.prior

/-- The words of the blocks that are written to in place, for this status and this machine. Of the
machine only what is not behind a pointer is taken from the view. -/
def own (P : Places) (status : Nat) (view : View) (module : ModuleView) : Part → Cells
  | .machine => ⟨P.machine, [status.toU256, P.values, P.otherValues, P.internal, P.frames,
      P.otherFrames, view.globalState, view.pc.module.toNat.toU256, view.pc.function.toNat.toU256,
      view.pc.instruction.toNat.toU256, view.recovery, view.modules]⟩
  | .values => ⟨P.values, [P.valueArray, view.values.below]⟩
  | .valueArray => ⟨P.valueArray, [P.valueInner]⟩
  | .otherValues => ⟨P.otherValues, [view.otherValues.inactive, view.otherValues.rest]⟩
  | .internal => ⟨P.internal, [P.internalArray, view.internal.below]⟩
  | .internalArray => ⟨P.internalArray, [P.internalInner]⟩
  | .frames => ⟨P.frames, [P.framesInner, frameBase view.frames P.prior]⟩
  | .frame => match P.frame, view.frames.top with
    | some (place, returnTo), some frame => ⟨place, [returnTo.1, frame.locals,
        frame.callerModule.toNat.toU256, frame.callerInternals.toNat.toU256]⟩
    | _, _ => ⟨(0x80 : Nat).toU256, []⟩
  | .otherFrames => ⟨P.otherFrames, [view.otherFrames.inactive, view.otherFrames.rest]⟩
  | .module => ⟨P.module, [module.globals, P.memory, module.tables, module.functions, module.extra,
      module.internals.toNat.toU256]⟩
  | .memory => ⟨P.memory, [module.size.toNat.toU256, module.maxPages.toNat.toU256, module.memory]⟩

/-- The blocks that a value stack operation leaves alone. The word at `0x60` is the length of
every uninitialized dynamic array. -/
def others (P : Places) : List Cells :=
  let frames := P.older.toList.map Saved.place ++ P.frame.toList.map Prod.fst
  ⟨(0x60 : Nat).toU256, [0]⟩ :: pointers P.internalInner P.internalItems ::
    ⟨P.framesInner, frames.length.toU256 :: frames⟩ ::
    ((P.internalItems ++ P.frame.toList.map Prod.snd).map Held.cells ++
      P.older.toList.flatMap Saved.cells)

/-- Read-only blocks for this part of a step. -/
def fixed (P : Places) : List Cells :=
  pointers P.valueInner P.valueItems :: (P.valueItems.map Held.cells ++ P.others)

/-- A sign extension or reinterpretation can write to the top value once popped. The fresh
pointer array then lies above every original value. -/
def TopApart (P : Places) (more : List Cells) : Prop :=
  ∀ first tail, P.valueItems = first :: tail →
    ∀ b ∈ tail.map Held.cells ++ P.others ++ more, (Held.cells first).Apart b

/-- The places have the values that the view shows. -/
structure Show (P : Places) (view : View) : Prop where
  values : P.valueItems.map Prod.snd = view.values.shown
  internal : P.internalItems.map Prod.snd = view.internal.shown
  frame : P.frame.map (·.2.2) = view.frames.top.map RawFrame.returnTo
  prior : ShowsPrior view.frames P.prior

end Places

/-- The machine at `mach` and the module at `mod` are in the memory, below the free pointer `fp`,
and so are the blocks of `more`, which are fixed too. -/
def Machinery (mach mod : U256) (status : Nat) (view : View) (module : ModuleView)
    (more : List Cells) (fp : U256) (m : Jaune.Memory) (prior : Option Prior := none) : Prop :=
  ∃ P : Places, P.machine = mach ∧ P.module = mod ∧ P.prior = prior ∧ P.Show view ∧
    Heap m fp (P.own status view module) (P.fixed ++ more)

end Blanc.Nitro.Deployed

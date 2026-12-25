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

/-- Reading the last entry, as `pop` and `peek` do, returns the first value of the model. -/
theorem pointers_last {p : U256} {item : Held} {tail : List Held} {m : Jaune.Memory}
    (stored : (pointers p (item :: tail)).In m) :
    m.wordAt (p.toNat + 32 * (tail.length + 1)) = item.1 := by
  apply stored (tail.length + 1)
  change ((List.map Prod.fst (item :: tail)).reverse)[tail.length]? = some item.1
  rw [List.map_cons, List.reverse_cons]
  have atEnd := List.getElem?_concat_length (l := (tail.map Prod.fst).reverse) (a := item.1)
  rwa [List.length_reverse, List.length_map] at atEnd

/-- A push copies the old pointers in order and appends one pointer at the end. -/
theorem pointers_push {p q : U256} {item : Held} {tail : List Held} {m m' : Jaune.Memory}
    (stored : (pointers p tail).In m)
    (count : m'.wordAt q.toNat = (tail.length + 1).toU256)
    (copy : ∀ i < tail.length,
      m'.wordAt (q.toNat + 32 * (i + 1)) = m.wordAt (p.toNat + 32 * (i + 1)))
    (last : m'.wordAt (q.toNat + 32 * (tail.length + 1)) = item.1) :
    (pointers q (item :: tail)).In m' := by
  refine Cells.in_cons count ?_
  intro i w at_
  rw [List.map_cons, List.reverse_cons] at at_
  by_cases before : i < tail.length
  · rw [List.getElem?_append_left (by rwa [List.length_reverse, List.length_map])] at at_
    rw [copy i before]
    exact stored (i + 1) w at_
  have limit := (List.getElem?_eq_some_iff.mp at_).1
  rw [List.length_append, List.length_reverse, List.length_map, List.length_singleton] at limit
  obtain rfl : i = tail.length := by omega
  rw [List.getElem?_append_right (by rw [List.length_reverse, List.length_map]),
    List.length_reverse, List.length_map, Nat.sub_self] at at_
  cases at_
  exact last

/-- A pop copies all the pointers except the last one. -/
theorem pointers_pop {p q : U256} {item : Held} {tail : List Held} {m m' : Jaune.Memory}
    (stored : (pointers p (item :: tail)).In m)
    (count : m'.wordAt q.toNat = tail.length.toU256)
    (copy : ∀ i < tail.length,
      m'.wordAt (q.toNat + 32 * (i + 1)) = m.wordAt (p.toNat + 32 * (i + 1))) :
    (pointers q tail).In m' := by
  refine Cells.in_cons count ?_
  intro i w at_
  have before := (List.getElem?_eq_some_iff.mp at_).1
  rw [List.length_reverse, List.length_map] at before
  rw [copy i before]
  apply stored (i + 1)
  change ((List.map Prod.fst (item :: tail)).reverse)[i]? = some w
  rw [List.map_cons, List.reverse_cons, List.getElem?_append_left (by
    rwa [List.length_reverse, List.length_map])]
  exact at_

namespace Places

/-- A heap with explicit witnesses for the addresses. -/
structure Holds (P : Places) (status : Nat) (view : View) (module : ModuleView)
    (more : List Cells) (fp : U256) (m : Jaune.Memory) : Prop where
  shown : P.Show view
  heap : Heap m fp (P.own status view module) (P.fixed ++ more)

variable {P : Places} {status : Nat} {view : View} {module : ModuleView}
  {more : List Cells} {fp fp' : U256} {m m' : Jaune.Memory}

theorem Holds.machinery (h : P.Holds status view module more fp m) :
    Machinery P.machine P.module status view module more fp m P.prior :=
  ⟨P, rfl, rfl, rfl, h.shown, h.heap⟩

/-- The pointer buffer, with the length followed by the pointers in array order. -/
theorem Holds.pointers_in (h : P.Holds status view module more fp m) :
    (pointers P.valueInner P.valueItems).In m :=
  h.heap.fixed_in _ (List.mem_append_left _ List.mem_cons_self)

/-- The allocation of a value leaves the machine in place, with the new value available. -/
theorem Holds.allocate (h : P.Holds status view module more fp m) (item : Held)
    (free : m'.wordAt 0x40 = fp') (kept : m'.AgreeOn 0x60 fp.toNat m)
    (fresh : (Held.cells item).Fresh fp fp') (value : (Held.cells item).In m') :
    P.Holds status view module (Held.cells item :: more) fp' m' := by
  have le : fp.toNat ≤ fp'.toNat :=
    fresh.low.trans ((Nat.le_add_right _ _).trans fresh.high)
  refine ⟨h.shown, h.heap.grow free le kept ?_⟩
  intro b member
  rcases List.mem_append.mp member with old | extra
  · exact .inl (List.mem_append_left _ old)
  rcases List.mem_cons.mp extra with rfl | old
  · exact .inr ⟨value, fresh⟩
  · exact .inl (List.mem_append_right _ old)

/-- Writing a new machine status leaves every other field alone. -/
theorem Holds.setStatus (h : P.Holds status view module more fp m) (next : Nat) :
    P.Holds next view module more fp (m.write P.machine.toNat next.toU256.toBytes) := by
  refine ⟨h.shown, h.heap.store .machine 0 next.toU256 (show 0 < 12 by decide) ?_ rfl rfl⟩
  intro j other
  cases j <;> first | exact (other rfl).elim | rfl

/-- The three stores of `MachineLib.setPcFromData` in Prover0, in program order. -/
theorem Holds.setPc (h : P.Holds status view module more fp m) (pc : ProgramCounter) :
    P.Holds status {view with pc} module more fp
      (((m.write (P.machine.toNat + 0x120) pc.instruction.toNat.toU256.toBytes).write
        (P.machine.toNat + 0x100) pc.function.toNat.toU256.toBytes).write
          (P.machine.toNat + 0xe0) pc.module.toNat.toU256.toBytes) := by
  let v₁ : View := {view with pc := {view.pc with instruction := pc.instruction}}
  let v₂ : View := {view with pc := {pc with module := view.pc.module}}
  have first := h.heap.store (own' := P.own status v₁ module) .machine 9
    pc.instruction.toNat.toU256 (show 9 < 12 by decide) (by
      intro j other
      cases j <;> first | exact (other rfl).elim | rfl) rfl rfl
  have second := first.store (own' := P.own status v₂ module) .machine 8
    pc.function.toNat.toU256 (show 8 < 12 by decide) (by
      intro j other
      cases j <;> first | exact (other rfl).elim | rfl) rfl rfl
  refine ⟨⟨h.shown.values, h.shown.internal, h.shown.frame, h.shown.prior⟩,
    second.store .machine 7 pc.module.toNat.toU256 (show 7 < 12 by decide) ?_ rfl rfl⟩
  intro j other
  cases j <;> first | exact (other rfl).elim | rfl

/-- The effect of `ValueArrayLib` on the array of pointers, including the free pointer and the
frame for all earlier allocations except the one word that points at this array. -/
structure Replaced (P : Places) (items : List Held) (inner fp fp' : U256)
    (m m' : Jaune.Memory) : Prop where
  free : m'.wordAt 0x40 = fp'
  fresh : (pointers inner items).Fresh fp fp'
  kept : ∀ j, 0x60 ≤ j → j < fp.toNat →
    j < P.valueArray.toNat ∨ P.valueArray.toNat + 32 ≤ j → m'.byteAt j = m.byteAt j
  pointer : m'.wordAt P.valueArray.toNat = inner
  array : (pointers inner items).In m'

/-- Transfer the stack when the value pointers are copied into a fresh array. This permits
duplicating an existing value and keeping popped values live for later instructions. -/
theorem Holds.replace (h : P.Holds status view module more fp m)
    {inner : U256} {items : List Held} {extra : List Cells}
    (replaced : P.Replaced items inner fp fp' m m')
    (preserved : items.map Held.cells ++ extra ⊆ P.fixed ++ more) :
    Holds {P with valueItems := items, valueInner := inner} status
      {view with values := {view.values with shown := items.map Prod.snd}} module extra fp' m' := by
  have le : fp.toNat ≤ fp'.toNat :=
    replaced.fresh.low.trans ((Nat.le_add_right _ _).trans replaced.fresh.high)
  refine ⟨⟨rfl, h.shown.internal, h.shown.frame, h.shown.prior⟩,
    h.heap.write .valueArray replaced.free le replaced.kept ?_ ?_ rfl rfl ?_⟩
  · intro j other
    cases j <;> first | exact (other rfl).elim | rfl
  · exact Cells.in_cons replaced.pointer fun _ _ absent => by cases absent
  · intro b member
    rcases List.mem_append.mp member with main | old
    · rcases List.mem_cons.mp main with rfl | rest
      · exact .inr ⟨replaced.array, replaced.fresh⟩
      rcases List.mem_append.mp rest with fromItems | fromOthers
      · exact .inl (preserved (List.mem_append_left _ fromItems))
      · exact .inl (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_right _ fromOthers)))
    · exact .inl (preserved (List.mem_append_right _ old))

/-- Push a new or already shared value. The pointer to its block may also remain in `more`. -/
theorem Holds.push (h : P.Holds status view module more fp m) (item : Held)
    {inner : U256} (present : Held.cells item ∈ P.fixed ++ more)
    (replaced : P.Replaced (item :: P.valueItems) inner fp fp' m m') :
    Holds {P with valueItems := item :: P.valueItems, valueInner := inner} status
      {view with values := {view.values with shown := item.2 :: view.values.shown}} module more fp' m' := by
  rw [← h.shown.values]
  refine h.replace replaced ?_
  intro b member
  rcases List.mem_append.mp member with main | old
  · rcases List.mem_cons.mp main with rfl | rest
    · exact present
    · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_left _ rest))
  · exact List.mem_append_right _ old

/-- Pop the last pointer in memory, leaving its value available in `more`. -/
theorem Holds.pop (h : P.Holds status view module more fp m)
    {item : Held} {tail : List Held} {inner : U256} (top : P.valueItems = item :: tail)
    (replaced : P.Replaced tail inner fp fp' m m') :
    m.wordAt (P.valueInner.toNat + 32 * (tail.length + 1)) = item.1 ∧
    view.values.shown = item.2 :: tail.map Prod.snd ∧
    Holds {P with valueItems := tail, valueInner := inner} status
      {view with values := {view.values with shown := tail.map Prod.snd}} module
        (Held.cells item :: more) fp' m' := by
  have stored := h.pointers_in
  rw [top] at stored
  refine ⟨pointers_last stored, by rw [← h.shown.values, top, List.map_cons], h.replace replaced ?_⟩
  intro b member
  rw [fixed, top, List.map_cons]
  rcases List.mem_append.mp member with kept | extra
  · exact List.mem_append_left _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_cons_of_mem _ kept)))
  rcases List.mem_cons.mp extra with rfl | old
  · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_left _ List.mem_cons_self))
  · exact List.mem_append_right _ old

/-- A popped, unaliased input value remains separate from all retained values, including the
new array of pointers. Thus a sign extension or reinterpretation may overwrite it. -/
theorem Holds.popApart (h : P.Holds status view module more fp m)
    {item : Held} {tail : List Held} {inner : U256} (top : P.valueItems = item :: tail)
    (apart : P.TopApart more) (replaced : P.Replaced tail inner fp fp' m m') :
    ∀ b ∈ (Places.fixed {P with valueItems := tail, valueInner := inner}) ++ more,
      (Held.cells item).Apart b := by
  intro b member
  rcases List.mem_append.mp member with main | extra
  · rcases List.mem_cons.mp main with rfl | rest
    · have old : Held.cells item ∈ P.fixed ++ more := by
        rw [fixed, top, List.map_cons]
        exact List.mem_append_left _ (List.mem_cons_of_mem _
          (List.mem_append_left _ List.mem_cons_self))
      exact .inl ((h.heap.fixed_high _ old).trans replaced.fresh.low)
    · exact apart item tail top _ (List.mem_append_left _ rest)
  · exact apart item tail top _ (List.mem_append_right _ extra)

end Places

end Blanc.Nitro.Deployed

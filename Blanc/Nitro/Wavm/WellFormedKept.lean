import Blanc.Nitro.Wavm.WellFormed

/-!
# A step keeps the sizes in a machine

`Machine.wellFormed_next` and `Machine.fits_next`: every machine that a program within the limits
comes to is within them, if the modules that are added on the way are. The first is about the limits
of WebAssembly alone, the second also about the numbers of 32 bits. They are proved together:
`indices` says whether the numbers are asked about.
-/

namespace Blanc.Nitro

open Jaune

theorem Memory.length_write {memory after : Memory} {address : Nat} {bytes : Bytes}
    (h : memory.write address bytes = some after) :
    after.content.length = memory.content.length ∧ after.maxPages = memory.maxPages := by
  unfold Memory.write at h
  dsimp only at h
  split at h
  · cases h
    refine ⟨?_, rfl⟩
    simp only [List.length_append, List.length_take, List.length_drop]
    omega
  · cases h

theorem Memory.WellFormed.write {memory after : Memory} (within : memory.WellFormed)
    {address : Nat} {bytes : Bytes} (h : memory.write address bytes = some after) :
    after.WellFormed := by
  obtain ⟨length, max⟩ := Memory.length_write h
  unfold Memory.WellFormed Memory.pages at within ⊢
  rwa [length, max]

/--
A module within the limits.
-/
structure Module.Fits (indices : Prop) (module : Module) : Prop extends module.WellFormed where
  /-- The numbers. -/
  numbers : indices → module.IndicesFit

/-- A module stays within the limits if its memory is changed and stays so. -/
theorem Module.Fits.withMemory {indices : Prop} {module : Module} (h : module.Fits indices)
    {memory : Memory} (within : memory.WellFormed) : { module with memory }.Fits indices :=
  ⟨{ h with memory := within }, fun asked => { h.numbers asked with }⟩

/--
The local variables of a thread's frames have numbers of 32 bits.
-/
def Thread.Fits (indices : Prop) (thread : Thread) : Prop :=
  ∀ frame ∈ thread.frames, indices → frame.locals.length < 2 ^ 32

/--
A running machine within the limits.
-/
def Running.Fits (indices : Prop) (state : Running) : Prop :=
  ((indices → state.modules.length ≤ 2 ^ 32) ∧ ∀ module ∈ state.modules, module.Fits indices) ∧
    ∀ thread ∈ state.main :: state.cothreads, thread.Fits indices

theorem Running.fits_iff {indices : Prop} {state : Running} :
    state.Fits indices ↔
      (Machine.running state).WellFormed ∧ (indices → (Machine.running state).IndicesFit) :=
  ⟨fun h => ⟨fun m hm => (h.1.2 m hm).toWellFormed, fun asked =>
    ⟨⟨h.1.1 asked, fun m hm => (h.1.2 m hm).numbers asked⟩, fun t ht f hf => h.2 t ht f hf asked⟩⟩,
    fun h => ⟨⟨fun asked => (h.2 asked).1.1, fun m hm => ⟨h.1 m hm, fun asked =>
      (h.2 asked).1.2 m hm⟩⟩, fun t ht f hf asked => (h.2 asked).2 t ht f hf⟩⟩

namespace Running.Fits

variable {indices : Prop} {state : Running}

theorem module_mem (h : state.Fits indices) {m : Module} (hm : m ∈ state.modules) :
    m.Fits indices := h.1.2 m hm

theorem main (h : state.Fits indices) : state.main.Fits indices := h.2 _ List.mem_cons_self

theorem cothread (h : state.Fits indices) {t : Thread} (ht : t ∈ state.cothreads) :
    t.Fits indices :=
  h.2 _ (List.mem_cons_of_mem _ ht)

theorem active (h : state.Fits indices) : state.active.Fits indices := by
  unfold Running.active
  split
  · exact h.main
  · have head : ∀ threads : List Thread, (∀ t ∈ threads, t.Fits indices) →
        (threads.headD state.main).Fits indices := by
      rintro (_ | ⟨newest, others⟩) all
      · exact h.main
      · exact all newest List.mem_cons_self
    exact head _ fun _ => h.cothread

end Running.Fits

namespace Execution

/--
From a machine within the limits, `action` leaves a machine within them, and what it gives satisfies
`good`.
-/
def Keeps (indices : Prop) {α : Type} (action : Execution α) (good : α → Prop) : Prop :=
  ∀ before, before.Fits indices → ∀ result after, action.run before = some (result, after) →
    after.Fits indices ∧ ∀ x, result = .ok x → good x

variable {indices : Prop} {α β : Type} {good : α → Prop} {good' : β → Prop}

theorem keeps_pure {x : α} (h : good x) : Keeps indices (pure x) good := by
  rintro before within _ _ ⟨⟩
  exact ⟨within, by rintro _ ⟨⟩; exact h⟩

theorem keeps_throw {e : Halt} : Keeps indices (throw e : Execution α) good := by
  rintro before within _ _ ⟨⟩
  exact ⟨within, by rintro _ ⟨⟩⟩

theorem keeps_fail : Keeps indices (fail : Execution α) good := keeps_throw

theorem keeps_invalid : Keeps indices (invalid : Execution α) good := by
  rintro before within _ _ ⟨⟩

theorem keeps_get : Keeps indices get (Running.Fits indices) := by
  rintro before within _ _ ⟨⟩
  exact ⟨within, by rintro _ ⟨⟩; exact within⟩

theorem keeps_set {state : Running} (h : state.Fits indices) :
    Keeps indices (set state : Execution Unit) fun _ => True := by
  rintro before - _ _ ⟨⟩
  exact ⟨h, fun _ _ => trivial⟩

theorem keeps_bind {action : Execution α} {next : α → Execution β}
    (first : Keeps indices action good) (rest : ∀ x, good x → Keeps indices (next x) good') :
    Keeps indices (action >>= next) good' := by
  intro before within result after ran
  change (action.run before >>= fun p => _) = _ at ran
  rcases hr : action.run before with _ | ⟨r, middle⟩ <;> rw [hr] at ran
  · cases ran
  · obtain ⟨kept, holds⟩ := first before within r middle hr
    cases r with
    | ok x => exact rest x (holds x rfl) middle kept result after ran
    | error e =>
      cases ran
      exact ⟨kept, by rintro _ ⟨⟩⟩

theorem Keeps.mono {action : Execution α} {weaker : α → Prop} (h : Keeps indices action good)
    (le : ∀ x, good x → weaker x) : Keeps indices action weaker :=
  fun before within result after ran =>
    let ⟨kept, holds⟩ := h before within result after ran
    ⟨kept, fun x hx => le x (holds x hx)⟩

theorem keeps_orFail {x : Option α} (h : ∀ y, x = some y → good y) :
    Keeps indices (orFail x) good := by
  cases x with
  | none => exact keeps_fail
  | some y => exact keeps_pure (h y rfl)

theorem keeps_orInvalid {x : Option α} (h : ∀ y, x = some y → good y) :
    Keeps indices (orInvalid x) good := by
  cases x with
  | none => exact keeps_invalid
  | some y => exact keeps_pure (h y rfl)

theorem keeps_thread : Keeps indices thread (Thread.Fits indices) :=
  keeps_bind keeps_get fun _ within => keeps_pure within.active

theorem keeps_setThread {changed : Thread} (h : changed.Fits indices) :
    Keeps indices (setThread changed) fun _ => True := by
  refine keeps_bind keeps_get fun state within => ?_
  split
  · refine keeps_set ⟨within.1, fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h
    · exact within.cothread ht
  · refine keeps_set ⟨within.1, fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact within.main
    · rcases List.mem_cons.mp ht with rfl | ht
      · exact h
      · exact within.cothread (List.mem_of_mem_tail ht)

theorem keeps_push {value : Value} : Keeps indices (push value) fun _ => True :=
  keeps_bind keeps_thread fun _ h => keeps_setThread h

theorem keeps_pop : Keeps indices pop fun _ => True := by
  refine keeps_bind keeps_thread fun t h => ?_
  split
  · exact keeps_invalid
  · exact keeps_bind (keeps_setThread h) fun _ _ => keeps_pure trivial

theorem keeps_popInteger {width : Width} : Keeps indices (popInteger width) fun _ => True := by
  cases width <;>
  · refine keeps_bind keeps_pop fun v _ => ?_
    split
    · exact keeps_pure trivial
    · exact keeps_invalid

theorem keeps_pushInteger {width : Width} {x : BitVec width.bits} :
    Keeps indices (pushInteger width x) fun _ => True := by
  cases width <;> exact keeps_push

theorem keeps_frame : Keeps indices frame fun f => indices → f.locals.length < 2 ^ 32 :=
  keeps_bind keeps_thread fun _ h => keeps_orInvalid fun f hf => h f (List.mem_of_mem_head? hf)

theorem keeps_module : Keeps indices module (Module.Fits indices) :=
  keeps_bind keeps_get fun _ within =>
    keeps_orInvalid fun _ hm => within.module_mem (List.mem_of_getElem? hm)

theorem keeps_setModule {changed : Module} (h : changed.Fits indices) :
    Keeps indices (setModule changed) fun _ => True := by
  refine keeps_bind keeps_get fun s within => keeps_set ⟨⟨?_, fun m hm => ?_⟩, within.2⟩
  · exact fun asked => List.length_set.trans_le (within.1.1 asked)
  · rcases List.mem_or_eq_of_mem_set hm with hm | rfl
    · exact within.module_mem hm
    · exact h

theorem keeps_goTo {pc : ProgramCounter} : Keeps indices (goTo pc) fun _ => True :=
  keeps_bind keeps_get fun _ within => keeps_set within

theorem keeps_addIndex {a b : Index} : Keeps indices (addIndex a b) fun _ => True := by
  unfold addIndex
  split
  · exact keeps_pure trivial
  · exact keeps_invalid

theorem keeps_pushCall {caller internals : Index} :
    Keeps indices (pushCall caller internals) fun _ => True :=
  keeps_bind keeps_get fun _ _ => keeps_bind keeps_push fun _ _ => keeps_bind keeps_push fun _ _ =>
    keeps_push

theorem keeps_callForCaller {number function : Index} :
    Keeps indices (callForCaller number function) fun _ => True :=
  keeps_bind keeps_frame fun _ _ => keeps_bind keeps_pushCall fun _ _ => keeps_goTo

theorem keeps_deliver {address : Nat} {piece : Bytes} :
    Keeps indices (deliver address piece) fun _ => True := by
  refine keeps_bind keeps_module fun m hm => ?_
  refine keeps_bind (keeps_orFail (good := Memory.WellFormed) fun _ h => hm.memory.write h)
    fun _ h => ?_
  exact keeps_bind (keeps_setModule (hm.withMemory h)) fun _ _ => keeps_push

end Execution

/--
The modules that a supply adds are within the limits.
-/
def Supply.Fits (indices : Prop) : Supply → Prop
  | .module linked => linked.Fits indices
  | _ => True

theorem Supply.fits_of {indices : Prop} : {supply : Supply} →
    (∀ m, supply = .module m → m.Fits indices) → supply.Fits indices
  | .module m, h => h m rfl
  | .nothing, _ | .preimage _, _ | .message .., _ => trivial

open Execution

/--
An instruction from a program within the limits keeps the machine within them.
-/
theorem Instruction.keeps {indices : Prop} {setting : Setting} {supply : Supply}
    (supplied : supply.Fits indices) {instruction : Instruction}
    (locals : indices → ∀ types, instruction = .init_frame types → types.length < 2 ^ 32) :
    Keeps indices (instruction.execute setting supply) fun _ => True := by
  cases instruction with
  | unreachable => exact keeps_fail
  | nop => exact keeps_pure trivial
  | «return» =>
    refine keeps_bind keeps_thread fun t h => ?_
    split
    · exact keeps_invalid
    · rename_i innermost outer frames
      refine keeps_bind (keeps_setThread fun f hf => h f (frames ▸ List.mem_cons_of_mem _ hf))
        fun _ _ => ?_
      split
      · exact keeps_goTo
      · exact keeps_fail
      · exact keeps_invalid
  | call function => exact keeps_bind keeps_get fun _ _ => keeps_callForCaller
  | call_indirect number type =>
    refine keeps_bind keeps_popInteger fun _ _ => keeps_bind keeps_module fun _ _ =>
      keeps_bind (keeps_orInvalid (good := fun _ => True) fun _ _ => trivial) fun _ _ =>
      keeps_bind (keeps_orFail (good := fun _ => True) fun _ _ => trivial) fun element _ => ?_
    split
    · dsimp only
      split
      · exact keeps_bind (good := fun _ => True) keeps_fail fun _ _ =>
          keeps_bind keeps_get fun _ _ => keeps_callForCaller
      · exact keeps_bind keeps_get fun _ _ => keeps_callForCaller
    · dsimp only
      split
      · exact keeps_bind (good := fun _ => True) keeps_fail fun _ _ => keeps_fail
      · exact keeps_fail
    · dsimp only
      split
      · exact keeps_bind (good := fun _ => True) keeps_fail fun _ _ => keeps_invalid
      · exact keeps_invalid
  | local_get index =>
    exact keeps_bind keeps_frame fun _ _ =>
      keeps_bind (keeps_orInvalid (good := fun _ => True) fun _ _ => trivial) fun _ _ => keeps_push
  | local_set index =>
    refine keeps_bind keeps_pop fun value _ => keeps_bind keeps_thread fun t h => ?_
    split
    · exact keeps_invalid
    · rename_i innermost outer frames
      have rest : Keeps indices (setThread { t with frames :=
          { innermost with locals := innermost.locals.set index.toNat value } :: outer })
          fun _ => True := by
        refine keeps_setThread fun f hf => ?_
        rcases List.mem_cons.mp hf with rfl | hf
        · exact fun asked =>
            List.length_set.trans_lt (h innermost (frames ▸ List.mem_cons_self) asked)
        · exact h f (frames ▸ List.mem_cons_of_mem _ hf)
      split
      · exact keeps_bind (good := fun _ => True) keeps_invalid fun _ _ => rest
      · exact rest
  | global_get index =>
    exact keeps_bind keeps_module fun _ _ =>
      keeps_bind (keeps_orInvalid (good := fun _ => True) fun _ _ => trivial) fun _ _ => keeps_push
  | global_set index =>
    refine keeps_bind keeps_pop fun value _ => keeps_bind keeps_module fun m h => ?_
    have rest : Keeps indices (setModule { m with globals := m.globals.set index.toNat value })
        fun _ => True :=
      keeps_setModule { h with numbers := fun asked =>
        { h.numbers asked with
          globalCount := List.length_set.trans_lt (h.numbers asked).globalCount } }
    split
    · exact keeps_bind (good := fun _ => True) keeps_invalid fun _ _ => rest
    · exact rest
  | load operation offset =>
    exact keeps_bind keeps_popInteger fun _ _ => keeps_bind keeps_module fun _ _ =>
      keeps_bind (keeps_orFail (good := fun _ => True) fun _ _ => trivial) fun _ _ => keeps_push
  | store operation offset =>
    exact keeps_bind keeps_pop fun _ _ =>
      keeps_bind (keeps_orInvalid (good := fun _ => True) fun _ _ => trivial) fun _ _ =>
      keeps_bind keeps_popInteger fun _ _ => keeps_bind keeps_module fun _ h =>
      keeps_bind (keeps_orFail (good := Memory.WellFormed) fun _ hw => h.memory.write hw)
        fun _ hm => keeps_setModule (h.withMemory hm)
  | memory_size => exact keeps_bind keeps_module fun _ _ => keeps_push
  | memory_grow =>
    refine keeps_bind keeps_popInteger fun added _ => keeps_bind keeps_module fun m h => ?_
    dsimp only
    split
    · rename_i fits
      refine keeps_bind (keeps_setModule (h.withMemory ?_)) fun _ _ => keeps_push
      obtain ⟨⟨k, hk⟩, pages, max⟩ := h.memory
      have length : (m.memory.content ++
          List.replicate (BitVec.toNat added * pageSize) 0).length =
          pageSize * (k + BitVec.toNat added) := by
        rw [List.length_append, List.length_replicate, hk, Nat.mul_add, Nat.mul_comm pageSize
          (BitVec.toNat added)]
      refine ⟨⟨_, length⟩, ?_, max⟩
      unfold Memory.pages at fits ⊢
      rw [length, Nat.mul_div_cancel_left _ (by decide)]
      rwa [hk, Nat.mul_div_cancel_left _ (by decide)] at fits
    · exact keeps_push
  | drop => exact keeps_bind keeps_pop fun _ _ => keeps_pure trivial
  | select =>
    exact keeps_bind keeps_popInteger fun _ _ => keeps_bind keeps_pop fun _ _ =>
      keeps_bind keeps_pop fun _ _ => keeps_push
  | i32_const x => exact keeps_push
  | i64_const x => exact keeps_push
  | f32_const x => exact keeps_push
  | f64_const x => exact keeps_push
  | eqz width => exact keeps_bind keeps_popInteger fun _ _ => keeps_push
  | compare width operation =>
    exact keeps_bind keeps_popInteger fun _ _ => keeps_bind keeps_popInteger fun _ _ => keeps_push
  | count width operation => exact keeps_bind keeps_popInteger fun _ _ => keeps_pushInteger
  | compute width operation =>
    exact keeps_bind keeps_popInteger fun _ _ => keeps_bind keeps_popInteger fun _ _ =>
      keeps_bind (keeps_orFail (good := fun _ => True) fun _ _ => trivial) fun _ _ =>
        keeps_pushInteger
  | convert operation =>
    exact keeps_bind keeps_pop fun _ _ =>
      keeps_bind (keeps_orInvalid (good := fun _ => True) fun _ _ => trivial) fun _ _ => keeps_push
  | init_frame types =>
    refine keeps_bind keeps_popInteger fun _ _ => keeps_bind keeps_popInteger fun _ _ =>
      keeps_bind keeps_pop fun _ _ => keeps_bind keeps_thread fun t h => ?_
    refine keeps_setThread fun f hf => ?_
    rcases List.mem_cons.mp hf with rfl | hf
    · exact fun asked => List.length_map (f := ValueType.initial) ▸ locals asked types rfl
    · exact h f hf
  | jump target => exact keeps_bind keeps_get fun _ _ => keeps_goTo
  | jump_if target =>
    refine keeps_bind keeps_popInteger fun _ _ => ?_
    split
    · exact keeps_bind keeps_get fun _ _ => keeps_goTo
    · exact keeps_pure trivial
  | move_to_internal =>
    exact keeps_bind keeps_pop fun _ _ =>
      keeps_bind keeps_get fun _ within => keeps_set within
  | move_from_internal =>
    refine keeps_bind keeps_get fun s within => ?_
    split
    · exact keeps_invalid
    · exact keeps_bind (keeps_set within) fun _ _ => keeps_push
  | dup => exact keeps_bind keeps_pop fun _ _ => keeps_bind keeps_push fun _ _ => keeps_push
  | cross_module_call number function =>
    exact keeps_bind keeps_get fun _ _ => keeps_bind keeps_module fun _ _ =>
      keeps_bind keeps_pushCall fun _ _ => keeps_goTo
  | cross_module_forward number function => exact keeps_callForCaller
  | cross_module_internal_call number =>
    exact keeps_bind keeps_popInteger fun _ _ => keeps_bind keeps_get fun _ _ =>
      keeps_bind (keeps_orInvalid (good := fun _ => True) fun _ _ => trivial) fun _ _ =>
      keeps_bind keeps_get fun _ _ => keeps_bind keeps_module fun _ _ =>
      keeps_bind keeps_pushCall fun _ _ => keeps_bind keeps_addIndex fun _ _ => keeps_goTo
  | caller_module_internal_call number =>
    refine keeps_bind keeps_get fun _ _ => keeps_bind keeps_module fun _ _ =>
      keeps_bind keeps_pushCall fun _ _ => keeps_bind keeps_frame fun _ _ => ?_
    split
    · exact keeps_bind (good := fun _ => True) keeps_fail fun _ _ =>
        keeps_bind keeps_addIndex fun _ _ => keeps_goTo
    · exact keeps_bind keeps_addIndex fun _ _ => keeps_goTo
  | get_global_state_bytes32 =>
    refine keeps_bind keeps_popInteger fun address _ => keeps_bind keeps_popInteger fun _ _ =>
      keeps_bind keeps_get fun _ _ => ?_
    have rest : ∀ value : Hash32, Keeps indices (do
        let current ← module
        let _ ← orFail (current.memory.readWord address.toNat)
        let memory ← orFail (current.memory.write address.toNat value.toBytes)
        setModule { current with memory }) fun _ => True := fun value =>
      keeps_bind keeps_module fun _ h =>
        keeps_bind (keeps_orFail (good := fun _ => True) fun _ _ => trivial) fun _ _ =>
        keeps_bind (keeps_orFail (good := Memory.WellFormed) fun _ hw => h.memory.write hw)
          fun _ hm => keeps_setModule (h.withMemory hm)
    dsimp only
    split
    · exact keeps_bind (keeps_pure (good := fun _ => True) trivial) fun _ _ => rest _
    · exact keeps_bind (keeps_pure (good := fun _ => True) trivial) fun _ _ => rest _
    · exact keeps_bind (good := fun _ => True) keeps_fail fun _ _ => rest _
  | set_global_state_bytes32 =>
    refine keeps_bind keeps_popInteger fun _ _ => keeps_bind keeps_popInteger fun _ _ =>
      keeps_bind keeps_module fun _ _ =>
      keeps_bind (keeps_orFail (good := fun _ => True) fun _ _ => trivial) fun _ _ =>
      keeps_bind keeps_get fun s within => ?_
    split
    · exact keeps_set within
    · exact keeps_set within
    · exact keeps_fail
  | get_global_state_u64 =>
    refine keeps_bind keeps_popInteger fun _ _ => keeps_bind keeps_get fun s within => ?_
    dsimp only
    split
    · exact keeps_push
    · exact keeps_push
    · exact keeps_fail
  | set_global_state_u64 =>
    refine keeps_bind keeps_popInteger fun _ _ => keeps_bind keeps_popInteger fun _ _ =>
      keeps_bind keeps_get fun s within => ?_
    split
    · exact keeps_set within
    · exact keeps_set within
    · exact keeps_fail
  | read_preimage kind =>
    refine keeps_bind keeps_popInteger fun offset _ =>
      keeps_bind keeps_popInteger fun address _ => ?_
    have hash : ∀ {next : Bytes → Execution Unit}, (∀ x, Keeps indices (next x) fun _ => True) →
        Keeps indices (do next (← orFail ((← module).memory.readWord address.toNat)))
          fun _ => True :=
      fun h => keeps_bind keeps_module fun _ _ =>
        keeps_bind (keeps_orFail (good := fun _ => True) fun _ _ => trivial) fun x _ => h x
    split
    · rename_i content
      have rest := @hash (fun hash => do
          if kind.admits setting hash content = false then invalid
          deliver address.toNat (content.extract offset.toNat (offset.toNat + 32))) fun x => by
        dsimp only
        split
        · exact keeps_bind (good := fun _ => True) keeps_invalid fun _ _ => keeps_deliver
        · exact keeps_deliver
      dsimp only
      split
      · exact keeps_bind (good := fun _ => True) keeps_fail fun _ _ => rest
      · exact rest
    · have rest := @hash (fun _ => invalid) fun _ => keeps_invalid
      dsimp only
      split
      · exact keeps_bind (good := fun _ => True) keeps_fail fun _ _ => rest
      · exact rest
  | halt_and_set_finished => exact keeps_throw
  | unlink_module =>
    exact keeps_bind keeps_get fun s within => keeps_set
      ⟨⟨fun asked => (List.length_dropLast ▸ Nat.sub_le _ _ :
          s.modules.dropLast.length ≤ _).trans (within.1.1 asked),
        fun m hm => within.module_mem (List.mem_of_mem_dropLast hm)⟩, within.2⟩
  | link_module =>
    refine keeps_bind keeps_popInteger fun _ _ => keeps_bind keeps_module fun _ _ =>
      keeps_bind (keeps_orFail (good := fun _ => True) fun _ _ => trivial) fun hash _ => ?_
    split
    · rename_i linked
      have rest : Keeps indices (do
          let state ← get
          let count := state.modules.length
          if 2 ^ 32 ≤ count then invalid
          set { state with modules := state.modules ++ [linked] }
          push (.i32 (.ofNat 32 count))) fun _ => True := by
        refine keeps_bind keeps_get fun s within => ?_
        dsimp only
        split
        · exact keeps_bind (good := fun _ => False) keeps_invalid fun _ h => h.elim
        · rename_i room
          refine keeps_bind (keeps_set ⟨⟨?_, fun m hm => ?_⟩, within.2⟩) fun _ _ => keeps_push
          · intro
            rw [List.length_append, List.length_singleton]
            omega
          · rcases List.mem_append.mp hm with hm | hm
            · exact within.module_mem hm
            · exact List.mem_singleton.mp hm ▸ supplied
      split
      · exact keeps_bind (good := fun _ => True) keeps_invalid fun _ _ => rest
      · exact rest
    · exact keeps_invalid
  | new_cothread =>
    refine keeps_bind keeps_get fun s within => ?_
    have rest : Keeps indices (set { s with cothreads := ⟨[], []⟩ :: s.cothreads } : Execution Unit)
        fun _ => True := by
      refine keeps_set ⟨within.1, fun t ht => ?_⟩
      rcases List.mem_cons.mp ht with rfl | ht
      · exact within.main
      · rcases List.mem_cons.mp ht with rfl | ht
        · intro f hf
          cases hf
        · exact within.cothread ht
    split
    · exact keeps_bind (good := fun _ => True) keeps_fail fun _ _ => rest
    · exact rest
  | pop_cothread =>
    refine keeps_bind keeps_get fun s within => ?_
    split
    · exact keeps_bind (good := fun _ => False) keeps_fail fun _ h => h.elim
    · refine keeps_set ⟨within.1, fun t ht => ?_⟩
      rcases List.mem_cons.mp ht with rfl | ht
      · exact within.main
      · exact within.cothread (List.mem_of_mem_tail ht)
  | switch_thread offset =>
    refine keeps_bind keeps_get fun s within => ?_
    dsimp only
    split
    · split <;> exact keeps_bind (good := fun _ => False) keeps_fail fun _ h => h.elim
    · split
      · exact keeps_set within
      · exact keeps_bind keeps_addIndex fun _ _ => keeps_set within
  | read_inbox_message inbox =>
    refine keeps_bind keeps_popInteger fun offset _ => keeps_bind keeps_popInteger fun address _ =>
      keeps_bind keeps_popInteger fun index _ => ?_
    have hash : ∀ {next : Execution Unit}, Keeps indices next (fun _ => True) →
        Keeps indices (do let _ ← orFail ((← module).memory.readWord address.toNat); next)
          fun _ => True :=
      fun h => keeps_bind keeps_module fun _ _ =>
        keeps_bind (keeps_orFail (good := fun _ => True) fun _ _ => trivial) fun _ _ => h
    split
    · dsimp only
      split
      · exact keeps_bind (good := fun _ => False) keeps_fail fun _ h => h.elim
      · refine hash ?_
        split
        · exact keeps_bind (good := fun _ => False) keeps_invalid fun _ h => h.elim
        · split
          · exact keeps_bind (good := fun _ => False) keeps_invalid fun _ h => h.elim
          · split
            · exact keeps_bind (good := fun _ => False) keeps_invalid fun _ h => h.elim
            · exact keeps_deliver
    · dsimp only
      split
      · exact keeps_bind (good := fun _ => False) keeps_fail fun _ h => h.elim
      · exact hash keeps_invalid

/--
The machine that starts a program within the limits is within them.
-/
theorem Setting.start_fits {setting : Setting} (count : setting.program.length ≤ 2 ^ 32)
    (modules : ∀ m ∈ setting.program, m.WellFormed ∧ m.IndicesFit) (globalState : GlobalState) :
    (setting.start globalState).WellFormed ∧ (setting.start globalState).IndicesFit := by
  refine ⟨fun m hm => (modules m hm).1, ⟨count, fun m hm => (modules m hm).2⟩, fun t ht f hf => ?_⟩
  cases List.mem_singleton.mp ht
  cases hf

private theorem next_fits {indices : Prop} {setting : Setting} {step : Nat} {supply : Supply}
    {machine after : Machine} (fits : machine.WellFormed ∧ (indices → machine.IndicesFit))
    (start : ∀ globalState, (setting.start globalState).WellFormed ∧
      (indices → (setting.start globalState).IndicesFit))
    (supplied : supply.Fits indices) (rule : machine.next setting step supply = some after) :
    after.WellFormed ∧ (indices → after.IndicesFit) := by
  unfold Machine.next at rule
  split at rule
  · cases rule
  cases machine with
  | finished globalState =>
    dsimp only at rule
    split at rule <;> cases rule
    · exact start _
    · exact ⟨trivial, fun _ => trivial⟩
  | errored globalState =>
    cases rule
    exact ⟨trivial, fun _ => trivial⟩
  | running state =>
    have fits := Running.fits_iff.mpr fits
    obtain ⟨-, -, rule⟩ := Option.bind_eq_some_iff.mp rule
    split at rule
    · cases rule
      exact ⟨trivial, fun _ => trivial⟩
    · unfold Running.next at rule
      obtain ⟨instruction, next, rule⟩ := Option.bind_eq_some_iff.mp rule
      have locals : indices → ∀ types, instruction = .init_frame types → types.length < 2 ^ 32 := by
        rintro asked types rfl
        obtain ⟨m, hm, next⟩ := Option.bind_eq_some_iff.mp next
        obtain ⟨code, hc, next⟩ := Option.bind_eq_some_iff.mp next
        exact ((fits.module_mem (List.mem_of_getElem? hm)).numbers asked).localCount code
          (List.mem_of_getElem? hc) types (List.mem_of_getElem? next)
      have keeps := fun pc => keeps_bind (good := fun _ => True)
        (keeps_bind (keeps_addIndex (a := pc) (b := 1)) fun x _ =>
          keeps_goTo (pc := { state.pc with instruction := x }))
        fun _ _ => Instruction.keeps (setting := setting) supplied locals
      obtain ⟨⟨result, last⟩, ran, rule⟩ := Option.bind_eq_some_iff.mp rule
      have kept := (keeps _ state fits result last ran).1
      rcases result with (_ | _) | _
      · cases rule
        unfold Running.afterFailure
        split
        · exact ⟨trivial, fun _ => trivial⟩
        · exact Running.fits_iff.mp kept
      · cases rule
        exact ⟨trivial, fun _ => trivial⟩
      · cases rule
        exact Running.fits_iff.mp kept

/--
A step leaves the modules of a machine within the limits of WebAssembly, if a module that it links
is within them, and if so are the modules that a program starts with.
-/
theorem Machine.wellFormed_next {setting : Setting} {step : Nat} {supply : Supply}
    {machine after : Machine} (wellFormed : machine.WellFormed)
    (program : ∀ m ∈ setting.program, m.WellFormed)
    (linked : ∀ m, supply = .module m → m.WellFormed)
    (rule : machine.next setting step supply = some after) : after.WellFormed :=
  (next_fits (indices := False) ⟨wellFormed, False.elim⟩ (fun _ => ⟨program, False.elim⟩)
    (Supply.fits_of fun m eq => ⟨linked m eq, False.elim⟩) rule).1

/--
A step leaves a machine within both limits, if a module that it links is within them, and if so are
the modules that a program starts with.
-/
theorem Machine.fits_next {setting : Setting} {step : Nat} {supply : Supply}
    {machine after : Machine} (sizes : machine.WellFormed ∧ machine.IndicesFit)
    (count : setting.program.length ≤ 2 ^ 32)
    (program : ∀ m ∈ setting.program, m.WellFormed ∧ m.IndicesFit)
    (linked : ∀ m, supply = .module m → m.WellFormed ∧ m.IndicesFit)
    (rule : machine.next setting step supply = some after) :
    after.WellFormed ∧ after.IndicesFit := by
  have start := Setting.start_fits count program
  obtain ⟨wellFormed, indices⟩ := next_fits (indices := True) ⟨sizes.1, fun _ => sizes.2⟩
    (fun globalState => ⟨(start globalState).1, fun _ => (start globalState).2⟩)
    (Supply.fits_of fun m eq => ⟨(linked m eq).1, fun _ => (linked m eq).2⟩) rule
  exact ⟨wellFormed, indices trivial⟩

end Blanc.Nitro

import Blanc.Lift.Eval
import Blanc.NativePilot.Compiler.Eval

/-!
# A native program as a lifted one

The lifted trees `SFunc` and native code `FuncOpt` evaluate alike, so what is built for the trees,
above all the symbolic walk `sym_run`, serves native programs too. `lift` writes the routines of a
native program as trees, and `Fits.evaluates` turns an evaluation of the trees into one of the
program.

A jump of native code includes the push of its target, so the tree pushes a word before it jumps; no
rule looks at that word. Code that falls through goes on in the tree of the next routine, which costs
the one gas of the `JUMPDEST` and nothing else.

`lift` may also cut a routine. The code from a cut on is a tree of its own, and the routine jumps
there. That is 11 gas more than the program needs. It is for the place where a routine goes back to
its caller: a tree cannot be summarised past that place before the caller is known.
-/

namespace Blanc.NativePilot.Compiler

open Jaune Blanc.Lift

/-- The push of a jump target. -/
def pushTarget : NextOp := .push [0] (by decide)

/-- A jump may go to routine `j`. -/
def isTarget (rs : List RoutineOpt) (j : Nat) : Bool :=
  match rs[j]? with
  | some r => r.entryDest
  | none => false

/-- The tree `g` does what the code `f` of routine `i` does. -/
inductive Fits (rs : List RoutineOpt) (ts : List SFunc) : Nat → FuncOpt → SFunc → Prop
  | next {i : Nat} {n : NextOp} {f : FuncOpt} {g : SFunc} :
      Fits rs ts i f g → Fits rs ts i (.next n f) (.next n g)
  | last {i : Nat} {l : HaltOp} : Fits rs ts i (.last l) (.last l)
  | jumpIf {i j : Nat} {f : FuncOpt} {g : SFunc} : isTarget rs j = true → Fits rs ts i f g →
      Fits rs ts i (.jumpIf j f) (.next pushTarget (.branchTo g j))
  | call {i j : Nat} : isTarget rs j = true →
      Fits rs ts i (.call j) (.next pushTarget (.jump j))
  | fallthrough {i : Nat} {r : RoutineOpt} {g : SFunc} : rs[i + 1]? = some r →
      Fits rs ts (i + 1) r.body g → Fits rs ts i .fallthrough (.dest g)
  | cut {i k : Nat} {f : FuncOpt} {g : SFunc} : ts[k]? = some g → Fits rs ts i f g →
      Fits rs ts i f (.next pushTarget (.jump k))

/-- The trees `ts` do what the routines `rs` do. There may be more trees, for the cuts. -/
def FitsAll (rs : List RoutineOpt) (ts : List SFunc) : Prop :=
  ∀ (j : Nat) (r : RoutineOpt), rs[j]? = some r →
    ∃ g, ts[j]? = some (.dest g) ∧ Fits rs ts j r.body g

/-! ## The check -/

/-- `fits` below, where `enter` goes on into another routine or past a cut. -/
def fitsIn (rs : List RoutineOpt) (ts : List SFunc) (enter : Nat → FuncOpt → SFunc → Bool)
    (i : Nat) : FuncOpt → SFunc → Bool
  | .last l, .last l' => decide (l = l')
  | .next n f, .next m (.jump k) =>
    decide (m = pushTarget) && (ts[k]?.elim false fun g => enter i (.next n f) g)
  | .next n f, .next m g => decide (n = m) && fitsIn rs ts enter i f g
  | .jumpIf j f, .next m (.branchTo g k) =>
    decide (m = pushTarget) && (Nat.beq j k && (isTarget rs j && fitsIn rs ts enter i f g))
  | .jumpIf j f, .next m (.jump k) =>
    decide (m = pushTarget) && (ts[k]?.elim false fun g => enter i (.jumpIf j f) g)
  | .call j, .next m (.jump k) => decide (m = pushTarget) && (Nat.beq j k && isTarget rs j)
  | .fallthrough, .dest g => rs[i + 1]?.elim false fun r => enter (i + 1) r.body g
  | _, _ => false

/-- Whether `g` fits the code `f` of routine `i`, over at most `n` falls and cuts. -/
def fits (rs : List RoutineOpt) (ts : List SFunc) : Nat → Nat → FuncOpt → SFunc → Bool
  | 0 => fun _ _ _ => false
  | n + 1 => fitsIn rs ts (fits rs ts n)

/-- Whether every routine has its tree. -/
def fitsAll (rs : List RoutineOpt) (ts : List SFunc) : Bool :=
  rs.zipIdx.all fun (r, j) => match ts[j]? with
    | some (.dest g) => fits rs ts 24 j r.body g
    | _ => false

private theorem elim_true {α : Type} {o : Option α} {p : α → Bool} (h : o.elim false p = true) :
    ∃ x, o = some x ∧ p x = true := by
  cases o with
  | none => cases h
  | some x => exact ⟨x, rfl, h⟩

private theorem fitsIn_sound {rs : List RoutineOpt} {ts : List SFunc}
    {enter : Nat → FuncOpt → SFunc → Bool}
    (inner : ∀ {i f g}, enter i f g = true → Fits rs ts i f g) {i : Nat} {f : FuncOpt} :
    ∀ {g : SFunc}, fitsIn rs ts enter i f g = true → Fits rs ts i f g := by
  have cut : ∀ {f : FuncOpt} {m : NextOp} {k : Nat}, (decide (m = pushTarget) &&
      (ts[k]?.elim false fun g => enter i f g)) = true →
      Fits rs ts i f (.next m (.jump k)) := by
    intro f m k h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨g, lookup, h⟩ := elim_true h
    exact .cut lookup (inner h)
  induction f with
  | last l =>
    intro g h
    cases g with
    | last l' => exact of_decide_eq_true h ▸ .last
    | _ => cases h
  | next n f ih =>
    intro g h
    cases g with
    | next m g =>
      cases g with
      | jump k => exact cut h
      | _ =>
        have h := Bool.and_eq_true_iff.mp h
        exact of_decide_eq_true h.1 ▸ .next (ih h.2)
    | _ => cases h
  | branch => intro g h; cases h
  | jumpIf j f ih =>
    intro g h
    cases g with
    | next m g =>
      cases g with
      | jump k => exact cut h
      | branchTo g k =>
        simp only [fitsIn, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at h
        obtain ⟨rfl, rfl, is, h⟩ := h
        exact .jumpIf is (ih h)
      | _ => cases h
    | _ => cases h
  | call j =>
    intro g h
    cases g with
    | next m g =>
      cases g with
      | jump k =>
        simp only [fitsIn, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at h
        obtain ⟨rfl, rfl, is⟩ := h
        exact .call is
      | _ => cases h
    | _ => cases h
  | fallthrough =>
    intro g h
    cases g with
    | dest g =>
      obtain ⟨r, lookup, h⟩ := elim_true h
      exact .fallthrough lookup (inner h)
    | _ => cases h

private theorem fits_sound {rs : List RoutineOpt} {ts : List SFunc} : ∀ {n i : Nat} {f : FuncOpt}
    {g : SFunc}, fits rs ts n i f g = true → Fits rs ts i f g
  | 0, _, _, _, h => by cases h
  | _ + 1, _, _, _, h => fitsIn_sound (fun h => fits_sound h) h

/-- What the kernel evaluates about the trees of a program. -/
theorem fitsAll_sound {rs : List RoutineOpt} {ts : List SFunc} (h : fitsAll rs ts = true) :
    FitsAll rs ts := by
  intro j r there
  have h := List.all_eq_true.mp h (r, j) (List.mem_zipIdx_iff_getElem?.mpr there)
  dsimp only at h
  split at h
  · exact ⟨_, ‹_›, fits_sound h⟩
  · cases h

/-! ## Evaluation -/

section Evaluation

variable {R : CallRule} {rs : List RoutineOpt} {ts : List SFunc} {W : World} {ctx : CallContext}

private theorem isTarget_get {j : Nat} (is : isTarget rs j = true) :
    ∃ r, rs[j]? = some r ∧ r.entryDest = true := by
  unfold isTarget at is
  split at is
  · exact ⟨_, ‹_›, is⟩
  · cases is

/-- What a rule can say of a push is what the push does. `s₀` is any state of a frame. -/
private theorem pushTarget_inv (s₀ : Frame.State) {a b : Core} {c : Nat}
    (quiet : Quiet W ctx a pushTarget c b) :
    b = { a with stack := Nat.toU256 0 :: a.stack } ∧ a.stack.length < 1024 ∧ 3 ≤ c := by
  let s : Frame.State := { s₀ with
    world := W
    machine := { s₀.machine with
      stack := a.stack, memory := a.memory, returnData := a.returnData
      gasLeft := c + b.memGas + 3 } }
  have core : a.At W s := ⟨rfl, rfl, rfl, .refl W⟩
  obtain ⟨t, step, core', left, -⟩ := quiet.forth s core (by
    change _ ≤ c + b.memGas + 3 + _
    omega)
  have step := step 0
  have room : a.stack.length < 1024 := by
    by_cases room : a.stack.length < 1024
    · exact room
    · have gas : 3 ≤ c + b.memGas + 3 := Nat.le_add_left _ _
      simp only [pushTarget, NextOp.step, Family.step, WordRow.step, NextOp.pushRow, Machine.popWords,
        Frame.State.liftMachine, Machine.chargeGas, safeSub, Machine.push, bind, Except.bind, s,
        room, Step.ofHalt, List.isEmpty_cons, Bool.not_false, Bool.true_or, Bool.false_eq_true,
        ↓reduceIte, Gas.veryLow, gas] at step
      cases step
  have moves := SymbolicPush.step_success ⟨0, ctx, s⟩ [0] (by decide)
    (Nat.le_add_left _ _) room (.inl (List.cons_ne_nil _ _))
  have same := step.symm.trans moves
  cases same
  have stack := core'.stack
  have memory := core'.memory
  have data := core'.returnData
  refine ⟨?_, room, ?_⟩
  · cases b
    exact congr (congrArg₂ Core.mk stack.symm memory.symm) data.symm
  · have same : b.memGas = a.memGas := congrArg (fun m : Memory => calculateMemoryGasCost m.size)
      (memory.symm.trans rfl)
    change c + b.memGas + 3 + a.memGas ≤ c + b.memGas + 3 - 3 + b.memGas + c at left
    omega

/-- The tree `g` goes on after the push of a target that `f` begins with. -/
private inductive Pushed (rs : List RoutineOpt) (ts : List SFunc) (i : Nat) :
    FuncOpt → SFunc → Prop
  | jumpIf {j : Nat} {f : FuncOpt} {g : SFunc} : isTarget rs j = true → Fits rs ts i f g →
      Pushed rs ts i (.jumpIf j f) (.branchTo g j)
  | call {j : Nat} : isTarget rs j = true → Pushed rs ts i (.call j) (.jump j)
  | cut {k : Nat} {f : FuncOpt} {g : SFunc} : ts[k]? = some g → Fits rs ts i f g →
      Pushed rs ts i f (.jump k)

private theorem Fits.push {i : Nat} {f : FuncOpt} {n : NextOp} {g : SFunc}
    (fits : Fits rs ts i f (.next n g)) :
    (∃ f', f = .next n f' ∧ Fits rs ts i f' g) ∨ n = pushTarget ∧ Pushed rs ts i f g := by
  cases fits with
  | next fits => exact .inl ⟨_, rfl, fits⟩
  | jumpIf is fits => exact .inr ⟨rfl, .jumpIf is fits⟩
  | call is => exact .inr ⟨rfl, .call is⟩
  | cut lookup fits => exact .inr ⟨rfl, .cut lookup fits⟩

/-- The gas of a `JUMPDEST` that a jump pays for. Without gas the code is stuck. -/
private theorem paid {i n k : Nat} {a : Core} {f : FuncOpt} {e : End} {H : List Act}
    (ev : FuncOpt.Eval R rs W ctx i a f e (n + 1 + (k - 1)) H) (free : k = 0 → e = .stuck ∧ H = []) :
    FuncOpt.Eval R rs W ctx i a f e (n + k) H := by
  cases k with
  | zero =>
    obtain ⟨rfl, rfl⟩ := free rfl
    exact .weaken (.forget ev trivial) (Nat.zero_le _) (List.Subset.refl _)
  | succ k => exact .weaken ev (by omega) (List.Subset.refl _)

private theorem evaluates_core (s₀ : Frame.State) (all : FitsAll rs ts) {a : Core} {g : SFunc} {e : End}
    {c : Nat} {H : List Act} (ev : SFunc.Eval R ts W ctx a g e c H) :
    (∀ {i f}, Fits rs ts i f g → FuncOpt.Eval R rs W ctx i a f e c H) ∧
    (∀ {i f a' d}, Pushed rs ts i f g → a = { a' with stack := d :: a'.stack } →
      a'.stack.length < 1024 → FuncOpt.Eval R rs W ctx i a' f e (3 + c) H) ∧
    (∀ {i f g'}, g = .dest g' → Fits rs ts i f g' →
      FuncOpt.Eval R rs W ctx i a f e (c - 1) H ∧ (c = 0 → e = .stuck ∧ H = [])) := by
  -- The routine that a jump goes to.
  have target : ∀ {j : Nat} {g : SFunc}, isTarget rs j = true → ts[j]? = some g →
      ∃ r g', rs[j]? = some r ∧ r.entryDest = true ∧ g = .dest g' ∧ Fits rs ts j r.body g' := by
    intro j g is lookup
    obtain ⟨r, there, header⟩ := isTarget_get is
    obtain ⟨g', lookup', fits⟩ := all j r there
    exact ⟨r, g', there, header, Option.some.inj (lookup.symm.trans lookup'), fits⟩
  induction ev with
  | next quiet _ ih =>
    refine ⟨fun fits => ?_, fun pushed => (by cases pushed), fun no => (by cases no)⟩
    rcases fits.push with ⟨f', rfl, inner⟩ | ⟨rfl, pushed⟩
    · exact .next quiet (ih.1 inner)
    · obtain ⟨same, room, cost⟩ := pushTarget_inv s₀ quiet
      exact .weaken (ih.2.1 pushed same room) (by omega) (List.Subset.refl _)
  | keccak stack quiet _ ih =>
    refine ⟨fun fits => ?_, fun pushed => (by cases pushed), fun no => (by cases no)⟩
    rcases fits.push with ⟨f', rfl, inner⟩ | ⟨no, -⟩
    · exact .keccak stack quiet (ih.1 inner)
    · cases no
  | call answer _ _ failed ih =>
    refine ⟨fun fits => ?_, fun pushed => (by cases pushed), fun no => (by cases no)⟩
    rcases fits.push with ⟨f', rfl, inner⟩ | ⟨no, -⟩
    · rcases inner.push with ⟨f', rfl, last⟩ | ⟨no, -⟩
      · exact .call answer (fun out => (failed out).1 last) (ih.1 last)
      · cases no
    · cases no
  | refused refuses _ failed =>
    refine ⟨fun fits => ?_, fun pushed => (by cases pushed), fun no => (by cases no)⟩
    rcases fits.push with ⟨f', rfl, inner⟩ | ⟨no, -⟩
    · rcases inner.push with ⟨f', rfl, last⟩ | ⟨no, -⟩
      · exact .refused refuses (fun out => (failed out).1 last)
      · cases no
    · cases no
  | pcAt | ret | callRet | callHalt | undefined | zero | succ =>
    exact ⟨fun fits => (by cases fits), fun pushed => (by cases pushed), fun no => (by cases no)⟩
  | dest _ ih =>
    refine ⟨fun fits => ?_, fun pushed => (by cases pushed), fun same fits => ?_⟩
    · cases fits with
      | fallthrough lookup fits => exact .fallthrough lookup (ih.1 fits)
    · cases same
      exact ⟨by rw [Nat.add_sub_cancel_left]; exact ih.1 fits, fun no => by omega⟩
  | toZero stack _ ih =>
    refine ⟨fun fits => (by cases fits), fun pushed same room => ?_, fun no => (by cases no)⟩
    subst same
    obtain ⟨-, below⟩ := List.cons.inj stack
    cases pushed with
    | jumpIf _ fits =>
      exact .weaken (.jumpIfZero below (by rw [below] at room; exact room) (ih.1 fits)) (by omega)
        (List.Subset.refl _)
  | toSucc nonzero lookup stack _ ih =>
    refine ⟨fun fits => (by cases fits), fun pushed same room => ?_, fun no => (by cases no)⟩
    subst same
    obtain ⟨-, below⟩ := List.cons.inj stack
    cases pushed with
    | jumpIf is _ =>
      obtain ⟨r, g, there, header, rfl, fits⟩ := target is lookup
      obtain ⟨rest, free⟩ := ih.2.2 rfl fits
      rw [← Nat.add_assoc]
      exact paid (.jumpIfSucc nonzero below (by rw [below] at room; exact room) there header rest) free
  | jump lookup stack _ ih =>
    refine ⟨fun fits => (by cases fits), fun pushed same room => ?_, fun no => (by cases no)⟩
    subst same
    obtain ⟨-, rfl⟩ := List.cons.inj stack
    cases pushed with
    | call is =>
      obtain ⟨r, g, there, header, rfl, fits⟩ := target is lookup
      obtain ⟨rest, free⟩ := ih.2.2 rfl fits
      rw [← Nat.add_assoc]
      exact paid (.call_ there header room rest) free
    | cut lookup' fits =>
      cases lookup.symm.trans lookup'
      exact .weaken (ih.1 fits) (by omega) (List.Subset.refl _)
  | stop le => exact ⟨fun fits => (by cases fits; exact .stop le), fun pushed => (by cases pushed),
      fun no => (by cases no)⟩
  | return_ stack le =>
    exact ⟨fun fits => (by cases fits; exact .return_ stack le), fun pushed => (by cases pushed),
      fun no => (by cases no)⟩
  | revert stack le =>
    exact ⟨fun fits => (by cases fits; exact .revert stack le), fun pushed => (by cases pushed),
      fun no => (by cases no)⟩
  | revertStuck =>
    exact ⟨fun fits => (by cases fits; exact .revertStuck), fun pushed => (by cases pushed),
      fun no => (by cases no)⟩
  | weaken _ more fewer ih =>
    exact ⟨fun fits => .weaken (ih.1 fits) more fewer,
      fun pushed same room => .weaken (ih.2.1 pushed same room) (by omega) fewer,
      fun same fits => ⟨.weaken (ih.2.2 same fits).1 (Nat.sub_le_sub_right more 1) fewer, fun zero => by
        obtain ⟨stuck, none⟩ := (ih.2.2 same fits).2 (by omega)
        exact ⟨stuck, List.subset_nil.mp (none ▸ fewer)⟩⟩⟩
  | forget _ fails ih =>
    exact ⟨fun fits => .forget (ih.1 fits) fails,
      fun pushed same room => .weaken (.forget (ih.2.1 pushed same room) fails) (Nat.zero_le _)
        (List.Subset.refl _),
      fun same fits => ⟨.forget (ih.2.2 same fits).1 fails, fun _ => ⟨rfl, rfl⟩⟩⟩

/-- **An evaluation of the trees from a routine is one of the program.** The gas of the `JUMPDEST`
at its start is part of the bound. `s₀` is any state of a frame. -/
theorem FitsAll.evaluates (all : FitsAll rs ts) (s₀ : Frame.State) {j : Nat} {r : RoutineOpt}
    {g : SFunc} (routine : rs[j]? = some r) (tree : ts[j]? = some g) {a : Core} {e : End} {c : Nat}
    {H : List Act} (ev : SFunc.Eval R ts W ctx a g e c H) :
    FuncOpt.Eval R rs W ctx j a r.body e c H := by
  obtain ⟨g', there, fits⟩ := all j r routine
  cases tree.symm.trans there
  exact .weaken ((evaluates_core s₀ all ev).2.2 rfl fits).1 (Nat.sub_le _ _) (List.Subset.refl _)

end Evaluation

end Blanc.NativePilot.Compiler

import Blanc.Nitro.Check.Instructions
import Blanc.Nitro.Check.Grow

/-!
# Instructions about numbers
-/

namespace Blanc.Nitro.Check

open Jaune

variable {mode : Mode} {context : Context} {supply : Supply} {blobProof : Bytes} {state : Running}
  {module : Module} {extra : Bytes}

/-- The last thing that an instruction does is to push an integer. -/
theorem follows_pushInteger_done {before : Shown → Running → Prop}
    (start : ∀ shown state, before shown state → Stands shown state) (width : Width)
    (x : BitVec width.bits) :
    Follows mode before (pushInteger width x) (Execution.pushInteger width x) Done := by
  cases width <;> exact follows_push_done start rfl

/-- Both take two integers, the upper one first. -/
theorem follows_two {α β : Type} (width : Width) {next : BitVec width.bits → BitVec width.bits → Run α}
    {next' : BitVec width.bits → BitVec width.bits → Execution β}
    {good : α → β → Shown → Running → Prop}
    (rest : ∀ b a, Follows mode (Popped mode state extra 2) (next b a) (next' b a) good)
    (grows : ∀ b a, Run.Grows (next b a)) :
    Follows mode (Popped mode state extra 0)
      (popInteger width >>= fun b => popInteger width >>= fun a => next b a)
      (Execution.popInteger width >>= fun b => Execution.popInteger width >>= fun a => next' b a)
      good := by
  refine (follows_popInteger (by decide) width).bind (fun b b' => ?_) fun _ =>
    .bind .popInteger fun _ => grows _ _
  refine .assume (fun _ _ h => h.1) fun same => ?_
  subst same
  refine Follows.weaken (before := Popped mode state extra 1) ?_ (fun _ _ h => h.2.2) fun _ _ _ _ h => h
  refine (follows_popInteger (by decide) width).bind (fun a a' => ?_) fun _ => grows _ _
  refine .assume (fun _ _ h => h.1) fun same => ?_
  subst same
  exact (rest b a).weaken (fun _ _ h => h.2.2) fun _ _ _ _ h => h

theorem raw_zero {value : Value} : (raw value).content = 0 ↔ value.content = 0 := by
  rw [← raw_content value]
  constructor
  · intro h
    rw [h]
    rfl
  · exact fun h => U256.toNat_inj _ _ h

theorem raw_zero32 (x : BitVec 32) : (raw (.i32 x)).content = 0 ↔ x = 0 :=
  raw_zero.trans ⟨fun h => BitVec.eq_of_toNat_eq h, fun h => congrArg BitVec.toNat h⟩

theorem raw_zero64 (x : BitVec 64) : (raw (.i64 x)).content = 0 ↔ x = 0 :=
  raw_zero.trans ⟨fun h => BitVec.eq_of_toNat_eq h, fun h => congrArg BitVec.toNat h⟩

/-- The programs convert a value as the rule does. -/
theorem converted_eq {operation : Conversion} {value result : Value}
    (h : operation.apply value = some result) :
    converted (raw value) operation = some (raw result) := by
  have content := raw_content value
  cases operation <;> cases value <;> cases h
  case i32_wrap_i64 x => exact congrArg (Option.map _) (raw_integer64 x)
  case i64_extend_i32_s x => exact congrArg (Option.map _) (raw_integer32 x)
  case i64_extend_i32_u x => exact congrArg (Option.map _) (raw_integer32 x)
  case i32_reinterpret_f32 | i64_reinterpret_f64 | f32_reinterpret_i32 | f64_reinterpret_i64 => rfl
  all_goals
    unfold converted
    refine (ite_eq_left rfl).trans ?_
    first | unfold converted.low8 | unfold converted.low16 | unfold low
    rw [content]
    unfold Value.content
    dsimp only
    rw [BitVec.ofNat_toNat]

namespace Carried

theorem eqz (width : Width) : Carried mode context supply blobProof state module (.eqz width) := by
  refine ⟨.eqz width, by cases width <;> rfl, ?_⟩
  cases width
  all_goals
    unfold Instruction.execute Execution.popInteger
    dsimp only
    rw [bind_assoc]
    refine (follows_pop (by decide)).bind (fun value value' => ?_) fun _ => by run_grows
    refine .assume (fun _ _ h => h.1) fun same => ?_
    subst same
    cases value' <;> first
      | exact .invalid
      | (rename_i x
         refine .require (fun _ => rfl) fun _ => ?_
         refine follows_push_done (b := .i32 (if x = 0 then 1 else 0)) (fun _ _ h => h.2.2.stands) ?_
         first
           | rw [ite_congr (propext (raw_zero32 x)) (fun _ => rfl) fun _ => rfl]
           | rw [ite_congr (propext (raw_zero64 x)) (fun _ => rfl) fun _ => rfl])

theorem compare (width : Width) (operation : Comparison) :
    Carried mode context supply blobProof state module (.compare width operation) :=
  ⟨.compare width operation, by cases width <;> cases operation <;> rfl,
    follows_two width (fun _ _ => follows_push_done Popped.stands_all rfl) fun _ _ => .push⟩

theorem count (width : Width) (operation : BitCount) :
    Carried mode context supply blobProof state module (.count width operation) := by
  refine ⟨.count width operation, by cases width <;> cases operation <;> rfl,
    (follows_popInteger (by decide) width).bind (fun a a' => ?_) fun _ => .pushInteger⟩
  refine .assume (fun _ _ h => h.1) fun same => ?_
  subst same
  exact follows_pushInteger_done (fun _ _ h => h.2.2.stands) _ _

theorem compute (width : Width) (operation : Arithmetic) :
    Carried mode context supply blobProof state module (.compute width operation) := by
  refine ⟨.compute width operation, by cases width <;> cases operation <;> rfl,
    follows_two width (fun b a => ?_) fun _ _ => by run_grows⟩
  cases operation.apply a b with
  | none => exact .fail fun _ _ h => h.stands.view
  | some result => exact follows_pushInteger_done Popped.stands_all _ _

theorem convert (operation : Conversion) :
    Carried mode context supply blobProof state module (.convert operation) := by
  refine ⟨.convert operation, by cases operation <;> rfl,
    (follows_pop (by decide)).bind (fun value value' => ?_) fun _ => .bind .orRefuse fun _ => .push⟩
  refine .assume (fun _ _ h => h.1) fun same => ?_
  subst same
  refine .orInvalid fun result made => ?_
  refine .orRefuse (fun _ => ne_none (converted_eq made)) fun shown made' => ?_
  cases (converted_eq made).symm.trans made'
  exact follows_push_done (fun _ _ h => h.2.2.stands) rfl

end Carried

end Blanc.Nitro.Check

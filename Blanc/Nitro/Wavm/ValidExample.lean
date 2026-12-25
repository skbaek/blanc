import Blanc.Nitro.Wavm.Valid
import Mathlib.Data.List.Forall2

/-!
# A small valid program

A program as Nitro would compile it, with its certificate: a check that the definition of a valid
program admits the shapes that Nitro makes.
-/

namespace Blanc.Nitro

open Jaune

instance (value : Value) (type : ValueType) : Decidable (value.HasType type) :=
  inferInstanceAs (Decidable (_ ∨ _))

instance (values : List Value) (types : List ValueType) : Decidable (HaveTypes values types) :=
  inferInstanceAs (Decidable (List.Forall₂ _ _ _))

instance {program : Certificate} {module : ModuleCertificate} {tables : List Table}
    {function : FunctionCertificate} {code : Function} :
    Decidable (function.Valid program module tables code) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

instance {program : Certificate} {certificate : ModuleCertificate} {module : Module} :
    Decidable (certificate.Valid program module) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩

/--
Whether a program is valid with a certificate can be decided.
-/
instance {certificate : Certificate} {program : List Module} :
    Decidable (certificate.Valid program) :=
  decidable_of_iff (_ ∧ _) ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

namespace ValidExample

/--
The type of functions that take and return one 32-bit integer.
-/
def unary : FunctionType := ⟨[.i32], [.i32]⟩

/--
The instructions of the library's module. Function 0 has two arguments, a loop, a call through the
table and a call. Function 1 returns its argument. Function 2 is Nitro's `ProgramCallMain`, which
runs an internal function of a module that it is given in a cothread. Function 3 reads a byte of its
caller's memory. Functions 4 and 5 are internal: they read a byte of memory, and they do nothing.
-/
def libraryCode : List Function :=
  [[.init_frame [.i32, .i32], .local_set 1, .local_set 0,
      -- The loop starts here and counts the first argument down.
      .local_get 0, .i32_const 1, .compute .w32 .sub, .dup, .local_set 0, .jump_if 3,
      .local_get 1, .i32_const 0, .call_indirect 0 unary, .call 1, .return],
    [.init_frame [.i32], .local_set 0, .local_get 0, .return],
    [.init_frame [.i32, .i32], .local_set 1, .local_set 0, .local_get 1, .local_get 0,
      .move_to_internal, .move_to_internal, .switch_thread 8, .move_from_internal,
      .move_from_internal, .cross_module_internal_call 1, .move_to_internal, .switch_thread 0,
      .move_from_internal, .return, .i32_const 1, .return],
    [.init_frame [.i32], .local_set 0, .local_get 0, .caller_module_internal_call 0, .return],
    [.init_frame [], .load .i32_load8_u 0, .return],
    [.init_frame [], .return]]

/--
A program of two modules. The first calls the library and ends, and the code after that is not
reached.
-/
def program : List Module :=
  [{ globals := []
     memory := ⟨[], 0⟩
     tables := []
     functions := [[.init_frame [], .i32_const 3, .i32_const 4, .cross_module_call 1 0, .drop,
       .halt_and_set_finished, .return]]
     extraHash := 0
     internalsOffset := 0 },
    { globals := [.i64 0]
      memory := ⟨[], 0⟩
      tables := [⟨.funcRef, [⟨unary, .funcRef 1⟩, ⟨⟨[], []⟩, .refNull⟩]⟩]
      functions := libraryCode
      extraHash := 0
      internalsOffset := 4 }]

/--
What an instruction finds that has these values and local variables, and nothing on the internal
stack.
-/
def finds (values : List ValueType) (locals : Option (List ValueType)) : Option ThreadType :=
  some ⟨values, [], locals⟩

/--
The types in the program.
-/
def certificate : Certificate where
  internals := [unary, unary]
  modules :=
    [{ globals := []
       functions := [⟨⟨[], []⟩, 0, [none, finds [] (some []), finds [.i32] (some []),
         finds [.i32, .i32] (some []), finds [.i32] (some []), finds [] (some []), none]⟩]
       internalsOffset := 0
       internalCount := 0 },
      { globals := [.i64]
        internalsOffset := 4
        internalCount := 2
        functions :=
          let one : Option (List ValueType) := some [.i32]
          let two : Option (List ValueType) := some [.i32, .i32]
          [⟨⟨[.i32, .i32], [.i32]⟩, 0,
              [none, finds [.i32, .i32] two, finds [.i32] two, finds [] two, finds [.i32] two,
                finds [.i32, .i32] two, finds [.i32] two, finds [.i32, .i32] two, finds [.i32] two,
                finds [] two, finds [.i32] two, finds [.i32, .i32] two, finds [.i32] two,
                finds [.i32] two]⟩,
            ⟨unary, 0, [none, finds [.i32] one, finds [] one, finds [.i32] one]⟩,
            ⟨⟨[.i32, .i32], [.i32]⟩, 0,
              [none, finds [.i32, .i32] two, finds [.i32] two, finds [] two, finds [.i32] two,
                finds [.i32, .i32] two, some ⟨[.i32], [.i32], two⟩, some ⟨[], [.i32, .i32], two⟩,
                -- From here on the cothread runs, which has no frame.
                some ⟨[], [.i32, .i32], none⟩, some ⟨[.i32], [.i32], none⟩,
                finds [.i32, .i32] none, finds [.i32] none, some ⟨[], [.i32], none⟩,
                -- From here on the main thread runs, in the frame of any function that switched.
                some ⟨[], [.i32], some []⟩, finds [.i32] (some []),
                -- Here it goes on if the cothread failed.
                finds [] two, finds [.i32] two]⟩,
            ⟨unary, 1, [none, finds [.i32] one, finds [] one, finds [.i32] one, finds [.i32] one]⟩,
            ⟨unary, 0, [none, finds [.i32] (some []), finds [.i32] (some [])]⟩,
            ⟨unary, 0, [none, finds [.i32] (some [])]⟩] }]

/--
The program is valid.
-/
example : certificate.Valid program := by decide

/--
It is not valid if the loop goes back to an instruction that finds something else.
-/
example : ¬ certificate.Valid (program.set 1 { program[1] with
    functions := libraryCode.set 0 (libraryCode[0].set 8 (.jump_if 4)) }) := by decide

end ValidExample

end Blanc.Nitro

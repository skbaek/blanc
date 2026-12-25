import Batteries.Data.Nat.Bitwise.Lemmas
import Blanc.Lift.SymCall
import Mathlib.Data.Nat.Bitwise
import Blanc.NativePilot.Nitro.Table

/-!
# Walks through the native Nitro verifier

`native_run` is `sym_run` for the trees of `Blanc/NativePilot/Nitro/Table.lean`: it stops at routines
that are given by name, and it closes the paths that end in a rejection.
-/

namespace Blanc.NativePilot.Nitro

open Jaune Blanc.Lift Blanc.NativePilot.Compiler

/-- What the walks need of the call: the instructions that the program uses and that not every fork
has, and a bound `L` on the memory. -/
structure Setting (ctx : CallContext) (L : Nat) : Prop where
  push0 : ctx.block.rules.opcodes.push0 = true
  shifts : ctx.block.rules.opcodes.shifts = true
  clz : ctx.block.rules.opcodes.clz = true
  mcopy : ctx.block.rules.opcodes.mcopy = true
  words : 32 ∣ L
  small : L < 2 ^ 256
  /-- The memory with a fixed place. -/
  fixed : 1536 ≤ L

variable {R : CallRule} {W : World} {ctx : CallContext} {S : List U256} {m : Memory} {rd : Bytes}
  {k L : Nat} {Q : End → Trace → Prop} {a : Core} {f : SFunc}

/-- What a routine leaves of the memory: the bytes from `n` on. The start of the memory is scratch
space. -/
structure Above (n L : Nat) (m m' : Memory) : Prop where
  size : m'.size ≤ L
  grown : m.size ≤ m'.size
  bytes : ∀ j, n ≤ j → m'.byteAt j = m.byteAt j

theorem Above.trans {n n' : Nat} {m m' m'' : Memory} (first : Above n L m m')
    (second : Above n' L m' m'') (le : n' ≤ n := by decide) : Above n L m m'' :=
  ⟨second.size, Nat.le_trans first.grown second.grown, fun j h =>
    (second.bytes j (Nat.le_trans le h)).trans (first.bytes j h)⟩

theorem Above.wordAt {n i : Nat} {m m' : Memory} (above : Above n L m m') (le : n ≤ i := by decide) :
    m'.wordAt i = m.wordAt i :=
  Memory.wordAt_eq_of_agreeOn fun j h _ => above.bytes j (Nat.le_trans le h)

/-- The program compares words with `XOR`. -/
theorem xor_eq_zero {x y : U256} : U256.xor x y = 0 ↔ x = y := by
  constructor
  · intro same
    have := congrArg U256.toNat same
    rw [U256.toNat_xor] at this
    exact U256.toNat_inj _ _ (Nat.xor_eq_zero_iff.mp this)
  · rintro rfl
    apply U256.toNat_inj
    rw [U256.toNat_xor, Nat.xor_self]
    rfl

/-- Nobody asks what a frame hashed that failed, or for how much gas. -/
theorem stuck (ends : ∃ k, SFunc.Ends R trees W ctx a f k fun e _ => e.Fails) (gas : 0 < k)
    (q : Q .stuck []) : SFunc.Ends R trees W ctx a f k Q := by
  obtain ⟨_, e, c, H, ev, -, fails⟩ := ends
  exact ⟨_, _, _, .forget ev fails, gas, q⟩

private theorem digits_stuck (set : Setting ctx L) (room : S.length + 24 ≤ 1024) : ∀ {n : Nat}
    {digits cursor : U256} {m : Memory}, digits.toNat < 32 ^ n → cursor.toNat + n + 1 ≤ L →
    m.size ≤ L → ∃ k, SFunc.Ends R trees W ctx ⟨digits :: cursor :: S, m, rd⟩ Tree.«reason.char» k
      fun e _ => e.Fails := by
  have ⟨push0, shifts, clz, mcopy, words, small, fixed⟩ := set
  intro n
  induction n with
  | zero =>
    intro digits cursor m few near size
    have cap : cursor.toNat + 1 ≤ L := by omega
    refine ⟨1000, ?_⟩
    sym_run -[37]
    · decide
    · exact trivial
    · have none : digits.toNat = 0 := by omega
      refine (h (U256.toNat_inj _ _ ?_)).elim
      rw [U256.toNat_shiftRight, none, Nat.zero_shiftRight]
      rfl
  | succ n ih =>
    intro digits cursor m few near size
    have cap : cursor.toNat + 1 ≤ L := by omega
    refine ⟨1000, ?_⟩
    sym_run -[37]
    · decide
    · exact trivial
    · refine stuck (ih ?_ ?_ size) (by decide) trivial
      · rw [U256.toNat_shiftRight, Nat.shiftRight_eq_div_pow, U256.toNat_toU256_of_lt (by decide)]
        exact Nat.div_lt_of_lt_mul (by omega)
      · rw [U256.toNat_add, U256.toNat_toU256_of_lt (by decide), Nat.lowBits_eq]
        omega

/-- Every rejection comes to `reason.char`, which writes the reason and reverts. -/
theorem rejected (set : Setting ctx L) (room : S.length + 24 ≤ 1024) (size : m.size ≤ L)
    {digits : U256} (gas : 0 < k) (q : Q .stuck []) :
    SFunc.Ends R trees W ctx ⟨digits :: Nat.toU256 96 :: S, m, rd⟩ Tree.«reason.char» k Q := by
  have := set.fixed
  refine stuck (digits_stuck (n := 52) set room ?_ ?_ size) gas q
  · exact Nat.lt_of_lt_of_le digits.toNat_lt (by decide)
  · rw [U256.toNat_toU256_of_lt (by decide)]
    omega

/-! ## The tactic -/

/-- A routine by its name, or with `←` the place in it from where it goes back to its caller. -/
syntax routine := ("← ")? ident

section

open Lean Meta Elab Tactic

private def place (kind label : String) : MetaM Nat := do
  let name := (`Blanc.NativePilot.Nitro ++ .mkSimple kind) ++ .mkSimple label
  match (← getConstInfo name).value?.bind (·.nat?) with
  | some n => return n
  | none => throwError "native_run: `{name}` is no place"

private def close (g : MVarId) : TacticM (List MVarId) := do
  let type ← instantiateMVars (← g.getType)
  if type.isAppOf ``LT.lt then
    try Tactic.run g (evalTactic (← `(tactic| omega)))
    catch _ => return [g]
  else if type.isAppOf ``SFunc.Ends && (type.getAppArgs[5]!).isConstOf ``Tree.«reason.char» then
    Tactic.run g (evalTactic (← `(tactic|
      refine rejected $(mkIdent `set) ?_ (by assumption) ?_ ?_ <;> first
        | (simp only [List.length_cons]; omega) | omega | skip)))
  else return [g]

private def walk (stops : Array (TSyntax ``routine)) (warn : Bool) : TacticM Unit := do
  let stops ← stops.mapM fun (r : TSyntax ``routine) => withRef r do
    place (if r.raw[0].getNumArgs == 0 then "At" else "BackAt")
      (r.raw[1].getId.toString (escape := false))
  if ((← getLCtx).findFromUserName? `push0).isNone then
    let ns := #["push0", "shifts", "clz", "mcopy", "words", "small", "fixed"].map
      (mkIdent <| .mkSimple ·)
    evalTactic (← `(tactic| have ⟨$(ns[0]!), $(ns[1]!), $(ns[2]!), $(ns[3]!), $(ns[4]!), $(ns[5]!),
      $(ns[6]!)⟩ := $(mkIdent `set)))
  let goals ← Sym.Tac.run ((← place "At" "reason.char") :: stops.toList) (← getMainGoal)
    (ask := true) (warn := warn) (sizes := true)
  let left ← goals.mapM close
  replaceMainGoal left.flatten

/-- `native_run -[fold.step, ← fold.test]` walks as `sym_run` does and stops where it would go into
one of these routines, or to the code from where one goes back. It closes the paths that end in a
rejection, up to `Q .stuck []`, and the goals about gas that `omega` closes. The facts of the call
are the hypothesis `set : Setting ctx L`. -/
syntax "native_run" (" -[" routine,* "]")? : tactic

/-- `native_run` up to an instruction that the walk cannot do, where the proof goes on by hand. -/
syntax "native_reach" (" -[" routine,* "]")? : tactic

elab_rules : tactic
  | `(tactic| native_run $[-[$rs,*]]?) => walk ((rs.map (·.getElems)).getD #[]) true
  | `(tactic| native_reach $[-[$rs,*]]?) => walk ((rs.map (·.getElems)).getD #[]) false

end

end Blanc.NativePilot.Nitro

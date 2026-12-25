import Blanc.Lift.MemFacts
import Blanc.NativePilot.Compiler.EvalReturn
import Blanc.NativePilot.Compiler.EvalTactic
import Blanc.NativePilot.Nitro.Table
import Batteries.Data.Nat.Bitwise.Lemmas
import Jaune.WordBits

/-!
# What the proofs about the native Nitro verifier share

The fork's opcodes, the part of memory that a routine leaves alone, and the way back from a routine.
-/

namespace Blanc.NativePilot.Nitro

open Jaune Blanc.Lift Blanc.NativePilot.Compiler

/-- The instructions that the program uses and that not every fork has. -/
structure Opcodes (ctx : CallContext) : Prop where
  push0 : ctx.block.rules.opcodes.push0 = true
  shifts : ctx.block.rules.opcodes.shifts = true
  clz : ctx.block.rules.opcodes.clz = true
  mcopy : ctx.block.rules.opcodes.mcopy = true

/-- `m'` is `m` but for the bytes below `n`. Routines use the start of memory as scratch space. -/
structure Above (n : Nat) (m m' : Memory) : Prop where
  size : m'.size = m.size
  bytes : ∀ j, n ≤ j → m'.byteAt j = m.byteAt j

theorem Above.refl (n : Nat) (m : Memory) : Above n m m := ⟨rfl, fun _ _ => rfl⟩

theorem Above.trans {n k : Nat} {m m' m'' : Memory} (first : Above n m m') (second : Above k m' m'')
    (le : k ≤ n) : Above n m m'' :=
  ⟨second.size.trans first.size, fun j h =>
    (second.bytes j (Nat.le_trans le h)).trans (first.bytes j h)⟩

theorem Above.write {n i : Nat} {m m' : Memory} {bs : Bytes} (above : Above n m m')
    (low : i + bs.length ≤ n) (inside : n ≤ m.size) : Above n m (m'.write i bs) := by
  refine ⟨?_, fun j h => (Memory.byteAt_write_of_ge (Nat.le_trans low h)).trans (above.bytes j h)⟩
  rw [← above.size]
  cases bs with
  | nil => rfl
  | cons b bs =>
    simp only [Memory.write]
    split
    · split <;> rfl
    · rename_i no
      exact absurd (Nat.le_trans low (above.size ▸ inside)) no

theorem Above.store {n i : Nat} {m m' : Memory} (above : Above n m m') (x : U256)
    (low : i + 32 ≤ n) (inside : n ≤ m.size) : Above n m (m'.write i x.toBytes) :=
  above.write low inside

theorem Above.extend {n i k : Nat} {m m' : Memory} (above : Above n m m') (inside : i + k ≤ m.size)
    (whole : 32 ∣ m.size) : Above n m (m'.extend i k) := by
  refine ⟨?_, above.bytes⟩
  rw [← above.size]
  simp only [Memory.extend, memorySizeAfterAccess, ceilDiv]
  have := above.size
  repeat' split
  all_goals omega

theorem Above.wordAt {n i : Nat} {m m' : Memory} (above : Above n m m') (le : n ≤ i) :
    m'.wordAt i = m.wordAt i :=
  Memory.wordAt_eq_of_agreeOn fun j h _ => above.bytes j (Nat.le_trans le h)

theorem Above.mono {n k : Nat} {m m' : Memory} (above : Above n m m') (le : n ≤ k) : Above k m m' :=
  ⟨above.size, fun j h => above.bytes j (Nat.le_trans le h)⟩

/-- What a hash of a text and a word reads, with the text at the end of the first word of memory. -/
theorem text_word {m : Memory} {w x : U256} {z n : Nat} (le : z ≤ 32) (size : z + n = 64) :
    (((m.write 32 x.toBytes).write 0 w.toBytes).read z n).1 = w.toBytes.drop z ++ x.toBytes := by
  have length (y : U256) : y.toBytes.length = 32 := rfl
  have split : n = (w.toBytes.length - z) + 32 := by rw [length]; omega
  have place : z + (w.toBytes.length - z) = 32 := by rw [length]; omega
  rw [split, Memory.read_append, place]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · have := Memory.read_write_drop (m.write 32 x.toBytes) 0 z w.toBytes le
    rwa [Nat.zero_add] at this
  · exact Eq.trans (Memory.read_eq_of_agreeOn (Memory.agreeOn_write_of_disjoint _ _ _ _ _
      (.inl (by rw [length])))) (Memory.read_write_exact m 32 x.toBytes)

/-- The programs compare words with `XOR`. -/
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

/-- The tag `t` on top of the stack leads from the code `f` of routine `i` to the code `g` of
routine `j`, for the gas `c`. -/
def Returns (i : Nat) (f : FuncOpt) (t : U256) (j : Nat) (g : FuncOpt) (c : Nat) : Prop :=
  match runTag table 80 i f [t] with
  | some (j', g', c') => j' = j ∧ g' = g ∧ c' = c
  | none => False

/-- Go back to the caller. -/
theorem Returns.eval {R : CallRule} {W : World} {ctx : CallContext} {i j c k : Nat}
    {f g : FuncOpt} {t : U256} {S : List U256} {m : Memory} {data : Bytes} {e : End}
    {H : List Act} (way : Returns i f t j g c) (room : S.length + 16 ≤ 1024)
    (rest : FuncOpt.Eval R table W ctx j ⟨S, m, data⟩ g e k H) :
    FuncOpt.Eval R table W ctx i ⟨t :: S, m, data⟩ f e (c + k) H := by
  unfold Returns at way
  split at way
  · rename_i found
    obtain ⟨rfl, rfl, rfl⟩ := way
    exact .tagged (K := [t]) found room rest
  · exact way.elim

/-! ## Rejections -/

variable {R : CallRule} {W : World} {ctx : CallContext} {S : List U256} {m : Memory} {data : Bytes}

private theorem char_stuck (fork : Opcodes ctx) (room : S.length ≤ 1000) (digits cursor : U256) :
    FuncOpt.Eval R table W ctx At.«reason.char» ⟨digits :: cursor :: S, m, data⟩
      Code.«reason.char» .stuck 0 [] := by
  obtain ⟨push0, shifts, clz, mcopy⟩ := fork
  induction number : digits.toNat using Nat.strongRecOn generalizing digits cursor m with
  | _ n ih =>
    subst number
    -- The two cases have different gas, so they part before the evaluation starts.
    by_cases more : digits >>> 5 = 0 <;> (stuck_start; unfold Code.«reason.char»; quiet_steps)
    · pass more
      quiet_steps
      exact .revertStuck
    · take more to Lookup.«reason.char»
      refine ih (digits >>> 5).toNat ?_ _ _ rfl
      have pos : digits.toNat ≠ 0 := fun zero => more <| U256.toNat_inj _ _ <| by
        rw [U256.toNat_shiftRight, zero]
        rfl
      rw [U256.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
      omega

/-- `reason` reverts, whatever is on the stack. -/
theorem reason_stuck (fork : Opcodes ctx) (room : S.length ≤ 1000) (digits : U256) :
    FuncOpt.Eval R table W ctx At.«reason» ⟨digits :: S, m, data⟩ Code.«reason» .stuck 0 [] := by
  have ⟨push0, shifts, clz, mcopy⟩ := fork
  stuck_start
  unfold Code.«reason»
  quiet_steps
  go Lookup.«reason.char»
  exact char_stuck fork room _ _

/-- `bounds` reverts, whatever is on the stack. -/
theorem bounds_stuck (fork : Opcodes ctx) (room : S.length ≤ 1000) :
    FuncOpt.Eval R table W ctx At.«bounds» ⟨S, m, data⟩ Code.«bounds» .stuck 0 [] := by
  have ⟨push0, shifts, clz, mcopy⟩ := fork
  stuck_start
  unfold Code.«bounds»
  quiet_steps
  go Lookup.«panic»
  unfold Code.«panic»
  quiet_steps
  exact .revertStuck

/-- The code after the first `n` instructions and jumps not taken. -/
def _root_.Blanc.NativePilot.Compiler.FuncOpt.skip : Nat → FuncOpt → FuncOpt
  | n + 1, .next _ f => f.skip n
  | n + 1, .jumpIf _ f => f.skip n
  | _, f => f

end Blanc.NativePilot.Nitro

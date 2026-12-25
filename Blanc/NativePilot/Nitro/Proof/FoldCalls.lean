import Blanc.NativePilot.Nitro.Proof.Fold

/-!
# What `fold` computes, and its callers

The root that `fold` leaves is the one of `Check.fold`. The callers here run from one way into
`fold` up to the code that gets the root.
-/

namespace Blanc.NativePilot.Nitro

open Jaune Blanc.Lift Blanc.NativePilot.Compiler Blanc.Nitro
open Blanc.Chain (asciiBytes)

variable {R : CallRule} {W : World} {ctx : CallContext} {S : List U256} {data : Bytes}
  {e : End} {k : Nat} {H : List Act}

/-- `Check.fold` finds no root exactly if the path is too short for the index. Otherwise its root
has the bytes that `fold` leaves, and its hashes are those of the leaf and those that `fold` does. -/
theorem fold_model (tag : String) : ∀ {path : List U256} {i : Nat} {h : U256}
    {leaf : Commitment}, leaf.bytes = h.toBytes →
    match Check.fold tag i leaf path with
    | none => i / 2 ^ path.length ≠ 0
    | some root => i / 2 ^ path.length = 0 ∧
        root.bytes = (foldWord (asciiBytes tag) i h path).toBytes ∧
        ∀ x ∈ root.hashed, x ∈ leaf.hashed ∨ Act.hash x ∈ foldActs (asciiBytes tag) i h path
  | [], i, h, leaf, same => by
    unfold Check.fold
    rw [List.length_nil, Nat.pow_zero, Nat.div_one]
    split
    · rename_i found
      split at found
      · cases found
      · assumption
    · rename_i found
      split at found
      · cases found
        exact ⟨by assumption, same, fun x h => .inl h⟩
      · cases found
  | s :: path, i, h, leaf, same => by
    have above : ∃ c : Commitment, c.bytes = asciiBytes tag ++ children i h s ∧
        c.hashed = leaf.hashed ∧
        Check.fold tag i leaf (s :: path) = Check.fold tag (i / 2) (.keccak c) path := by
      unfold children
      rw [← same]
      by_cases bit : i % 2 = 0
      · refine ⟨tag ++ leaf ++ word s, ?_, ?_, ?_⟩
        · rw [ite_eq_left bit]
          exact List.append_assoc ..
        · exact List.append_nil _
        · rw [Check.fold, ite_eq_left bit]
          rfl
      · refine ⟨tag ++ word s ++ leaf, ?_, rfl, ?_⟩
        · rw [ite_eq_right bit]
          exact List.append_assoc ..
        · rw [Check.fold, ite_eq_right bit]
          rfl
    obtain ⟨c, bytes, hashed, step⟩ := above
    have next := fold_model tag (path := path) (i := i / 2) (leaf := .keccak c)
      (congrArg (fun b => (Bytes.keccak b).toBytes) bytes)
    rw [step, List.length_cons, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
    split at next
    · exact next
    · refine ⟨next.1, next.2.1, fun x mem => ?_⟩
      rcases next.2.2 x mem with own | later
      · rcases List.mem_cons.mp own with rfl | inner
        · exact .inr (bytes ▸ List.mem_cons_self)
        · exact .inl (hashed ▸ inner)
      · exact .inr (List.mem_cons_of_mem _ later)

/-! ## The way to a module -/

theorem module_kind : Kind (Nat.toU256 0x4d6f64756c65) 26 (asciiBytes "Module merkle tree:") := by
  unfold Kind
  decide +kernel

/-- The path of a module. `ret` names the caller. -/
theorem fold_module (fork : Opcodes ctx) {ret h : U256} {p i j c : Nat} {g : FuncOpt} {m : Jaune.Memory}
    (way : Returns At.«fold.test» foldEnd ret j g c) (room : S.length ≤ 900) (near : p < 2 ^ 200)
    (small : i < 2 ^ 256) (inside : 604 ≤ m.size) (whole : 32 ∣ m.size)
    (stop : p + 1 + 32 * countAt ctx.calldata p ≤ (m.wordAt 572).toNat)
    (short : i / 2 ^ countAt ctx.calldata p = 0)
    (rest : ∀ m', Above 109 m m' → FuncOpt.Eval R table W ctx j
      ⟨foldWord (asciiBytes "Module merkle tree:") i h
          (wordsAt ctx.calldata (p + 1) (countAt ctx.calldata p)) ::
        Nat.toU256 (p + 1 + 32 * countAt ctx.calldata p) :: S, m', data⟩ g e k H) :
    FuncOpt.Eval R table W ctx At.«fold.module»
      ⟨ret :: Nat.toU256 p :: Nat.toU256 i :: h :: S, m, data⟩ Code.«fold.module» e
      (161 * countAt ctx.calldata p + 180 + c + k)
      (foldActs (asciiBytes "Module merkle tree:") i h
        (wordsAt ctx.calldata (p + 1) (countAt ctx.calldata p)) ++ H) := by
  eval_start
  · unfold Code.«fold.module»
    quiet_steps
    go Lookup.«fold»
    exact fold_run fork way room module_kind near small inside whole stop short rest
  · gas
  · exact List.Subset.refl _

/-! ## The way to a function -/

theorem function_kind :
    Kind (Nat.toU256 0x46756e6374696f6e) 24 (asciiBytes "Function merkle tree:") := by
  unfold Kind
  decide +kernel

private theorem function_text :
    (Nat.toU256 0x46756e6374696f6e3a).toBytes.drop 23 = asciiBytes "Function:" := by
  decide +kernel

theorem function_way : Returns At.«fold.test» foldEnd (Nat.toU256 2) At.«$ret.fold:2»
    (Code.«$ret.fold:2».skip 1) 66 := ⟨rfl, rfl, rfl⟩

/-- With the root of a function's instructions, go on to the path of the function in its module. -/
theorem function_fold (fork : Opcodes ctx) {root : U256} {p i : Nat} {m : Jaune.Memory}
    (room : S.length ≤ 900) (near : p < 2 ^ 200) (small : i < 2 ^ 256) (inside : 604 ≤ m.size)
    (whole : 32 ∣ m.size) (named : (m.wordAt 244) >>> 224 = Nat.toU256 i)
    (stop : p + 1 + 32 * countAt ctx.calldata p ≤ (m.wordAt 572).toNat)
    (short : i / 2 ^ countAt ctx.calldata p = 0)
    (rest : ∀ m', Above 109 m m' → FuncOpt.Eval R table W ctx At.«$ret.fold:2»
      ⟨foldWord (asciiBytes "Function merkle tree:") i
          (asciiBytes "Function:" ++ root.toBytes).keccak
          (wordsAt ctx.calldata (p + 1) (countAt ctx.calldata p)) ::
        Nat.toU256 (p + 1 + 32 * countAt ctx.calldata p) :: S, m', data⟩
      (Code.«$ret.fold:2».skip 1) e k H) :
    FuncOpt.Eval R table W ctx At.«$ret.fold:1» ⟨root :: Nat.toU256 p :: S, m, data⟩
      (Code.«$ret.fold:1».skip 1) e (161 * countAt ctx.calldata p + 326 + k)
      (.hash (asciiBytes "Function:" ++ root.toBytes) ::
        (foldActs (asciiBytes "Function merkle tree:") i
          (asciiBytes "Function:" ++ root.toBytes).keccak
          (wordsAt ctx.calldata (p + 1) (countAt ctx.calldata p)) ++ H)) := by
  have ⟨push0, shifts, clz, mcopy⟩ := fork
  eval_start
  · unfold Code.«$ret.fold:1» FuncOpt.skip
    quiet_steps
    hash_step
    quiet_steps
    rw [text_word (by decide) rfl, function_text]
    have scratch := (((Above.refl 109 m).store (i := 32) root (by decide) (by omega)).store (i := 0)
      (Nat.toU256 0x46756e6374696f6e3a) (by decide) (by omega)).extend (i := 23) (k := 41)
      (by omega) whole
    have above := scratch.extend (i := 244) (k := 32) (by omega) whole
    have index := (congrArg (fun x : U256 => x >>> 224) (scratch.wordAt (i := 244)
      (by decide))).trans named
    unfold Memory.wordAt at index
    rw [index]
    go Lookup.«fold»
    exact fold_run fork function_way room function_kind near small (above.size ▸ inside)
      (above.size ▸ whole) (above.wordAt (i := 572) (by decide) ▸ stop) short
      fun m' above' => rest m' (above.trans above' (Nat.le_refl _))
  · have : ceilDiv (Nat.toU256 41).toNat 32 = 2 := by decide
    gas
  · words
    rw [text_word (by decide) rfl, function_text]

end Blanc.NativePilot.Nitro

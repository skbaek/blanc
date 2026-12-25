import Blanc.NativePilot.Nitro.Proof.Fold

/-!
# What `fold` computes, and its callers

The root that `fold` leaves is the one of `Check.fold`. The callers here run from one way into
`fold` up to the code that gets the root.
-/

namespace Blanc.NativePilot.Nitro

open Jaune Blanc.Lift Blanc.NativePilot.Compiler Blanc.Nitro
open Blanc.Chain (asciiBytes)

variable {R : CallRule} {W : World} {ctx : CallContext} {S : List U256} {rd : Bytes} {k L : Nat}
  {Q : End → Trace → Prop} {m : Jaune.Memory}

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
theorem fold_module (set : Setting ctx L) {ret p i h stop : U256}
    (room : S.length + 40 ≤ 1024) (size : m.size ≤ L)
    (limit : m.wordAt 572 = stop)
    (near : p.toNat < 2 ^ 200) (gas : 161 * countAt ctx.calldata p.toNat + 500 < k)
    (good : p.toNat + 1 + 32 * countAt ctx.calldata p.toNat ≤ stop.toNat →
      i.toNat / 2 ^ countAt ctx.calldata p.toNat = 0 → ∀ m', Above 109 L m m' →
      SFunc.Ends R trees W ctx
        ⟨ret :: foldWord (asciiBytes "Module merkle tree:") i.toNat h
            (wordsAt ctx.calldata (p.toNat + 1) (countAt ctx.calldata p.toNat)) ::
          Nat.toU256 (p.toNat + 1 + 32 * countAt ctx.calldata p.toNat) :: S, m', rd⟩
        Back.«fold.test» (k - (161 * countAt ctx.calldata p.toNat + 192)) fun e H =>
          Q e (foldActs (asciiBytes "Module merkle tree:") i.toNat h
            (wordsAt ctx.calldata (p.toNat + 1) (countAt ctx.calldata p.toNat)) ++ H))
    (bad : ¬(p.toNat + 1 + 32 * countAt ctx.calldata p.toNat ≤ stop.toNat ∧
      i.toNat / 2 ^ countAt ctx.calldata p.toNat = 0) → ∀ H, Q .stuck H) :
    SFunc.Ends R trees W ctx ⟨ret :: p :: i :: h :: S, m, rd⟩ Tree.«fold.module» k Q := by
  native_run -[fold]
  have kept : Above 109 L m m_1 := ⟨size, grown, fun j _ => frame j⟩
  exact fold_ends set module_kind room size cell near (by omega)
    (fun inside short m' above => .more (good inside short m' (kept.trans above)) (by omega)) bad

/-! ## The way to a function -/

theorem function_kind :
    Kind (Nat.toU256 0x46756e6374696f6e) 24 (asciiBytes "Function merkle tree:") := by
  unfold Kind
  decide +kernel

private theorem function_text :
    ((Nat.toU256 0x46756e6374696f6e3a).toBytes.drop 23).take 9 = asciiBytes "Function:" := by
  decide +kernel

/-- With the root of a function's instructions, go on to the path of the function in its module. The
caller of `fold` there is the code after `$ret.fold:2`. -/
theorem function_fold (set : Setting ctx L) {root p tag index stop : U256}
    (room : S.length + 40 ≤ 1024) (size : m.size ≤ L) (limit : m.wordAt 572 = stop)
    (place : m.wordAt 244 = index) (near : p.toNat < 2 ^ 200)
    (gas : 161 * countAt ctx.calldata p.toNat + 700 < k)
    (good : p.toNat + 1 + 32 * countAt ctx.calldata p.toNat ≤ stop.toNat →
      (index >>> 224).toNat / 2 ^ countAt ctx.calldata p.toNat = 0 → ∀ m', Above 109 L m m' →
      SFunc.Ends R trees W ctx
        ⟨Nat.toU256 2 :: foldWord (asciiBytes "Function merkle tree:") (index >>> 224).toNat
            (asciiBytes "Function:" ++ root.toBytes).keccak
            (wordsAt ctx.calldata (p.toNat + 1) (countAt ctx.calldata p.toNat)) ::
          Nat.toU256 (p.toNat + 1 + 32 * countAt ctx.calldata p.toNat) :: S, m', rd⟩
        Back.«fold.test» (k - (161 * countAt ctx.calldata p.toNat + 274)) fun e H =>
          Q e (.hash (asciiBytes "Function:" ++ root.toBytes) ::
            (foldActs (asciiBytes "Function merkle tree:") (index >>> 224).toNat
              (asciiBytes "Function:" ++ root.toBytes).keccak
              (wordsAt ctx.calldata (p.toNat + 1) (countAt ctx.calldata p.toNat)) ++ H)))
    (bad : ¬(p.toNat + 1 + 32 * countAt ctx.calldata p.toNat ≤ stop.toNat ∧
      (index >>> 224).toNat / 2 ^ countAt ctx.calldata p.toNat = 0) → ∀ H, Q .stuck H) :
    SFunc.Ends R trees W ctx ⟨tag :: root :: p :: S, m, rd⟩ Tree.«$ret.fold:1» k Q := by
  native_run -[fold]
  rw [function_text]
  have kept : Above 109 L m m_1 := ⟨size, grown, fun j le => frame j (.inr (by omega))⟩
  exact fold_ends set function_kind room size (by assumption) near (by omega)
    (fun inside short m' above => .more (good inside short m' (kept.trans above)) (by omega))
    fun no _ => bad no _

end Blanc.NativePilot.Nitro

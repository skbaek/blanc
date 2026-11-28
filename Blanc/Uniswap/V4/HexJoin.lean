import Jaune.Basic

/-!
# Decoding a joined hex string line by line

`Hex.toBytes (String.join ls)` is the concatenation of the lines' decodings when each line
decodes. Lets a kernel check decode a long hex literal one line at a time (a whole-string
`String.toList` in the kernel is quadratic). Contract-neutral; a hoist candidate.
-/

namespace Blanc.V4.HexJoin

open Jaune

theorem go_acc : ∀ (xs acc : Bytes),
    Nibbles.toBytes.go acc xs = (Nibbles.toBytes.go [] xs).map (acc.reverse ++ ·)
  | [], acc => by
    simp only [Nibbles.toBytes.go, List.reverse_nil, Option.map_some, List.append_nil]
  | [_], acc => by simp only [Nibbles.toBytes.go, Option.map_none]
  | x :: y :: xs, acc => by
    rw [Nibbles.toBytes.go, Nibbles.toBytes.go, go_acc xs, go_acc xs [((x <<< 4) ||| y)],
      Option.map_map]
    congr 1
    funext r
    simp only [Function.comp_apply, List.reverse_cons, List.append_assoc, List.reverse_nil,
      List.nil_append, List.cons_append]

theorem go_append : ∀ (xs acc ys r : Bytes), Nibbles.toBytes.go acc xs = some r →
    Nibbles.toBytes.go acc (xs ++ ys) = (Nibbles.toBytes.go [] ys).map (r ++ ·)
  | [], acc, ys, r, h => by
    simp only [Nibbles.toBytes.go, Option.some.injEq] at h
    subst h
    rw [List.nil_append, go_acc]
  | [_], _, _, _, h => by simp only [Nibbles.toBytes.go, reduceCtorEq] at h
  | x :: y :: xs, acc, ys, r, h => by
    rw [Nibbles.toBytes.go] at h
    rw [List.cons_append, List.cons_append, Nibbles.toBytes.go]
    exact go_append xs _ ys r h

theorem toBytes_append {a b : String} {x y : Bytes} (ha : Hex.toBytes a = some x)
    (hb : Hex.toBytes b = some y) : Hex.toBytes (a ++ b) = some (x ++ y) := by
  unfold Hex.toBytes at ha hb ⊢
  rw [String.toList_append, List.mapM_append]
  obtain ⟨na, hna, ha⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨nb, hnb, hb⟩ := Option.bind_eq_some_iff.mp hb
  rw [hna, hnb]
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  unfold Nibbles.toBytes at ha hb ⊢
  rw [go_append na [] nb x ha, hb, Option.map_some]

/-- **A joined hex string decodes line by line.** -/
theorem toBytes_join : ∀ {ls : List String} {bs : List Bytes}, ls.mapM Hex.toBytes = some bs →
    Hex.toBytes (String.join ls) = some bs.flatten
  | [], bs, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    rfl
  | l :: ls, bs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨x, hx, xs, hxs, rfl⟩ := h
    rw [String.join_cons, List.flatten_cons]
    exact toBytes_append hx (toBytes_join hxs)

/-- Split a `mapM` at `n`. -/
theorem mapM_split {α β : Type} {f : α → Option β} {L : List α} (n : Nat) {b1 b2 : List β}
    (h1 : (L.take n).mapM f = some b1) (h2 : (L.drop n).mapM f = some b2) :
    L.mapM f = some (b1 ++ b2) := by
  rw [← List.take_append_drop n L, List.mapM_append, h1, h2]
  rfl

end Blanc.V4.HexJoin

import Blanc.NativePilot.Compiler.Syntax

/-!
# Native Blanc compiler: decode, boundary walk and exact execution

Proves against Jaune's `Frame.Running`, `Frame.State`, `Frame.Run`, `Frame.run_iff` and
`noPushBefore_peel`:

1. **Byte-slice decoding**: Every byte sequence emitted by `NextOp.toBytes`, `HaltOp.toUInt8`,
   `JumpOp.toUInt8`, and `PUSH2` decodes via `ByteArray.getOp` to the exact AST instruction.
2. **Jump-destination boundary walk**: Every `JUMPDEST` emitted by `Func.compile` (in `.branch`)
   and `Table.compile` (at every table entry) satisfies `noPushBefore code loc 32 = true`, hence
   `jumpable code loc = true`.
3. **Exact execution soundness (`Prog.compile_sound`, `Prog.compile_run_eq`)**: Every derivation of
   `Prog.RunExact p ctx s (.exit out)` over compiled bytecode `code` produces a Jaune
   `Frame.Run ⟨0, ctx, s⟩ (.exit out)` and therefore `Frame.run ⟨0, ctx, s⟩ = out` (supporting
   same-frame steps, child calls via `enter`/`settle`/`resumeCaller`, exact branch/call gas
   charges `13`/`14`/`12`, and exact stack headroom `< 1024`).
-/

namespace Blanc.NativePilot.Compiler

open Jaune Blanc.Lift

/-! ### Low-level `ByteArray` / `List.Slice` bridges -/

private lemma byteArray_toList_loop_step (bs : ByteArray) (i : Nat) (r : List UInt8)
    (h : i < bs.size) :
    _root_.ByteArray.toList.loop bs i r = _root_.ByteArray.toList.loop bs (i + 1) (bs[i] :: r) := by
  conv => lhs; unfold _root_.ByteArray.toList.loop
  rw [ite_eq_left h]
  congr 2
  conv => lhs; whnf
  generalize Nat.decLt _ _ = d
  cases d with
  | isFalse h' => exact absurd h h'
  | isTrue _ => rfl

theorem byteArray_toList_eq_data_toList (xs : ByteArray) :
    xs.toList = xs.data.toList := by
  have gen :
      ∀ xs ys : List UInt8,
        _root_.ByteArray.toList.loop
          ⟨⟨xs ++ ys⟩⟩ xs.length xs.reverse = xs ++ ys := by
    intro xs ys
    induction ys generalizing xs with
    | nil =>
      unfold _root_.ByteArray.toList.loop
      rw [ite_eq_right _, List.reverse_reverse, List.append_nil]
      simp only [ByteArray.size, List.append_nil, List.size_toArray, lt_self_iff_false,
          not_false_eq_true]
    | cons y ys ih =>
      rw [byteArray_toList_loop_step _ _ _ (by simp only [ByteArray.size, List.size_toArray,
          List.length_append, List.length_cons, lt_add_iff_pos_right, add_pos_iff, zero_lt_one,
          or_true])]
      have hrw : (⟨⟨xs ++ y :: ys⟩⟩ : ByteArray)[xs.length]'(by simp only [ByteArray.size,
          List.size_toArray, List.length_append, List.length_cons, lt_add_iff_pos_right,
          add_pos_iff, zero_lt_one, or_true]) = y := by
        simp only [ByteArray.getElem_eq_getElem_data, List.getElem_toArray, Std.le_refl,
            List.getElem_append_right, tsub_self, List.getElem_cons_zero]
      have hrw' : xs.length + 1 = (xs ++ [y]).length := by
        simp only [List.length_append, List.length_cons, List.length_nil, zero_add]
      have hrw'' : y :: xs.reverse = (xs ++ [y]).reverse := by
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append]
      rw [hrw, List.append_cons, hrw', hrw'', ih]
  rcases xs with ⟨⟨xs⟩⟩
  exact gen [] xs

theorem byteArray_size_eq_length_toList (xs : ByteArray) :
    xs.size = xs.toList.length := by
  simp only [ByteArray.size, Array.size]
  rw [byteArray_toList_eq_data_toList]

theorem getElem_of_slice_cons {cd : ByteArray} {k : Nat} {b : UInt8} {rest : Bytes}
    (h : List.Slice cd.toList k (b :: rest)) :
    ∃ hk : k < cd.size, cd[k] = b := by
  have hget : cd.toList[k]? = some b := List.getElem?_eq_of_slice h
  have hlt_list : k < cd.toList.length := (List.getElem?_eq_some_iff.mp hget).1
  have hk : k < cd.size := by rw [byteArray_size_eq_length_toList]; exact hlt_list
  refine ⟨hk, ?_⟩
  rw [byteArray_toList_eq_data_toList, Array.getElem?_toList] at hget
  exact (Array.getElem?_eq_some_iff.mp hget).choose_spec

theorem byteD_of_slice_cons {cd : ByteArray} {k : Nat} {b : UInt8} {rest : Bytes}
    (h : List.Slice cd.toList k (b :: rest)) :
    cd.byteD k = b := by
  obtain ⟨hk, hb⟩ := getElem_of_slice_cons h
  simp only [ByteArray.byteD, hk, ↓reduceDIte, hb]

theorem sliceD_of_slice {cd : ByteArray} {k : Nat} {ys : Bytes}
    (h : List.Slice cd.toList k ys) :
    cd.sliceD k ys.length 0 = ys := by
  induction ys generalizing k with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨hk, hb⟩ := getElem_of_slice_cons h
    have hsuf : List.Slice cd.toList (k + 1) bs := by
      have h' : List.Slice cd.toList k ([b] ++ bs) := h
      simpa only [List.length_cons, List.length_nil, zero_add] using List.slice_suffix h'
    simp only [List.length_cons, ByteArray.sliceD, hk, ↓reduceDIte, hb, ih hsuf]

theorem noPushBefore_zero (cd : ByteArray) (m : Nat) : noPushBefore cd 0 m = true := by
  cases m <;> rfl

/-- A successful `guard` gives its condition. -/
theorem guard_eq_some_prop {P : Prop} [Decidable P] {u : Unit}
    (h : (guard P : Option Unit) = some u) : P := by
  unfold guard at h
  split at h
  · assumption
  · cases h

private theorem guard_bool_eq_some {b : Bool} {u : Unit}
    (h : (guard (b = true) : Option Unit) = some u) : b = true :=
  guard_eq_some_prop h

/-! ### Decoding lemmas for emitted instructions -/

private def decodeByte (cd : ByteArray) (pc : Nat) (b : UInt8) : Option Op :=
  match h : b.toOpClass with
  | .plain =>
    match b with
    | 0xE6 => some (.next (.dupn (cd.byteD (pc + 1))))
    | 0xE7 => some (.next (.swapn (cd.byteD (pc + 1))))
    | 0xE8 => some (.next (.exchange (cd.byteD (pc + 1))))
    | _ => b.toPlainOp <&> (.next ∘ .plain)
  | .message => b.toMessageOp <&> (.next ∘ .message)
  | .jump => b.toJumpOp <&> .jump
  | .halt => b.toHaltOp <&> .halt
  | .push =>
    let le := le_of_toOpClass_eq_push b h
    let bs : Bytes := cd.sliceD (pc + 1) (b.toNat - 95) 0
    let le' : bs.length ≤ 32 := by simp only [ByteArray.length_sliceD, tsub_le_iff_right,
        Nat.reduceAdd, le, bs]
    some <| .next <| .push bs le'

private theorem getOp_eq_of_byte {cd : ByteArray} {pc : Nat} (hk : pc < cd.size)
    {b : UInt8} (hb : cd[pc] = b) :
    cd.getOp pc = decodeByte cd pc b := by
  have h1 : cd.getOp pc = decodeByte cd pc cd[pc] := by
    unfold ByteArray.getOp decodeByte
    rw [dite_eq_left hk]
    dsimp only
    rfl
  rw [h1, hb]

theorem getOp_of_slice_plain {cd : ByteArray} {pc : Nat} {o : PlainOp}
    (h : List.Slice cd.toList pc [PlainOp.toUInt8 o]) :
    NextOp.At cd pc (.plain o) := by
  obtain ⟨hk, hb⟩ := getElem_of_slice_cons h
  unfold NextOp.At
  rw [getOp_eq_of_byte hk hb]
  unfold decodeByte
  have hcls := PlainOp.toOpClass_toUInt8 o
  have hne := PlainOp.toUInt8_ne_eip8024 o
  have hdec := PlainOp.toPlainOp_toUInt8 o
  generalize hbe : PlainOp.toUInt8 o = b at hcls hne hdec
  have h1 : b ≠ 0xE6 := hne.1
  have h2 : b ≠ 0xE7 := hne.2.1
  have h3 : b ≠ 0xE8 := hne.2.2
  split
  · split
    · exfalso; exact h1 rfl
    · exfalso; exact h2 rfl
    · exfalso; exact h3 rfl
    · rw [hdec]; rfl
  · rw [hcls] at *; cases ‹_›
  · rw [hcls] at *; cases ‹_›
  · rw [hcls] at *; cases ‹_›
  · rw [hcls] at *; cases ‹_›

theorem getOp_of_slice_message {cd : ByteArray} {pc : Nat} {o : MessageOp}
    (h : List.Slice cd.toList pc [MessageOp.toUInt8 o]) :
    NextOp.At cd pc (.message o) := by
  obtain ⟨hk, hb⟩ := getElem_of_slice_cons h
  unfold NextOp.At
  rw [getOp_eq_of_byte hk hb]
  unfold decodeByte
  have hcls := MessageOp.toOpClass_toUInt8 o
  have hdec := MessageOp.toMessageOp_toUInt8 o
  split
  · rw [hcls] at *; cases ‹_›
  · rw [hdec]; rfl
  · rw [hcls] at *; cases ‹_›
  · rw [hcls] at *; cases ‹_›
  · rw [hcls] at *; cases ‹_›

theorem getOp_of_slice_push {cd : ByteArray} {pc : Nat} {bs : Bytes} (hb : bs.length ≤ 32)
    (h : List.Slice cd.toList pc (pushToB8L bs)) :
    NextOp.At cd pc (.push bs hb) := by
  obtain ⟨hk, hbyte⟩ := getElem_of_slice_cons h
  have hsuf : List.Slice cd.toList (pc + 1) bs := by
    have h' : List.Slice cd.toList pc ([pushToB8 bs] ++ bs) := h
    simpa only [List.length_cons, List.length_nil, zero_add] using List.slice_suffix h'
  unfold NextOp.At
  rw [getOp_eq_of_byte hk hbyte]
  unfold decodeByte
  have hcls := pushToB8_toOpClass hb
  have hnat := pushToB8_toNat hb
  have hlen : (pushToB8 bs).toNat - 95 = bs.length := by omega
  split
  · rw [hcls] at *; cases ‹_›
  · rw [hcls] at *; cases ‹_›
  · rw [hcls] at *; cases ‹_›
  · rw [hcls] at *; cases ‹_›
  · dsimp only
    congr 2
    apply NextOp.push_congr
    rw [hlen]
    exact sliceD_of_slice hsuf

theorem getOp_of_slice_next {cd : ByteArray} {pc : Nat} {i : NextOp}
    (h : List.Slice cd.toList pc (NextOp.toBytes i)) :
    NextOp.At cd pc i := by
  cases i with
  | plain o => exact getOp_of_slice_plain h
  | message o => exact getOp_of_slice_message h
  | push bs hb => exact getOp_of_slice_push hb h
  | dupn a =>
    obtain ⟨hk, hb⟩ := getElem_of_slice_cons h
    have hsuf : List.Slice cd.toList (pc + 1) [a] := by
      have h' : List.Slice cd.toList pc ([0xE6] ++ [a]) := h
      simpa only [List.length_cons, List.length_nil, zero_add] using List.slice_suffix h'
    unfold NextOp.At
    rw [getOp_eq_of_byte hk hb]
    have ha := byteD_of_slice_cons hsuf
    change some (Op.next (NextOp.dupn (cd.byteD (pc + 1)))) = some (Op.next (NextOp.dupn a))
    rw [ha]
  | swapn a =>
    obtain ⟨hk, hb⟩ := getElem_of_slice_cons h
    have hsuf : List.Slice cd.toList (pc + 1) [a] := by
      have h' : List.Slice cd.toList pc ([0xE7] ++ [a]) := h
      simpa only [List.length_cons, List.length_nil, zero_add] using List.slice_suffix h'
    unfold NextOp.At
    rw [getOp_eq_of_byte hk hb]
    have ha := byteD_of_slice_cons hsuf
    change some (Op.next (NextOp.swapn (cd.byteD (pc + 1)))) = some (Op.next (NextOp.swapn a))
    rw [ha]
  | exchange a =>
    obtain ⟨hk, hb⟩ := getElem_of_slice_cons h
    have hsuf : List.Slice cd.toList (pc + 1) [a] := by
      have h' : List.Slice cd.toList pc ([0xE8] ++ [a]) := h
      simpa only [List.length_cons, List.length_nil, zero_add] using List.slice_suffix h'
    unfold NextOp.At
    rw [getOp_eq_of_byte hk hb]
    have ha := byteD_of_slice_cons hsuf
    change some (Op.next (NextOp.exchange (cd.byteD (pc + 1)))) = some (Op.next (NextOp.exchange a))
    rw [ha]

theorem getOp_of_slice_halt {cd : ByteArray} {pc : Nat} {o : HaltOp}
    (h : List.Slice cd.toList pc [o.toUInt8]) :
    HaltOp.At cd pc o := by
  obtain ⟨hk, hb⟩ := getElem_of_slice_cons h
  unfold HaltOp.At
  rw [getOp_eq_of_byte hk hb]
  unfold decodeByte
  have hcls := HaltOp.toOpClass_toUInt8 o
  split
  · rw [hcls] at *; cases ‹_›
  · rw [hcls] at *; cases ‹_›
  · rw [hcls] at *; cases ‹_›
  · rw [toHaltOp_toUInt8]; rfl
  · rw [hcls] at *; cases ‹_›

theorem getOp_of_slice_jump {cd : ByteArray} {pc : Nat} {j : JumpOp}
    (h : List.Slice cd.toList pc [j.toUInt8]) :
    cd.getOp pc = some (.jump j) := by
  obtain ⟨hk, hb⟩ := getElem_of_slice_cons h
  rw [getOp_eq_of_byte hk hb]
  unfold decodeByte
  have hcls := JumpOp.toOpClass_toUInt8 j
  split
  · rw [hcls] at *; cases ‹_›
  · rw [hcls] at *; cases ‹_›
  · rw [toJumpOp_toUInt8]; rfl
  · rw [hcls] at *; cases ‹_›
  · rw [hcls] at *; cases ‹_›

theorem jumpable_of_slice_jumpdest {cd : ByteArray} {loc : Nat}
    (h : List.Slice cd.toList loc [JumpOp.toUInt8 .jumpdest])
    (hnp : noPushBefore cd loc 32 = true) :
    jumpable cd loc = true := by
  obtain ⟨hk, hb⟩ := getElem_of_slice_cons h
  unfold jumpable
  rw [dite_eq_left hk, ite_eq_left hb]
  exact hnp

/-! ### Instruction-boundary (`noPushBefore`) preservation across compiled code -/

private theorem decodeSingle_not_push (a : UInt8) (h : (decodeSingle a).isSome = true) :
    a.toNat < 96 ∨ 127 < a.toNat := by
  unfold decodeSingle at h
  by_cases hc : a ≤ 0x5A ∨ 0x80 ≤ a
  · rcases hc with h1 | h2
    · left; have := UInt8.le_iff_toNat_le.mp h1; change a.toNat ≤ 90 at this; omega
    · right; have := UInt8.le_iff_toNat_le.mp h2; change 128 ≤ a.toNat at this; omega
  · simp only [hc, ↓reduceIte, Option.isSome_none, Bool.false_eq_true] at h

private theorem decodePair_not_push (a : UInt8) (h : (decodePair a).isSome = true) :
    a.toNat < 96 ∨ 127 < a.toNat := by
  unfold decodePair at h
  by_cases hc : a ≤ 0x51 ∨ 0x80 ≤ a
  · rcases hc with h1 | h2
    · left; have := UInt8.le_iff_toNat_le.mp h1; change a.toNat ≤ 81 at this; omega
    · right; have := UInt8.le_iff_toNat_le.mp h2; change 128 ≤ a.toNat at this; omega
  · simp only [hc, ↓reduceIte, Option.isSome_none, Bool.false_eq_true] at h

theorem noPushBefore_nextOp {cd : ByteArray} {k : Nat} {i : NextOp} {zs : Bytes}
    (hacc : NextOp.immAccepted i = true)
    (h : List.Slice cd.toList k (NextOp.toBytes i ++ zs))
    (hnp : noPushBefore cd k 32 = true) :
    noPushBefore cd (k + i.size) 32 = true ∧ List.Slice cd.toList (k + i.size) zs := by
  cases i with
  | plain o =>
    exact noPushBefore_peel (b := PlainOp.toUInt8 o) (ys := []) (zs := zs)
      h hnp rfl (Or.inr ⟨PlainOp.toUInt8_not_push o, rfl⟩)
  | message o =>
    exact noPushBefore_peel (b := MessageOp.toUInt8 o) (ys := []) (zs := zs)
      h hnp rfl (Or.inr ⟨MessageOp.toUInt8_not_push o, rfl⟩)
  | push bs hb =>
    cases bs with
    | nil =>
      exact noPushBefore_peel (b := 0x5F) (ys := []) (zs := zs)
        h hnp rfl (Or.inr ⟨by decide, rfl⟩)
    | cons b bs' =>
      have hnat := pushToB8_toNat hb
      have hlen : (b :: bs').length ≥ 1 := Nat.succ_le_succ (Nat.zero_le _)
      exact noPushBefore_peel (b := pushToB8 (b :: bs')) (ys := b :: bs') (zs := zs)
        h hnp (by simp only [NextOp.size, List.length_cons])
        (Or.inl ⟨by omega, by omega, by simp only [NextOp.size, List.length_cons, hnat]; omega⟩)
  | dupn a =>
    have h1 := noPushBefore_peel (b := 0xE6) (ys := []) (zs := a :: zs)
      (by simpa only [List.cons_append, List.nil_append,
          NextOp.toBytes] using h) hnp rfl (Or.inr ⟨by decide, rfl⟩)
    have h2 := noPushBefore_peel (b := a) (ys := []) (zs := zs)
      h1.2 h1.1 rfl (Or.inr ⟨decodeSingle_not_push a hacc, rfl⟩)
    simpa only [NextOp.size, List.length_nil, zero_add, Nat.add_assoc, Nat.reduceAdd] using h2
  | swapn a =>
    have h1 := noPushBefore_peel (b := 0xE7) (ys := []) (zs := a :: zs)
      (by simpa only [List.cons_append, List.nil_append,
          NextOp.toBytes] using h) hnp rfl (Or.inr ⟨by decide, rfl⟩)
    have h2 := noPushBefore_peel (b := a) (ys := []) (zs := zs)
      h1.2 h1.1 rfl (Or.inr ⟨decodeSingle_not_push a hacc, rfl⟩)
    simpa only [NextOp.size, List.length_nil, zero_add, Nat.add_assoc, Nat.reduceAdd] using h2
  | exchange a =>
    have h1 := noPushBefore_peel (b := 0xE8) (ys := []) (zs := a :: zs)
      (by simpa only [List.cons_append, List.nil_append,
          NextOp.toBytes] using h) hnp rfl (Or.inr ⟨by decide, rfl⟩)
    have h2 := noPushBefore_peel (b := a) (ys := []) (zs := zs)
      h1.2 h1.1 rfl (Or.inr ⟨decodePair_not_push a hacc, rfl⟩)
    simpa only [NextOp.size, List.length_nil, zero_add, Nat.add_assoc, Nat.reduceAdd] using h2

theorem noPushBefore_push2 {cd : ByteArray} {k : Nat} {hi lo : UInt8} {zs : Bytes}
    (h : List.Slice cd.toList k (([0x61, hi, lo] : Bytes) ++ zs))
    (hnp : noPushBefore cd k 32 = true) :
    noPushBefore cd (k + 3) 32 = true ∧ List.Slice cd.toList (k + 3) zs :=
  noPushBefore_peel (b := 0x61) (ys := [hi, lo]) (zs := zs)
    h hnp rfl (Or.inl ⟨by decide, by decide, by decide⟩)

theorem noPushBefore_compile_func {cd : ByteArray} {l : List (Nat × Func)} :
    ∀ {f : Func} {k : Nat} {bs zs : Bytes},
      Func.compile l k f = some bs →
      List.Slice cd.toList k (bs ++ zs) →
      noPushBefore cd k 32 = true →
      noPushBefore cd (k + bs.length) 32 = true ∧ List.Slice cd.toList (k + bs.length) zs := by
  intro f
  induction f with
  | last o =>
    intro k bs zs hcomp hslice hnp
    simp only [Func.compile, Option.pure_def, Option.some.injEq] at hcomp
    subst hcomp
    exact noPushBefore_peel (b := o.toUInt8) (ys := []) (zs := zs)
      hslice hnp rfl (Or.inr ⟨HaltOp.toUInt8_not_push o, rfl⟩)
  | next i p ih =>
    intro k bs zs hcomp hslice hnp
    simp only [Func.compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hcomp
    rcases hcomp with ⟨_, hguard, pbs, hp, rfl⟩
    have hacc := guard_bool_eq_some hguard
    have hslice' : List.Slice cd.toList k (NextOp.toBytes i ++ (pbs ++ zs)) := by
      simpa only [List.append_assoc] using hslice
    obtain ⟨hnp1, hs1⟩ := noPushBefore_nextOp hacc hslice' hnp
    obtain ⟨hnp2, hs2⟩ := ih hp hs1 hnp1
    rw [List.length_append, NextOp.length_toBytes, ← Nat.add_assoc]
    exact ⟨hnp2, hs2⟩
  | branch p q ihp ihq =>
    intro k bs zs hcomp hslice hnp
    simp only [Func.compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hcomp
    rcases hcomp with ⟨pbs, hp, _, _, qbs, hq, rfl⟩
    let loc := k + pbs.length + 4
    have hs0 : List.Slice cd.toList k
        (([0x61, (loc >>> 8).toUInt8, loc.toUInt8] : Bytes) ++
         ([JumpOp.toUInt8 .jumpi] ++ (pbs ++ ([JumpOp.toUInt8 .jumpdest] ++ (qbs ++ zs))))) := by
      simpa only [Nat.toUInt8_eq, UInt8.ofNat_add, UInt8.reduceOfNat, List.cons_append,
          List.nil_append, List.append_assoc, loc] using hslice
    obtain ⟨hnp1, hs1⟩ := noPushBefore_push2 hs0 hnp
    obtain ⟨hnp2, hs2⟩ := noPushBefore_peel (b := JumpOp.toUInt8 .jumpi) (ys := [])
      hs1 hnp1 rfl (Or.inr ⟨JumpOp.toUInt8_not_push .jumpi, rfl⟩)
    simp only [List.length_nil] at hnp2 hs2
    rw [show k + 3 + (0 + 1) = k + 4 by omega] at hnp2 hs2
    obtain ⟨hnp3, hs3⟩ := ihp hp hs2 hnp2
    rw [show k + 4 + pbs.length = loc by omega] at hnp3 hs3
    obtain ⟨hnp4, hs4⟩ := noPushBefore_peel (b := JumpOp.toUInt8 .jumpdest) (ys := [])
      hs3 hnp3 rfl (Or.inr ⟨JumpOp.toUInt8_not_push .jumpdest, rfl⟩)
    simp only [List.length_nil] at hnp4 hs4
    obtain ⟨hnp5, hs5⟩ := ihq hq hs4 hnp4
    have hlen : (([0x61] : Bytes) ++ [(loc >>> 8).toUInt8, loc.toUInt8] ++
        [JumpOp.toUInt8 .jumpi] ++ pbs ++ [JumpOp.toUInt8 .jumpdest] ++ qbs).length =
        4 + pbs.length + 1 + qbs.length := by
      simp only [Nat.toUInt8_eq, List.cons_append, List.nil_append, List.append_assoc,
          List.length_cons, List.length_append]; omega
    rw [hlen, show k + (4 + pbs.length + 1 + qbs.length) = loc + (0 + 1) + qbs.length by omega]
    exact ⟨hnp5, hs5⟩
  | call idx =>
    intro k bs zs hcomp hslice hnp
    simp only [Func.compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hcomp
    rcases hcomp with ⟨⟨loc, g⟩, _, _, _, rfl⟩
    have hs0 : List.Slice cd.toList k
        (([0x61, (loc >>> 8).toUInt8, loc.toUInt8] : Bytes) ++ ([JumpOp.toUInt8 .jump] ++ zs)) := by
      simpa only [Nat.toUInt8_eq, List.cons_append, List.nil_append] using hslice
    obtain ⟨hnp1, hs1⟩ := noPushBefore_push2 hs0 hnp
    obtain ⟨hnp2, hs2⟩ := noPushBefore_peel (b := JumpOp.toUInt8 .jump) (ys := [])
      hs1 hnp1 rfl (Or.inr ⟨JumpOp.toUInt8_not_push .jump, rfl⟩)
    simp only [List.length_nil] at hnp2 hs2
    have hlen : (([0x61] : Bytes) ++ [(loc >>> 8).toUInt8, loc.toUInt8] ++ [JumpOp.toUInt8 .jump]).length = 4 := rfl
    rw [hlen, show k + 4 = k + 3 + (0 + 1) by omega]
    exact ⟨hnp2, hs2⟩

theorem table_jumpable {cd : ByteArray} {l : List (Nat × Func)} :
    ∀ {k : Nat} {fs : List Func} {bs zs : Bytes},
      Table.compile l (table k fs) = some bs →
      List.Slice cd.toList k (bs ++ zs) →
      noPushBefore cd k 32 = true →
      ∀ {idx : Nat} {loc : Nat} {f : Func}, (table k fs)[idx]? = some (loc, f) →
        ∃ cp post,
          Func.compile l (loc + 1) f = some cp ∧
          cd.getOp loc = some (.jump .jumpdest) ∧
          jumpable cd loc = true ∧
          noPushBefore cd (loc + 1) 32 = true ∧
          List.Slice cd.toList (loc + 1) (cp ++ post) := by
  intro k fs
  induction fs generalizing k with
  | nil =>
    intro bs zs _ _ _ idx loc f hget
    simp only [table, List.length_nil, not_lt_zero, not_false_eq_true, getElem?_neg,
        reduceCtorEq] at hget
  | cons g gs ih =>
    intro bs zs hcomp hslice hnp idx loc f hget
    obtain ⟨cp, cl', hcp, hcl, rfl⟩ := Table.compile_cons_eq_some hcomp
    have hslice0 : List.Slice cd.toList k ([JumpOp.toUInt8 .jumpdest] ++ (cp ++ (cl' ++ zs))) := by
      simpa only [List.cons_append, List.nil_append, List.append_assoc] using hslice
    obtain ⟨hnp1, hs1⟩ := noPushBefore_peel (b := JumpOp.toUInt8 .jumpdest) (ys := [])
      hslice0 hnp rfl (Or.inr ⟨JumpOp.toUInt8_not_push .jumpdest, rfl⟩)
    cases idx with
    | zero =>
      simp only [table, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget
      rcases hget with ⟨rfl, rfl⟩
      have hjd_slice : List.Slice cd.toList k [JumpOp.toUInt8 .jumpdest] :=
        List.slice_prefix hslice0
      exact ⟨cp, cl' ++ zs, hcp, getOp_of_slice_jump hjd_slice,
        jumpable_of_slice_jumpdest hjd_slice hnp, hnp1, hs1⟩
    | succ idx' =>
      simp only [table, List.getElem?_cons_succ] at hget
      obtain ⟨hnp2, hs2⟩ := noPushBefore_compile_func hcp hs1 hnp1
      have hlen_cp := Func.length_compile hcp
      rw [hlen_cp, show k + 1 + compsize g = k + compsize g + 1 by omega] at hnp2 hs2
      exact ih hcl hs2 hnp2 hget

/-! ### Exact-gas, exact-state operational semantics of compiled `Func` and `Prog` -/

/-- Exact operational semantics of a `Func` over a static jump table `fs`, directly targeting
Jaune's `Frame.Run.End`. -/
inductive Func.RunExact (fs : List Func) (ctx : CallContext) :
    Frame.State → Func → Frame.Run.End → Prop
  | last {s o out} :
      HaltOp.step ctx s o = out →
      Func.RunExact fs ctx s (.last o) (.exit out)
  | nextExit {s i f exitVal} :
      (∀ pc, NextOp.step ⟨pc, ctx, s⟩ i = .exit exitVal) →
      Func.RunExact fs ctx s (.next i f) (.exit (.ok exitVal))
  | nextStep {s s' i f e} :
      (∀ pc, NextOp.step ⟨pc, ctx, s⟩ i = .next (pc + i.size) s') →
      Func.RunExact fs ctx s' f e →
      Func.RunExact fs ctx s (.next i f) e
  | nextSpawnDone {s i f child pending result s' e} :
      (∀ pc, NextOp.step ⟨pc, ctx, s⟩ i = .spawn child pending (pc + i.size)) →
      enter child = .done result →
      resumeCaller ctx.block.rules child pending result = .ok s' →
      Func.RunExact fs ctx s' f e →
      Func.RunExact fs ctx s (.next i f) e
  | nextSpawnDoneEnd {s i f child pending result out} :
      (∀ pc, NextOp.step ⟨pc, ctx, s⟩ i = .spawn child pending (pc + i.size)) →
      enter child = .done result →
      resumeCaller ctx.block.rules child pending result = .error out →
      Func.RunExact fs ctx s (.next i f) (.exit out)
  | nextSpawnRan {s i f child pending cr raw s' e} :
      (∀ pc, NextOp.step ⟨pc, ctx, s⟩ i = .spawn child pending (pc + i.size)) →
      enter child = .run cr →
      Nonempty (Frame.Run cr (.exit raw)) →
      resumeCaller ctx.block.rules child pending (raw >>= settle child) = .ok s' →
      Func.RunExact fs ctx s' f e →
      Func.RunExact fs ctx s (.next i f) e
  | nextSpawnRanEnd {s i f child pending cr raw out} :
      (∀ pc, NextOp.step ⟨pc, ctx, s⟩ i = .spawn child pending (pc + i.size)) →
      enter child = .run cr →
      Nonempty (Frame.Run cr (.exit raw)) →
      resumeCaller ctx.block.rules child pending (raw >>= settle child) = .error out →
      Func.RunExact fs ctx s (.next i f) (.exit out)
  | branchZero {s rest f g e} :
      s.machine.stack = 0 :: rest →
      13 ≤ s.machine.gasLeft →
      rest.length + 1 < 1024 →
      Func.RunExact fs ctx (wordPost s rest 13) f e →
      Func.RunExact fs ctx s (.branch f g) e
  | branchSucc {s w rest f g e} :
      w ≠ 0 →
      s.machine.stack = w :: rest →
      14 ≤ s.machine.gasLeft →
      rest.length + 1 < 1024 →
      Func.RunExact fs ctx (wordPost s rest 14) g e →
      Func.RunExact fs ctx s (.branch f g) e
  | call {s k f e} :
      fs[k]? = some f →
      12 ≤ s.machine.gasLeft →
      s.machine.stack.length < 1024 →
      Func.RunExact fs ctx (wordPost s s.machine.stack 12) f e →
      Func.RunExact fs ctx s (.call k) e

/-- Whole-program exact run, entered at `pc = 0` (`JUMPDEST` costs 1 gas). -/
def Prog.RunExact (p : Prog) (ctx : CallContext) (s : Frame.State) (e : Frame.Run.End) : Prop :=
  1 ≤ s.machine.gasLeft ∧
  Func.RunExact (p.main :: p.aux) ctx (wordPost s s.machine.stack 1) p.main e

/-! ### Main compiler soundness theorem -/

private theorem table_getElem?_of_list {k : Nat} {fs : List Func} {idx : Nat} {f : Func}
    (h : fs[idx]? = some f) :
    ∃ loc, (table k fs)[idx]? = some (loc, f) := by
  induction fs generalizing k idx with
  | nil => simp only [List.length_nil, not_lt_zero, not_false_eq_true, getElem?_neg,
      reduceCtorEq] at h
  | cons g gs ih =>
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨k, rfl⟩
    | succ idx' =>
      simp only [List.getElem?_cons_succ] at h
      obtain ⟨loc, hloc⟩ := ih h (k := k + compsize g + 1)
      exact ⟨loc, hloc⟩

/-- Two consecutive stack updates and charges are one. -/
theorem wordPost_wordPost (s : Frame.State) (S1 S2 : List U256) (c1 c2 : Nat) :
    wordPost (wordPost s S1 c1) S2 c2 = wordPost s S2 (c1 + c2) := by
  simp only [wordPost, Nat.sub_sub]

/-- **Compiled `Func` soundness**: whenever `f` is compiled at `pc` inside `ctx.code` at a valid
instruction boundary and `table` entries live in `ctx.code`, any `Func.RunExact` derivation yields
a real Jaune `Frame.Run` from `⟨pc, ctx, s⟩`. -/
theorem Func.compile_sound {p : Prog} {bs : Bytes} {ctx : CallContext}
    (hprog : Prog.compile p = some bs) (hcode : ctx.code = ByteArray.mk bs.toArray)
    {s : Frame.State} {f : Func} {e : Frame.Run.End}
    (hrun : Func.RunExact (p.main :: p.aux) ctx s f e) :
    ∀ {pc : Nat} {cp post : Bytes},
      Func.compile (table 0 (p.main :: p.aux)) pc f = some cp →
      List.Slice ctx.code.toList pc (cp ++ post) →
      noPushBefore ctx.code pc 32 = true →
      Nonempty (Frame.Run ⟨pc, ctx, s⟩ e) := by
  have hcode_list : ctx.code.toList = bs := by
    rw [hcode, byteArray_toList_eq_data_toList]
  have htable_slice : List.Slice ctx.code.toList 0 (bs ++ []) := by
    rw [hcode_list, List.append_nil]; exact List.slice_refl _
  induction hrun with
  | @last s0 o0 out0 hstep =>
    intro pc cp post hcomp hslice _
    simp only [Func.compile, Option.pure_def, Option.some.injEq] at hcomp
    subst hcomp
    have hdec := getOp_of_slice_halt (List.slice_prefix hslice)
    have hs : step ⟨pc, ctx, s0⟩ = (HaltOp.step ctx s0 o0).map Step.exit := step_of_halt hdec
    rw [hstep] at hs
    exact ⟨Frame.Run.halt hs⟩
  | @nextExit s0 i0 f0 exitVal hstep =>
    intro pc cp post hcomp hslice _
    simp only [Func.compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hcomp
    rcases hcomp with ⟨_, _, pbs, _, rfl⟩
    have hslice' : List.Slice ctx.code.toList pc (NextOp.toBytes i0 ++ (pbs ++ post)) := by
      simpa only [List.append_assoc] using hslice
    have hdec := getOp_of_slice_next (List.slice_prefix hslice')
    have hs : step ⟨pc, ctx, s0⟩ = .ok (.exit exitVal) := by
      rw [step_of_next hdec, hstep pc]
    exact ⟨Frame.Run.halt hs⟩
  | @nextStep s0 s1 i0 f0 e0 hstep _ ih =>
    intro pc cp post hcomp hslice hnp
    simp only [Func.compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hcomp
    rcases hcomp with ⟨_, hguard, pbs, hp, rfl⟩
    have hacc := guard_bool_eq_some hguard
    have hslice' : List.Slice ctx.code.toList pc (NextOp.toBytes i0 ++ (pbs ++ post)) := by
      simpa only [List.append_assoc] using hslice
    have hdec := getOp_of_slice_next (List.slice_prefix hslice')
    have hs : step ⟨pc, ctx, s0⟩ = .ok (.next (pc + i0.size) s1) := by
      rw [step_of_next hdec, hstep pc]
    obtain ⟨hnp1, hs1⟩ := noPushBefore_nextOp hacc hslice' hnp
    obtain ⟨rest⟩ := ih hp hs1 hnp1
    exact ⟨Frame.Run.next hs rest⟩
  | @nextSpawnDone s0 i0 f0 child pending result s1 e0 hstep he hr _ ih =>
    intro pc cp post hcomp hslice hnp
    simp only [Func.compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hcomp
    rcases hcomp with ⟨_, hguard, pbs, hp, rfl⟩
    have hacc := guard_bool_eq_some hguard
    have hslice' : List.Slice ctx.code.toList pc (NextOp.toBytes i0 ++ (pbs ++ post)) := by
      simpa only [List.append_assoc] using hslice
    have hdec := getOp_of_slice_next (List.slice_prefix hslice')
    have hs : step ⟨pc, ctx, s0⟩ = .ok (.spawn child pending (pc + i0.size)) := by
      rw [step_of_next hdec, hstep pc]
    obtain ⟨hnp1, hs1⟩ := noPushBefore_nextOp hacc hslice' hnp
    obtain ⟨rest⟩ := ih hp hs1 hnp1
    exact ⟨Frame.Run.callDone hs he hr rest⟩
  | @nextSpawnDoneEnd s0 i0 f0 child pending result out0 hstep he hr =>
    intro pc cp post hcomp hslice _
    simp only [Func.compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hcomp
    rcases hcomp with ⟨_, _, pbs, _, rfl⟩
    have hslice' : List.Slice ctx.code.toList pc (NextOp.toBytes i0 ++ (pbs ++ post)) := by
      simpa only [List.append_assoc] using hslice
    have hdec := getOp_of_slice_next (List.slice_prefix hslice')
    have hs : step ⟨pc, ctx, s0⟩ = .ok (.spawn child pending (pc + i0.size)) := by
      rw [step_of_next hdec, hstep pc]
    exact ⟨Frame.Run.callDoneEnd hs he hr⟩
  | @nextSpawnRan s0 i0 f0 child pending cr raw s1 e0 hstep he hchild hr _ ih =>
    intro pc cp post hcomp hslice hnp
    simp only [Func.compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hcomp
    rcases hcomp with ⟨_, hguard, pbs, hp, rfl⟩
    have hacc := guard_bool_eq_some hguard
    have hslice' : List.Slice ctx.code.toList pc (NextOp.toBytes i0 ++ (pbs ++ post)) := by
      simpa only [List.append_assoc] using hslice
    have hdec := getOp_of_slice_next (List.slice_prefix hslice')
    have hs : step ⟨pc, ctx, s0⟩ = .ok (.spawn child pending (pc + i0.size)) := by
      rw [step_of_next hdec, hstep pc]
    obtain ⟨hnp1, hs1⟩ := noPushBefore_nextOp hacc hslice' hnp
    obtain ⟨childRun⟩ := hchild
    obtain ⟨rest⟩ := ih hp hs1 hnp1
    exact ⟨Frame.Run.callRan hs he childRun hr rest⟩
  | @nextSpawnRanEnd s0 i0 f0 child pending cr raw out0 hstep he hchild hr =>
    intro pc cp post hcomp hslice _
    simp only [Func.compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hcomp
    rcases hcomp with ⟨_, _, pbs, _, rfl⟩
    have hslice' : List.Slice ctx.code.toList pc (NextOp.toBytes i0 ++ (pbs ++ post)) := by
      simpa only [List.append_assoc] using hslice
    have hdec := getOp_of_slice_next (List.slice_prefix hslice')
    have hs : step ⟨pc, ctx, s0⟩ = .ok (.spawn child pending (pc + i0.size)) := by
      rw [step_of_next hdec, hstep pc]
    obtain ⟨childRun⟩ := hchild
    exact ⟨Frame.Run.callRanEnd hs he childRun hr⟩
  | @branchZero s0 rest f0 g0 e0 hstk hgas hroom _ ih =>
    intro pc cp post hcomp hslice hnp
    simp only [Func.compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hcomp
    rcases hcomp with ⟨pbs, hp, _, _, qbs, _, rfl⟩
    let loc := pc + pbs.length + 4
    let locBytes : Bytes := [(loc >>> 8).toUInt8, loc.toUInt8]
    have hs0 : List.Slice ctx.code.toList pc
        (pushToB8L locBytes ++ ([JumpOp.toUInt8 .jumpi] ++ (pbs ++ ([JumpOp.toUInt8 .jumpdest] ++ (qbs ++ post))))) := by
      simpa only [pushToB8L, pushToB8, Nat.toUInt8_eq, UInt8.ofNat_add, UInt8.reduceOfNat,
          List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, UInt8.reduceAdd,
          List.cons_append, List.nil_append, List.append_assoc, loc, locBytes] using hslice
    have hdec1 : NextOp.At ctx.code pc (.push locBytes (by simp only [Nat.toUInt8_eq,
        List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, Nat.reduceLeDiff, locBytes])) :=
      getOp_of_slice_push (by simp only [Nat.toUInt8_eq, List.length_cons, List.length_nil,
          zero_add, Nat.reduceAdd, Nat.reduceLeDiff, locBytes]) (List.slice_prefix hs0)
    have hstep1 := Forward.step_push (r := ⟨pc, ctx, s0⟩) hdec1 (by simp only [Nat.toUInt8_eq,
        ne_eq, reduceCtorEq, not_false_eq_true, locBytes])
      (by dsimp only; unfold Gas.veryLow; omega) (by dsimp only; rw [hstk, List.length_cons]; exact hroom)
    have hs0' : List.Slice ctx.code.toList pc
        (([0x61, (loc >>> 8).toUInt8, loc.toUInt8] : Bytes) ++
         ([JumpOp.toUInt8 .jumpi] ++ (pbs ++ ([JumpOp.toUInt8 .jumpdest] ++ (qbs ++ post))))) := by
      simpa only [Nat.toUInt8_eq, UInt8.ofNat_add, UInt8.reduceOfNat, List.cons_append,
          List.nil_append, List.append_assoc, loc] using hslice
    obtain ⟨hnp1, hs1⟩ := noPushBefore_push2 hs0' hnp
    have hdec2 := getOp_of_slice_jump (List.slice_prefix hs1)
    have hstep2 := Forward.step_jumpi_fall
      (r := ⟨pc + locBytes.length + 1, ctx, wordPost s0 (locBytes.toU256 :: s0.machine.stack) Gas.veryLow⟩)
      (by simpa only [Nat.toUInt8_eq, List.length_cons, List.length_nil, zero_add, Nat.reduceAdd,
          locBytes] using hdec2) (by dsimp only [wordPost]; rw [hstk])
      (by dsimp only [wordPost]; unfold Gas.veryLow Gas.high; omega)
    obtain ⟨hnp2, hs2⟩ := noPushBefore_peel (b := JumpOp.toUInt8 .jumpi) (ys := [])
      hs1 hnp1 rfl (Or.inr ⟨JumpOp.toUInt8_not_push .jumpi, rfl⟩)
    simp only [List.length_nil] at hnp2 hs2
    rw [show pc + 3 + (0 + 1) = pc + 4 by omega] at hnp2 hs2
    obtain ⟨restRun⟩ := ih hp hs2 hnp2
    have hpost : wordPost (wordPost s0 (locBytes.toU256 :: s0.machine.stack) Gas.veryLow) rest Gas.high =
        wordPost s0 rest 13 := by
      rw [wordPost_wordPost]; rfl
    have hpc2 : pc + locBytes.length + 1 + 1 = pc + 4 := by
      simp only [Nat.toUInt8_eq, List.length_cons, List.length_nil, zero_add, Nat.reduceAdd,
        locBytes]
    rw [hpost, hpc2] at hstep2
    exact ⟨Frame.Run.next hstep1 (Frame.Run.next hstep2 restRun)⟩
  | @branchSucc s0 w rest f0 g0 e0 hw hstk hgas hroom _ ih =>
    intro pc cp post hcomp hslice hnp
    simp only [Func.compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hcomp
    rcases hcomp with ⟨pbs, hp, _, hgloc, qbs, hq, rfl⟩
    have hloc : pc + pbs.length + 4 < 2 ^ 16 := guard_eq_some_prop hgloc
    let loc := pc + pbs.length + 4
    let locBytes : Bytes := [(loc >>> 8).toUInt8, loc.toUInt8]
    have hs0 : List.Slice ctx.code.toList pc
        (pushToB8L locBytes ++ ([JumpOp.toUInt8 .jumpi] ++ (pbs ++ ([JumpOp.toUInt8 .jumpdest] ++ (qbs ++ post))))) := by
      simpa only [pushToB8L, pushToB8, Nat.toUInt8_eq, UInt8.ofNat_add, UInt8.reduceOfNat,
          List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, UInt8.reduceAdd,
          List.cons_append, List.nil_append, List.append_assoc, loc, locBytes] using hslice
    have hdec1 : NextOp.At ctx.code pc (.push locBytes (by simp only [Nat.toUInt8_eq,
        List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, Nat.reduceLeDiff, locBytes])) :=
      getOp_of_slice_push (by simp only [Nat.toUInt8_eq, List.length_cons, List.length_nil,
          zero_add, Nat.reduceAdd, Nat.reduceLeDiff, locBytes]) (List.slice_prefix hs0)
    have hstep1 := Forward.step_push (r := ⟨pc, ctx, s0⟩) hdec1 (by simp only [Nat.toUInt8_eq,
        ne_eq, reduceCtorEq, not_false_eq_true, locBytes])
      (by dsimp only; unfold Gas.veryLow; omega) (by dsimp only; rw [hstk, List.length_cons]; exact hroom)
    have hs0' : List.Slice ctx.code.toList pc
        (([0x61, (loc >>> 8).toUInt8, loc.toUInt8] : Bytes) ++
         ([JumpOp.toUInt8 .jumpi] ++ (pbs ++ ([JumpOp.toUInt8 .jumpdest] ++ (qbs ++ post))))) := by
      simpa only [Nat.toUInt8_eq, UInt8.ofNat_add, UInt8.reduceOfNat, List.cons_append,
          List.nil_append, List.append_assoc, loc] using hslice
    obtain ⟨hnp1, hs1⟩ := noPushBefore_push2 hs0' hnp
    have hdec2 := getOp_of_slice_jump (List.slice_prefix hs1)
    obtain ⟨hnp2, hs2⟩ := noPushBefore_peel (b := JumpOp.toUInt8 .jumpi) (ys := [])
      hs1 hnp1 rfl (Or.inr ⟨JumpOp.toUInt8_not_push .jumpi, rfl⟩)
    simp only [List.length_nil] at hnp2 hs2
    rw [show pc + 3 + (0 + 1) = pc + 4 by omega] at hnp2 hs2
    obtain ⟨hnp3, hs3⟩ := noPushBefore_compile_func hp hs2 hnp2
    rw [show pc + 4 + pbs.length = loc by omega] at hnp3 hs3
    have hjd_slice : List.Slice ctx.code.toList loc [JumpOp.toUInt8 .jumpdest] :=
      List.slice_prefix hs3
    have hdec3 := getOp_of_slice_jump hjd_slice
    have hjb := jumpable_of_slice_jumpdest hjd_slice hnp3
    have hloc_u256 : locBytes.toU256.toNat = loc := by
      rw [show locBytes.toU256 = loc.toU256 from toU256_push2_loc hloc, U256.toNat_toU256_of_lt (by omega)]
    have hstep2 := Forward.step_jumpi_taken
      (r := ⟨pc + locBytes.length + 1, ctx, wordPost s0 (locBytes.toU256 :: s0.machine.stack) Gas.veryLow⟩)
      (by simpa only [Nat.toUInt8_eq, List.length_cons, List.length_nil, zero_add, Nat.reduceAdd,
          locBytes] using hdec2) (by dsimp only [wordPost]; rw [hstk]) hw
      (by simpa only [hloc_u256] using hjb)
      (by dsimp only [wordPost]; unfold Gas.veryLow Gas.high; omega)
    rw [hloc_u256] at hstep2
    have hstep3 := Forward.step_jumpdest
      (r := ⟨loc, ctx, wordPost (wordPost s0 (locBytes.toU256 :: s0.machine.stack) Gas.veryLow) rest Gas.high⟩)
      hdec3 (by dsimp only [wordPost]; unfold Gas.veryLow Gas.high Gas.jumpdest; omega)
    obtain ⟨hnp4, hs4⟩ := noPushBefore_peel (b := JumpOp.toUInt8 .jumpdest) (ys := [])
      hs3 hnp3 rfl (Or.inr ⟨JumpOp.toUInt8_not_push .jumpdest, rfl⟩)
    simp only [List.length_nil] at hnp4 hs4
    obtain ⟨restRun⟩ := ih hq hs4 hnp4
    have hpost : wordPost (wordPost (wordPost s0 (locBytes.toU256 :: s0.machine.stack) Gas.veryLow) rest Gas.high)
        (wordPost (wordPost s0 (locBytes.toU256 :: s0.machine.stack) Gas.veryLow) rest Gas.high).machine.stack Gas.jumpdest =
        wordPost s0 rest 14 := by
      simp only [wordPost, Gas.veryLow, Gas.high, Nat.sub_sub, Nat.reduceAdd, Gas.jumpdest]
    rw [hpost] at hstep3
    exact ⟨Frame.Run.next hstep1 (Frame.Run.next hstep2 (Frame.Run.next hstep3 restRun))⟩
  | @call s0 k f0 e0 hget hgas hroom _ ih =>
    intro pc cp post hcomp hslice hnp
    simp only [Func.compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hcomp
    rcases hcomp with ⟨⟨loc, g⟩, htget, _, hgloc, rfl⟩
    have hloc : loc < 2 ^ 16 := guard_eq_some_prop hgloc
    obtain ⟨loc', hget'⟩ := table_getElem?_of_list (k := 0) hget
    rw [hget'] at htget
    simp only [Option.some.injEq, Prod.mk.injEq] at htget
    rcases htget with ⟨hloc_eq, rfl⟩
    subst hloc_eq
    let locBytes : Bytes := [(loc' >>> 8).toUInt8, loc'.toUInt8]
    have hs0 : List.Slice ctx.code.toList pc
        (pushToB8L locBytes ++ ([JumpOp.toUInt8 .jump] ++ post)) := by
      simpa only [pushToB8L, pushToB8, Nat.toUInt8_eq, List.length_cons, List.length_nil, zero_add,
          Nat.reduceAdd, UInt8.reduceOfNat, UInt8.reduceAdd, List.cons_append, List.nil_append,
          locBytes] using hslice
    have hdec1 : NextOp.At ctx.code pc (.push locBytes (by simp only [Nat.toUInt8_eq,
        List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, Nat.reduceLeDiff, locBytes])) :=
      getOp_of_slice_push (by simp only [Nat.toUInt8_eq, List.length_cons, List.length_nil,
          zero_add, Nat.reduceAdd, Nat.reduceLeDiff, locBytes]) (List.slice_prefix hs0)
    have hstep1 := Forward.step_push (r := ⟨pc, ctx, s0⟩) hdec1 (by simp only [Nat.toUInt8_eq,
        ne_eq, reduceCtorEq, not_false_eq_true, locBytes])
      (by dsimp only; unfold Gas.veryLow; omega) hroom
    have hs0' : List.Slice ctx.code.toList pc
        (([0x61, (loc' >>> 8).toUInt8, loc'.toUInt8] : Bytes) ++ ([JumpOp.toUInt8 .jump] ++ post)) := by
      simpa only [Nat.toUInt8_eq, List.cons_append, List.nil_append] using hslice
    obtain ⟨hnp1, hs1⟩ := noPushBefore_push2 hs0' hnp
    have hdec2 := getOp_of_slice_jump (List.slice_prefix hs1)
    obtain ⟨cp', post', hcp', hdec3, hjb, hnp3, hs3⟩ :=
      table_jumpable hprog htable_slice (noPushBefore_zero _ 32) hget'
    have hloc_u256 : locBytes.toU256.toNat = loc' := by
      rw [show locBytes.toU256 = loc'.toU256 from toU256_push2_loc hloc, U256.toNat_toU256_of_lt (by omega)]
    have hstep2 := Forward.step_jump
      (r := ⟨pc + locBytes.length + 1, ctx, wordPost s0 (locBytes.toU256 :: s0.machine.stack) Gas.veryLow⟩)
      (by simpa only [Nat.toUInt8_eq, List.length_cons, List.length_nil, zero_add, Nat.reduceAdd,
          locBytes] using hdec2) (by dsimp only [wordPost])
      (by simpa only [hloc_u256] using hjb)
      (by dsimp only [wordPost]; unfold Gas.veryLow Gas.mid; omega)
    rw [hloc_u256] at hstep2
    have hstep3 := Forward.step_jumpdest
      (r := ⟨loc', ctx, wordPost (wordPost s0 (locBytes.toU256 :: s0.machine.stack) Gas.veryLow) s0.machine.stack Gas.mid⟩)
      hdec3 (by dsimp only [wordPost]; unfold Gas.veryLow Gas.mid Gas.jumpdest; omega)
    obtain ⟨restRun⟩ := ih hcp' hs3 hnp3
    have hpost : wordPost (wordPost (wordPost s0 (locBytes.toU256 :: s0.machine.stack) Gas.veryLow) s0.machine.stack Gas.mid)
        (wordPost (wordPost s0 (locBytes.toU256 :: s0.machine.stack) Gas.veryLow) s0.machine.stack Gas.mid).machine.stack Gas.jumpdest =
        wordPost s0 s0.machine.stack 12 := by
      simp only [wordPost, Gas.veryLow, Gas.mid, Nat.sub_sub, Nat.reduceAdd, Gas.jumpdest]
    rw [hpost] at hstep3
    exact ⟨Frame.Run.next hstep1 (Frame.Run.next hstep2 (Frame.Run.next hstep3 restRun))⟩

/-- **Whole-program compiler soundness**: if `Prog.compile p = some bs` and `Prog.RunExact p ctx s e`,
then `⟨0, ctx, s⟩` has a Jaune `Frame.Run` to `e`. -/
theorem Prog.compile_sound {p : Prog} {bs : Bytes} {ctx : CallContext} {s : Frame.State}
    {e : Frame.Run.End}
    (hprog : Prog.compile p = some bs)
    (hcode : ctx.code = ByteArray.mk bs.toArray)
    (hrun : Prog.RunExact p ctx s e) :
    Nonempty (Frame.Run ⟨0, ctx, s⟩ e) := by
  have hcode_list : ctx.code.toList = bs := by
    rw [hcode, byteArray_toList_eq_data_toList]
  have htable_slice : List.Slice ctx.code.toList 0 (bs ++ []) := by
    rw [hcode_list, List.append_nil]; exact List.slice_refl _
  obtain ⟨cp, post, hcp, hdec0, _, hnp1, hs1⟩ :=
    table_jumpable hprog htable_slice (noPushBefore_zero _ 32)
      (idx := 0) (loc := 0) (f := p.main) rfl
  have hstep0 := Forward.step_jumpdest (r := ⟨0, ctx, s⟩) hdec0 hrun.1
  obtain ⟨restRun⟩ := Func.compile_sound hprog hcode hrun.2 hcp hs1 hnp1
  exact ⟨Frame.Run.next hstep0 restRun⟩

/-- **Adequacy bridge**: any `Prog.RunExact p ctx s (.exit out)` determines the total Jaune
interpreter's exact exit `Frame.run ⟨0, ctx, s⟩ = out`. -/
theorem Prog.compile_run_eq {p : Prog} {bs : Bytes} {ctx : CallContext} {s : Frame.State}
    {out : Except Fault Frame.Exit}
    (hprog : Prog.compile p = some bs)
    (hcode : ctx.code = ByteArray.mk bs.toArray)
    (hrun : Prog.RunExact p ctx s (.exit out)) :
    Frame.run ⟨0, ctx, s⟩ = out :=
  (Frame.run_iff ⟨0, ctx, s⟩ out).mp (Prog.compile_sound hprog hcode hrun)

end Blanc.NativePilot.Compiler

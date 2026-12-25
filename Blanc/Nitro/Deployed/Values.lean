import Blanc.Lift.SymCall
import Blanc.Lift.NitroOsp.Entry.Cert
import Blanc.Lift.NitroOsp.HostIo.Cert

/-!
# `ValueStack.hash` of the deployed contracts

The heap form of a value stack, and the summary of the routine that hashes it.
-/

namespace Blanc.Nitro.Deployed

open Jaune Blanc.Lift Blanc.Lift.Sym

/-- A value: its type and its contents. -/
abbrev Slot := U256 × U256

/-- The value `v` is held at `x`, below the free pointer `fp`. -/
structure SlotAt (m : Memory) (fp : Nat) (x : U256) (v : Slot) : Prop where
  heap : 0x80 ≤ x.toNat
  below : x.toNat + 0x40 ≤ fp
  type : m.wordAt x.toNat = v.1
  contents : m.wordAt (x.toNat + 0x20) = v.2
  known : v.1.toNat < 7

/-- The words from `at_` on point to the values `vs`. -/
def SlotsAt (m : Memory) (fp : Nat) : Nat → List Slot → Prop
  | _, [] => True
  | at_, v :: vs => SlotAt m fp (m.wordAt at_) v ∧ SlotsAt m fp (at_ + 0x20) vs

/-- `m'` came after `m`: the heap below the free pointer `fp`, and the empty array at `0x60`, are as
they were. The free pointer grew by at most `n`. -/
structure Grown (L : Nat) (m : Memory) (fp n : Nat) (m' : Memory) : Prop where
  size : m'.size ≤ L
  kept : m'.AgreeOn 0x60 fp m
  low : fp ≤ (m'.wordAt 0x40).toNat
  high : (m'.wordAt 0x40).toNat ≤ fp + n

theorem SlotAt.keep {m m' : Memory} {fp fp' : Nat} {x : U256} {v : Slot} (h : SlotAt m fp x v)
    (kept : m'.AgreeOn 0x60 fp m) (le : fp ≤ fp') : SlotAt m' fp' x v := by
  have := h.heap
  have := h.below
  refine ⟨h.heap, by omega, ?_, ?_, h.known⟩
  · rw [← h.type]
    exact Memory.wordAt_eq_of_agreeOn (kept.mono (by omega) (by omega))
  · rw [← h.contents]
    exact Memory.wordAt_eq_of_agreeOn (kept.mono (by omega) (by omega))

theorem SlotsAt.keep {m m' : Memory} {fp fp' : Nat} (kept : m'.AgreeOn 0x60 fp m) (le : fp ≤ fp') :
    ∀ {vs : List Slot} {at_ : Nat}, 0x60 ≤ at_ → at_ + 0x20 * vs.length ≤ fp →
      SlotsAt m fp at_ vs → SlotsAt m' fp' at_ vs
  | [], _, _, _, _ => trivial
  | v :: vs, at_, low, high, ⟨h, hs⟩ => by
    rw [List.length_cons] at high
    refine ⟨?_, SlotsAt.keep kept le (by omega) (by omega) hs⟩
    rw [Memory.wordAt_eq_of_agreeOn (kept.mono (by omega) (by omega))]
    exact h.keep kept le

/-! ## The hash -/

variable {R : CallRule} {W : World} {ctx : CallContext} {T : List U256} {rd : Bytes} {L : Nat}

theorem element {i inner : U256} (small : inner.toNat + 0x20 * i.toNat < 2 ^ 256) :
    (Nat.toU256 0x20 * i + inner).toNat = inner.toNat + 0x20 * i.toNat := by
  rw [U256.toNat_add, U256.toNat_mul, U256.toNat_toU256_of_lt (by decide)]
  simp only [Nat.lowBits_eq]
  omega

/-- A value stack `sp` in the heap: the array `arr` of its values, whose `len` pointers follow the
word at `inner`. -/
structure Stack (m : Memory) (fp : Nat) (sp arr inner len : U256) : Prop where
  low1 : 0x80 ≤ sp.toNat
  high1 : sp.toNat + 0x40 ≤ fp
  at1 : m.wordAt sp.toNat = arr
  low2 : 0x80 ≤ arr.toNat
  high2 : arr.toNat + 0x20 ≤ fp
  at2 : m.wordAt arr.toNat = inner
  low3 : 0x60 ≤ inner.toNat
  high3 : inner.toNat + 0x20 + 0x20 * len.toNat ≤ fp
  at3 : m.wordAt inner.toNat = len

theorem Stack.keep {m m' : Memory} {fp fp' : Nat} {sp arr inner len : U256}
    (h : Stack m fp sp arr inner len) (kept : m'.AgreeOn 0x60 fp m) (le : fp ≤ fp') :
    Stack m' fp' sp arr inner len := by
  obtain ⟨low1, high1, at1, low2, high2, at2, low3, high3, at3⟩ := h
  have word {i : Nat} (low : 0x60 ≤ i) (high : i + 0x20 ≤ fp) : m'.wordAt i = m.wordAt i :=
    Memory.wordAt_eq_of_agreeOn (kept.mono low high)
  exact ⟨low1, by omega, (word (by omega) (by omega)).trans at1, low2, by omega,
    (word (by omega) (by omega)).trans at2, low3, by omega, (word low3 (by omega)).trans at3⟩

/-- What the hash of a value is taken of: "Value:", the type and the contents. -/
def valueBytes (v : Slot) : Bytes :=
  ([86, 97, 108, 117, 101, 58] : Bytes) ++ (List.take 1 (v.1 <<< 248).toBytes ++ v.2.toBytes)

/-- What the hash of a stack is taken of: "Value stack:", the value on top and the hash below. -/
def stackBytes (h : U256) (v : Slot) : Bytes :=
  ([86, 97, 108, 117, 101, 32, 115, 116, 97, 99, 107, 58] : Bytes) ++
    ((valueBytes v).keccak.toBytes ++ h.toBytes)

/-- The hash of the values `vs`, the top last, on a stack with the hash `h`. -/
def stackHash (h : U256) (vs : List Slot) : U256 := vs.foldl (fun h v => (stackBytes h v).keccak) h

/-- The strings hashed on the way. -/
def stackHashes : U256 → List Slot → Trace
  | _, [] => []
  | h, v :: vs => .hash (valueBytes v) :: .hash (stackBytes h v) :: stackHashes (stackBytes h v).keccak vs

/-- The contracts that have `ValueStackLib.hash`: the program, the routine, and its loop. -/
inductive HasValueStackHash : List SFunc → SFunc → SFunc → Prop
  | entry : HasValueStackHash NitroOsp.Entry.cert.prog NitroOsp.Entry.t_175e_c77
      NitroOsp.Entry.t_176a_c148
  | hostIo : HasValueStackHash NitroOsp.HostIo.cert.prog NitroOsp.HostIo.t_3027_c104
      NitroOsp.HostIo.t_3033_c174

variable {fs : List SFunc} {hash loop : SFunc}

/-! Budgets are written `length * constant`. The other way around, a check of
`constant * (length + 1)` by unfolding counts the constant down. -/

theorem valueStackLoop (site : HasValueStackHash fs hash loop)
    (push0 : ctx.block.rules.opcodes.push0 = true)
    (shifts : ctx.block.rules.opcodes.shifts = true) (words : 32 ∣ L) (small : L < 2 ^ 256)
    (room : T.length + 40 ≤ 1024) {len sp ret arr inner : U256} (vs : List Slot)
    {m : Memory} {i h fp : U256} (size : m.size ≤ L) (free : m.wordAt 0x40 = fp)
    (cap : fp.toNat + vs.length * 243 + 0x100 ≤ L) (stack : Stack m fp.toNat sp arr inner len)
    (count : len.toNat = i.toNat + vs.length)
    (slots : SlotsAt m fp.toNat (inner.toNat + 0x20 + 0x20 * i.toNat) vs) :
    SFunc.Ends R fs W ctx ⟨i :: len :: h :: sp :: ret :: T, m, rd⟩
      loop (vs.length * 740 + 100) fun e H => ∃ m',
        e = .returned ⟨stackHash h vs :: T, m', rd⟩ ∧ H = stackHashes h vs ∧
          Grown L m fp.toNat (vs.length * 243) m' := by
  induction vs generalizing m i h fp with
  | nil =>
    obtain ⟨low1, high1, at1, low2, high2, at2, low3, high3, at3⟩ := stack
    rw [List.length_nil] at *
    cases site <;> sym_run <;>
      exact ⟨_, rfl, rfl, size, fun j _ _ => frame j, by rw [at_40], by rw [at_40]; omega⟩
  | cons v vs ih =>
    have ⟨low1, high1, at1, low2, high2, at2, low3, high3, at3⟩ := stack
    obtain ⟨⟨low4, high4, at4, at5, known⟩, slots⟩ := slots
    rw [List.length_cons] at count cap ⊢
    have place := element (i := i) (inner := inner) (by omega)
    have at6 : m.wordAt ((Nat.toU256 0x20 * i + inner).toNat + 0x20) =
        m.wordAt (inner.toNat + 0x20 + 0x20 * i.toNat) := by
      rw [place, Nat.add_right_comm]
    have high6 : (Nat.toU256 0x20 * i + inner).toNat + 0x40 ≤ fp.toNat := by omega
    have low6 : 0x60 ≤ (Nat.toU256 0x20 * i + inner).toNat := by omega
    generalize m.wordAt (inner.toNat + 0x20 + 0x20 * i.toNat) = x at *
    have cap' : fp.toNat + 0x1f3 ≤ L := by omega
    have high3' : inner.toNat + 0x20 ≤ fp.toNat := by omega
    have up : (fp + Nat.toU256 243).toNat = fp.toNat + 243 :=
      U256.toNat_add_toU256_of_lt (by omega)
    have next : (i + Nat.toU256 1).toNat = i.toNat + 1 := U256.toNat_add_toU256_of_lt (by omega)
    cases site <;> (
      sym_run
      · rw [‹i + Nat.toU256 1 = 0›] at next
        cases next
      · have kept : Memory.AgreeOn 0x60 fp.toNat _ m := fun j _ _ => frame j (by omega)
        refine ((ih size at_40 (by omega) (stack.keep kept (by omega)) (by omega) ?_).more
          (by omega)).mono ?_
        · rw [next, Nat.mul_succ, ← Nat.add_assoc]
          exact slots.keep kept (by omega) (by omega) (by omega)
        · rintro _ _ ⟨m', rfl, rfl, size, kept', low, high⟩
          exact ⟨m', rfl, rfl, size, (kept'.mono (Nat.le_refl _) (by omega)).trans kept, by omega,
            by omega⟩)

/-- **`ValueStackLib.hash`.** The stack `sp` holds the values `vs`, the top last, and the hash `h` of
the values below. -/
theorem valueStackHash (site : HasValueStackHash fs hash loop)
    (push0 : ctx.block.rules.opcodes.push0 = true)
    (shifts : ctx.block.rules.opcodes.shifts = true) (words : 32 ∣ L) (small : L < 2 ^ 256)
    (room : T.length + 40 ≤ 1024) {len sp ret arr inner : U256} (vs : List Slot)
    {m : Memory} {h fp : U256} (size : m.size ≤ L) (free : m.wordAt 0x40 = fp)
    (cap : fp.toNat + vs.length * 243 + 0x100 ≤ L) (stack : Stack m fp.toNat sp arr inner len)
    (below : m.wordAt (sp.toNat + 0x20) = h) (count : len.toNat = vs.length)
    (slots : SlotsAt m fp.toNat (inner.toNat + 0x20) vs) :
    SFunc.Ends R fs W ctx ⟨sp :: ret :: T, m, rd⟩
      hash (vs.length * 740 + 200) fun e H => ∃ m',
        e = .returned ⟨stackHash h vs :: T, m', rd⟩ ∧ H = stackHashes h vs ∧
          Grown L m fp.toNat (vs.length * 243) m' := by
  have ⟨low1, high1, at1, low2, high2, at2, low3, high3, at3⟩ := stack
  have high3' : inner.toNat + 0x20 ≤ fp.toNat := by omega
  have cap' : fp.toNat + 0x100 ≤ L := by omega
  have zero : (Nat.toU256 0).toNat = 0 := rfl
  cases site <;> (
    sym_block
    have kept : Memory.AgreeOn 0x60 fp.toNat _ m := fun j _ _ => frame j
    refine ((valueStackLoop (by constructor) push0 shifts words small room vs size at_40 (by omega)
      (stack.keep kept (by omega)) (by rw [zero]; omega)
      (by rw [zero]; exact slots.keep kept (by omega) (by omega) (by omega))).more (by omega)).mono ?_
    rintro _ _ ⟨m', rfl, rfl, size, kept', low, high⟩
    exact ⟨m', rfl, rfl, size, kept'.trans kept, low, high⟩)

end Blanc.Nitro.Deployed

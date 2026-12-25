import Blanc.NativePilot.Nitro.Proof.Walk
import Blanc.Nitro.Check.Execute

/-!
# The two stacks of values

A stack lies in memory as in the proof: the hash of its lowest part, then the values shown, the top
one last, each in 33 bytes. `Stacked` says so. `pop`, `pop.int` and `append` read and change it as
`Check.pop`, `Check.popInteger` and `Check.push` change the list.
-/

namespace Blanc.NativePilot.Nitro

open Jaune Blanc.Lift Blanc.NativePilot.Compiler
open Blanc.Nitro (Width)
open Blanc.Nitro.Check (RawValue)

variable {R : CallRule} {W : World} {ctx : CallContext} {S : List U256} {rd : Bytes} {k L : Nat}
  {Q : End → Trace → Prop} {m : Memory}

/-- The value at the address `i`: a byte for the type, and the content. -/
def ValueAt (m : Memory) (i : Nat) (value : RawValue) : Prop :=
  m.byteAt i = value.type ∧ m.wordAt (i + 1) = value.content

/-- The program takes the first byte of a word. -/
theorem byte_zero (m : Memory) (i : Nat) :
    Sym.Bin.byte.den (Nat.toU256 0) (m.wordAt i) = (m.byteAt i).toU256 := by
  change ((m.wordAt i).toBytes.getD 0 0).toU256 = _
  rw [← Memory.read_wordAt_bytes, Memory.read_eq_map]
  rfl

theorem low_byte (b : UInt8) : (b.toU256.toBytes.drop 31).take 1 = [b] := by
  change [b.toUInt64.toUInt32.toUInt16.toUInt8] = _
  rw [UInt64.toUInt16_toUInt32, UInt64.toUInt8_toUInt16]
  exact congrArg (fun x => [x]) (UInt8.toUInt8_toUInt64 b)

theorem byteAt_of_read {m : Memory} {i n : Nat} {x : UInt8} {xs : Bytes}
    (text : (m.read i (n + 1)).1 = x :: xs) : m.byteAt i = x := by
  rw [Memory.read_eq_map, List.range_succ_eq_map] at text
  exact (List.cons.inj text).1

/-- The address of the top one of `n` values above the base `b`. -/
abbrev top (b n : Nat) : Nat := b + 33 * n

/-- The values `shown`, the top first, lie above the base `b`, and there the hash of those below. -/
def Stacked (m : Memory) (b : Nat) (below : U256) : (shown : List RawValue) → Prop
  | [] => m.byteAt b = 32 ∧ m.wordAt (b + 1) = below
  | value :: rest => ValueAt m (top b (rest.length + 1)) value ∧ Stacked m b below rest

theorem Stacked.keep {m m' : Memory} {b : Nat} {below : U256} : ∀ {shown : List RawValue},
    Stacked m b below shown → (∀ j, b ≤ j → j < top b shown.length + 33 → m'.byteAt j = m.byteAt j) →
    Stacked m' b below shown
  | [], h, same => ⟨(same b (Nat.le_refl _) (by unfold top; omega)).trans h.1,
      (Memory.wordAt_eq_of_agreeOn fun j lo hi =>
        same j (by omega) (by simp only [List.length_nil]; omega)).trans h.2⟩
  | value :: rest, h, same => by
    simp only [List.length_cons, top] at same
    refine ⟨⟨(same _ (by unfold top; omega) (by unfold top; omega)).trans h.1.1,
      (Memory.wordAt_eq_of_agreeOn fun j lo hi => same j ?_ ?_).trans h.1.2⟩,
      h.2.keep fun j lo hi => same j lo ?_⟩ <;> unfold top at * <;> omega

/-- A slot with the address of a top value: that of the values or that of the internal stack. -/
def Slot (slot : Nat) : Prop := slot = 444 ∨ slot = 476

/-- `pop` and `pop.internal` give the top value and take it off the stack. Without a value they
reject. -/
theorem pop_ends (set : Setting ctx L) {ret : U256} {slot b : Nat} {below : U256}
    {shown : List RawValue} (is : Slot slot) (room : S.length + 40 ≤ 1024) (size : m.size ≤ L)
    (gas : 120 < k) (high : 700 ≤ b) (inside : top b shown.length + 33 ≤ L)
    (pointer : m.wordAt slot = Nat.toU256 (top b shown.length)) (stack : Stacked m b below shown)
    (good : ∀ value rest, shown = value :: rest → value.type.toNat ≤ 6 → ∀ m', m'.size ≤ L →
      m.size ≤ m'.size → (∀ j, j < slot ∨ slot + 32 ≤ j → m'.byteAt j = m.byteAt j) →
      m'.wordAt slot = Nat.toU256 (top b rest.length) →
      SFunc.Ends R trees W ctx ⟨ret :: value.type.toU256 :: value.content :: S, m', rd⟩
        Back.«pop.at» (k - 100) Q)
    (bad : (∀ value rest, shown = value :: rest → 6 < value.type.toNat) → ∀ H, Q .stuck H) :
    SFunc.Ends R trees W ctx ⟨Nat.toU256 slot :: ret :: S, m, rd⟩ Tree.«pop.from» k Q := by
  have fixed := set.fixed
  have small := set.small
  generalize sp_eq : Nat.toU256 (top b shown.length) = sp at pointer
  have addr : sp.toNat = top b shown.length := by
    rw [← sp_eq, U256.toNat_toU256_of_lt (by omega)]
  have cap : sp.toNat + 33 ≤ L := by omega
  have above : 508 ≤ sp.toNat := by unfold top at addr; omega
  have type := byte_zero m sp.toNat
  have found : ∀ t : U256, t = (m.byteAt sp.toNat).toU256 → t.toNat ≤ (Nat.toU256 6).toNat →
      ∃ value rest, shown = value :: rest ∧ value.type.toNat ≤ 6 ∧ t = value.type.toU256 ∧
        m.wordAt (sp.toNat + 1) = value.content ∧ sp + Nat.toU256
        115792089237316195423570985008687907853269984665640564039457584007913129639903 =
          Nat.toU256 (top b rest.length) := by
    rintro _ rfl few
    rw [UInt8.toNat_toU256, U256.toNat_toU256_of_lt (by decide)] at few
    cases shown with
    | nil =>
      rw [addr] at few
      change (m.byteAt b).toNat ≤ 6 at few
      rw [stack.1] at few
      exact absurd few (by decide)
    | cons value rest =>
      rw [addr]
      obtain ⟨⟨tag, content⟩, -⟩ := stack
      refine ⟨value, rest, rfl, ?_, congrArg _ tag, content, U256.toNat_inj _ _ ?_⟩
      · rw [addr] at few
        exact tag ▸ few
      · simp only [List.length_cons, top] at *
        rw [U256.toNat_add, addr, U256.toNat_toU256_of_lt (by decide),
          U256.toNat_toU256_of_lt (by omega), Nat.lowBits_eq]
        omega
  have none (h : (Nat.toU256 6).toNat < (Sym.Bin.byte.den (Nat.toU256 0) (m.wordAt sp.toNat)).toNat) :
      ∀ value rest, shown = value :: rest → 6 < value.type.toNat := by
    rintro value rest rfl
    rw [type, UInt8.toNat_toU256, addr] at h
    exact stack.1.1 ▸ h
  rcases is with rfl | rfl
  · native_run -[← pop.at]
    · rename_i pointer' _
      obtain ⟨value, rest, rfl, least, first, second, down⟩ := found _ type h
      rw [first, second]
      exact .more (good value rest rfl least m_1 size grown frame (pointer'.trans down)) (by omega)
    · exact bad (none h) []
  · native_run -[← pop.at]
    · rename_i pointer' _
      obtain ⟨value, rest, rfl, least, first, second, down⟩ := found _ type h
      rw [first, second]
      exact .more (good value rest rfl least m_1 size grown frame (pointer'.trans down)) (by omega)
    · exact bad (none h) []

/-- The number by which `pop.int` knows a width. -/
def wide : Width → Nat
  | .w32 => 0
  | .w64 => 1

private theorem integer_some {width : Width} {value : RawValue}
    (type : Nat.toU256 (wide width) = value.type.toU256)
    (short : value.content >>> (Nat.toU256 width.bits).toNat = 0) :
    ∃ x, value.integer width = some x ∧ value.content = Nat.toU256 x.toNat := by
  have tag : value.type.toNat = wide width := by
    have := congrArg U256.toNat type
    rw [UInt8.toNat_toU256, U256.toNat_toU256_of_lt (by cases width <;> decide)] at this
    exact this.symm
  have small : value.content.toNat < 2 ^ width.bits := by
    have := congrArg U256.toNat short
    rw [U256.toNat_shiftRight, U256.toNat_toU256_of_lt (by cases width <;> decide),
      Nat.shiftRight_eq_div_pow] at this
    exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp this
  refine ⟨.ofNat _ value.content.toNat, ite_eq_left
    ⟨UInt8.toNat_inj.mp (tag.trans (by cases width <;> rfl)), small⟩, ?_⟩
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  exact U256.toNat_inj _ _ (U256.toNat_toU256_of_lt (U256.toNat_lt _)).symm

private theorem integer_none {width : Width} {value : RawValue}
    (no : ¬(Nat.toU256 (wide width) = value.type.toU256 ∧
      value.content >>> (Nat.toU256 width.bits).toNat = 0)) : value.integer width = none := by
  refine ite_eq_right fun ok => no ⟨?_, U256.toNat_inj _ _ ?_⟩
  · rw [ok.1]
    cases width <;> decide
  · rw [U256.toNat_shiftRight, U256.toNat_toU256_of_lt (by cases width <;> decide),
      Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt ok.2

/-- `pop.int`, from its jump to `pop` on, takes an integer of the given width off the values. -/
theorem popInt_ends (set : Setting ctx L) {ret : U256} {b : Nat} {below : U256}
    {shown : List RawValue} (width : Width) (room : S.length + 60 ≤ 1024) (size : m.size ≤ L)
    (gas : 500 < k) (high : 700 ≤ b) (inside : top b shown.length + 33 ≤ L)
    (pointer : m.wordAt 444 = Nat.toU256 (top b shown.length)) (stack : Stacked m b below shown)
    (good : ∀ value rest x, shown = value :: rest → value.integer width = some x → ∀ m',
      m'.size ≤ L → m.size ≤ m'.size → (∀ j, j < 444 ∨ 476 ≤ j → m'.byteAt j = m.byteAt j) →
      m'.wordAt 444 = Nat.toU256 (top b rest.length) →
      SFunc.Ends R trees W ctx ⟨ret :: Nat.toU256 x.toNat :: S, m', rd⟩
        Back.«$ret.pop:10» (k - 420) Q)
    (bad : (∀ value rest, shown = value :: rest → value.integer width = .none) → ∀ H, Q .stuck H) :
    SFunc.Ends R trees W ctx ⟨Nat.toU256 10 :: Nat.toU256 (wide width) :: ret :: S, m, rd⟩ Tree.«pop» k Q := by
  native_run -[pop.from]
  refine pop_ends set (slot := 444) (.inl rfl) (by simp only [List.length_cons]; omega) size
    (by omega) high inside cell (stack.keep fun j _ _ => frame j) ?_ ?_
  · intro value rest is few m' size' grown' frame' pointer'
    have no (failed : value.integer width = none) : Q .stuck [] :=
      bad (fun value' rest' is' => by cases is.symm.trans is'; exact failed) []
    have yes (type : Nat.toU256 (wide width) = value.type.toU256)
        (short : value.content >>> (Nat.toU256 width.bits).toNat = 0) {m'' : Memory}
        (size'' : m''.size ≤ L) (grown'' : m'.size ≤ m''.size)
        (frame'' : ∀ j, m''.byteAt j = m'.byteAt j) :
        SFunc.Ends R trees W ctx ⟨ret :: value.content :: S, m'', rd⟩ Back.«$ret.pop:10»
          (k - 420) Q := by
      obtain ⟨x, found, same⟩ := integer_some type short
      rw [same]
      refine good value rest x is found m'' size''
        (Nat.le_trans grown (Nat.le_trans grown' grown''))
        (fun j out => (frame'' j).trans ((frame' j out).trans (frame j))) ?_
      exact (Memory.wordAt_eq_of_agreeOn fun j _ _ => frame'' j).trans pointer'
    cases width
    · change SFunc.Ends R trees W ctx ⟨_ :: _ :: _ :: Nat.toU256 0 :: _, _, _⟩ _ _ _
      native_run -[← «$ret.pop:10»]
      · exact .more (yes ‹_› h size grown frame_1) (by omega)
      · exact no (integer_none fun ok => h ok.2)
      · exact no (integer_none fun ok => h ok.1)
    · change SFunc.Ends R trees W ctx ⟨_ :: _ :: _ :: Nat.toU256 1 :: _, _, _⟩ _ _ _
      native_run -[← «$ret.pop:10»]
      · exact .more (yes ‹_› h size grown frame_1) (by omega)
      · exact no (integer_none fun ok => h ok.2)
      · exact no (integer_none fun ok => h ok.1)
  · intro few
    refine bad fun value rest is => ?_
    have := few value rest is
    unfold RawValue.integer
    cases width <;> refine ite_eq_right fun h => ?_ <;> rw [h.1] at this <;>
      exact absurd this (by decide)

/-- `append` puts a value on top of a stack. The word under the slot says how to go on. -/
theorem append_ends (set : Setting ctx L) {slot b then_ : Nat} {value : RawValue}
    {shown : List RawValue} (is : Slot slot) (way : then_ = 0 ∨ then_ = 1)
    (room : S.length + 40 ≤ 1024) (size : m.size ≤ L)
    (gas : 120 < k) (high : 700 ≤ b) (inside : top b (shown.length + 1) + 33 ≤ L)
    (pointer : m.wordAt slot = Nat.toU256 (top b shown.length))
    (good : ∀ m', m'.size ≤ L → m.size ≤ m'.size →
      (∀ j, j < slot ∨ slot + 32 ≤ j → j < top b (shown.length + 1) ∨ top b (shown.length + 2) ≤ j →
        m'.byteAt j = m.byteAt j) →
      m'.wordAt slot = Nat.toU256 (top b (shown.length + 1)) →
      ValueAt m' (top b (shown.length + 1)) value →
      SFunc.Ends R trees W ctx ⟨S, m', rd⟩
        (if then_ = 0 then Tree.«commit» else Tree.«dirty») (k - 120) Q) :
    SFunc.Ends R trees W ctx
      ⟨Nat.toU256 slot :: Nat.toU256 then_ :: value.type.toU256 :: value.content :: S, m, rd⟩
      Tree.«append» k Q := by
  have fixed := set.fixed
  have small := set.small
  generalize sp_eq : Nat.toU256 (top b shown.length) = sp at pointer
  have addr : sp.toNat = top b shown.length := by
    rw [← sp_eq, U256.toNat_toU256_of_lt (by unfold top at *; omega)]
  have cap : sp.toNat + 66 ≤ L := by unfold top at *; omega
  have above : 508 ≤ sp.toNat := by unfold top at addr; omega
  have next : (sp + Nat.toU256 33) = Nat.toU256 (top b (shown.length + 1)) := by
    unfold top at *
    apply U256.toNat_inj
    rw [U256.toNat_add, addr, U256.toNat_toU256_of_lt (by decide),
      U256.toNat_toU256_of_lt (by omega), Nat.lowBits_eq]
    omega
  have place : sp.toNat + 33 = top b (shown.length + 1) := by unfold top at *; omega
  have last : sp.toNat + 66 = top b (shown.length + 2) := by unfold top at *; omega
  rcases is with rfl | rfl <;> rcases way with rfl | rfl
  all_goals
    native_run -[commit, dirty]
    rename_i content
    rw [low_byte] at text
    refine .more (good m_1 size grown (fun j a b => frame j ⟨by omega, a⟩) (cell.trans next)
      ⟨?_, ?_⟩) (by omega)
    · rw [← place]
      exact byteAt_of_read text
    · rw [← place]
      exact content

end Blanc.NativePilot.Nitro

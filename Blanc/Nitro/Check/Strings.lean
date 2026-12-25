import Blanc.Nitro.Check.Model
import Blanc.Nitro.Wavm.WitnessSize
import Blanc.Chain.WordBytes

/-!
# What a hash fixes

Numbers and words as bytes, and what follows from two equal hashes when no two strings among those
at hand have the same hash.
-/

namespace Blanc.Nitro

open Jaune

/-! ## Numbers and words -/

theorem toNat_bigEndian : ∀ size value, Bytes.toNat (bigEndian size value) = value % 256 ^ size
  | 0, value => (Nat.mod_one value).symm
  | size + 1, value => by
    have digit : Bytes.toNat [UInt8.ofNat value] = value % 256 := by
      rw [Bytes.toNat_cons]
      exact (Nat.add_zero _).trans ((Nat.mul_one _).trans UInt8.toNat_ofNat')
    rw [bigEndian, Chain.toNat_append, toNat_bigEndian size, digit, Nat.pow_succ, Nat.mul_comm (256 ^ size),
      Nat.mod_mul, Nat.add_comm, Nat.mul_comm]
    rfl

/-- Bytes are the digits of the number that they write. -/
theorem bigEndian_toNat (bytes : Bytes) : bigEndian bytes.length (Bytes.toNat bytes) = bytes := by
  refine Chain.eq_of_toNat_eq (length_bigEndian _ _) ?_
  rw [toNat_bigEndian, Nat.mod_eq_of_lt (Bytes.toNat_lt _)]

theorem bigEndian_inj {size a b : Nat} (ha : a < 256 ^ size) (hb : b < 256 ^ size)
    (same : bigEndian size a = bigEndian size b) : a = b := by
  have h := congrArg Bytes.toNat same
  rwa [toNat_bigEndian, toNat_bigEndian, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

/-- Thirty-two bytes are the bytes of the word that they write. -/
theorem toBytes_toU256 {bytes : Bytes} (length : bytes.length = 32) :
    (Bytes.toU256 bytes).toBytes = bytes := by
  have h : (Bytes.toNat bytes).toU256.toBytes = bytes := by
    refine Chain.eq_of_toNat_eq ((U256.length_toBytes _).trans length.symm) ?_
    rw [Chain.toNat_toBytes, U256.toNat_toU256_of_lt]
    have := Bytes.toNat_lt bytes
    rwa [length] at this
  rw [← h, U256.toU256_toBytes]

/-- A number in 32 bytes is a word. -/
theorem bigEndian_word (value : Nat) : bigEndian 32 value = value.toU256.toBytes := by
  refine Chain.eq_of_toNat_eq ((length_bigEndian _ _).trans (U256.length_toBytes _).symm) ?_
  rw [toNat_bigEndian, Chain.toNat_toBytes, U256.toNat_toU256, Nat.lowBits_eq]
  rfl

theorem toBytes_inj {a b : Hash32} (same : a.toBytes = b.toBytes) : a = b := by
  rw [← U256.toU256_toBytes a, same, U256.toU256_toBytes]

namespace Commitment

theorem bytes_raw (content : Bytes) : (raw content).bytes = content := rfl
theorem bytes_append (a b : Commitment) : (a ++ b).bytes = a.bytes ++ b.bytes := rfl
theorem bytes_keccak (a : Commitment) : a.keccak.bytes = (Bytes.keccak a.bytes).toBytes := rfl
theorem hashed_raw (content : Bytes) : (raw content).hashed = [] := rfl
theorem hashed_append (a b : Commitment) : (a ++ b).hashed = a.hashed ++ b.hashed := rfl
theorem hashed_keccak (a : Commitment) : a.keccak.hashed = a.bytes :: a.hashed := rfl

theorem length_append (a b : Commitment) :
    (a ++ b).bytes.length = a.bytes.length + b.bytes.length := List.length_append

theorem digest_keccak (a : Commitment) : a.keccak.digest = Bytes.keccak a.bytes :=
  U256.toU256_toBytes _

/-- The word of a hash is the hash. -/
theorem toBytes_digest {a : Commitment} (length : a.bytes.length = 32) :
    a.digest.toBytes = a.bytes := toBytes_toU256 length

theorem length_keccak (a : Commitment) : a.keccak.bytes.length = 32 := U256.length_toBytes _

end Commitment

theorem bytes_word (hash : Hash32) : (word hash).bytes = hash.toBytes := rfl
theorem hashed_word (hash : Hash32) : (word hash).hashed = [] := rfl
theorem length_word (hash : Hash32) : (word hash).bytes.length = 32 := U256.length_toBytes _
theorem digest_word (hash : Hash32) : (word hash).digest = hash := U256.toU256_toBytes _
theorem bytes_number (size value : Nat) : (number size value).bytes = bigEndian size value := rfl
theorem hashed_number (size value : Nat) : (number size value).hashed = [] := rfl
theorem length_number (size value : Nat) : (number size value).bytes.length = size :=
  length_bigEndian size value

theorem zeroHash_bytes : zeroHash.bytes = (0 : Hash32).toBytes := by decide +kernel

namespace Check

theorem absent_toBytes : absent.toBytes = List.replicate 32 255 := toBytes_toU256 rfl

theorem absentHash_bytes : absentHash.bytes = absent.toBytes := absent_toBytes.symm

/-! ## Coincidences -/

/-- Domains compared to zero at an empty stack or an unoccupied Merkle position. The
fixed-height memory tree uses its own leaf encoding at every position. -/
def zeroTags : List String :=
  ["Value stack:", "Stack frame stack:", "cothread:",
    "Value:", "Module:", "Function:", "Instructions:", "Table:", "Table element:",
    "Value merkle tree:", "Module merkle tree:", "Function merkle tree:",
    "Instruction merkle tree:", "Table merkle tree:", "Table element merkle tree:"]

/-- The input starts with one of the tags whose hash is compared with the zero marker. -/
def ZeroInput (input : Bytes) : Prop :=
  ∃ tag ∈ zeroTags, ∃ rest, input = Chain.asciiBytes tag ++ rest

theorem ZeroInput.tagged {tag : String} {rest : Commitment} (mem : tag ∈ zeroTags) :
    ZeroInput (tag ++ rest : Commitment).bytes :=
  ⟨tag, mem, rest.bytes, rfl⟩

theorem ZeroInput.pair {tag : String} {a b : Commitment} (mem : tag ∈ zeroTags) :
    ZeroInput (tag ++ a ++ b : Commitment).bytes :=
  ⟨tag, mem, a.bytes ++ b.bytes, List.append_assoc _ _ _⟩

/-- A hash checked when opening a commitment cannot stand for an empty stack or leaf. -/
def NoZero (strings : Bytes → Prop) : Prop :=
  ∀ string, strings string → ZeroInput string → Bytes.keccak string ≠ 0

/-- A sufficient condition for the stack hashes at hand to differ from the absent marker. -/
def NoAbsent (strings : Bytes → Prop) : Prop :=
  ∀ string, strings string → Bytes.keccak string ≠ absent

/-- A string hashed in a function type commitment. Indirect calls compare these hashes. -/
def TypeString (string : Bytes) : Prop :=
  ∃ type : FunctionType, string ∈ type.commitment.hashed

/-- What is assumed against an attacker: different strings have different hashes. -/
def NoCollision (strings : Bytes → Prop) : Prop :=
  ∀ first second, strings first → strings second → Bytes.keccak first = Bytes.keccak second →
    first = second

end Check

/-- All strings that a commitment hashes are among these. -/
def Commitment.Within (strings : Bytes → Prop) (commitment : Commitment) : Prop :=
  ∀ string ∈ commitment.hashed, strings string

namespace Commitment.Within

variable {strings : Bytes → Prop} {a b : Commitment}

theorem raw (content : Bytes) : (Commitment.raw content).Within strings := fun _ h => nomatch h

theorem append (ha : a.Within strings) (hb : b.Within strings) : (a ++ b).Within strings :=
  fun _ h => (List.mem_append.mp h).elim (ha _) (hb _)

theorem left (h : (a ++ b).Within strings) : a.Within strings :=
  fun _ ha => h _ (List.mem_append_left _ ha)

theorem right (h : (a ++ b).Within strings) : b.Within strings :=
  fun _ hb => h _ (List.mem_append_right _ hb)

theorem mono {more : Bytes → Prop} (h : a.Within strings)
    (le : ∀ string, strings string → more string) : a.Within more := fun _ ha => le _ (h _ ha)

theorem content (h : a.keccak.Within strings) : a.Within strings :=
  fun _ ha => h _ (List.mem_cons_of_mem _ ha)

theorem self (h : a.keccak.Within strings) : strings a.bytes := h _ List.mem_cons_self

theorem keccak (h : a.Within strings) (self : strings a.bytes) : a.keccak.Within strings := by
  intro _ hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact self
  · exact h _ hs

end Commitment.Within

namespace Check

variable {strings : Bytes → Prop}

/-- Two equal hashes are hashes of the same string. -/
theorem NoCollision.open (apart : NoCollision strings) {a b : Commitment}
    (ha : a.keccak.Within strings) (hb : b.keccak.Within strings)
    (same : a.keccak.bytes = b.keccak.bytes) : a.bytes = b.bytes :=
  apart _ _ ha.self hb.self (toBytes_inj same)

theorem NoZero.ne_zero (clear : NoZero strings) {a : Commitment}
    (ha : a.keccak.Within strings) (opening : ZeroInput a.bytes) :
    a.keccak.bytes ≠ (0 : Hash32).toBytes :=
  fun h => clear _ ha.self opening (toBytes_inj h)

theorem NoAbsent.ne_absent (clear : NoAbsent strings) {a : Commitment}
    (ha : a.keccak.Within strings) : a.keccak.bytes ≠ absent.toBytes :=
  fun h => clear _ ha.self (toBytes_inj h)

/-- Two strings that start the same way and have parts of the same lengths have the same parts. -/
theorem append_split {a b c d : Commitment} (same : (a ++ b).bytes = (c ++ d).bytes)
    (length : a.bytes.length = c.bytes.length) : a.bytes = c.bytes ∧ b.bytes = d.bytes :=
  List.append_inj same length

/-- The same, where the length of the second parts is known. -/
theorem append_split' {a b c d : Commitment} (same : (a ++ b).bytes = (c ++ d).bytes)
    (length : b.bytes.length = d.bytes.length) : a.bytes = c.bytes ∧ b.bytes = d.bytes :=
  List.append_inj' same length

end Check

end Blanc.Nitro

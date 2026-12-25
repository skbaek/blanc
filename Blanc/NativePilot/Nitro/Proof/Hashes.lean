import Blanc.Chain.Slots
import Blanc.NativePilot.Nitro.Proof.Walk

/-!
# The native program's two hash functions

`state` hashes a machine that has stopped, `start` one that starts. Neither reads the world.
-/

namespace Blanc.NativePilot.Nitro

open Jaune Blanc.Lift Blanc.NativePilot.Compiler
open Blanc.Chain (asciiBytes)

variable {R : CallRule} {W : World} {ctx : CallContext} {S : List U256} {rd : Bytes} {k L : Nat}
  {Q : End → Trace → Prop} {m : Memory}

/-- The word of the call's input at `i`. -/
abbrev input (ctx : CallContext) (i : Nat) : U256 :=
  Bytes.toU256 (ctx.calldata.sliceD (Nat.toU256 i).toNat 32 0)

/-- `word` ends in this way: the first word of the memory is the answer. -/
theorem answers (set : Setting ctx L) (size : m.size ≤ L) (gas : 0 < k)
    (q : Q (.finished (m.wordAt 0).toBytes L) []) :
    SFunc.Ends R trees W ctx ⟨Nat.toU256 0 :: Nat.toU256 32 :: S, m, rd⟩ (.last .return_) k Q := by
  refine ⟨_, _, _, .return_ (size := L) rfl ?_, gas, ?_⟩
  · exact Sym.size_access size (Nat.le_trans (by decide : 0 + 32 ≤ 1536) set.fixed) set.words
  · have out : (m.wordAt 0).toBytes = (m.read 0 32).1 :=
      (Memory.read_wordAt_bytes _ _).symm
    exact out ▸ q

/-- What is hashed for a global state: its two hashes and the low 8 bytes of its two positions. -/
def stateText (hashes : Bytes) (inbox message : U256) : Bytes :=
  asciiBytes "Global state:" ++ (hashes ++ (inbox.toBytes.drop 24 ++ message.toBytes.drop 24))

/-- What is hashed for a machine that has stopped. -/
def stoppedText (status : U256) (state : U256) : Bytes :=
  asciiBytes (if status = 1 then "Machine finished:" else "Machine errored:") ++ state.toBytes

/-- A string that starts inside one word and ends with the next. -/
theorem read_tail (m : Memory) (i d : Nat) (inside : d ≤ 32) :
    (m.read (i + d) (32 - d + 32)).1 = (m.wordAt i).toBytes.drop d ++ (m.wordAt (i + 32)).toBytes := by
  rw [Memory.read_append, show i + d + (32 - d) = i + 32 by omega, ← Memory.read_wordAt_bytes,
    ← Memory.read_wordAt_bytes]
  congr 1
  have both := Memory.read_append m i d (32 - d)
  rw [show d + (32 - d) = 32 by omega] at both
  rw [both, List.drop_left' (Memory.read_length _ _ _)]

private theorem state_tag : ((Nat.toU256 5658758574928491311076386039098).toBytes.drop 19).take 13 =
    asciiBytes "Global state:" := by decide +kernel

private theorem finished_tag :
    (Nat.toU256 26331193523616114923651239622085393605690).toBytes.drop 15 =
      asciiBytes "Machine finished:" := by decide +kernel

private theorem errored_tag :
    (Nat.toU256 102856224701625448920443134878322877498).toBytes.drop 16 =
      asciiBytes "Machine errored:" := by decide +kernel

/-- The program checks the size of three numbers and of the input at once. -/
theorem header_eq_zero {inbox message status len : U256} :
    U256.or (U256.or message inbox >>> (Nat.toU256 64).toNat)
        (U256.or (U256.ltCheck (Nat.toU256 2) status) (U256.ltCheck len (Nat.toU256 164))) = 0 ↔
      (inbox.toNat < 2 ^ 64 ∧ message.toNat < 2 ^ 64) ∧ status.toNat ≤ 2 ∧ 164 ≤ len.toNat := by
  have two : (Nat.toU256 2).toNat = 2 := by decide
  have size : (Nat.toU256 164).toNat = 164 := by decide
  have shift : (Nat.toU256 64).toNat = 64 := by decide
  have zero : ∀ x : U256, x = 0 ↔ x.toNat = 0 := fun x =>
    ⟨fun h => h ▸ rfl, fun h => U256.toNat_inj _ _ h⟩
  have less : ∀ x y : U256, (U256.ltCheck x y).toNat = 0 ↔ y.toNat ≤ x.toNat := by
    intro x y
    rw [← zero, U256.ltCheck_eq_zero_iff, U256.lt_iff_toNat_lt_toNat, Nat.not_lt]
  rw [zero, U256.toNat_or, U256.toNat_or, U256.toNat_shiftRight, U256.toNat_or, Nat.or_eq_zero_iff,
    Nat.or_eq_zero_iff, less, less, two, size, shift, Nat.shiftRight_eq_div_pow,
    Nat.div_eq_zero_iff_lt (by decide)]
  exact and_congr_left fun _ =>
    ⟨fun h => ⟨Nat.lt_of_le_of_lt Nat.right_le_or h, Nat.lt_of_le_of_lt Nat.left_le_or h⟩,
      fun h => Nat.or_lt_two_pow h.2 h.1⟩

private theorem take_drop {n d : Nat} {w : U256} (all : n + d = 32) :
    (w.toBytes.drop d).take n = w.toBytes.drop d :=
  List.take_of_length_le (by rw [List.length_drop, U256.length_toBytes]; omega)

/-- `getMachineHash` with the hash of the global state at hand: the hash of the machine is the
answer. -/
theorem stopped_answers (set : Setting ctx L) (room : S.length + 40 ≤ 1024) (size : m.size ≤ L)
    (gas : 500 < k) {x state status : U256} (stopped : status = 1 ∨ status = 2)
    (good : Q (.finished (Bytes.keccak (stoppedText status state)).toBytes L)
      [.hash (stoppedText status state)]) :
    SFunc.Ends R trees W ctx ⟨x :: state :: status :: S, m, rd⟩ Tree.«$ret.state.hash:0» k Q := by
  rcases stopped with rfl | rfl
  · change SFunc.Ends R trees W ctx ⟨_ :: _ :: Nat.toU256 1 :: _, _, _⟩ _ _ _
    native_run
    rename_i answer _ _
    refine answers set size (by omega) ?_
    rw [answer, take_drop (by decide), finished_tag]
    exact good
  · change SFunc.Ends R trees W ctx ⟨_ :: _ :: Nat.toU256 2 :: _, _, _⟩ _ _ _
    native_run
    rename_i answer _ _
    refine answers set size (by omega) ?_
    rw [answer, take_drop (by decide), errored_tag]
    exact good

/-- `getMachineHash`, from the words of its input. It reverts if the input is not in order. -/
theorem state_ends (set : Setting ctx L) (room : S.length + 40 ≤ 1024) (size : m.size ≤ L)
    (gas : 1000 < k) (value : ctx.value = 0)
    (selector : input ctx 0 >>> (Nat.toU256 224).toNat = Nat.toU256 0xc39619c4) {hashes : Bytes} {inbox message status : U256}
    (len : ctx.calldata.length = 164)
    (at4 : ctx.calldata.sliceD (Nat.toU256 4).toNat 64 0 = hashes)
    (at68 : Bytes.toU256 (ctx.calldata.sliceD (Nat.toU256 68).toNat 32 0) = inbox)
    (at100 : Bytes.toU256 (ctx.calldata.sliceD (Nat.toU256 100).toNat 32 0) = message)
    (at132 : Bytes.toU256 (ctx.calldata.sliceD (Nat.toU256 132).toNat 32 0) = status)
    (good : (inbox.toNat < 2 ^ 64 ∧ message.toNat < 2 ^ 64 ∧ (status = 1 ∨ status = 2)) →
      let state := stateText hashes inbox message
      let stopped := stoppedText status (Bytes.keccak state)
      Q (.finished (Bytes.keccak stopped).toBytes L) [.hash state, .hash stopped])
    (bad : ¬(inbox.toNat < 2 ^ 64 ∧ message.toNat < 2 ^ 64 ∧ (status = 1 ∨ status = 2)) →
      ∀ H, Q .stuck H) :
    SFunc.Ends R trees W ctx ⟨S, m, rd⟩ Tree.«entry» k Q := by
  native_run -[«$ret.state.hash:0», start, prove]
  all_goals try first
    | exact absurd value h
    | (rw [selector] at h; exact absurd h (by decide))
  · rename U256.or _ _ = 0 => head
    rw [len, at68, at100, at132] at head
    rw [at132] at h
    rw [at4, at68, at100, at132, state_tag, take_drop (by decide), take_drop (by decide)]
    have ⟨bounds, few, _⟩ := header_eq_zero.mp head
    have one : status = 1 ∨ status = 2 := by
      have : status.toNat ≠ 0 := fun h' => h (U256.toNat_inj _ _ h')
      have : status.toNat = 1 ∨ status.toNat = 2 := by omega
      exact this.imp (U256.toNat_inj _ _ ·) (U256.toNat_inj _ _ ·)
    exact stopped_answers set (by omega) size (by omega) one (good ⟨bounds.1, bounds.2, one⟩)
  · refine bad (fun ok => ?_) []
    rw [at132] at h
    rcases ok.2.2 with rfl | rfl <;> exact absurd h (by decide)
  · refine bad (fun ok => h ?_) []
    rw [len, at68, at100, at132]
    refine header_eq_zero.mpr ⟨⟨ok.1, ok.2.1⟩, ?_, by decide⟩
    rcases ok.2.2 with rfl | rfl <;> decide

/-- The hash of the values of a machine that starts, and that of its frames. -/
def startValues : U256 :=
  Nat.toU256 24924252613858397895845613225533546674830123080760836598633394560722547589716

@[inherit_doc startValues]
def startFrames : U256 :=
  Nat.toU256 68962172205762814800554719366685623129061904752200139546030206813372260446162

/-- What is hashed for a machine that starts. -/
def startText (state modules : U256) : Bytes :=
  asciiBytes "Machine running:" ++ (startValues.toBytes ++ ((Nat.toU256 0).toBytes ++
    (startFrames.toBytes ++ (state.toBytes ++ (List.replicate 12 0 ++
      (List.replicate 32 255 ++ modules.toBytes))))))

private theorem running_tag :
    ((Nat.toU256 102856224701625448921380723623254189882).toBytes.drop 16).take 16 =
      asciiBytes "Machine running:" := by decide +kernel

private theorem ones : (Nat.toU256
    115792089237316195423570985008687907853269984665640564039457584007913129639935).toBytes =
      List.replicate 32 255 := by decide +kernel

private theorem zeros : ((Nat.toU256 0).toBytes.drop 0).take 12 = List.replicate 12 0 := by
  decide +kernel

/-- `getStartMachineHash`, from the two words of its input. -/
theorem start_ends (set : Setting ctx L) (room : S.length + 40 ≤ 1024) (size : m.size ≤ L)
    (gas : 1000 < k) (value : ctx.value = 0)
    (selector : input ctx 0 >>> (Nat.toU256 224).toNat = Nat.toU256 0x04997be4)
    (len : ctx.calldata.length = 68)
    (good : let text := startText (input ctx 4) (input ctx 36)
      Q (.finished (Bytes.keccak text).toBytes L) [.hash text]) :
    SFunc.Ends R trees W ctx ⟨S, m, rd⟩ Tree.«entry» k Q := by
  native_reach -[prove]
  all_goals try first
    | exact absurd value h
    | (rw [selector] at h; exact absurd h (by decide))
    | exact absurd selector.symm (by with_reducible assumption)
  · rename_i answer _ _ _ _ _ _
    refine answers set size (by omega) ?_
    rw [answer, running_tag, ones, zeros]
    exact good
  · rw [len] at h
    exact absurd h (by decide)

end Blanc.NativePilot.Nitro

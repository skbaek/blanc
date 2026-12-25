import Blanc.Lift.CalldataSelectorWord
import Blanc.Lift.CallKeepSite
import Blanc.Lift.PlainCall
import Blanc.NativePilot.Nitro.Proof.Hashes
import Blanc.NativePilot.Nitro.Proof.Program
import Blanc.Nitro.Osp.Start

/-!
# The two hash functions of the native verifier

`getMachineHash` and `getStartMachineHash` for the native program, from the bytes of its code: what
they return is the commitment, with 10,000 and 20,000 gas they return it, and `getMachineHash`
refuses a machine that has not stopped and positions that do not fit.
-/

namespace Blanc.Nitro.Native

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.NativePilot.Nitro

variable {call : Jaune.Frame}

/-! ## Between the call and the evaluation -/

/-- The forks of the native verifier have the instructions that it uses. -/
theorem setting {ctx : CallContext} {L : Nat} (fork : ctx.block.fork ∈ Verifier.native.forks)
    (words : 32 ∣ L) (small : L < 2 ^ 256) (fixed : 1536 ≤ L) :
    NativePilot.Nitro.Setting ctx L := by
  have has : ctx.block.rules.opcodes.push0 = true ∧ ctx.block.rules.opcodes.shifts = true ∧
      ctx.block.rules.opcodes.clz = true ∧ ctx.block.rules.opcodes.mcopy = true := by
    unfold BlockContext.rules
    generalize ctx.block.fork = f at fork
    simp only [Verifier.forks, List.mem_cons, List.not_mem_nil, or_false] at fork
    rcases fork with rfl | rfl | rfl <;> decide
  exact ⟨has.1, has.2.1, has.2.2.1, has.2.2.2, words, small, fixed⟩

/-- The memory that the two functions may use. -/
private abbrev limit : Nat := 1536

/-- What an evaluation of the program without calls says of a plain call of it. -/
private theorem answered {data : Bytes} (asked : Verifier.native.Asked call data)
    {Q : End → Trace → Prop} {k : Nat}
    (ends : NativePilot.Nitro.Setting call.message.context limit → SFunc.Ends .none trees
      call.checkpoint.world call.message.context ⟨[], .empty, []⟩ Tree.«entry» k Q) :
    ∃ e H, Q e H ∧
      (∀ output, replyBytes? (outcome call) = some output →
        ∃ last, e.Exits call.checkpoint.world (.finished output last)) ∧
      (∀ output, e = .finished output limit → k + 150 ≤ call.message.gas →
        ReturnsWithin (k + 150) call.message (outcome call) output) := by
  have plain := asked.plain
  obtain ⟨e, c, H, ev, cheap, holds⟩ :=
    ends (setting asked.fork (by decide) (by decide) (Nat.le_refl _))
  obtain ⟨⟨pc, ctx, s⟩, enters, rfl, rfl, core, gas⟩ := IsPlain.enters plain
  have is : call.message.context.code = NativePilot.Nitro.code := plain.code.trans asked.entry
  change s.machine.gasLeft = _ at gas
  refine ⟨e, H, holds, fun output reply => ?_, ?_⟩
  · obtain ⟨last, ran⟩ := finished_of_reply plain.kind enters reply
    have run := ran ▸ Frame.Run.canonical (⟨0, call.message.context, s⟩ : Frame.Running)
    exact ⟨last, (program_back is ⟨False.elim, False.elim⟩ ev core run (VisitOf.self run)).1⟩
  · rintro output rfl enough
    have memory : (End.finished output limit).memGas = 148 := rfl
    have none : (⟨[], .empty, []⟩ : Core).memGas = 0 := rfl
    obtain ⟨last, ran, exits, left⟩ := program_forth_alone (s := s) is ev trivial core (by omega)
    exact returnsWithin_of_exit plain.kind enters ran exits (by omega)

/-- What is read of the input at the place where `middle` is. -/
private theorem slice {front middle rest : Bytes} {i n : Nat} (before : front.length = i)
    (size : middle.length = n) : (front ++ (middle ++ rest)).sliceD i n 0 = middle := by
  rw [List.sliceD, List.drop_left' before, List.takeD_eq_take _ (by
    rw [List.length_append]; omega), List.take_left' size]

private theorem length_selector (signature : String) :
    ((Bytes.keccak (asciiBytes signature)).toBytes.take 4).length = 4 := by
  rw [List.length_take, U256.length_toBytes]
  rfl

/-- The selector as the program computes it. -/
private theorem selected {ctx : CallContext} {signature : String} {arguments : Bytes} {n : Nat}
    (data : ctx.calldata = callData signature arguments) (small : n < 2 ^ 32)
    (is : (Bytes.toU256 ((Bytes.keccak (asciiBytes signature)).toBytes.take 4)).toNat = n) :
    input ctx 0 >>> (Nat.toU256 224).toNat = Nat.toU256 n :=
  calldataSelectorWord_shr (cd := ctx.calldata)
    (by rw [data, callData, calldataSelector_append_four (length_selector _)]; exact is) small

/-! ## `getMachineHash` -/

/-- The input in five words. -/
private abbrev request (blockHash sendRoot inbox message status : U256) : Bytes :=
  callData "getMachineHash(((bytes32[2],uint64[2]),uint8))"
    (blockHash.toBytes ++ sendRoot.toBytes ++ inbox.toBytes ++ message.toBytes ++ status.toBytes)

private theorem machine_ends {W : World} {ctx : CallContext}
    {blockHash sendRoot inbox message status : U256}
    (set : NativePilot.Nitro.Setting ctx limit) (value : ctx.value = 0)
    (data : ctx.calldata = request blockHash sendRoot inbox message status) :
    SFunc.Ends .none trees W ctx ⟨[], .empty, []⟩ Tree.«entry» 1100 fun e _ =>
      ((inbox.toNat < 2 ^ 64 ∧ message.toNat < 2 ^ 64 ∧ (status = 1 ∨ status = 2)) ∧
        e = .finished (Bytes.keccak (stoppedText status (Bytes.keccak
          (stateText (blockHash.toBytes ++ sendRoot.toBytes) inbox message)))).toBytes limit) ∨
      ¬(inbox.toNat < 2 ^ 64 ∧ message.toNat < 2 ^ 64 ∧ (status = 1 ∨ status = 2)) ∧
        e = .stuck := by
  have word (w : U256) : w.toBytes.length = 32 := U256.length_toBytes w
  have head := length_selector "getMachineHash(((bytes32[2],uint64[2]),uint8))"
  have chosen := selected (n := 0xc39619c4) data (by decide) (by decide +kernel)
  rw [request, callData] at data
  generalize (Bytes.keccak (asciiBytes "getMachineHash(((bytes32[2],uint64[2]),uint8))")).toBytes.take
    4 = selector at data head
  refine state_ends (hashes := blockHash.toBytes ++ sendRoot.toBytes) (inbox := inbox)
    (message := message) (status := status) set (by decide) (by decide) (by decide) value chosen
    ?_ ?_ ?_ ?_ ?_ (fun ok => .inl ⟨ok, rfl⟩) fun no _ => .inr ⟨no, rfl⟩
  · rw [data]
    simp only [List.length_append, word, head]
  · rw [data, show selector ++ (blockHash.toBytes ++ sendRoot.toBytes ++ inbox.toBytes ++
      message.toBytes ++ status.toBytes) = selector ++ ((blockHash.toBytes ++ sendRoot.toBytes) ++
        (inbox.toBytes ++ (message.toBytes ++ status.toBytes))) by simp only [List.append_assoc]]
    exact slice head (by simp only [List.length_append, word])
  · rw [data, show selector ++ (blockHash.toBytes ++ sendRoot.toBytes ++ inbox.toBytes ++
      message.toBytes ++ status.toBytes) = (selector ++ (blockHash.toBytes ++ sendRoot.toBytes)) ++
        (inbox.toBytes ++ (message.toBytes ++ status.toBytes)) by simp only [List.append_assoc]]
    refine (congrArg _ (slice ?_ (word _))).trans (U256.toU256_toBytes _)
    simp only [List.length_append, word, head]
    decide
  · rw [data, show selector ++ (blockHash.toBytes ++ sendRoot.toBytes ++ inbox.toBytes ++
      message.toBytes ++ status.toBytes) = (selector ++ (blockHash.toBytes ++ sendRoot.toBytes ++
        inbox.toBytes)) ++ (message.toBytes ++ status.toBytes) by simp only [List.append_assoc]]
    refine (congrArg _ (slice ?_ (word _))).trans (U256.toU256_toBytes _)
    simp only [List.length_append, word, head]
    decide
  · rw [data, show selector ++ (blockHash.toBytes ++ sendRoot.toBytes ++ inbox.toBytes ++
      message.toBytes ++ status.toBytes) = (selector ++ (blockHash.toBytes ++ sendRoot.toBytes ++
        inbox.toBytes ++ message.toBytes)) ++ (status.toBytes ++ []) by
          simp only [List.append_assoc, List.append_nil]]
    refine (congrArg _ (slice ?_ (word _))).trans (U256.toU256_toBytes _)
    simp only [List.length_append, word, head]
    decide

private theorem bigEndian_drop (value : Nat) : ∀ {a b : Nat},
    (bigEndian (a + b) value).drop a = bigEndian b value := by
  intro a b
  induction b generalizing value with
  | zero => exact List.drop_of_length_le (Nat.le_of_eq (length_bigEndian _ _))
  | succ b ih =>
    rw [← Nat.add_assoc, bigEndian, List.drop_append_of_le_length (by
      rw [length_bigEndian]; exact Nat.le_add_right _ _), ih]
    rfl

/-- The hash of a global state, in the program's words. -/
theorem commitment_state (state : GlobalState) : state.commitment.bytes =
    (Bytes.keccak (stateText (state.blockHash.toBytes ++ state.sendRoot.toBytes)
      (Nat.toU256 state.inboxPosition.toNat) (Nat.toU256 state.positionInMessage.toNat))).toBytes := by
  have low (n : Nat) : (Nat.toU256 n).toBytes.drop 24 = bigEndian 8 n := by
    rw [← bigEndian_word]
    have drop := bigEndian_drop n (a := 24) (b := 8)
    rwa [show 24 + 8 = 32 from rfl] at drop
  rw [stateText, low, low, GlobalState.commitment, Commitment.bytes_keccak]
  congr 2

private theorem hash_stopped (state : GlobalState) (failed : Bool) :
    (if failed then Machine.errored state else .finished state).hash =
      (Bytes.keccak (stoppedText (Nat.toU256 (if failed then 2 else 1)) (Bytes.keccak (stateText
        (state.blockHash.toBytes ++ state.sendRoot.toBytes)
        (Nat.toU256 state.inboxPosition.toNat)
        (Nat.toU256 state.positionInMessage.toNat))))).toBytes := by
  have same := commitment_state state
  cases failed
  · change (Bytes.keccak (_ ++ state.commitment.bytes)).toBytes = _
    rw [same]
    rfl
  · change (Bytes.keccak (_ ++ state.commitment.bytes)).toBytes = _
    rw [same]
    rfl

/-- `getMachineHash_correct` for the native verifier. -/
theorem getMachineHash_correct {globalState : GlobalState} {failed : Bool}
    (asked : Verifier.native.Asked call (getMachineHashInput (if failed then 2 else 1) globalState)) :
    let hash := (if failed then Machine.errored globalState else .finished globalState).hash
    (∀ output, replyBytes? (outcome call) = some output → output = hash) ∧
      (10000 ≤ call.message.gas → ReturnsWithin 10000 call.message (outcome call) hash) := by
  obtain ⟨e, H, holds, back, forth⟩ :=
    answered asked fun set => machine_ends set asked.plain.value asked.input
  have small (position : BitVec 64) : (Nat.toU256 position.toNat).toNat < 2 ^ 64 := by
    have := position.isLt
    rwa [U256.toNat_toU256_of_lt (by omega)]
  have stopped : Nat.toU256 (if failed then 2 else 1) = 1 ∨
      Nat.toU256 (if failed then 2 else 1) = 2 := by cases failed <;> decide
  obtain ⟨-, is⟩ | ⟨no, -⟩ := holds
  · rw [← hash_stopped] at is
    refine ⟨fun output reply => ?_, fun enough => ?_⟩
    · obtain ⟨last, exits⟩ := back output reply
      rw [is] at exits
      exact exits.1
    · obtain ⟨g, m, w, s, t, result, spent⟩ := forth _ is (by omega)
      exact ⟨g, m, w, s, t, result, by omega⟩
  · exact absurd ⟨small _, small _, stopped⟩ no

/-- `getMachineHash_refuses` for the native verifier. -/
theorem getMachineHash_refuses {blockHash sendRoot inboxPosition positionInMessage status : U256}
    (asked : Verifier.native.Asked call (callData "getMachineHash(((bytes32[2],uint64[2]),uint8))"
      (blockHash.toBytes ++ sendRoot.toBytes ++ inboxPosition.toBytes ++
        positionInMessage.toBytes ++ status.toBytes)))
    (returned : (replyBytes? (outcome call)).isSome) :
    inboxPosition.toNat < 2 ^ 64 ∧ positionInMessage.toNat < 2 ^ 64 ∧
      (status.toNat = 1 ∨ status.toNat = 2) := by
  obtain ⟨e, H, holds, back, -⟩ :=
    answered asked fun set => machine_ends set asked.plain.value asked.input
  obtain ⟨output, reply⟩ := Option.isSome_iff_exists.mp returned
  obtain ⟨last, exits⟩ := back output reply
  obtain ⟨ok, -⟩ | ⟨-, rfl⟩ := holds
  · exact ⟨ok.1, ok.2.1, ok.2.2.imp (congrArg U256.toNat) (congrArg U256.toNat)⟩
  · exact exits.elim

/-! ## `getStartMachineHash` -/

private theorem hash_start (state root : Hash32) :
    startMachineHash state root = (Bytes.keccak (startText state root)).toBytes := by
  have values : (threadsHash (valuesHash [.i32 0, .i32 0, .refNull]) []).bytes =
      startValues.toBytes := by decide +kernel
  have frames : (threadsHash (stackHash "Stack frame stack:" []) []).bytes = startFrames.toBytes := by
    decide +kernel
  have none : (valuesHash []).bytes = (Nat.toU256 0).toBytes := by decide +kernel
  have place : (number 12 (ProgramCounter.number ⟨0, 0, 0⟩)).bytes = List.replicate 12 0 := by
    decide
  have absent : absentHash.bytes = List.replicate 32 255 := rfl
  simp only [startMachineHash, startText, word, Commitment.bytes_keccak,
    Commitment.bytes_append, Commitment.bytes_raw, values, frames, none, place, absent,
    List.append_assoc]

/--
The native verifier takes any two ABI words. No opening of either commitment is needed.
-/
theorem getStartMachineHash_roots {state root : Hash32}
    (asked : Verifier.native.Asked call (startInput state root)) :
    let hash := startMachineHash state root
    (∀ output, replyBytes? (outcome call) = some output → output = hash) ∧
      (20000 ≤ call.message.gas → ReturnsWithin 20000 call.message (outcome call) hash) := by
  have data := asked.input
  have head := length_selector "getStartMachineHash(bytes32,bytes32)"
  have chosen := selected (n := 0x04997be4) data (by decide) (by decide +kernel)
  have first := U256.length_toBytes state
  have second := U256.length_toBytes root
  rw [startInput, callData] at data
  generalize (Bytes.keccak (asciiBytes "getStartMachineHash(bytes32,bytes32)")).toBytes.take 4 =
    selector at data head
  obtain ⟨e, H, is, back, forth⟩ :=
    answered (Q := fun e _ => e = .finished (startMachineHash state root) limit) (k := 1100) asked
      fun set => start_ends set (by decide) (by decide) (by decide) asked.plain.value chosen
        (by rw [data]; simp only [List.length_append, head, first, second])
        (by
          have at4 : input call.message.context 4 = state := by
            rw [input, data]
            exact (congrArg _ (slice head first)).trans (U256.toU256_toBytes _)
          have at36 : input call.message.context 36 = root := by
            have found := slice (i := 36) (front := selector ++ state.toBytes)
              (rest := []) (by rw [List.length_append, head, first]) second
            rw [List.append_nil, List.append_assoc] at found
            rw [input, data]
            exact (congrArg _ found).trans (U256.toU256_toBytes _)
          rw [at4, at36]
          exact congrArg (End.finished · limit) (hash_start _ _).symm)
  refine ⟨fun output reply => ?_, fun enough => ?_⟩
  · obtain ⟨last, exits⟩ := back output reply
    rw [is] at exits
    exact exits.1
  · obtain ⟨g, m, w, s, t, result, spent⟩ := forth _ is (by omega)
    exact ⟨g, m, w, s, t, result, by omega⟩

/-- `getStartMachineHash_correct` for the native verifier. -/
theorem getStartMachineHash_correct {setting : Setting} {globalState : GlobalState}
    (asked : Verifier.native.Asked call (getStartMachineHashInput setting globalState)) :
    let hash := (setting.start globalState).hash
    (∀ output, replyBytes? (outcome call) = some output → output = hash) ∧
      (20000 ≤ call.message.gas → ReturnsWithin 20000 call.message (outcome call) hash) := by
  rw [← startInput_of_start] at asked
  have result := getStartMachineHash_roots asked
  rw [startMachineHash_of_start] at result
  exact result

end Blanc.Nitro.Native

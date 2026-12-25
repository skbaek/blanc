import Blanc.Nitro.Check.Parse

/-!
# Reading the global state
-/

namespace Blanc.Nitro.Check

open Jaune

theorem GlobalState.eq_of_bytes {a b : GlobalState} {strings : Bytes → Prop}
    (apart : NoCollision strings) (ha : a.commitment.Within strings)
    (hb : b.commitment.Within strings) (same : a.commitment.bytes = b.commitment.bytes) : a = b := by
  have whole := (append_split (apart.open ha hb same) rfl).2
  obtain ⟨whole, position⟩ :=
    append_split' whole ((length_number _ _).trans (length_number _ _).symm)
  obtain ⟨whole, inbox⟩ := append_split' whole ((length_number _ _).trans (length_number _ _).symm)
  obtain ⟨block, send⟩ := append_split' whole ((length_word _).trans (length_word _).symm)
  obtain ⟨_, _, inboxPosition, positionInMessage⟩ := a
  obtain ⟨_, _, inboxPosition', positionInMessage'⟩ := b
  cases toBytes_inj block
  cases toBytes_inj send
  cases BitVec.eq_of_toNat_eq (bigEndian_inj inboxPosition.isLt inboxPosition'.isLt inbox)
  cases BitVec.eq_of_toNat_eq
    (bigEndian_inj positionInMessage.isLt positionInMessage'.isLt position)
  rfl

theorem grows_globalState {hash : Hash32} : Reading.Grows (Reading.globalState hash) :=
  .bind .word fun _ => .bind .word fun _ => .bind .number fun _ => .bind .number fun _ =>
    .bind .compare fun _ => .pure

/-- The programs read the global state that has the hash. -/
theorem yields_globalState {mode : Mode} {state : GlobalState} {hash : Hash32}
    (within : ¬ mode.honest → state.commitment.Within mode.strings)
    (same : hash.toBytes = state.commitment.bytes) {proof : Proof} {left : Bytes}
    (honest : mode.honest → proof.rest = state.encoding.bytes ++ left) :
    Yields mode state left (Reading.globalState hash proof) := by
  by_cases mine : mode.honest
  · have reads : Reads (Reading.globalState hash) state.encoding.bytes state := by
      refine ((Reads.word state.blockHash).bind ((Reads.word state.sendRoot).bind
        ((Reads.number (size := 8) state.inboxPosition.isLt).bind
          ((Reads.number (size := 8) state.positionInMessage.isLt).bind (text' := []) ?_)))).cast ?_
      · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        exact (Reads.compare same.symm).bind (text' := []) (.pure _)
      · unfold GlobalState.encoding
        simp only [Commitment.bytes_append, List.append_assoc, List.append_nil]
        rfl
    obtain ⟨proof', ran, rest⟩ := reads proof left (honest mine)
    rw [ran]
    exact fun _ => ⟨rfl, fun _ => rest⟩
  · cases ran : Reading.globalState hash proof with
    | none => exact mine
    | some r =>
      intro fair
      obtain ⟨⟨_, _⟩, -, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨⟨_, _⟩, -, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨⟨_, _⟩, -, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨⟨_, _⟩, -, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨⟨_, _⟩, compared, ran⟩ := Option.bind_eq_some_iff.mp ran
      cases ran
      obtain ⟨equal, among⟩ := compare_eq compared
      exact ⟨GlobalState.eq_of_bytes (mode.apart mine) (fair.within mine among) (within mine)
        (equal.trans same), fun h => absurd h mine⟩

end Blanc.Nitro.Check

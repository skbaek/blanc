import Blanc.Nitro.Check.Inbox
import Blanc.Nitro.Check.Preimage
import Blanc.Nitro.Osp.Headline

/-!
# What the headlines and the model say of reads from outside

Internal. The headlines speak of the points of a blob, of provable preimages and of the questions to
the Bridge in their own words. This file puts these into the words of the model.
-/

namespace Blanc.Nitro

open Jaune Blanc.Chain Check

/-- The point that the programs work out for an offset is that of the word at the offset. -/
theorem pointOf_eq_blobPoint (offset : Nat) : pointOf offset = blobPoint (offset / 32) := by
  rw [pointOf_eq, show blsModulus =
    0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001 from rfl]
  rfl

/-- What the headline says of an accepted point evaluation, as `Carried.read_preimage` asks for
it. -/
theorem points_of_blobPoint {setting : Setting} {input : Bytes}
    (h : ∀ index < 4096, input.extract 32 64 = wordOf (blobPoint index) →
      input.extract 64 96 = (setting.blob (Bytes.toU256 (input.take 32))).extract
        (32 * index) (32 * index + 32)) :
    ∀ index < 4096, input.extract 32 64 = (pointOf (32 * index)).toU256.toBytes →
      input.extract 64 96 = (setting.blob (Bytes.toU256 (input.take 32))).extract
        (32 * index) (32 * index + 32) := fun index small point => by
  refine h index small ?_
  rw [point, pointOf_eq_blobPoint, Nat.mul_div_cancel_left _ (by decide)]
  rfl

/-- What the headline says of the preimage that a step reads, as `Carried.read_preimage` asks for
it. -/
theorem Machine.PreimageIsProvable.provable {step : Nat} {supply : Supply} {blobProof : Bytes}
    {state : Running} (h : (Machine.running state).PreimageIsProvable step supply blobProof)
    (early : step ≠ lastStep) {kind : PreimageKind}
    (instruction : state.instruction = some (.read_preimage kind)) {module : Module}
    (here : state.modules[state.pc.module.toNat]? = some module) {content : Bytes}
    (supplied : supply = .preimage content) (aligned : integerAt state.active.values 0 % 32 = 0)
    {hash : Bytes}
    (word : module.memory.readWord (integerAt state.active.values 1) = some hash) :
    PreimageKind.Provable blobProof hash content (integerAt state.active.values 0) kind := by
  have reads : (Machine.running state).preimageRead? step =
      some (kind, hash, integerAt state.active.values 0) := by
    unfold Machine.preimageRead?
    dsimp only
    rw [instruction, here]
    change ((guard (step ≠ lastStep) : Option Unit).bind fun _ =>
      (guard (integerAt state.active.values 0 % 32 = 0) : Option Unit).bind fun _ =>
        (module.memory.readWord (integerAt state.active.values 1)).bind fun hash =>
          some (kind, hash, integerAt state.active.values 0)) = _
    rw [word]
    unfold guard
    rw [ite_eq_left early, ite_eq_left aligned]
    rfl
  have := h kind hash _ content reads supplied
  cases kind with
  | keccak256 => exact this
  | sha256 => exact this
  | versionedHash =>
    refine ⟨this.1, fun inside => ?_⟩
    rw [this.2 inside, pointOf_eq_blobPoint]
    rfl

/-- What a program asks the Bridge about a message is what the headline allows it to ask. -/
theorem questions_asksAbout {inbox : Inbox} {index : BitVec 64} {content : Bytes}
    {question : Inbox × BitVec 64} (h : question ∈ questions inbox index.toNat content) :
    (Supply.message inbox index content).AsksAbout question.1 question.2.toNat := by
  -- The one before number `count`, if there is one.
  have before : ∀ {asked : Inbox} {count : Nat}, count < 2 ^ 64 →
      question ∈ (match count with
        | 0 => []
        | before + 1 => [(asked, BitVec.ofNat 64 before)]) →
      question.1 = asked ∧ question.2.toNat + 1 = count := by
    intro asked count small mem
    cases count with
    | zero => cases mem
    | succ before =>
      cases List.mem_singleton.mp mem
      refine ⟨rfl, congrArg Nat.succ ?_⟩
      exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (Nat.lt_of_succ_lt small))
  unfold questions at h
  rcases List.mem_append.mp h with own | batch
  · rcases List.mem_cons.mp own with rfl | mem
    · refine .inl ⟨rfl, .inl ?_⟩
      exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt index.isLt)
    · obtain ⟨same, next⟩ := before index.isLt mem
      exact .inl ⟨same, .inr next⟩
  · cases inbox with
    | sequencer =>
      have small : delayedCount content < 2 ^ 64 := by
        unfold delayedCount
        have short : (content.extract 32 40).length ≤ 8 := by
          rw [List.extract_eq_take_drop]
          exact List.length_take_le _ _
        exact Nat.lt_of_lt_of_le (Bytes.toNat_lt _)
          (Nat.pow_le_pow_right (n := 256) (by decide) short)
      obtain ⟨same, next⟩ := before small batch
      exact .inr ⟨rfl, same, next⟩
    | delayed => cases batch

/-- The supplies that the programs cannot tell from this one are those that the headline leaves
open. -/
theorem SameSupply.withSenderPadding {supply other : Supply} (h : SameSupply supply other) :
    ∃ padding, other = supply.withSenderPadding padding := by
  cases supply with
  | message inbox index content =>
    obtain ⟨bytes, rfl, same⟩ := h
    cases inbox with
    | sequencer => exact ⟨Vector.replicate 12 0, congrArg _ same⟩
    | delayed =>
      obtain ⟨padding, rfl⟩ := same
      exact ⟨padding, rfl⟩
  | _ => exact ⟨Vector.replicate 12 0, h⟩

end Blanc.Nitro

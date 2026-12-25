import Blanc.Lift.CodeStarts
import Blanc.Lift.StaticReadCert

/-!
# A frame that only reads, from its bytes

A frame entered at pc `0` runs only at instruction starts of its code. So if no instruction start
holds an operation that writes, logs, destroys, creates or calls otherwise than by `STATICCALL`,
the frame executes none (`spine_staticRead_of_bytes`), with no certificate. Contract-neutral.
-/

namespace Blanc.Lift

open Jaune Blanc.Chain

/-- The byte is that of an operation which only reads. -/
def staticReadByte (b : UInt8) : Bool :=
  staticReadOp (b.toPlainOp.map fun op => .next (.plain op)) &&
    staticReadOp (b.toMessageOp.map fun op => .next (.message op)) &&
    staticReadOp (b.toHaltOp.map .halt)

theorem getOp_plain {C : ByteArray} {p : Nat} (hp : p < C.size) {op : PlainOp}
    (h : C.getOp p = some (.next (.plain op))) : C[p].toPlainOp = some op := by
  unfold ByteArray.getOp at h
  simp only [hp, ↓reduceDIte] at h
  split at h
  · split at h
    · cases h
    · cases h
    · cases h
    · rcases hpl : C[p].toPlainOp with _ | op' <;> rw [hpl] at h <;> cases h
      rfl
  · rcases hm : C[p].toMessageOp with _ | x <;> rw [hm] at h <;> cases h
  · rcases hm : C[p].toJumpOp with _ | x <;> rw [hm] at h <;> cases h
  · rcases hm : C[p].toHaltOp with _ | x <;> rw [hm] at h <;> cases h
  · cases h

/-- **The bytes decide it.** -/
theorem spine_staticRead_of_bytes {C : ByteArray} (closed : StartClosed C)
    (bytes : startsAll (fun b _ => staticReadByte b) (starts C.data.toList 0) C.data.toList = true)
    {F : Frame.Run.Node} (hcode : F.start.context.code = C) (hpc : F.start.pc = 0) :
    SpineAll StaticRead F := by
  intro w mem
  obtain ⟨code, start⟩ := frame_spine_startAt closed hcode hpc w mem
  refine .of_op ?_
  change staticReadOp (w.start.context.code.getOp w.start.pc) = true
  rw [code]
  generalize w.start.pc = p at start ⊢
  rcases start with past | start
  · rw [getOp_of_size_le past]
    rfl
  obtain ⟨hp, -⟩ := starts_next _ 0 p start
  have hp' : p < C.size := by rw [ByteArray.size_eq_length]; exact hp
  have here := startsAll_spec _ _ bytes p hp start
  rw [← ByteArray.getElem_eq_toList C p hp'] at here
  simp only [staticReadByte, Bool.and_eq_true] at here
  obtain ⟨⟨plain, message⟩, halt⟩ := here
  have spec := getOp_spec C p hp'
  rcases h : C.getOp p with _ | op
  · rfl
  cases op with
  | next n =>
    cases n with
    | plain op => rw [getOp_plain hp' h] at plain; exact plain
    | message op => rw [spec.1 op h] at message; exact message
    | push | dupn | swapn | exchange => rfl
  | jump j => rfl
  | halt l => rw [spec.2.1 l h] at halt; exact halt

end Blanc.Lift

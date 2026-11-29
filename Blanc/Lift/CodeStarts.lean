import Blanc.Lift.NodeKinds
import Blanc.Lift.Store
import Blanc.Chain.SpineBridgeFacts

/-!
# Every node of a frame runs at an instruction start

Contract-neutral. A frame entered at pc `0` only ever runs at **instruction starts** of its code,
in the sense of the linear forward scan that skips `PUSH` immediates (Jaune's `opStarts`, the scan
`jumpable` accepts jump destinations by, `jumpable_eq_jumpdestOk`), or past the end of the code
(where `getOp` reads `STOP`), provided the code holds none of EIP-8024's two-byte stack-access
operations at an instruction start. This holds of **every** run, stopping or not, so a property of
the bytes at instruction starts holds of every operation a frame executes itself, with no
certificate.

* `starts`: the scan (Jaune's private `scanStarts`, restated; `opStarts_eq` relates the two on a
  given code by evaluation);
* `StartAt C p`: `p` is an instruction start of `C`, or at or past its end;
* `spine_startAt`: every node of a run from an instruction start runs at one;
* `startsAll`, `startsAll_spec`: a linear check of a property of each start's byte and the next byte.
-/

namespace Blanc.Lift

open Jaune Blanc.Chain

/-! ## The scan -/

/-- Jaune's instruction-start scan, restated: `n` immediate bytes remain to skip. -/
def starts : List UInt8 → Nat → List Bool
  | [], _ => []
  | _ :: bs, n + 1 => false :: starts bs n
  | b :: bs, 0 => true :: starts bs (pushWidth b)

theorem ByteArray.size_eq_length (C : ByteArray) : C.size = C.data.toList.length := rfl

/-- `p` is an instruction start of `C`, or at or past its end. -/
def StartAt (C : ByteArray) (p : Nat) : Prop :=
  C.size ≤ p ∨ (starts C.data.toList 0).getD p false = true

theorem startAt_zero (C : ByteArray) : StartAt C 0 := by
  unfold StartAt
  rcases h : C.data.toList with _ | ⟨b, bs⟩
  · left
    rw [ByteArray.size_eq_length, h]; exact Nat.le_refl _
  · right; rfl

private theorem starts_skip : ∀ (bs : List UInt8) (k : Nat), k < bs.length → (starts bs k).getD k false = true
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | b :: bs, 0, _ => rfl
  | b :: bs, k + 1, h => by
    simp only [starts, List.getD_cons_succ]
    exact starts_skip bs k (Nat.lt_of_succ_lt_succ h)

theorem starts_next : ∀ (xs : List UInt8) (n p : Nat), (starts xs n).getD p false = true →
    ∃ h : p < xs.length, xs.length ≤ p + 1 + pushWidth xs[p] ∨
      (starts xs n).getD (p + 1 + pushWidth xs[p]) false = true
  | [], _, p, h => by simp only [starts, List.getD_nil, Bool.false_eq_true] at h
  | b :: bs, n + 1, 0, h => by simp only [starts, List.getD_cons_zero, Bool.false_eq_true] at h
  | b :: bs, n + 1, q + 1, h => by
    simp only [starts, List.getD_cons_succ] at h
    obtain ⟨hq, hr⟩ := starts_next bs n q h
    refine ⟨Nat.succ_lt_succ hq, ?_⟩
    simp only [List.getElem_cons_succ, List.length_cons]
    rcases hr with hr | hr
    · left; omega
    · right
      rw [show q + 1 + 1 + pushWidth bs[q] = (q + 1 + pushWidth bs[q]) + 1 by omega]
      simp only [starts, List.getD_cons_succ]
      exact hr
  | b :: bs, 0, 0, _ => by
    refine ⟨Nat.zero_lt_succ _, ?_⟩
    simp only [List.getElem_cons_zero, List.length_cons]
    by_cases hk : pushWidth b < bs.length
    · right
      rw [show 0 + 1 + pushWidth b = pushWidth b + 1 by omega]
      simp only [starts, List.getD_cons_succ]
      exact starts_skip bs _ hk
    · left; omega
  | b :: bs, 0, q + 1, h => by
    simp only [starts, List.getD_cons_succ] at h
    obtain ⟨hq, hr⟩ := starts_next bs (pushWidth b) q h
    refine ⟨Nat.succ_lt_succ hq, ?_⟩
    simp only [List.getElem_cons_succ, List.length_cons]
    rcases hr with hr | hr
    · left; omega
    · right
      rw [show q + 1 + 1 + pushWidth bs[q] = (q + 1 + pushWidth bs[q]) + 1 by omega]
      simp only [starts, List.getD_cons_succ]
      exact hr

/-! ## A linear check over the starts -/

/-- `P` holds of the byte at every flagged position and the byte after it. -/
def startsAll (P : UInt8 → Option UInt8 → Bool) : List Bool → List UInt8 → Bool
  | s :: ss, b :: bs => (!s || P b bs.head?) && startsAll P ss bs
  | _, _ => true

theorem startsAll_spec {P : UInt8 → Option UInt8 → Bool} :
    ∀ (ss : List Bool) (xs : List UInt8), startsAll P ss xs = true →
      ∀ p (hp : p < xs.length), ss.getD p false = true → P xs[p] xs[p + 1]? = true
  | [], _, _, p, _, hs => by simp only [List.getD_nil, Bool.false_eq_true] at hs
  | _ :: _, [], _, p, hp, _ => absurd hp (Nat.not_lt_zero _)
  | s :: ss, b :: bs, h, 0, _, hs => by
    simp only [startsAll, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    simp only [List.getD_cons_zero] at hs
    rcases h.1 with h1 | h1
    · rw [hs] at h1; cases h1
    · simp only [List.getElem_cons_zero, zero_add, List.getElem?_cons_succ]
      cases bs <;> exact h1
  | s :: ss, b :: bs, h, q + 1, hp, hs => by
    simp only [startsAll, Bool.and_eq_true] at h
    simp only [List.getD_cons_succ] at hs
    simp only [List.getElem_cons_succ, List.getElem?_cons_succ]
    exact startsAll_spec ss bs h.2 q (Nat.lt_of_succ_lt_succ hp) hs

/-! ## What `getOp` decodes at an in-range position -/

theorem ByteArray.getElem_eq_toList (C : ByteArray) (p : Nat) (hp : p < C.size) :
    C[p] = C.data.toList[p]'(by rw [← ByteArray.size_eq_length]; exact hp) := rfl

/-- How an operation decoded at a byte relates to the byte. -/
inductive OpOfByte (b : UInt8) : Op → Prop
  | stack {n : NextOp} : (b = 0xE6 ∨ b = 0xE7 ∨ b = 0xE8) →
      (∃ i, n = .dupn i ∨ n = .swapn i ∨ n = .exchange i) → OpOfByte b (.next n)
  | plain {op : PlainOp} : b.toOpClass = .plain → OpOfByte b (.next (.plain op))
  | message {x : MessageOp} : b.toOpClass = .message → b.toMessageOp = some x → OpOfByte b (.next (.message x))
  | jump {j : JumpOp} : b.toOpClass = .jump → OpOfByte b (.jump j)
  | halt {l : HaltOp} : b.toHaltOp = some l → OpOfByte b (.halt l)
  | push {xs : Bytes} {h : xs.length ≤ 32} : b.toOpClass = .push → xs.length = b.toNat - 95 →
      OpOfByte b (.next (.push xs h))

theorem uint8_forall {P : UInt8 → Prop} (h : ∀ n < 256, P (UInt8.ofNat n)) (b : UInt8) : P b := by
  have := h b.toNat b.toNat_lt
  rwa [UInt8.ofNat_toNat] at this

theorem push_width : ∀ b : UInt8, b.toOpClass = .push → b.toNat - 95 = pushWidth b :=
  uint8_forall (by decide +kernel)
theorem plain_width : ∀ b : UInt8, b.toOpClass = .plain → pushWidth b = 0 := uint8_forall (by decide +kernel)
theorem message_width : ∀ b : UInt8, b.toOpClass = .message → pushWidth b = 0 := uint8_forall (by decide +kernel)
theorem jump_width : ∀ b : UInt8, b.toOpClass = .jump → pushWidth b = 0 := uint8_forall (by decide +kernel)

/-- One byte's operation class and decoded operations, as `getOp` reads them. -/
theorem getOp_spec (C : ByteArray) (p : Nat) (hp : p < C.size) :
    (∀ x, C.getOp p = some (.next (.message x)) → C[p].toMessageOp = some x) ∧
    (∀ l, C.getOp p = some (.halt l) → C[p].toHaltOp = some l) ∧
    (∀ n, C.getOp p = some (.next n) →
      C[p] = 0xE6 ∨ C[p] = 0xE7 ∨ C[p] = 0xE8 ∨ n.size = 1 + pushWidth C[p]) ∧
    (∀ j, C.getOp p = some (.jump j) → pushWidth C[p] = 0) := by
  have key : ∀ o, C.getOp p = some o → OpOfByte C[p] o := by
    intro o h
    unfold ByteArray.getOp at h
    simp only [hp, ↓reduceDIte] at h
    split at h
    · rename_i hc
      split at h
      · rename_i hb _; cases h; exact .stack (.inl hb) ⟨_, .inl rfl⟩
      · rename_i hb _; cases h; exact .stack (.inr (.inl hb)) ⟨_, .inr (.inl rfl)⟩
      · rename_i hb _; cases h; exact .stack (.inr (.inr hb)) ⟨_, .inr (.inr rfl)⟩
      · rename_i hne1 hne2 hne3
        rcases hpl : C[p].toPlainOp with _ | op <;> rw [hpl] at h <;> cases h
        exact .plain hc
    · rename_i hc
      rcases hm : C[p].toMessageOp with _ | x <;> rw [hm] at h <;> cases h
      exact .message hc hm
    · rename_i hc
      rcases hm : C[p].toJumpOp with _ | x <;> rw [hm] at h <;> cases h
      exact .jump hc
    · rename_i hc
      rcases hm : C[p].toHaltOp with _ | x <;> rw [hm] at h <;> cases h
      exact .halt hm
    · rename_i hc
      cases h
      exact .push hc (by simp only [ByteArray.length_sliceD])
  refine ⟨fun x h => ?_, fun l h => ?_, fun n h => ?_, fun j h => ?_⟩
  · cases key _ h with
    | stack _ hi => obtain ⟨i, hi | hi | hi⟩ := hi <;> cases hi
    | message _ hm => exact hm
  · cases key _ h with
    | halt hm => exact hm
  · cases key _ h with
    | stack hs _ => exact Or.elim hs (fun h => .inl h) (fun h => .inr (Or.elim h (fun h => .inl h) (fun h => .inr (.inl h))))
    | plain hc => exact .inr (.inr (.inr (by rw [NextOp.size, plain_width _ hc])))
    | message hc _ => exact .inr (.inr (.inr (by rw [NextOp.size, message_width _ hc])))
    | push hc hl => exact .inr (.inr (.inr (by rw [NextOp.size, hl, push_width _ hc]; omega)))
  · cases key _ h with
    | jump hc => exact jump_width _ hc

/-! ## Facts of the bytes at instruction starts -/

/-- A message-operation byte. -/
def msgByte (b : UInt8) : Bool := b.toMessageOp.isSome

/-- At an instruction start: no `CALLCODE`, `DELEGATECALL` or `SELFDESTRUCT` byte, and no message
operation directly followed by another. -/
def startOk (b : UInt8) (nb : Option UInt8) : Bool :=
  b != 0xF2 && b != 0xF4 && b != 0xFF && (!msgByte b || !(nb.map msgByte).getD false)

theorem selfdestruct_byte : ∀ b : UInt8, b.toHaltOp = some .selfdestruct → b = 0xFF :=
  uint8_forall (by decide +kernel)
theorem delegatecall_byte : ∀ b : UInt8, b.toMessageOp = some .delegatecall → b = 0xF4 :=
  uint8_forall (by decide +kernel)
theorem callcode_byte : ∀ b : UInt8, b.toMessageOp = some .callcode → b = 0xF2 :=
  uint8_forall (by decide +kernel)

theorem getOp_of_size_le {C : ByteArray} {p : Nat} (h : C.size ≤ p) : C.getOp p = some (.halt .stop) := by
  unfold ByteArray.getOp
  simp only [show ¬ p < C.size by omega, ↓reduceDIte]

/-- **What `startOk` gives at an instruction start**: the operation there is none of `CALLCODE`,
`DELEGATECALL`, `SELFDESTRUCT`, and a message operation there is not followed by another. -/
theorem startOk_spec {C : ByteArray}
    (hok : startsAll startOk (starts C.data.toList 0) C.data.toList = true) {p : Nat}
    (hs : StartAt C p) :
    (C.getOp p ≠ some (.halt .selfdestruct) ∧ C.getOp p ≠ some (.next (.message .delegatecall)) ∧
        C.getOp p ≠ some (.next (.message .callcode))) ∧
      ∀ x, C.getOp p = some (.next (.message x)) → ∀ y, C.getOp (p + 1) ≠ some (.next (.message y)) := by
  rcases hs with hge | hs
  · rw [getOp_of_size_le hge]
    refine ⟨⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, fun x h => ?_⟩ <;> cases h
  · obtain ⟨hp, -⟩ := starts_next _ 0 p hs
    have hp' : p < C.size := by rw [ByteArray.size_eq_length]; exact hp
    have hP := startsAll_spec _ _ hok p hp hs
    rw [← ByteArray.getElem_eq_toList C p hp'] at hP
    have spec := getOp_spec C p hp'
    simp only [startOk, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, Bool.not_eq_true'] at hP
    obtain ⟨⟨⟨h2, h4⟩, hf⟩, hm⟩ := hP
    refine ⟨⟨fun h => hf (selfdestruct_byte _ (spec.2.1 _ h)), fun h => h4 (delegatecall_byte _ (spec.1 _ h)),
      fun h => h2 (callcode_byte _ (spec.1 _ h))⟩, fun x hx y hy => ?_⟩
    have hmx : msgByte C[p] = true := by simp only [msgByte, spec.1 _ hx, Option.isSome_some]
    rcases hm with hm | hm
    · rw [hmx] at hm; cases hm
    · by_cases hq : p + 1 < C.size
      · have hmy : msgByte C[p + 1] = true := by simp only [msgByte, (getOp_spec C (p + 1) hq).1 _ hy, Option.isSome_some]
        have hq' : p + 1 < C.data.toList.length := by rw [← ByteArray.size_eq_length]; exact hq
        rw [List.getElem?_eq_getElem hq', ← ByteArray.getElem_eq_toList C (p + 1) hq] at hm
        simp only [Option.map_some, Option.getD_some] at hm
        rw [hmy] at hm; cases hm
      · rw [getOp_of_size_le (by omega)] at hy; cases hy

/-! ## Where a step goes on -/

theorem jumpOp_runCore_pc {pc : Nat} {ctx : CallContext} {s : Frame.State} {j : JumpOp}
    {pc' : Nat} {s' : Frame.State} (h : JumpOp.stepCore pc ctx s j = .ok (pc', s')) :
    pc' = pc + 1 ∨ jumpable ctx.code pc' = true := by
  cases j <;> simp only [JumpOp.stepCore, bind, Except.bind, Except.assert] at h <;>
    (repeat' split at h) <;>
    simp_all only [ite_eq_left_iff, Bool.not_eq_true, reduceCtorEq, imp_false, Bool.not_eq_false,
      Except.ok.injEq, Prod.mk.injEq, or_true, true_or]

/-- A step that goes on in the frame goes on after the operation, or at a jump's target. -/
theorem step_next_pc {r : Frame.Running} {pc : Nat} {s : Frame.State}
    (h : step r = .ok (.next pc s)) :
    (∃ n, r.context.code.getOp r.pc = some (.next n) ∧ pc = r.pc + n.size) ∨
      (∃ j, r.context.code.getOp r.pc = some (.jump j) ∧
        (pc = r.pc + 1 ∨ jumpable r.context.code pc = true)) := by
  unfold step at h
  split at h
  · cases h
  · rename_i n hop
    have h' := Except.ok.inj h
    rcases nextOp_step_cases r n with ⟨s₁, e⟩ | ⟨c, q, e⟩ | ⟨rs, s₁, e⟩ <;> rw [e] at h' <;> cases h'
    exact .inl ⟨n, hop, rfl⟩
  · rename_i j hop
    have h' := Except.ok.inj h
    unfold Step.ofJump JumpOp.step at h'
    rcases hc : JumpOp.stepCore r.pc r.context r.state j with ⟨reason, st⟩ | ⟨pc₁, s₁⟩ <;>
      rw [hc] at h' <;> simp only [Step.next.injEq, reduceCtorEq] at h'
    rw [← h'.1]
    exact .inr ⟨j, hop, jumpOp_runCore_pc hc⟩
  · rename_i l _
    cases hl : HaltOp.step r.context r.state l <;> rw [hl] at h <;> cases h

/-- A step that spawns goes on after the message operation. -/
theorem step_spawn_pc {r : Frame.Running} {child : Frame} {p : Pending} {pc : Nat}
    (h : step r = .ok (.spawn child p pc)) :
    ∃ x, r.context.code.getOp r.pc = some (.next (.message x)) ∧ pc = r.pc + 1 := by
  obtain ⟨x, hx⟩ := step_spawn_getOp h
  refine ⟨x, hx, ?_⟩
  have hs : step r = .ok (NextOp.step r (.message x)) := by
    unfold step; rw [show r.getOp = _ from hx]
  rw [hs] at h
  have h' := Except.ok.inj h
  simp only [NextOp.step] at h'
  cases hm : MessageOp.step r.context r.state x <;> rw [hm] at h' <;>
    simp only [MessageOp.Outcome.toStep] at h'
  · exact absurd h' ofHalt_ne_spawn
  · cases h'; rfl

/-- A node's continuation in its frame is reached by a step that goes on or spawns. -/
theorem parentNext_step {nd nx : Frame.Run.Node} (h : nd.parentNext = some nx) :
    step nd.start = .ok (.next nx.start.pc nx.start.state) ∨
      ∃ c p, step nd.start = .ok (.spawn c p nx.start.pc) := by
  rcases nd with ⟨r, out, run⟩
  cases run <;> simp only [Frame.Run.Node.parentNext, Option.some.injEq, reduceCtorEq] at h
  all_goals subst h
  · exact .inl (by assumption)
  · exact .inr ⟨_, _, by assumption⟩
  · exact .inr ⟨_, _, by assumption⟩

/-! ## The invariant -/

/-- **The code is start-closed**: no instruction start holds a two-byte stack-access operation
(`DUPN`, `SWAPN`, `EXCHANGE`), and Jaune's scan is `starts`. -/
structure StartClosed (C : ByteArray) : Prop where
  noStack : startsAll (fun b _ => b != 0xE6 && b != 0xE7 && b != 0xE8) (starts C.data.toList 0) C.data.toList = true
  scan : opStarts C = starts C.data.toList 0

theorem startAt_next {C : ByteArray} (hC : StartClosed C) {p : Nat} (hs : StartAt C p) {n : NextOp}
    (hop : C.getOp p = some (.next n)) : StartAt C (p + n.size) := by
  rcases hs with hs | hs
  · unfold ByteArray.getOp at hop
    simp only [show ¬ p < C.size by omega, ↓reduceDIte, Option.some.injEq, reduceCtorEq] at hop
  · obtain ⟨hp, hr⟩ := starts_next _ 0 p hs
    have hp' : p < C.size := by rw [ByteArray.size_eq_length]; exact hp
    have hb := (getOp_spec C p hp').2.2.1 n hop
    have hns := startsAll_spec _ _ hC.noStack p hp hs
    rw [← ByteArray.getElem_eq_toList C p hp'] at hns hr
    rcases hb with hb | hb | hb | hb
    · rw [hb] at hns; cases hns
    · rw [hb] at hns; exact absurd hns (by decide)
    · rw [hb] at hns; exact absurd hns (by decide)
    · rw [hb, show p + (1 + pushWidth C[p]) = p + 1 + pushWidth C[p] by omega]
      rcases hr with hr | hr
      · left; rw [ByteArray.size_eq_length]; exact hr
      · right; exact hr

theorem startAt_succ {C : ByteArray} {p : Nat} (hs : StartAt C p) {j : JumpOp}
    (hop : C.getOp p = some (.jump j)) : StartAt C (p + 1) := by
  rcases hs with hs | hs
  · unfold ByteArray.getOp at hop
    simp only [show ¬ p < C.size by omega, ↓reduceDIte, Option.some.injEq, reduceCtorEq] at hop
  · obtain ⟨hp, hr⟩ := starts_next _ 0 p hs
    have hp' : p < C.size := by rw [ByteArray.size_eq_length]; exact hp
    have hw := (getOp_spec C p hp').2.2.2 j hop
    rw [← ByteArray.getElem_eq_toList C p hp', hw] at hr
    rcases hr with hr | hr
    · left; rw [ByteArray.size_eq_length]; omega
    · right; exact hr

theorem startAt_of_jumpable {C : ByteArray} (hC : StartClosed C) {d : Nat}
    (h : jumpable C d = true) : StartAt C d := by
  rw [jumpable_eq_jumpdestOk] at h
  unfold jumpdestOk at h
  split at h
  · simp only [decide_eq_true_eq] at h
    right
    have := h.2
    unfold opStartAt at this
    rw [hC.scan] at this
    exact this
  · cases h

/-- **One step keeps the frame at instruction starts.** -/
theorem parentNext_startAt {C : ByteArray} (hC : StartClosed C) {nd nx : Frame.Run.Node}
    (h : nd.parentNext = some nx) (hcode : nd.start.context.code = C) (hs : StartAt C nd.start.pc) :
    StartAt C nx.start.pc := by
  rcases parentNext_step h with h' | ⟨c, q, h'⟩
  · rcases step_next_pc h' with ⟨n, hop, hpc⟩ | ⟨j, hop, hpc | hpc⟩
    · rw [hcode] at hop; rw [hpc]; exact startAt_next hC hs hop
    · rw [hcode] at hop; rw [hpc]; exact startAt_succ hs hop
    · rw [hcode] at hpc; exact startAt_of_jumpable hC hpc
  · obtain ⟨x, hop, hpc⟩ := step_spawn_pc h'
    rw [hcode] at hop; rw [hpc]
    exact startAt_next (n := .message x) hC hs hop

/-- **Every node of a spine runs at an instruction start**, from a node that does, for
start-closed code. -/
theorem spine_startAt {C : ByteArray} (hC : StartClosed C) :
    ∀ (k : Nat) (nd : Frame.Run.Node), (Frame.Run.spine nd.run).length = k →
      nd.start.context.code = C → StartAt C nd.start.pc →
      ∀ w ∈ Frame.Run.spine nd.run, StartAt C w.start.pc := by
  intro k
  induction k with
  | zero =>
    intro nd hk
    rcases hn : nd.parentNext with _ | nx
    · rw [spine_of_parentNext_none hn] at hk; cases hk
    · rw [spine_of_parentNext_some hn] at hk; cases hk
  | succ k ih =>
    intro nd hk hcode hs w hw
    rcases hn : nd.parentNext with _ | nx
    · rw [spine_of_parentNext_none hn, List.mem_singleton] at hw
      subst hw; exact hs
    · rw [spine_of_parentNext_some hn, List.mem_cons] at hw
      rw [spine_of_parentNext_some hn, List.length_cons] at hk
      rcases hw with rfl | hw
      · exact hs
      · exact ih nx (by omega) (by rw [(parentNext_context hn).1]; exact hcode)
          (parentNext_startAt hC hn hcode hs) w hw

/-- Every node of the spine of a frame entered at pc `0`, of start-closed code, runs at an
instruction start, with the frame's code. -/
theorem frame_spine_startAt {C : ByteArray} (hC : StartClosed C) {F : Frame.Run.Node}
    (hcode : F.start.context.code = C) (hpc : F.start.pc = 0) :
    ∀ w ∈ Frame.Run.spine F.run, w.start.context.code = C ∧ StartAt C w.start.pc := by
  intro w hw
  refine ⟨?_, spine_startAt hC _ F rfl hcode (hpc ▸ startAt_zero C) w hw⟩
  rcases F with ⟨r, out, t⟩
  rw [spine_context t w hw]; exact hcode

end Blanc.Lift

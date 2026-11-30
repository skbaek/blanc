import Blanc.Lift.UniswapV4.PoolManager.HookPacketOrigin3
import Blanc.Lift.UniswapV4.PoolManager.HookOriginIn
import Blanc.Lift.UniswapV4.PoolManager.BeforeSwapAllocatorIn

/-!
# Additional hook-packet jump-in and allocator origin theorems

Assembles `HookPacketOrigin0..3` into frame-level predecessor theorems valid on every run of a
manager frame (no `Stops` premise):
- `jumpIn_{3b7e,3e40,38a2,3953,12ef,1203,1f7f,28a5,2951}_pred`: single-site `JUMPI` origins
- `jumpIn_{3c4c,3ee1}_pred`: single-site `0x3c4b` jump origins
- `jumpIn_{3efc,391b,39a0}_ret_pred`: packet-allocator return `0x2e6e` origins
- `allocator_12aa_origin`: narrows `0x2e2e` with `ret.toNat = 0x12aa` to `[0x12a9, 0x138f, 0x1f61]`
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

private theorem packetOrigin_closed :
    ScanClosed cert (fun pc a => hookPacketOriginIn pc a = true) allEntries := by
  refine scanClosed_of_batches _ allEntries_batches ?_
  intro entries member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · exact packetOrigin_b0
  · exact packetOrigin_b1
  · exact packetOrigin_b2
  · exact packetOrigin_b3
  · exact packetOrigin_b4
  · exact packetOrigin_b5
  · exact packetOrigin_b6
  · exact packetOrigin_b7
  · exact packetOrigin_b8
  · exact packetOrigin_b9
  · exact packetOrigin_b10
  · exact packetOrigin_b11

private theorem packetOrigin_proj {q : Nat → List AVal → Bool}
    (hq : ∀ pc a, hookPacketOriginIn pc a = true → q pc a = true) :
    ScanClosed cert (fun pc a => q pc a = true) allEntries := by
  intro k hk e g he hg
  have scan := packetOrigin_closed k hk e g he hg
  exact ⟨fun pa hpa => hq pa.1 pa.2 (scan.1 pa hpa), scan.2⟩

private theorem jumpIn_plain_jumpi {p site : Nat}
    (hq : ∀ pc a, hookPacketOriginIn pc a = true → jumpInAt decT p [site] pc a = true)
    (hsiteOp : code.getOp site = some (.jump .jumpi))
    (hp0 : p ≠ 0) {F x : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = p) :
    ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some x ∧ y.start.pc = site ∧
      ∃ dest cond rest, y.start.state.stack = dest :: cond :: rest ∧
        dest.toNat = p ∧ cond ≠ 0 ∧
        x.start.state.stack = rest ∧ x.start.state.memory = y.start.state.memory := by
  obtain ⟨y, hy, hnext, hsite, hjump⟩ := spine_jumpIn cert_check decT_apply
    (packetOrigin_proj hq) (by decide) hcode hpc hx hxp hp0
  have hyp : y.start.pc = site := by
    simpa only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] using hsite
  rcases hjump with ⟨hop, _⟩ | ⟨hop, dest, cond, rest, hstack, hdest, hnz⟩
  · rw [hyp, hsiteOp] at hop
    cases hop
  · have hop' : y.start.context.code.getOp y.start.pc = some (.jump .jumpi) := by
      rw [spine_context_of_mem hy, hcode]; exact hop
    obtain ⟨jr, hrun, _, hstate⟩ := parentNext_jumpOp hop' hnext
    obtain ⟨_, _, popped⟩ := jumpi_run hstack hrun
    have hpopped := popped.machine.stack
    change y.start.state.stack = [dest, cond] ++ jr.state.stack at hpopped
    rw [hstack, List.cons_append, List.singleton_append, List.cons.injEq] at hpopped
    exact ⟨y, hy, hnext, hyp, dest, cond, rest, hstack, hdest, hnz,
      by rw [← hstate, ← (List.cons.inj hpopped.2).2], by rw [← hstate]; exact popped.machine.memory.symm⟩

private theorem jumpIn_noRet_3c4b {p : Nat}
    (hqJ : ∀ pc a, hookPacketOriginIn pc a = true → jumpInAtM decT p [0x3c4b] [] false pc a = true)
    (hqR : ∀ pc a, hookPacketOriginIn pc a = true → retModeOkAt cert decT p [] pc a = true)
    (hp0 : p ≠ 0) {F x : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = p) :
    ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some x ∧ y.start.pc = 0x3c4b ∧
      ∃ dest rest, y.start.state.stack = dest :: rest ∧ dest.toNat = p ∧
        x.start.state.stack = rest ∧ x.start.state.memory = y.start.state.memory := by
  let K : Bool → List Nat := fun m => if m then [] else allEntries
  let Q : Bool → Nat → List AVal → Prop := fun m pc a =>
    if m then jumpInAtM decT p [0x3c4b] [] true pc a = true ∧ retModeOkAt cert decT p [] pc a = true
    else hookPacketOriginIn pc a = true
  have hK : ∀ m, ScanClosed cert (Q m) (K m) := by
    intro m
    cases m
    · exact packetOrigin_closed
    · intro k hk; cases hk
  have hC : CallsIn code cert Q K (fun ρ => decide (ρ.toNat = p)) := by
    refine callsIn_retModeAt (dec := decT) (tpcs := []) decT_apply ?_ ?_ ?_
    · intro m pc a hq; cases m <;> [exact hqR pc a hq; exact hq.2]
    · intro k e he
      have hk : k < cert.entries.length := (List.getElem?_eq_some_iff.mp he).1
      have hlen : cert.entries.length = 238 := by decide +kernel
      simp only [K, ite_false, Bool.false_eq_true, allEntries, List.mem_range]; omega
    · intro _ _ _ hpc; simp only [List.contains_nil, Bool.false_eq_true] at hpc
  obtain ⟨y, hy, hnext, hsite, hjump⟩ := spine_jumpIn_mode (p := p) (sites := [0x3c4b])
    (retSites := []) (R := fun _ => True) cert_check decT_apply hK
    (fun _ _ _ _ _ _ _ _ => trivial) hC
    (fun m pc a hq => by cases m <;> [exact hqJ pc a hq; exact hq.1])
    (by decide +kernel) hcode hpc hx hxp hp0
  have hyp : y.start.pc = 0x3c4b := by
    simpa only [List.append_nil, List.contains_cons, List.contains_nil, Bool.or_false,
      beq_iff_eq] using hsite
  rcases hjump with ⟨hop, dest, rest, hstack, hdest⟩ | ⟨hop, _⟩
  · have hop' : y.start.context.code.getOp y.start.pc = some (.jump .jump) := by
      rw [spine_context_of_mem hy, hcode]; exact hop
    obtain ⟨jr, hrun, _, hstate⟩ := parentNext_jumpOp hop' hnext
    obtain ⟨_, _, popped⟩ := jump_run hstack hrun
    have hpopped := popped.machine.stack
    change y.start.state.stack = [dest] ++ jr.state.stack at hpopped
    rw [hstack, List.singleton_append, List.cons.injEq] at hpopped
    exact ⟨y, hy, hnext, hyp, dest, rest, hstack, hdest,
      by rw [← hstate, ← hpopped.2], by rw [← hstate]; exact popped.machine.memory.symm⟩
  · have named : code.getOp 0x3c4b = some (.jump .jump) := op_jump (by decide +kernel)
    rw [hyp, named] at hop; cases hop

private theorem jumpIn_2e6e_ret {p : Nat}
    (hqJ : ∀ pc a, hookPacketOriginIn pc a = true → jumpInAtM decT p [] [0x2e6e] false pc a = true)
    (hqR : ∀ pc a, hookPacketOriginIn pc a = true → retModeOkAt cert decT p [0x2e2e] pc a = true)
    (htrue : scanClosedOnB cert (fun pc a =>
      jumpInAtM decT p [] [0x2e6e] true pc a && retModeOkAt cert decT p [0x2e2e] pc a) [138] [138] = true)
    (hp0 : p ≠ 0) {F x : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = p) :
    ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some x ∧ y.start.pc = 0x2e6e ∧
      ∃ ret rest, y.start.state.stack = ret :: rest ∧ ret.toNat = p ∧
        x.start.state.stack = rest ∧ x.start.state.memory = y.start.state.memory := by
  let K : Bool → List Nat := fun m => if m then [138] else allEntries
  let Q : Bool → Nat → List AVal → Prop := fun m pc a =>
    if m then (jumpInAtM decT p [] [0x2e6e] true pc a && retModeOkAt cert decT p [0x2e2e] pc a) = true
    else hookPacketOriginIn pc a = true
  have hK : ∀ m, ScanClosed cert (Q m) (K m) := by
    intro m
    cases m
    · exact packetOrigin_closed
    · exact scanClosed_of_batches [[138]] (fun k hk => ⟨[138], List.mem_singleton_self _, hk⟩)
        (fun entries h => by
          rw [List.mem_singleton.mp h]
          exact htrue)
  have soleAlloc : (List.range cert.entries.length).all (fun k =>
      match cert.entries[k]? with
      | some e => !(e.pc == 0x2e2e) || k == 138
      | none => true) = true := by decide +kernel
  have allocLen : cert.entries.length = 238 := by decide +kernel
  have hC : CallsIn code cert Q K (fun ρ => decide (ρ.toNat = p)) := by
    refine callsIn_retModeAt (dec := decT) (tpcs := [0x2e2e]) decT_apply ?_ ?_ ?_
    · intro m pc a hq; cases m <;> [exact hqR pc a hq; (simp only [Q, ite_true, Bool.and_eq_true] at hq; exact hq.2)]
    · intro k e he
      have hk : k < cert.entries.length := (List.getElem?_eq_some_iff.mp he).1
      simp only [K, ite_false, Bool.false_eq_true, allEntries, List.mem_range]; omega
    · intro k e he hepc
      have hk : k < cert.entries.length := (List.getElem?_eq_some_iff.mp he).1
      have h := List.all_eq_true.mp soleAlloc k (List.mem_range.mpr hk)
      simp only [he] at h
      simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at hepc
      simp only [hepc, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at h
      simp only [K, ite_true, List.mem_singleton]
      exact h
  obtain ⟨y, hy, hnext, hsite, hjump⟩ := spine_jumpIn_mode (p := p) (sites := [])
    (retSites := [0x2e6e]) (R := fun _ => True) cert_check decT_apply hK
    (fun _ _ _ _ _ _ _ _ => trivial) hC
    (fun m pc a hq => by cases m <;> [exact hqJ pc a hq; (simp only [Q, ite_true, Bool.and_eq_true] at hq; exact hq.1)])
    (by decide +kernel) hcode hpc hx hxp hp0
  have hyp : y.start.pc = 0x2e6e := by
    simpa only [List.nil_append, List.contains_cons, List.contains_nil, Bool.or_false,
      beq_iff_eq] using hsite
  rcases hjump with ⟨hop, ret, rest, hstack, hret⟩ | ⟨hop, _⟩
  · have hop' : y.start.context.code.getOp y.start.pc = some (.jump .jump) := by
      rw [spine_context_of_mem hy, hcode]; exact hop
    obtain ⟨jr, hrun, _, hstate⟩ := parentNext_jumpOp hop' hnext
    obtain ⟨_, _, popped⟩ := jump_run hstack hrun
    have hpopped := popped.machine.stack
    change y.start.state.stack = [ret] ++ jr.state.stack at hpopped
    rw [hstack, List.singleton_append, List.cons.injEq] at hpopped
    exact ⟨y, hy, hnext, hyp, ret, rest, hstack, hret,
      by rw [← hstate, ← hpopped.2], by rw [← hstate]; exact popped.machine.memory.symm⟩
  · have named : code.getOp 0x2e6e = some (.jump .jump) := op_jump (by decide +kernel)
    rw [hyp, named] at hop; cases hop

theorem jumpIn_3b7e_pred {F x : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = 0x3b7e) :
    ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some x ∧ y.start.pc = 0x3b76 ∧
      ∃ dest cond rest, y.start.state.stack = dest :: cond :: rest ∧
        dest.toNat = 0x3b7e ∧ cond ≠ 0 ∧
        x.start.state.stack = rest ∧ x.start.state.memory = y.start.state.memory :=
  jumpIn_plain_jumpi
    (fun _ _ h => by simp only [hookPacketOriginIn, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1)
    (op_jump (j := .jumpi) (by decide +kernel)) (by decide) hcode hpc hx hxp

theorem jumpIn_3e40_pred {F x : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = 0x3e40) :
    ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some x ∧ y.start.pc = 0x3db7 ∧
      ∃ dest cond rest, y.start.state.stack = dest :: cond :: rest ∧
        dest.toNat = 0x3e40 ∧ cond ≠ 0 ∧
        x.start.state.stack = rest ∧ x.start.state.memory = y.start.state.memory :=
  jumpIn_plain_jumpi
    (fun _ _ h => by simp only [hookPacketOriginIn, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2)
    (op_jump (j := .jumpi) (by decide +kernel)) (by decide) hcode hpc hx hxp

theorem jumpIn_38a2_pred {F x : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = 0x38a2) :
    ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some x ∧ y.start.pc = 0x3898 ∧
      ∃ dest cond rest, y.start.state.stack = dest :: cond :: rest ∧
        dest.toNat = 0x38a2 ∧ cond ≠ 0 ∧
        x.start.state.stack = rest ∧ x.start.state.memory = y.start.state.memory :=
  jumpIn_plain_jumpi
    (fun _ _ h => by simp only [hookPacketOriginIn, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2)
    (op_jump (j := .jumpi) (by decide +kernel)) (by decide) hcode hpc hx hxp

theorem jumpIn_3953_pred {F x : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = 0x3953) :
    ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some x ∧ y.start.pc = 0x394a ∧
      ∃ dest cond rest, y.start.state.stack = dest :: cond :: rest ∧
        dest.toNat = 0x3953 ∧ cond ≠ 0 ∧
        x.start.state.stack = rest ∧ x.start.state.memory = y.start.state.memory :=
  jumpIn_plain_jumpi
    (fun _ _ h => by simp only [hookPacketOriginIn, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2)
    (op_jump (j := .jumpi) (by decide +kernel)) (by decide) hcode hpc hx hxp

theorem jumpIn_12ef_pred {F x : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = 0x12ef) :
    ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some x ∧ y.start.pc = 0x12e8 ∧
      ∃ dest cond rest, y.start.state.stack = dest :: cond :: rest ∧
        dest.toNat = 0x12ef ∧ cond ≠ 0 ∧
        x.start.state.stack = rest ∧ x.start.state.memory = y.start.state.memory :=
  jumpIn_plain_jumpi
    (fun _ _ h => by simp only [hookPacketOriginIn, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2)
    (op_jump (j := .jumpi) (by decide +kernel)) (by decide) hcode hpc hx hxp

theorem jumpIn_1203_pred {F x : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = 0x1203) :
    ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some x ∧ y.start.pc = 0x11fc ∧
      ∃ dest cond rest, y.start.state.stack = dest :: cond :: rest ∧
        dest.toNat = 0x1203 ∧ cond ≠ 0 ∧
        x.start.state.stack = rest ∧ x.start.state.memory = y.start.state.memory :=
  jumpIn_plain_jumpi
    (fun _ _ h => by simp only [hookPacketOriginIn, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2)
    (op_jump (j := .jumpi) (by decide +kernel)) (by decide) hcode hpc hx hxp

theorem jumpIn_1f7f_pred {F x : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = 0x1f7f) :
    ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some x ∧ y.start.pc = 0x1f78 ∧
      ∃ dest cond rest, y.start.state.stack = dest :: cond :: rest ∧
        dest.toNat = 0x1f7f ∧ cond ≠ 0 ∧
        x.start.state.stack = rest ∧ x.start.state.memory = y.start.state.memory :=
  jumpIn_plain_jumpi
    (fun _ _ h => by simp only [hookPacketOriginIn, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.2)
    (op_jump (j := .jumpi) (by decide +kernel)) (by decide) hcode hpc hx hxp

theorem jumpIn_28a5_pred {F x : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = 0x28a5) :
    ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some x ∧ y.start.pc = 0x289e ∧
      ∃ dest cond rest, y.start.state.stack = dest :: cond :: rest ∧
        dest.toNat = 0x28a5 ∧ cond ≠ 0 ∧
        x.start.state.stack = rest ∧ x.start.state.memory = y.start.state.memory :=
  jumpIn_plain_jumpi
    (fun _ _ h => by simp only [hookPacketOriginIn, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.1.2)
    (op_jump (j := .jumpi) (by decide +kernel)) (by decide) hcode hpc hx hxp

theorem jumpIn_2951_pred {F x : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = 0x2951) :
    ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some x ∧ y.start.pc = 0x294a ∧
      ∃ dest cond rest, y.start.state.stack = dest :: cond :: rest ∧
        dest.toNat = 0x2951 ∧ cond ≠ 0 ∧
        x.start.state.stack = rest ∧ x.start.state.memory = y.start.state.memory :=
  jumpIn_plain_jumpi
    (fun _ _ h => by simp only [hookPacketOriginIn, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.1.1.2)
    (op_jump (j := .jumpi) (by decide +kernel)) (by decide) hcode hpc hx hxp

theorem jumpIn_3c4c_pred {F x : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = 0x3c4c) :
    ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some x ∧ y.start.pc = 0x3c4b ∧
      ∃ dest rest, y.start.state.stack = dest :: rest ∧ dest.toNat = 0x3c4c ∧
        x.start.state.stack = rest ∧ x.start.state.memory = y.start.state.memory :=
  jumpIn_noRet_3c4b
    (fun _ _ h => by simp only [hookPacketOriginIn, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.1.2)
    (fun _ _ h => by simp only [hookPacketOriginIn, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.2)
    (by decide) hcode hpc hx hxp

theorem jumpIn_3ee1_pred {F x : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = 0x3ee1) :
    ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some x ∧ y.start.pc = 0x3c4b ∧
      ∃ dest rest, y.start.state.stack = dest :: rest ∧ dest.toNat = 0x3ee1 ∧
        x.start.state.stack = rest ∧ x.start.state.memory = y.start.state.memory :=
  jumpIn_noRet_3c4b
    (fun _ _ h => by simp only [hookPacketOriginIn, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.2)
    (fun _ _ h => by simp only [hookPacketOriginIn, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.2)
    (by decide) hcode hpc hx hxp

theorem jumpIn_3efc_ret_pred {F x : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = 0x3efc) :
    ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some x ∧ y.start.pc = 0x2e6e ∧
      ∃ ret rest, y.start.state.stack = ret :: rest ∧ ret.toNat = 0x3efc ∧
        x.start.state.stack = rest ∧ x.start.state.memory = y.start.state.memory :=
  jumpIn_2e6e_ret
    (fun _ _ h => by simp only [hookPacketOriginIn, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.2)
    (fun _ _ h => by simp only [hookPacketOriginIn, Bool.and_eq_true] at h; exact h.1.1.1.1.1.2)
    packetOrigin_3efc_true (by decide) hcode hpc hx hxp

theorem jumpIn_391b_ret_pred {F x : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = 0x391b) :
    ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some x ∧ y.start.pc = 0x2e6e ∧
      ∃ ret rest, y.start.state.stack = ret :: rest ∧ ret.toNat = 0x391b ∧
        x.start.state.stack = rest ∧ x.start.state.memory = y.start.state.memory :=
  jumpIn_2e6e_ret
    (fun _ _ h => by simp only [hookPacketOriginIn, Bool.and_eq_true] at h; exact h.1.1.1.1.2)
    (fun _ _ h => by simp only [hookPacketOriginIn, Bool.and_eq_true] at h; exact h.1.1.1.2)
    packetOrigin_391b_true (by decide) hcode hpc hx hxp

theorem jumpIn_39a0_ret_pred {F x : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = 0x39a0) :
    ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some x ∧ y.start.pc = 0x2e6e ∧
      ∃ ret rest, y.start.state.stack = ret :: rest ∧ ret.toNat = 0x39a0 ∧
        x.start.state.stack = rest ∧ x.start.state.memory = y.start.state.memory :=
  jumpIn_2e6e_ret
    (fun _ _ h => by simp only [hookPacketOriginIn, Bool.and_eq_true] at h; exact h.1.1.2)
    (fun _ _ h => by simp only [hookPacketOriginIn, Bool.and_eq_true] at h; exact h.1.2)
    packetOrigin_39a0_true (by decide) hcode hpc hx hxp

/-- An allocator invocation whose return word is `0x12aa` comes from `0x12a9`, `0x138f`, or `0x1f61`. -/
theorem allocator_12aa_origin {F allocation : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (ha : allocation ∈ Frame.Run.spine F.run) (allocPc : allocation.start.pc = 0x2e2e)
    {ptr size ret : U256} {rest : List U256}
    (allocationStack : allocation.start.state.stack = ptr :: size :: ret :: rest)
    (retPc : ret.toNat = 0x12aa) :
    ∃ caller ∈ Frame.Run.spine F.run, caller.parentNext = some allocation ∧
      [0x12a9, 0x138f, 0x1f61].contains caller.start.pc = true := by
  obtain ⟨caller, hc, next, site, dest, args, stack, _⟩ :=
    packetAllocator_entry_pred hcode hpc ha allocPc
  have jump : caller.start.context.code.getOp caller.start.pc = some (.jump .jump) := by
    rw [spine_context_of_mem hc, hcode]
    have hmem := List.contains_iff_mem.mp site
    simp only [packetAllocatorSites, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h | h | h <;> (rw [h]; exact op_jump (by decide +kernel))
  obtain ⟨_, run, _, state⟩ := parentNext_jumpOp jump next
  obtain ⟨_, _, effect⟩ := jump_run stack run
  have concrete : caller.start.state.stack = dest :: ptr :: size :: ret :: rest := by
    rw [← allocationStack, ← state]; exact effect.stack_eq
  have closed : ScanClosed cert (fun pc a => allocator12aaOriginOk pc a = true) allEntries :=
    packetOrigin_proj fun _ _ h => by
      simp only [hookPacketOriginIn, Bool.and_eq_true] at h; exact h.2
  obtain ⟨a, ρ, words, base, checked, concreteWords, matched⟩ :=
    frame_spine_scan cert_check closed (by decide +kernel) hcode hpc caller hc
  refine ⟨caller, hc, next, ?_⟩
  simp only [allocator12aaOriginOk, site, ite_true] at checked
  split at checked
  · rename_i saved savedAt
    have hs : List.Forall₂ (AVal.Matches ρ) a words := matched
    obtain ⟨abstractBound, abstractWord⟩ := List.getElem?_eq_some_iff.mp savedAt
    have concreteBound : 3 < words.length := hs.length_eq ▸ abstractBound
    have concreteAt : words[3]? = some ret := by
      rw [← List.getElem?_append_left (l₂ := base) concreteBound, ← concreteWords, concrete]; rfl
    have concreteWord := (List.getElem?_eq_some_iff.mp concreteAt).2
    have word := hs.get abstractBound concreteBound
    change AVal.Matches ρ a[3] words[3] at word
    rw [abstractWord, concreteWord] at word
    change ret = saved at word
    rw [← word, retPc] at checked
    simpa only [bne_self_eq_false, Bool.false_or, List.contains_cons, List.contains_nil,
      Bool.or_false, Bool.or_eq_true, beq_iff_eq, or_assoc] using checked
  · simp only [Bool.false_eq_true] at checked

end Blanc.Lift.UniswapV4.PoolManager

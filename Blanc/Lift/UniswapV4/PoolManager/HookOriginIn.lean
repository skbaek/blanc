import Blanc.Lift.CallOrigin
import Blanc.Lift.UniswapV4.PoolManager.HookOriginIn3
import Blanc.Lift.UniswapV4.PoolManager.TransferBranchIn

/-!
# Origins along the PoolManager hook callback paths

Assembles the four batch modules (`HookOriginIn0..3`) into frame-level predecessor and
`callNext`-continuation origin theorems valid on every run of a manager frame (no `Stops` premise):

- `origin_38ef_pred`: any node at `0x38ef` is the return of a call at `0x3c5f`/`0x3efb` (`c44`) or
  `0x38ee`/`0x399f` (`c198`), with `SFunc.RunSpine` from the callee entry to that node.
- `origin_1f36_pred`: any node at `0x1f36` is the return of a call at `0x1f35`/`0x1fc0` (`c171`) or
  `0x28e5`/`0x2993` (`c137`), with `SFunc.RunSpine` from the callee entry to that node.
- `jumpIn_459f_pred`, `jumpIn_12aa_pred`, `jumpIn_3b44_pred`, `jumpIn_3d81_pred`,
  `jumpIn_385b_pred`, `jumpIn_128d_pred`, `jumpIn_137a_pred`, `jumpIn_3c16_pred`.

## Certificate nuances verified against `Cert.lean`

- `0x12aa` is the return address of the packet allocator (`138`, `0x2e2e`, returning at `0x2e6e`),
  so it uses mode-indexed `jumpInAtM` + `retModeOkAt` with `tpcs = [0x2e2e]` and `K true = [138]`.
- `0x128d` (`t_1203_c12`), `0x137a` (`t_12ef_c223`), and `0x3c16` (`t_3b7e_c152`, `t_3e40_c156`) are
  pushed onto the stack before argument preparation prior to their `.jump` (`159`, `146`, `196`/`197`),
  so they sit below `.const` tops and fail `noRetTo` in plain `jumpInAt`. Since they are never
  passed in any return slot, `jumpInAtM false` + `retModeOkAt` with `tpcs = []` and `K true = []`
  discharges them cleanly.
- `0x459f`, `0x3b44`, `0x3d81`, and `0x385b` are pushed immediately before their calls and pass
  plain `jumpInAt`.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

private theorem origin38ef_closed : CallOriginClosed cert 0x38ef origin38efSites allEntries := by
  refine callOriginClosed_of_batches _ allEntries_batches ?_
  intro entries member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · exact origin38ef_b0
  · exact origin38ef_b1
  · exact origin38ef_b2
  · exact origin38ef_b3
  · exact origin38ef_b4
  · exact origin38ef_b5
  · exact origin38ef_b6
  · exact origin38ef_b7
  · exact origin38ef_b8
  · exact origin38ef_b9
  · exact origin38ef_b10
  · exact origin38ef_b11

private theorem origin1f36_closed : CallOriginClosed cert 0x1f36 origin1f36Sites allEntries := by
  refine callOriginClosed_of_batches _ allEntries_batches ?_
  intro entries member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · exact origin1f36_b0
  · exact origin1f36_b1
  · exact origin1f36_b2
  · exact origin1f36_b3
  · exact origin1f36_b4
  · exact origin1f36_b5
  · exact origin1f36_b6
  · exact origin1f36_b7
  · exact origin1f36_b8
  · exact origin1f36_b9
  · exact origin1f36_b10
  · exact origin1f36_b11

private theorem originJump_closed :
    ScanClosed cert (fun pc a => hookOriginJumpIn pc a = true) allEntries := by
  refine scanClosed_of_batches _ allEntries_batches ?_
  intro entries member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · exact originJump_b0
  · exact originJump_b1
  · exact originJump_b2
  · exact originJump_b3
  · exact originJump_b4
  · exact originJump_b5
  · exact originJump_b6
  · exact originJump_b7
  · exact originJump_b8
  · exact originJump_b9
  · exact originJump_b10
  · exact originJump_b11

private theorem originJump_proj {q : Nat → List AVal → Bool}
    (hq : ∀ pc a, hookOriginJumpIn pc a = true → q pc a = true) :
    ScanClosed cert (fun pc a => q pc a = true) allEntries := by
  intro k hk e g he hg
  have scan := originJump_closed k hk e g he hg
  exact ⟨fun pa hpa => hq pa.1 pa.2 (scan.1 pa hpa), scan.2⟩

private theorem jumpIn_plain_jump {p : Nat} {sites : List Nat}
    (hq : ∀ pc a, hookOriginJumpIn pc a = true → jumpInAt decT p sites pc a = true)
    (hsites : ∀ s ∈ sites, code.getOp s = some (.jump .jump))
    (hp0 : p ≠ 0) {F x : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = p) :
    ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some x ∧ sites.contains y.start.pc = true ∧
      ∃ dest rest, y.start.state.stack = dest :: rest ∧ dest.toNat = p ∧
        x.start.state.stack = rest ∧ x.start.state.memory = y.start.state.memory := by
  obtain ⟨y, hy, hnext, hsite, hjump⟩ := spine_jumpIn cert_check decT_apply
    (originJump_proj hq) (by decide) hcode hpc hx hxp hp0
  rcases hjump with ⟨hop, dest, rest, hstack, hdest⟩ | ⟨hop, _⟩
  · have hop' : y.start.context.code.getOp y.start.pc = some (.jump .jump) := by
      rw [spine_context_of_mem hy, hcode]; exact hop
    obtain ⟨jr, hrun, _, hstate⟩ := parentNext_jumpOp hop' hnext
    obtain ⟨_, _, popped⟩ := jump_run hstack hrun
    have hpopped := popped.machine.stack
    change y.start.state.stack = [dest] ++ jr.state.stack at hpopped
    rw [hstack, List.singleton_append, List.cons.injEq] at hpopped
    exact ⟨y, hy, hnext, hsite, dest, rest, hstack, hdest,
      by rw [← hstate, ← hpopped.2], by rw [← hstate]; exact popped.machine.memory.symm⟩
  · rw [hsites y.start.pc (List.contains_iff_mem.mp hsite)] at hop
    cases hop

private theorem jumpIn_noRet_jump {p : Nat} {sites : List Nat}
    (hqJ : ∀ pc a, hookOriginJumpIn pc a = true → jumpInAtM decT p sites [] false pc a = true)
    (hqR : ∀ pc a, hookOriginJumpIn pc a = true → retModeOkAt cert decT p [] pc a = true)
    (hsites : ∀ s ∈ sites, code.getOp s = some (.jump .jump))
    (hp0 : p ≠ 0) {F x : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = p) :
    ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some x ∧ sites.contains y.start.pc = true ∧
      ∃ dest rest, y.start.state.stack = dest :: rest ∧ dest.toNat = p ∧
        x.start.state.stack = rest ∧ x.start.state.memory = y.start.state.memory := by
  let K : Bool → List Nat := fun m => if m then [] else allEntries
  let Q : Bool → Nat → List AVal → Prop := fun m pc a =>
    if m then jumpInAtM decT p sites [] true pc a = true ∧ retModeOkAt cert decT p [] pc a = true
    else hookOriginJumpIn pc a = true
  have hK : ∀ m, ScanClosed cert (Q m) (K m) := by
    intro m
    cases m
    · exact originJump_closed
    · intro k hk; cases hk
  have hC : CallsIn code cert Q K (fun ρ => decide (ρ.toNat = p)) := by
    refine callsIn_retModeAt (dec := decT) (tpcs := []) decT_apply ?_ ?_ ?_
    · intro m pc a hq
      cases m
      · exact hqR pc a hq
      · exact hq.2
    · intro k e he
      have hk : k < cert.entries.length := (List.getElem?_eq_some_iff.mp he).1
      have hlen : cert.entries.length = 238 := by decide +kernel
      simp only [K, ite_false, Bool.false_eq_true, allEntries, List.mem_range]
      omega
    · intro k e he hpc
      simp only [List.contains_nil, Bool.false_eq_true] at hpc
  obtain ⟨y, hy, hnext, hsite, hjump⟩ := spine_jumpIn_mode (p := p) (sites := sites) (retSites := [])
    (R := fun _ => True) cert_check decT_apply hK (fun _ _ _ _ _ _ _ _ => trivial) hC
    (fun m pc a hq => by
      cases m
      · exact hqJ pc a hq
      · exact hq.1)
    (by decide +kernel) hcode hpc hx hxp hp0
  rw [List.append_nil] at hsite
  rcases hjump with ⟨hop, dest, rest, hstack, hdest⟩ | ⟨hop, _⟩
  · have hop' : y.start.context.code.getOp y.start.pc = some (.jump .jump) := by
      rw [spine_context_of_mem hy, hcode]; exact hop
    obtain ⟨jr, hrun, _, hstate⟩ := parentNext_jumpOp hop' hnext
    obtain ⟨_, _, popped⟩ := jump_run hstack hrun
    have hpopped := popped.machine.stack
    change y.start.state.stack = [dest] ++ jr.state.stack at hpopped
    rw [hstack, List.singleton_append, List.cons.injEq] at hpopped
    exact ⟨y, hy, hnext, hsite, dest, rest, hstack, hdest,
      by rw [← hstate, ← hpopped.2], by rw [← hstate]; exact popped.machine.memory.symm⟩
  · rw [hsites y.start.pc (List.contains_iff_mem.mp hsite)] at hop
    cases hop

/-- Any spine node at `0x38ef` is the return of a `c44` (`0x3c5f`, `0x3efb`) or `c198` (`0x38ee`,
`0x399f`) call, with `SFunc.RunSpine` from the callee entry to `x`. -/
theorem origin_38ef_pred {F x : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = 0x38ef) :
    CallOriginWitness cert origin38efSites F x :=
  spine_callNext_origin cert_check origin38ef_closed (by decide) hcode hpc hx hxp

/-- The local return at the shared finalizer also identifies the callee frame
and the caller's stack suffix that the local execution preserved. -/
theorem origin_38ef_callee {F x : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = 0x38ef) :
    CallOriginCalleeWitness cert origin38efSites F x :=
  spine_callNext_origin_callee cert_check origin38ef_closed (by decide) hcode hpc hx hxp

/-- Any spine node at `0x1f36` is the return of a `c171` (`0x1f35`, `0x1fc0`) or `c137` (`0x28e5`,
`0x2993`) call, with `SFunc.RunSpine` from the callee entry to `x`. -/
theorem origin_1f36_pred {F x : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = 0x1f36) :
    CallOriginWitness cert origin1f36Sites F x :=
  spine_callNext_origin cert_check origin1f36_closed (by decide) hcode hpc hx hxp

/-- The finalizer return also exposes the encoder's actual frame and caller stack. -/
theorem origin_1f36_callee {F x : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = 0x1f36) :
    CallOriginCalleeWitness cert origin1f36Sites F x :=
  spine_callNext_origin_callee cert_check origin1f36_closed (by decide) hcode hpc hx hxp

/-- A node at `0x459f` (`callHookWithReturnDelta`) follows a `JUMP` at `0x3f07`, `0x3926`, or `0x39ab`. -/
theorem jumpIn_459f_pred {F x : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = 0x459f) :
    ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some x ∧
      [0x3f07, 0x3926, 0x39ab].contains y.start.pc = true ∧
      ∃ dest rest, y.start.state.stack = dest :: rest ∧ dest.toNat = 0x459f ∧
        x.start.state.stack = rest ∧ x.start.state.memory = y.start.state.memory :=
  jumpIn_plain_jump
    (fun _ _ h => by simp only [hookOriginJumpIn, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.1.1)
    (fun s hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> exact op_jump (by decide +kernel))
    (by decide) hcode hpc hx hxp

/-- A node at `0x3b44` (`Hooks.beforeSwap`) follows the `JUMP` at `0x064d`. -/
theorem jumpIn_3b44_pred {F x : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = 0x3b44) :
    ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some x ∧ y.start.pc = 0x064d ∧
      ∃ dest rest, y.start.state.stack = dest :: rest ∧ dest.toNat = 0x3b44 ∧
        x.start.state.stack = rest ∧ x.start.state.memory = y.start.state.memory := by
  obtain ⟨y, hy, hnext, hsite, hrest⟩ := jumpIn_plain_jump
    (fun _ _ h => by simp only [hookOriginJumpIn, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.1.2)
    (fun s hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      subst hs; exact op_jump (by decide +kernel))
    (by decide) hcode hpc hx hxp
  exact ⟨y, hy, hnext, by simpa only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] using hsite, hrest⟩

/-- A node at `0x3d81` (`Hooks.afterSwap`) follows the `JUMP` at `0x078e`. -/
theorem jumpIn_3d81_pred {F x : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = 0x3d81) :
    ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some x ∧ y.start.pc = 0x078e ∧
      ∃ dest rest, y.start.state.stack = dest :: rest ∧ dest.toNat = 0x3d81 ∧
        x.start.state.stack = rest ∧ x.start.state.memory = y.start.state.memory := by
  obtain ⟨y, hy, hnext, hsite, hrest⟩ := jumpIn_plain_jump
    (fun _ _ h => by simp only [hookOriginJumpIn, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.1.2)
    (fun s hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      subst hs; exact op_jump (by decide +kernel))
    (by decide) hcode hpc hx hxp
  exact ⟨y, hy, hnext, by simpa only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] using hsite, hrest⟩

/-- A node at `0x385b` (`Hooks.afterAddLiquidity` / `afterRemoveLiquidity`) follows the `JUMP` at `0x184d`. -/
theorem jumpIn_385b_pred {F x : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = 0x385b) :
    ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some x ∧ y.start.pc = 0x184d ∧
      ∃ dest rest, y.start.state.stack = dest :: rest ∧ dest.toNat = 0x385b ∧
        x.start.state.stack = rest ∧ x.start.state.memory = y.start.state.memory := by
  obtain ⟨y, hy, hnext, hsite, hrest⟩ := jumpIn_plain_jump
    (fun _ _ h => by simp only [hookOriginJumpIn, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1.2)
    (fun s hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      subst hs; exact op_jump (by decide +kernel))
    (by decide) hcode hpc hx hxp
  exact ⟨y, hy, hnext, by simpa only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] using hsite, hrest⟩

/-- A node at `0x12aa` follows the allocator return `JUMP` at `0x2e6e`. -/
theorem jumpIn_12aa_pred {F x : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = 0x12aa) :
    ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some x ∧ y.start.pc = 0x2e6e ∧
      ∃ ret rest, y.start.state.stack = ret :: rest ∧ ret.toNat = 0x12aa ∧
        x.start.state.stack = rest ∧ x.start.state.memory = y.start.state.memory := by
  let K : Bool → List Nat := fun m => if m then [138] else allEntries
  let Q : Bool → Nat → List AVal → Prop := fun m pc a =>
    if m then (jumpInAtM decT 0x12aa [] [0x2e6e] true pc a &&
        retModeOkAt cert decT 0x12aa [0x2e2e] pc a) = true
    else hookOriginJumpIn pc a = true
  have hK : ∀ m, ScanClosed cert (Q m) (K m) := by
    intro m
    cases m
    · exact originJump_closed
    · exact scanClosed_of_batches [[138]] (fun k hk => ⟨[138], List.mem_singleton_self _, hk⟩)
        (fun entries h => by rw [List.mem_singleton.mp h]; exact origin12aa_true)
  have soleAlloc :
      (List.range cert.entries.length).all (fun k => match cert.entries[k]? with
        | some e => !(e.pc == 0x2e2e) || k == 138
        | none => true) = true := by
    decide +kernel
  have allocLen : cert.entries.length = 238 := by decide +kernel
  have hC : CallsIn code cert Q K (fun ρ => decide (ρ.toNat = 0x12aa)) := by
    refine callsIn_retModeAt (dec := decT) (tpcs := [0x2e2e]) decT_apply ?_ ?_ ?_
    · intro m pc a hq
      cases m
      · simp only [Q, hookOriginJumpIn, Bool.and_eq_true] at hq
        exact hq.1.1.1.1.1.1.2
      · simp only [Q, ite_true, Bool.and_eq_true] at hq
        exact hq.2
    · intro k e he
      have hk : k < cert.entries.length := (List.getElem?_eq_some_iff.mp he).1
      simp only [K, ite_false, Bool.false_eq_true, allEntries, List.mem_range]
      omega
    · intro k e he hpc
      have hk : k < cert.entries.length := (List.getElem?_eq_some_iff.mp he).1
      have h := List.all_eq_true.mp soleAlloc k (List.mem_range.mpr hk)
      simp only [he] at h
      simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at hpc
      simp only [hpc, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at h
      simp only [K, ite_true, List.mem_singleton]
      exact h
  obtain ⟨y, hy, hnext, hsite, hjump⟩ := spine_jumpIn_mode (p := 0x12aa) (sites := []) (retSites := [0x2e6e])
    (R := fun _ => True) cert_check decT_apply hK (fun _ _ _ _ _ _ _ _ => trivial) hC
    (fun m pc a hq => by
      cases m
      · simp only [Q, hookOriginJumpIn, Bool.and_eq_true] at hq
        exact hq.1.1.1.1.1.1.1.2
      · simp only [Q, ite_true, Bool.and_eq_true] at hq
        exact hq.1)
    (by decide +kernel) hcode hpc hx hxp (by decide)
  have hyp : y.start.pc = 0x2e6e := by
    simpa only [List.nil_append, List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] using hsite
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
    rw [hyp, named] at hop
    cases hop

/-- A node at `0x128d` follows the `JUMP` at `0x128c`. -/
theorem jumpIn_128d_pred {F x : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = 0x128d) :
    ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some x ∧ y.start.pc = 0x128c ∧
      ∃ dest rest, y.start.state.stack = dest :: rest ∧ dest.toNat = 0x128d ∧
        x.start.state.stack = rest ∧ x.start.state.memory = y.start.state.memory := by
  obtain ⟨y, hy, hnext, hsite, hrest⟩ := jumpIn_noRet_jump
    (fun _ _ h => by simp only [hookOriginJumpIn, Bool.and_eq_true] at h; exact h.1.1.1.1.1.2)
    (fun _ _ h => by simp only [hookOriginJumpIn, Bool.and_eq_true] at h; exact h.1.1.1.1.2)
    (fun s hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      subst hs; exact op_jump (by decide +kernel))
    (by decide) hcode hpc hx hxp
  exact ⟨y, hy, hnext, by simpa only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] using hsite, hrest⟩

/-- A node at `0x137a` follows the `JUMP` at `0x1379`. -/
theorem jumpIn_137a_pred {F x : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = 0x137a) :
    ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some x ∧ y.start.pc = 0x1379 ∧
      ∃ dest rest, y.start.state.stack = dest :: rest ∧ dest.toNat = 0x137a ∧
        x.start.state.stack = rest ∧ x.start.state.memory = y.start.state.memory := by
  obtain ⟨y, hy, hnext, hsite, hrest⟩ := jumpIn_noRet_jump
    (fun _ _ h => by simp only [hookOriginJumpIn, Bool.and_eq_true] at h; exact h.1.1.1.2)
    (fun _ _ h => by simp only [hookOriginJumpIn, Bool.and_eq_true] at h; exact h.1.1.2)
    (fun s hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      subst hs; exact op_jump (by decide +kernel))
    (by decide) hcode hpc hx hxp
  exact ⟨y, hy, hnext, by simpa only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] using hsite, hrest⟩

/-- A node at `0x3c16` follows the `JUMP` at `0x3c15` (`beforeSwap`) or `0x3ee0` (`afterSwap`). -/
theorem jumpIn_3c16_pred {F x : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = 0x3c16) :
    ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some x ∧
      [0x3c15, 0x3ee0].contains y.start.pc = true ∧
      ∃ dest rest, y.start.state.stack = dest :: rest ∧ dest.toNat = 0x3c16 ∧
        x.start.state.stack = rest ∧ x.start.state.memory = y.start.state.memory :=
  jumpIn_noRet_jump
    (fun _ _ h => by simp only [hookOriginJumpIn, Bool.and_eq_true] at h; exact h.1.2)
    (fun _ _ h => by simp only [hookOriginJumpIn, Bool.and_eq_true] at h; exact h.2)
    (fun s hs => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> exact op_jump (by decide +kernel))
    (by decide) hcode hpc hx hxp

end Blanc.Lift.UniswapV4.PoolManager

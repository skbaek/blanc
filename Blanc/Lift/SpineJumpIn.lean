import Blanc.Lift.SpinePred
import Blanc.Lift.SpinePrefix

/-!
# Who jumps to a program point: the jump-in census over a certificate

Contract-neutral. `spine_back` (reading a frame run backwards one straight-line node at a time)
stops at a `JUMPDEST`: a node there can follow a jump from anywhere. This module names its
predecessor, in **every** run of a frame entered at pc `0` (finished, reverted, halted or
faulted), from one kernel scan of the certificate.

## Return addresses (the ρ-provenance)

A jump's target is the top of the stack. At a tree position whose abstract frame's top is a
constant the census reads it; at a function's return (`.ret` on top) the target is the return
address `ρ`, which `NodeIn` leaves existential. `prefix_scan_ret` (`Blanc/Lift/SpinePrefix.lean`)
keeps it: `NodeInR Q R` records `R ρ` whenever the frame holds `.ret`, for any `R` closed under
calls (`RetsIn Q R`: every constant below a constant top satisfies `R`, since a `callNext` enters
its callee with the return address read there). This is the same recursion as `prefix_scan`, which
is now its corollary with `R := True`; no recursion is duplicated.

## The census

`jumpInAt dec p sites pc a` (decidable, read through a decoder `dec` equal to `getOp`):

* no constant `p` lies below a constant top (so with `R ρ := ρ.toNat ≠ p`, `RetsIn` holds: no
  function returns to `p`);
* a straight-line operation (any `NextOp`, message operations included) or a `JUMPDEST` does not
  continue to `p`, and a `JUMPI` does not fall through to `p`;
* at a `JUMP` or `JUMPI` the top is a constant or the return address, and a constant top equal to
  `p` is at one of `sites`.

`spine_jumpIn`: if every entry of a closed `K ∋ 0` scans in the census, a node at `p ≠ 0` of a
frame entered at pc `0` follows a node at one of `sites` that ran a `JUMP` to `p`, or a `JUMPI` to
`p` with a nonzero condition, read off its stack. `scanClosedOnB` splits the closure check into
batches of entries, one kernel decision each.
-/

namespace Blanc.Lift

open Jaune Blanc.Chain

/-! ### Batched closure checks -/

/-- `scanClosedB` over the entries `Ks`, with membership in the closure `K`. -/
def scanClosedOnB (c : Cert) (q : Nat → List AVal → Bool) (K Ks : List Nat) : Bool :=
  Ks.all fun k =>
    match c.entries[k]?, c.prog[k]? with
    | some e, some g => scanInB q K (treeScan c.entries e.pc e.frame g)
    | _, _ => true

theorem scanClosedOnB_spec {c : Cert} {q : Nat → List AVal → Bool} {K Ks : List Nat}
    (h : scanClosedOnB c q K Ks = true) :
    ∀ k ∈ Ks, ∀ (e : Entry) (g : SFunc), c.entries[k]? = some e → c.prog[k]? = some g →
      ScanIn (fun p a => q p a = true) K (treeScan c.entries e.pc e.frame g) := by
  intro k hk e g he hg
  have hk' := List.all_eq_true.mp h k hk
  simp only [he, hg] at hk'
  exact scanIn_of_scanInB hk'

/-- A closure checked in batches: every entry of `K` is in a checked batch. -/
theorem scanClosed_of_batches {c : Cert} {q : Nat → List AVal → Bool} {K : List Nat}
    (parts : List (List Nat)) (hcov : ∀ k ∈ K, ∃ Ks ∈ parts, k ∈ Ks)
    (hparts : ∀ Ks ∈ parts, scanClosedOnB c q K Ks = true) :
    ScanClosed c (fun p a => q p a = true) K := by
  intro k hk e g he hg
  obtain ⟨Ks, hKs, hkKs⟩ := hcov k hk
  exact scanClosedOnB_spec (hparts Ks hKs) k hkKs e g he hg

/-! ### The census -/

/-- No constant `p` below a constant top. -/
def noRetTo (p : Nat) : List AVal → Bool
  | .const _ :: a' => a'.all fun v => match v with
    | .const r => r.toNat != p
    | _ => true
  | _ => true

/-- A jump's top: a constant (equal to `p` only at one of `sites`) or the return address. -/
def jumpTopOk (p : Nat) (sites : List Nat) (pc : Nat) : List AVal → Bool
  | .const t :: _ => t.toNat != p || sites.contains pc
  | .ret :: _ => true
  | _ => false

/-- **The jump-in census at `p`**, through the decoder `dec`. -/
def jumpInAt (dec : Nat → Option Op) (p : Nat) (sites : List Nat) (pc : Nat) (a : List AVal) :
    Bool :=
  noRetTo p a &&
    match dec pc with
    | some (.next n) => pc + n.size != p
    | some (.jump .jumpdest) => pc + 1 != p
    | some (.jump .jump) => jumpTopOk p sites pc a
    | some (.jump .jumpi) => pc + 1 != p && jumpTopOk p sites pc a
    | _ => true

/-- The census closes return addresses away from `p`. -/
theorem jumpIn_retsIn (dec : Nat → Option Op) (p : Nat) (sites : List Nat) :
    RetsIn (fun pc a => jumpInAt dec p sites pc a = true) (fun ρ => ρ.toNat ≠ p) := by
  intro pc tv a' i rr hq hi
  simp only [jumpInAt, Bool.and_eq_true] at hq
  have h := hq.1
  simp only [noRetTo, List.all_eq_true] at h
  have := h _ (List.mem_of_getElem? hi)
  simpa only [bne_iff_ne, ne_eq] using this

/-- The stack top a matched jump frame names: a constant, or the return address. -/
private theorem jumpTop_word {p : Nat} {sites : List Nat} {pc : Nat} {a : List AVal} {ρ : U256}
    {S base stack : List U256} (ht : jumpTopOk p sites pc a = true) (hs : stack = S ++ base)
    (hm : FrameMatches ρ a S) :
    ∃ w rest, stack = w :: rest ∧ (w.toNat = p → sites.contains pc = true ∨ (AVal.ret ∈ a ∧ w = ρ)) := by
  match a, hm, ht with
  | .const t :: _, .cons hw _, ht =>
    simp only [AVal.Matches] at hw
    subst hw
    refine ⟨_, _, by rw [hs]; rfl, fun he => .inl ?_⟩
    simp only [jumpTopOk, Bool.or_eq_true, bne_iff_ne, ne_eq] at ht
    exact ht.resolve_left (fun h => h he)
  | .ret :: _, .cons hw _, _ =>
    simp only [AVal.Matches] at hw
    subst hw
    exact ⟨_, _, by rw [hs]; rfl, fun _ => .inr ⟨List.mem_cons_self, rfl⟩⟩
  | [], _, ht => simp only [jumpTopOk, Bool.false_eq_true] at ht
  | .unk :: _, _, ht => simp only [jumpTopOk, Bool.false_eq_true] at ht
  | .nonzero :: _, _, ht => simp only [jumpTopOk, Bool.false_eq_true] at ht

/-- A `JUMPI` that ran found its two words. -/
theorem jumpi_run_words {r r' : Frame.Running} (h : JumpOp.step r .jumpi = .ok r') :
    ∃ d w rest, r.state.stack = d :: w :: rest := by
  rcases r with ⟨pc, ctx, ⟨⟨ops, memory, gasLeft, stateGas, returnData⟩, world, substate, trail⟩⟩
  rcases ops with _ | ⟨d, _ | ⟨w, rest⟩⟩
  · simp only [JumpOp.step, JumpOp.stepCore, Frame.State.pop, Frame.State.liftMachineValue,
      Frame.State.chargeGas, Frame.State.liftMachine, Machine.pop, Machine.chargeGas, safeSub,
      Frame.State.withMachine, bind, Except.bind, reduceCtorEq] at h
  · simp only [JumpOp.step, JumpOp.stepCore, Frame.State.pop, Frame.State.liftMachineValue,
      Frame.State.chargeGas, Frame.State.liftMachine, Machine.pop, Machine.chargeGas, safeSub,
      Frame.State.withMachine, bind, Except.bind, reduceCtorEq] at h
  · exact ⟨d, w, rest, rfl⟩

/-- **The jump-in census**: in any run of a frame entered at pc `0`, for a closed `(Q, K)` with
the census at `p` and `0 ∈ K`, a spine node at `p ≠ 0` follows a spine node at one of `sites` that
ran a `JUMP` to `p`, or a `JUMPI` to `p` whose condition is nonzero. -/
theorem spine_jumpIn {code : ByteArray} {c : Cert} (hc : Cert.check code c = true)
    {dec : Nat → Option Op} (hdec : ∀ pc, dec pc = code.getOp pc) {p : Nat} {sites K : List Nat}
    (hK : ScanClosed c (fun pc a => jumpInAt dec p sites pc a = true) K) (h0 : 0 ∈ K)
    {F x : Frame.Run.Node} (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = p) (hp0 : p ≠ 0) :
    ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some x ∧ sites.contains y.start.pc = true ∧
      ((code.getOp y.start.pc = some (.jump .jump) ∧
          ∃ t rest, y.start.state.stack = t :: rest ∧ t.toNat = p) ∨
        (code.getOp y.start.pc = some (.jump .jumpi) ∧
          ∃ t w rest, y.start.state.stack = t :: w :: rest ∧ t.toNat = p ∧ w ≠ 0)) := by
  have hne : x ≠ F := fun h => hp0 (by rw [← hxp, h, hpc])
  obtain ⟨y, hy, hyx⟩ := spine_pred_node hx hne
  have hall := frame_spine_scan_ret hc hK (jumpIn_retsIn dec p sites) h0 hcode hpc
  obtain ⟨a, ρ, S, base, hq, hs, hm, hρ⟩ := hall y hy
  have hyc : y.start.context.code = code := by rw [spine_context_of_mem hy]; exact hcode
  simp only [jumpInAt, Bool.and_eq_true] at hq
  obtain ⟨-, hq⟩ := hq
  rw [hdec] at hq
  refine ⟨y, hy, hyx, ?_⟩
  rcases hop : code.getOp y.start.pc with _ | l | n | j
  · rw [← hyc] at hop
    rw [parentNext_undefined hop] at hyx
    cases hyx
  · rw [← hyc] at hop
    rw [parentNext_halt hop] at hyx
    cases hyx
  · rw [hop] at hq
    rw [← hyc] at hop
    obtain ⟨-, hpcx, -⟩ := parentNext_nextOp hop hyx
    simp only [bne_iff_ne, ne_eq] at hq
    exact absurd (hpcx.symm.trans hxp) hq
  · have hop' : y.start.context.code.getOp y.start.pc = some (.jump j) := by rw [hyc]; exact hop
    obtain ⟨r', hj, hpc', hst'⟩ := parentNext_jumpOp hop' hyx
    rw [hop] at hq
    cases j with
    | jumpdest =>
      obtain ⟨h1, -, -⟩ := jumpdest_run hj
      simp only [bne_iff_ne, ne_eq] at hq
      exact absurd (by rw [← hxp, ← hpc', h1]) hq
    | jump =>
      obtain ⟨w, rest, hwr, hw⟩ := jumpTop_word hq hs hm
      obtain ⟨h1, -, -⟩ := jump_run hwr hj
      have hwp : w.toNat = p := by rw [← h1, hpc', hxp]
      rcases hw hwp with hsite | ⟨hr, rfl⟩
      · exact ⟨hsite, .inl ⟨rfl, w, rest, hwr, hwp⟩⟩
      · exact absurd hwp (hρ hr)
    | jumpi =>
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hq
      obtain ⟨hfall, hq⟩ := hq
      obtain ⟨w, rest0, hwr, hw⟩ := jumpTop_word hq hs hm
      obtain ⟨d, b, rest, hdb⟩ := jumpi_run_words hj
      have hwd : w = d := (List.cons.inj (hwr.symm.trans hdb)).1
      subst hwd
      obtain ⟨h1, -, -⟩ := jumpi_run hdb hj
      by_cases hb : b = 0
      · rw [if_pos hb] at h1
        exact absurd (by rw [← hxp, ← hpc', h1]) hfall
      · rw [if_neg hb] at h1
        have hwp : w.toNat = p := by rw [← h1, hpc', hxp]
        rcases hw hwp with hsite | ⟨hr, rfl⟩
        · exact ⟨hsite, .inr ⟨rfl, w, b, rest, hdb, hwp, hb⟩⟩
        · exact absurd hwp (hρ hr)

/-! ### Return addresses read in their mode

A program point `p` that is itself a return address (a function returns to `p`) fails
`noRetTo p`. Read every node in the mode `ρ.toNat = p` of its return address
(`frame_spine_scan_mode`, `Blanc/Lift/SpinePrefix.lean`): the functions entered with the return
address `p` are the entries of the mode-`true` closure, and a jump to the return address is a jump
to `p` only in that mode. `jumpInAtM` asks, in mode `true`, that such a jump be at one of
`retSites` (the returns of the functions called with `p`). `retModeOk dec p tpcs` closes the modes:
at a `JUMP`, a constant `p` below a constant top is read only where the top is at one of `tpcs` (the entries of
the mode-`true` closure). -/

/-- A jump's top in mode `m`: a constant (equal to `p` only at one of `sites`), or the return
address (in mode `true` only at one of `retSites`). -/
def jumpTopOkM (p : Nat) (sites retSites : List Nat) (m : Bool) (pc : Nat) : List AVal → Bool
  | .const t :: _ => t.toNat != p || sites.contains pc
  | .ret :: _ => !m || retSites.contains pc
  | _ => false

/-- **The jump-in census at `p` in mode `m`**, through the decoder `dec`. -/
def jumpInAtM (dec : Nat → Option Op) (p : Nat) (sites retSites : List Nat) (m : Bool) (pc : Nat)
    (a : List AVal) : Bool :=
  match dec pc with
  | some (.next n) => pc + n.size != p
  | some (.jump .jumpdest) => pc + 1 != p
  | some (.jump .jump) => jumpTopOkM p sites retSites m pc a
  | some (.jump .jumpi) => pc + 1 != p && jumpTopOkM p sites retSites m pc a
  | _ => true

/-- Not a `JUMP`. -/
def notJump : Option Op → Bool
  | some (.jump .jump) => false
  | _ => true

/-- At a `JUMP` (read through `dec`), a constant `p` below a constant top only where the top is at
one of `tpcs`. -/
def retModeOk (dec : Nat → Option Op) (p : Nat) (tpcs : List Nat) (pc : Nat) : List AVal → Bool
  | .const tv :: a' => notJump (dec pc) || tpcs.contains tv.toNat ||
    a'.all fun v => match v with
      | .const r => r.toNat != p
      | _ => true
  | _ => true

/-- `CallsIn` for the mode of `ρ.toNat = p`: the mode-`false` closure holds every entry and the
mode-`true` closure every entry at one of `tpcs`. -/
theorem callsIn_retMode {code : ByteArray} {c : Cert} {dec : Nat → Option Op}
    (hdec : ∀ pc, dec pc = code.getOp pc) {Q : Bool → Nat → List AVal → Prop}
    {K : Bool → List Nat} {p : Nat} {tpcs : List Nat}
    (hQ : ∀ m pc a, Q m pc a → retModeOk dec p tpcs pc a = true)
    (hKf : ∀ k e, c.entries[k]? = some e → k ∈ K false)
    (hKt : ∀ k e, c.entries[k]? = some e → tpcs.contains e.pc = true → k ∈ K true) :
    CallsIn code c Q K (fun ρ => decide (ρ.toNat = p)) := by
  intro m pc tv a' i rr k e hop hq hai he hepc _ _
  by_cases hr : rr.toNat = p
  · simp only [hr, decide_true]
    have h := hQ _ _ _ hq
    simp only [retModeOk, hdec, hop, notJump, Bool.false_or, Bool.or_eq_true,
      List.all_eq_true] at h
    rcases h with h | h
    · exact hKt k e he (by rw [hepc]; exact h)
    · have := h _ (List.mem_of_getElem? hai)
      simp only [hr, bne_self_eq_false, Bool.false_eq_true] at this
  · simp only [hr, decide_false]
    exact hKf k e he

private def returnSlotsAt (c : Cert) (pc : Nat) : List Nat :=
  c.entries.filterMap fun e => if e.pc == pc then e.frame.findIdx? (· == .ret) else none

/-- Check the constants at possible callee return slots. -/
def retModeOkAt (c : Cert) (dec : Nat → Option Op)
    (p : Nat) (tpcs : List Nat) (pc : Nat) : List AVal → Bool
  | .const target :: args => notJump (dec pc) || tpcs.contains target.toNat ||
    args.zipIdx.all fun (arg, i) => match arg with
      | .const address => address.toNat != p || !(returnSlotsAt c target.toNat).contains i
      | _ => true
  | _ => true

/-- The checked return slots route calls into the mode of their return address. -/
theorem callsIn_retModeAt {code : ByteArray} {c : Cert} {dec : Nat → Option Op}
    (hdec : ∀ pc, dec pc = code.getOp pc) {Q : Bool → Nat → List AVal → Prop}
    {K : Bool → List Nat} {p : Nat} {tpcs : List Nat}
    (hQ : ∀ m pc a, Q m pc a → retModeOkAt c dec p tpcs pc a = true)
    (hKf : ∀ k e, c.entries[k]? = some e → k ∈ K false)
    (hKt : ∀ k e, c.entries[k]? = some e → tpcs.contains e.pc = true → k ∈ K true) :
    CallsIn code c Q K (fun ρ => decide (ρ.toNat = p)) := by
  intro m pc tv args i rr k e hop hq hai he hepc hidx _
  by_cases hr : rr.toNat = p
  · simp only [hr, decide_true]
    have checked := hQ _ _ _ hq
    simp only [retModeOkAt, hdec, hop, notJump, Bool.false_or, Bool.or_eq_true] at checked
    rcases checked with htarget | hargs
    · exact hKt k e he (by rw [hepc]; exact htarget)
    · have slot : i ∈ returnSlotsAt c tv.toNat := by
        rw [← hepc]
        exact List.mem_filterMap.mpr ⟨e, List.mem_of_getElem? he, by
          simp only [beq_self_eq_true, ite_true, hidx]⟩
      have named := List.all_eq_true.mp hargs (.const rr, i) (List.mk_mem_zipIdx_iff_getElem?.mpr hai)
      have inSlots : (returnSlotsAt c tv.toNat).contains i = true := List.contains_iff_mem.mpr slot
      simp only [hr, bne_self_eq_false, Bool.false_or, inSlots, Bool.not_true, Bool.false_eq_true] at named
  · simp only [hr, decide_false]
    exact hKf k e he

/-- The stack top a matched jump frame names in mode `m`. -/
private theorem jumpTopM_word {p : Nat} {sites retSites : List Nat} {m : Bool} {pc : Nat}
    {a : List AVal} {ρ : U256} {S base stack : List U256}
    (ht : jumpTopOkM p sites retSites m pc a = true) (hs : stack = S ++ base)
    (hm : FrameMatches ρ a S) (hmode : m = decide (ρ.toNat = p)) :
    ∃ w rest, stack = w :: rest ∧ (w.toNat = p → (sites ++ retSites).contains pc = true) := by
  match a, hm, ht with
  | .const t :: _, .cons hw _, ht =>
    simp only [AVal.Matches] at hw
    subst hw
    refine ⟨_, _, by rw [hs]; rfl, fun he => ?_⟩
    simp only [jumpTopOkM, Bool.or_eq_true, bne_iff_ne, ne_eq] at ht
    simp only [List.contains_append, ht.resolve_left (fun h => h he), Bool.true_or]
  | .ret :: _, .cons hw _, ht =>
    simp only [AVal.Matches] at hw
    subst hw
    refine ⟨_, _, by rw [hs]; rfl, fun he => ?_⟩
    simp only [jumpTopOkM, he, decide_true] at ht hmode
    subst hmode
    simp only [Bool.not_true, Bool.false_or] at ht
    simp only [List.contains_append, ht, Bool.or_true]
  | [], _, ht => simp only [jumpTopOkM, Bool.false_eq_true] at ht
  | .unk :: _, _, ht => simp only [jumpTopOkM, Bool.false_eq_true] at ht
  | .nonzero :: _, _, ht => simp only [jumpTopOkM, Bool.false_eq_true] at ht

/-- **The jump-in census, mode-indexed**: in any run of a frame entered at pc `0`, for closed
`(Q m, K m)` implying the census at `p` in mode `m`, with entry `0` in the mode-`false` closure
and calls entering their callee's mode, a spine node at `p ≠ 0` follows a spine node at one of
`sites` or `retSites` that ran a `JUMP` to `p`, or a `JUMPI` to `p` whose condition is nonzero. -/
theorem spine_jumpIn_mode {code : ByteArray} {c : Cert} (hc : Cert.check code c = true)
    {dec : Nat → Option Op} (hdec : ∀ pc, dec pc = code.getOp pc) {p : Nat}
    {sites retSites : List Nat} {Q : Bool → Nat → List AVal → Prop} {R : U256 → Prop}
    {K : Bool → List Nat} (hK : ∀ m, ScanClosed c (Q m) (K m)) (hR : ∀ m, RetsIn (Q m) R)
    (hC : CallsIn code c Q K (fun ρ => decide (ρ.toNat = p)))
    (hQ : ∀ m pc a, Q m pc a → jumpInAtM dec p sites retSites m pc a = true) (h0 : 0 ∈ K false)
    {F x : Frame.Run.Node} (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = p) (hp0 : p ≠ 0) :
    ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some x ∧
      (sites ++ retSites).contains y.start.pc = true ∧
      ((code.getOp y.start.pc = some (.jump .jump) ∧
          ∃ t rest, y.start.state.stack = t :: rest ∧ t.toNat = p) ∨
        (code.getOp y.start.pc = some (.jump .jumpi) ∧
          ∃ t w rest, y.start.state.stack = t :: w :: rest ∧ t.toNat = p ∧ w ≠ 0)) := by
  have hne : x ≠ F := fun h => hp0 (by rw [← hxp, h, hpc])
  obtain ⟨y, hy, hyx⟩ := spine_pred_node hx hne
  have h0' : 0 ∈ K (decide ((0 : U256).toNat = p)) := by
    have : decide ((0 : U256).toNat = p) = false := decide_eq_false (fun h => hp0 h.symm)
    rw [this]; exact h0
  have hall := frame_spine_scan_mode hc hK hR hC h0' hcode hpc
  obtain ⟨a, ρ, S, base, hq, hs, hm, -⟩ := hall y hy
  have hyc : y.start.context.code = code := by rw [spine_context_of_mem hy]; exact hcode
  have hq := hQ _ _ _ hq
  simp only [jumpInAtM] at hq
  rw [hdec] at hq
  refine ⟨y, hy, hyx, ?_⟩
  rcases hop : code.getOp y.start.pc with _ | l | n | j
  · rw [← hyc] at hop
    rw [parentNext_undefined hop] at hyx
    cases hyx
  · rw [← hyc] at hop
    rw [parentNext_halt hop] at hyx
    cases hyx
  · rw [hop] at hq
    rw [← hyc] at hop
    obtain ⟨-, hpcx, -⟩ := parentNext_nextOp hop hyx
    simp only [bne_iff_ne, ne_eq] at hq
    exact absurd (hpcx.symm.trans hxp) hq
  · have hop' : y.start.context.code.getOp y.start.pc = some (.jump j) := by rw [hyc]; exact hop
    obtain ⟨r', hj, hpc', hst'⟩ := parentNext_jumpOp hop' hyx
    rw [hop] at hq
    cases j with
    | jumpdest =>
      obtain ⟨h1, -, -⟩ := jumpdest_run hj
      simp only [bne_iff_ne, ne_eq] at hq
      exact absurd (by rw [← hxp, ← hpc', h1]) hq
    | jump =>
      obtain ⟨w, rest, hwr, hw⟩ := jumpTopM_word hq hs hm rfl
      obtain ⟨h1, -, -⟩ := jump_run hwr hj
      have hwp : w.toNat = p := by rw [← h1, hpc', hxp]
      exact ⟨hw hwp, .inl ⟨rfl, w, rest, hwr, hwp⟩⟩
    | jumpi =>
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hq
      obtain ⟨hfall, hq⟩ := hq
      obtain ⟨w, rest0, hwr, hw⟩ := jumpTopM_word hq hs hm rfl
      obtain ⟨d, b, rest, hdb⟩ := jumpi_run_words hj
      have hwd : w = d := (List.cons.inj (hwr.symm.trans hdb)).1
      subst hwd
      obtain ⟨h1, -, -⟩ := jumpi_run hdb hj
      by_cases hb : b = 0
      · rw [if_pos hb] at h1
        exact absurd (by rw [← hxp, ← hpc', h1]) hfall
      · rw [if_neg hb] at h1
        have hwp : w.toNat = p := by rw [← h1, hpc', hxp]
        exact ⟨hw hwp, .inr ⟨rfl, w, b, rest, hdb, hwp, hb⟩⟩

end Blanc.Lift

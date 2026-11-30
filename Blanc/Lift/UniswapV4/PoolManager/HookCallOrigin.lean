import Blanc.Lift.SpinePrefix

/-!
# Origin of a `callNext` continuation on any frame spine

Contract-neutral. A function call `.callNext k (.dest f0)` returns to the `JUMPDEST` at `rr.toNat`.
When `p ≠ 0` is never reached by `.next`, `.dest`, `.branch`, `.branchTo`, or `.jump`, and every
`.callNext k f` whose return slot holds `.const rr` with `rr.toNat = p` lies in `callSites` and
never re-visits `p` after its initial `.dest`, any spine node `x` at `p` in any run of a frame
entered at pc `0` (finished, reverted, halted, or faulted) is the local return of a call node
`call` in `callSites`, with a certified `SFunc.RunSpine` from `call`'s callee entry `sub` to `x`.
-/

namespace Blanc.Lift

open Jaune Blanc.Chain

/-! ### Decidable scan for `callNext`-continuation origin -/

/-- Check that `pc ≠ p`, no non-call step lands at `p`, and every `.callNext k f` whose return
slot holds `.const r` with `r.toNat = p` satisfies `(pc, k) ∈ callSites`, `f = .dest f0`, and `f0`
passes the same check from `p + 1`. -/
def callOriginScanB (es : List Entry) (p : Nat) (callSites : List (Nat × Nat)) (K : List Nat) :
    Nat → List AVal → SFunc → Bool
  | pc, a, .next n f =>
    pc != p &&
      match absNext n a with
      | some a' => callOriginScanB es p callSites K (pc + n.size) a' f
      | none => false
  | pc, _, .last _ => pc != p
  | pc, a, .dest f => pc != p && callOriginScanB es p callSites K (pc + 1) a f
  | pc, a, .branch f g =>
    pc != p &&
      match a with
      | .const t :: v :: a' =>
        (v.jumps? == some true || callOriginScanB es p callSites K (pc + 1) a' f) &&
        (v.jumps? == some false || callOriginScanB es p callSites K t.toNat a' g)
      | _ => false
  | pc, a, .branchTo f k =>
    pc != p && K.contains k &&
      match a with
      | _ :: v :: a' =>
        v.jumps? == some true || callOriginScanB es p callSites K (pc + 1) a' f
      | _ => false
  | pc, _, .jump k => pc != p && K.contains k
  | pc, a, .callNext k (.dest f0) =>
    pc != p && K.contains k &&
      match a, es[k]? with
      | _ :: a', some e =>
        match e.frame.findIdx? (· == .ret) with
        | some i =>
          match a'[i]? with
          | some (.const r) =>
            if r.toNat == p then
              callSites.contains (pc, k) &&
                callOriginScanB es p callSites K (p + 1)
                  (List.replicate e.rets .unk ++ a'.drop e.frame.length) f0
            else
              callOriginScanB es p callSites K r.toNat
                (List.replicate e.rets .unk ++ a'.drop e.frame.length) (.dest f0)
          | _ => false
        | none => true
      | _, _ => false
  | _, _, .callNext _ _ => false
  | pc, _, .ret => pc != p
  | pc, a, .pcAt _ f =>
    pc != p && callOriginScanB es p callSites K (pc + 1) (.const pc.toU256 :: a) f
  | pc, _, .undefined => pc != p

/-- Every entry in `K` passes `callOriginScanB` within closure `K`. -/
def CallOriginClosed (c : Cert) (p : Nat) (callSites : List (Nat × Nat)) (K : List Nat) : Prop :=
  ∀ k ∈ K, ∀ (e : Entry) (g : SFunc), c.entries[k]? = some e → c.prog[k]? = some g →
    callOriginScanB c.entries p callSites K e.pc e.frame g = true

/-- Batched decidable closure check for `callOriginScanB` over entries `Ks`. -/
def callOriginClosedOnB (c : Cert) (p : Nat) (callSites : List (Nat × Nat))
    (K Ks : List Nat) : Bool :=
  Ks.all fun k =>
    match c.entries[k]?, c.prog[k]? with
    | some e, some g => callOriginScanB c.entries p callSites K e.pc e.frame g
    | _, _ => true

theorem callOriginClosedOnB_spec {c : Cert} {p : Nat} {callSites : List (Nat × Nat)}
    {K Ks : List Nat} (h : callOriginClosedOnB c p callSites K Ks = true) :
    ∀ k ∈ Ks, ∀ (e : Entry) (g : SFunc), c.entries[k]? = some e → c.prog[k]? = some g →
      callOriginScanB c.entries p callSites K e.pc e.frame g = true := by
  intro k hk e g he hg
  have hk' := List.all_eq_true.mp h k hk
  simp only [he, hg] at hk'
  exact hk'

/-- Assemble `CallOriginClosed` from verified batches covering `K`. -/
theorem callOriginClosed_of_batches {c : Cert} {p : Nat} {callSites : List (Nat × Nat)}
    {K : List Nat} (parts : List (List Nat)) (hcov : ∀ k ∈ K, ∃ Ks ∈ parts, k ∈ Ks)
    (hparts : ∀ Ks ∈ parts, callOriginClosedOnB c p callSites K Ks = true) :
    CallOriginClosed c p callSites K := by
  intro k hk e g he hg
  obtain ⟨Ks, hKs, hkKs⟩ := hcov k hk
  exact callOriginClosedOnB_spec (hparts Ks hKs) k hkKs e g he hg

/-! ### Witness and induction helpers -/

/-- A `callNext` call site on `nd`'s spine whose callee `sub` returns at `x`. -/
def CallOriginWitness (c : Cert) (callSites : List (Nat × Nat))
    (nd x : Frame.Run.Node) : Prop :=
  ∃ call ∈ Frame.Run.spine nd.run, ∃ k sub g,
    (call.start.pc, k) ∈ callSites ∧
    call.parentNext = some sub ∧
    c.prog[k]? = some g ∧
    SFunc.RunSpine c sub g (some x) ∧
    (∃ (e : Entry) (tv : U256),
      c.entries[k]? = some e ∧ sub.start.pc = e.pc ∧ tv.toNat = e.pc ∧
      call.start.context.code.getOp call.start.pc = some (.jump .jump) ∧
      PopBurn [tv] call.start.state sub.start.state) ∧
    (∃ (a : List AVal) (ρ : U256) (S base : List U256),
      call.start.state.stack = S ++ base ∧ FrameMatches ρ a S)

/-- An internal-call origin with the callee's matched entry stack and return word. -/
def CallOriginCalleeWitness (c : Cert) (callSites : List (Nat × Nat))
    (nd x : Frame.Run.Node) : Prop :=
  ∃ call ∈ Frame.Run.spine nd.run, ∃ k sub g,
    (call.start.pc, k) ∈ callSites ∧
    call.parentNext = some sub ∧
    c.prog[k]? = some g ∧
    SFunc.RunSpine c sub g (some x) ∧
    (∃ (e : Entry) (tv : U256),
      c.entries[k]? = some e ∧ sub.start.pc = e.pc ∧ tv.toNat = e.pc ∧
      call.start.context.code.getOp call.start.pc = some (.jump .jump) ∧
      PopBurn [tv] call.start.state sub.start.state ∧
      ∃ (ρ : U256) (frame base : List U256),
        x.start.pc = ρ.toNat ∧ sub.start.state.stack = frame ++ base ∧
        FrameMatches ρ e.frame frame) ∧
    (∃ (a : List AVal) (ρ : U256) (S base : List U256),
      call.start.state.stack = S ++ base ∧ FrameMatches ρ a S)

private theorem callOriginWitness_mono {c : Cert} {callSites : List (Nat × Nat)}
    {nd nx x : Frame.Run.Node} (hmem : nx ∈ Frame.Run.spine nd.run)
    (h : CallOriginCalleeWitness c callSites nx x) : CallOriginCalleeWitness c callSites nd x := by
  obtain ⟨call, hcall, k, sub, g, hsite, hsub, hg, hrun, hstep, hframe⟩ := h
  exact ⟨call, spine_mem_spine_trans hmem hcall, k, sub, g, hsite, hsub, hg, hrun, hstep, hframe⟩

private theorem ne_of_callOriginScanB {es : List Entry} {p : Nat} {callSites : List (Nat × Nat)}
    {K : List Nat} {pc : Nat} {a : List AVal} {f : SFunc}
    (h : callOriginScanB es p callSites K pc a f = true) : pc ≠ p := by
  cases f with
  | callNext k f0 =>
    cases f0 <;> simp only [callOriginScanB, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.false_eq_true] at h
    · exact h.1.1
  | branch _ _ | branchTo _ _ | jump _ | next _ _ | dest _ | pcAt _ _ =>
    simp only [callOriginScanB, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    first | exact h.1 | exact h.1.1
  | last _ | ret | undefined =>
    simp only [callOriginScanB, bne_iff_ne, ne_eq] at h
    exact h

private theorem tail_stack' {d : U256} {S0 base : List U256} {s s' : Frame.State}
    (hs : s.stack = d :: S0 ++ base) (pb : PopBurn [d] s s') : s'.stack = S0 ++ base := by
  have hst : s.stack = [d] ++ s'.stack := pb.machine.stack
  rw [hs] at hst
  simpa only [List.cons_append, List.nil_append, List.cons.injEq, true_and] using hst.symm

private theorem tail2_stack' {d w : U256} {S0 base : List U256} {s s' : Frame.State}
    (hs : s.stack = d :: w :: S0 ++ base) (pb : PopBurn [d, w] s s') : s'.stack = S0 ++ base := by
  have hst : s.stack = [d, w] ++ s'.stack := pb.machine.stack
  rw [hs] at hst
  simpa only [List.cons_append, List.nil_append, List.cons.injEq, true_and] using hst.symm

private theorem taken_zero' {ρ : U256} {v : AVal} {b : Bool} (hw : AVal.Matches ρ v 0)
    (h : v.jumps? = some true ∨ b = true) : b = true := by
  rcases h with h | h
  · cases v with
    | const w =>
      simp only [AVal.Matches] at hw
      subst hw
      simp only [AVal.jumps?, bne_self_eq_false, Option.some.injEq, Bool.false_eq_true] at h
    | ret => simp only [AVal.jumps?, reduceCtorEq] at h
    | unk => simp only [AVal.jumps?, reduceCtorEq] at h
  · exact h

private theorem taken_succ' {ρ w : U256} {v : AVal} {b : Bool} (hw : AVal.Matches ρ v w) (hnz : w ≠ 0)
    (h : v.jumps? = some false ∨ b = true) : b = true := by
  rcases h with h | h
  · cases v with
    | const w' =>
      simp only [AVal.Matches] at hw
      subst hw
      simp only [AVal.jumps?, Option.some.injEq, bne_eq_false_iff_eq] at h
      exact absurd h hnz
    | ret => simp only [AVal.jumps?, reduceCtorEq] at h
    | unk => simp only [AVal.jumps?, reduceCtorEq] at h
  · exact h

private theorem ret_mem_of_return' {n k : Nat} {a' : List AVal} {tv : U256}
    (h : AVal.ret ∈ List.replicate n AVal.unk ++ a'.drop k) : AVal.ret ∈ AVal.const tv :: a' := by
  rcases List.mem_append.mp h with h | h
  · simp only [List.mem_replicate, ne_eq, reduceCtorEq, and_false] at h
  · exact List.mem_cons_of_mem _ (List.mem_of_mem_drop h)

private def CallOriginClaim (code : ByteArray) (c : Cert) (p : Nat)
    (callSites : List (Nat × Nat)) (K : List Nat) (nd : Frame.Run.Node) : Prop :=
  nd.start.context.code = code →
  ∀ (m : Nat) (a : List AVal) (f : SFunc) (ρ : U256) (S base : List U256),
    checkNode code c.entries m nd.start.pc a f = true →
    nd.start.state.stack = S ++ base → FrameMatches ρ a S →
    callOriginScanB c.entries p callSites K nd.start.pc a f = true →
    (∀ x ∈ Frame.Run.spine nd.run, x.start.pc = p →
      CallOriginCalleeWitness c callSites nd x) ∨
    (AVal.ret ∈ a ∧ ∃ mid ∈ Frame.Run.spine nd.run, mid.start.pc = ρ.toNat ∧
      (∃ S', mid.start.state.stack = S' ++ base ∧ S'.length = m) ∧
      SFunc.RunSpine c nd f (some mid) ∧
      ∀ x ∈ Frame.Run.spine nd.run, x.start.pc = p →
        CallOriginCalleeWitness c callSites nd x ∨ x ∈ Frame.Run.spine mid.run)

private theorem callOrigin_cons {c : Cert} {callSites : List (Nat × Nat)} {p m : Nat}
    {ρ : U256} {base : List U256} {f g : SFunc} {nd nx : Frame.Run.Node} {a a' : List AVal}
    (hsp : Frame.Run.spine nd.run = nd :: Frame.Run.spine nx.run)
    (hne : nd.start.pc ≠ p) (hret : AVal.ret ∈ a' → AVal.ret ∈ a)
    (prepend : ∀ {mid}, SFunc.RunSpine c nx g (some mid) → SFunc.RunSpine c nd f (some mid))
    (h : (∀ x ∈ Frame.Run.spine nx.run, x.start.pc = p → CallOriginCalleeWitness c callSites nx x) ∨
      (AVal.ret ∈ a' ∧ ∃ mid ∈ Frame.Run.spine nx.run, mid.start.pc = ρ.toNat ∧
        (∃ S', mid.start.state.stack = S' ++ base ∧ S'.length = m) ∧
        SFunc.RunSpine c nx g (some mid) ∧
        ∀ x ∈ Frame.Run.spine nx.run, x.start.pc = p →
          CallOriginCalleeWitness c callSites nx x ∨ x ∈ Frame.Run.spine mid.run)) :
    (∀ x ∈ Frame.Run.spine nd.run, x.start.pc = p → CallOriginCalleeWitness c callSites nd x) ∨
      (AVal.ret ∈ a ∧ ∃ mid ∈ Frame.Run.spine nd.run, mid.start.pc = ρ.toNat ∧
        (∃ S', mid.start.state.stack = S' ++ base ∧ S'.length = m) ∧
        SFunc.RunSpine c nd f (some mid) ∧
        ∀ x ∈ Frame.Run.spine nd.run, x.start.pc = p →
          CallOriginCalleeWitness c callSites nd x ∨ x ∈ Frame.Run.spine mid.run) := by
  have hnx : nx ∈ Frame.Run.spine nd.run := by rw [hsp]; exact List.mem_cons_of_mem _ (spine_self_mem nx)
  rcases h with h | ⟨hr, mid, hmid, hP, hS, hrun, hcov⟩
  · left
    intro x hx hxp
    rw [hsp] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact absurd hxp hne
    · exact callOriginWitness_mono hnx (h x hx hxp)
  · right
    refine ⟨hret hr, mid, by rw [hsp]; exact List.mem_cons_of_mem _ hmid, hP, hS, prepend hrun,
      fun x hx hxp => ?_⟩
    rw [hsp] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact absurd hxp hne
    · exact (hcov x hx hxp).imp_left (callOriginWitness_mono hnx)

private theorem callOrigin_prefix {code : ByteArray} {c : Cert} {p : Nat}
    {callSites : List (Nat × Nat)} {K : List Nat} (hc : Cert.Checked code c)
    (hK : CallOriginClosed c p callSites K) :
    ∀ (N : Nat) (nd : Frame.Run.Node), (Frame.Run.spine nd.run).length < N →
      CallOriginClaim code c p callSites K nd
  | 0, _, hN => absurd hN (Nat.not_lt_zero _)
  | N + 1, nd, hN => by
    intro hcode m a f ρ S base hcheck hs hm hscan
    have hne : nd.start.pc ≠ p := ne_of_callOriginScanB hscan
    rcases hpn : nd.parentNext with _ | nx
    · left
      intro x hx hxp
      rw [spine_of_parentNext_none hpn, List.mem_singleton] at hx
      subst hx
      exact absurd hxp hne
    have hsp := spine_of_parentNext_some hpn
    have hnxMem : nx ∈ Frame.Run.spine nd.run := by rw [hsp]; exact List.mem_cons_of_mem _ (spine_self_mem nx)
    have hlen : (Frame.Run.spine nx.run).length < N := by
      rw [hsp, List.length_cons] at hN
      omega
    have IH := callOrigin_prefix hc hK N nx hlen
    have hcode' : nx.start.context.code = code := by
      rw [(parentNext_context hpn).1]; exact hcode
    cases f with
    | next n f =>
      simp only [checkNode, Bool.and_eq_true] at hcheck
      obtain ⟨⟨hat, -⟩, hrest⟩ := hcheck
      have hop : nd.start.context.code.getOp nd.start.pc = some (.next n) := by
        rw [hcode]; exact getOp_of_nextAt hat
      cases ha : absNext n a with
      | none => rw [ha] at hrest; cases hrest
      | some a' =>
        rw [ha] at hrest
        simp only [callOriginScanB, ha, Bool.and_eq_true] at hscan
        obtain ⟨hrun, hpc, -⟩ := parentNext_nextOp hop hpn
        obtain ⟨S', hs', hm'⟩ := absNext_sound (fun x _ => messageStackLaw_all _ x) ha hm hs hrun
        rw [← hpc] at hrest
        exact callOrigin_cons hsp hne (ret_mem_of_absNext ha)
          (fun h => .next hop hrun.toNextOpRun hpn (step_of_next hop) h)
          (IH hcode' m a' f ρ S' base hrest hs' hm' (by rw [hpc]; exact hscan.2))
    | last l =>
      simp only [checkNode] at hcheck
      have hop : nd.start.context.code.getOp nd.start.pc = some (.halt l) := by
        rw [hcode]; exact getOp_of_haltAt hcheck
      rw [parentNext_halt hop] at hpn
      cases hpn
    | dest f =>
      simp only [checkNode, Bool.and_eq_true] at hcheck
      obtain ⟨hat, hrest⟩ := hcheck
      simp only [callOriginScanB, Bool.and_eq_true] at hscan
      have hop : nd.start.context.code.getOp nd.start.pc = some (.jump .jumpdest) := by
        rw [hcode]; exact getOp_of_jumpAt hat
      obtain ⟨r', hj, hpc', hst'⟩ := parentNext_jumpOp hop hpn
      obtain ⟨hpc, -, hb⟩ := jumpdest_run hj
      have hs' : nx.start.state.stack = S ++ base := by
        rw [← hst']; exact hb.machine.stack.symm.trans hs
      have hpc0 : nx.start.pc = nd.start.pc + 1 := by rw [← hpc', hpc]
      rw [← hpc0] at hrest
      exact callOrigin_cons hsp hne id
        (fun h => .dest hop hpn (by rw [← hst']; exact hb) h)
        (IH hcode' m a f ρ S base hrest hs' hm (by rw [hpc0]; exact hscan.2))
    | branch f g =>
      simp only [checkNode] at hcheck
      match a, hm, hcheck, hscan with
      | .const tv :: v :: a', hm, hcheck, hscan =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcheck
        obtain ⟨⟨hat, hf⟩, hg⟩ := hcheck
        simp only [callOriginScanB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hscan
        obtain ⟨-, hsf, hsg⟩ := hscan
        cases hm with
        | @cons _ w1 _ S1 hw1 hm1 =>
          cases hm1 with
          | @cons _ w2 _ S0 hw2 hm0 =>
            simp only [AVal.Matches] at hw1
            subst w1
            have hop : nd.start.context.code.getOp nd.start.pc = some (.jump .jumpi) := by
              rw [hcode]; exact getOp_of_jumpAt hat
            obtain ⟨r', hj, hpc', hst'⟩ := parentNext_jumpOp hop hpn
            obtain ⟨hpc, -, pb⟩ := jumpi_run (by rw [hs]; rfl) hj
            have hs' : nx.start.state.stack = S0 ++ base := by
              rw [← hst']; exact tail2_stack' hs pb
            have hret : AVal.ret ∈ a' → AVal.ret ∈ AVal.const tv :: v :: a' :=
              fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
            by_cases hw : w2 = 0
            · subst hw
              have hf' := taken_zero' hw2 hf
              have hsf' := taken_zero' hw2 hsf
              have hpc0 : nx.start.pc = nd.start.pc + 1 := by
                rw [← hpc', hpc]; simp only [↓reduceIte]
              rw [← hpc0] at hf'
              exact callOrigin_cons hsp hne hret
                (fun h => .zero tv hop hpn (by rw [← hst']; exact pb) h)
                (IH hcode' m a' f ρ S0 base hf' hs' hm0 (by rw [hpc0]; exact hsf'))
            · have hg' := taken_succ' hw2 hw hg
              have hsg' := taken_succ' hw2 hw hsg
              have hpc0 : nx.start.pc = tv.toNat := by
                rw [← hpc', hpc]; simp only [hw, ↓reduceIte]
              rw [← hpc0] at hg'
              exact callOrigin_cons hsp hne hret
                (fun h => .succ tv w2 hw hop hpn (by rw [← hst']; exact pb) h)
                (IH hcode' m a' g ρ S0 base hg' hs' hm0 (by rw [hpc0]; exact hsg'))
      | [], _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
      | [_], _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
      | .ret :: _ :: _, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
      | .unk :: _ :: _, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
    | branchTo f k =>
      simp only [checkNode] at hcheck
      cases hes : c.entries[k]? with
      | none =>
        rw [hes] at hcheck
        rcases a with _ | ⟨_ | _ | _, _ | ⟨_, _⟩⟩ <;> simp only [Bool.false_eq_true] at hcheck
      | some e =>
        rw [hes] at hcheck
        match a, hm, hcheck, hscan with
        | .const tv :: v :: a', hm, hcheck, hscan =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcheck
          obtain ⟨⟨⟨⟨hat, hepc⟩, herets⟩, hgoto⟩, hf⟩ := hcheck
          simp only [callOriginScanB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
            List.contains_iff_mem] at hscan
          obtain ⟨⟨-, hkK⟩, hsf⟩ := hscan
          cases hm with
          | @cons _ w1 _ S1 hw1 hm1 =>
            cases hm1 with
            | @cons _ w2 _ S0 hw2 hm0 =>
              simp only [AVal.Matches] at hw1
              subst w1
              have hop : nd.start.context.code.getOp nd.start.pc = some (.jump .jumpi) := by
                rw [hcode]; exact getOp_of_jumpAt hat
              obtain ⟨r', hj, hpc', hst'⟩ := parentNext_jumpOp hop hpn
              obtain ⟨hpc, -, pb⟩ := jumpi_run (by rw [hs]; rfl) hj
              have hs' : nx.start.state.stack = S0 ++ base := by
                rw [← hst']; exact tail2_stack' hs pb
              by_cases hw : w2 = 0
              · subst hw
                have hf' := taken_zero' hw2 hf
                have hsf' := taken_zero' hw2 hsf
                have hpc0 : nx.start.pc = nd.start.pc + 1 := by
                  rw [← hpc', hpc]; simp only [↓reduceIte]
                rw [← hpc0] at hf'
                exact callOrigin_cons hsp hne
                  (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
                  (fun h => .toZero tv hop hpn (by rw [← hst']; exact pb) h)
                  (IH hcode' m a' f ρ S0 base hf' hs' hm0 (by rw [hpc0]; exact hsf'))
              · have hpc0 : nx.start.pc = e.pc := by
                  rw [← hpc', hpc, hepc]; simp only [hw, ↓reduceIte]
                obtain ⟨g, hg⟩ := cert_prog_of_entry c k e hes
                have hcg := hc k e g hes hg
                have hsg := hK k hkK e g hes hg
                rw [herets, ← hpc0] at hcg
                rw [← hpc0] at hsg
                exact callOrigin_cons hsp hne
                  (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ret_mem_of_gotoCompat hgoto h)))
                  (fun h => .toSucc tv w2 hw hg hop hpn (by rw [← hst']; exact pb) h)
                  (IH hcode' m e.frame g ρ S0 base hcg hs' (frameMatches_gotoCompat hgoto hm0) hsg)
        | [], _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
        | [_], _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
        | .ret :: _ :: _, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
        | .unk :: _ :: _, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
    | jump k =>
      simp only [checkNode] at hcheck
      cases hes : c.entries[k]? with
      | none =>
        rw [hes] at hcheck
        rcases a with _ | ⟨_ | _ | _, _⟩ <;> simp only [Bool.false_eq_true] at hcheck
      | some e =>
        rw [hes] at hcheck
        simp only [callOriginScanB, Bool.and_eq_true, List.contains_iff_mem] at hscan
        have hkK : k ∈ K := hscan.2
        match a, hm, hcheck with
        | .const tv :: a', hm, hcheck =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hcheck
          obtain ⟨⟨⟨hat, hepc⟩, herets⟩, hgoto⟩ := hcheck
          cases hm with
          | @cons _ w1 _ S0 hw1 hm0 =>
            simp only [AVal.Matches] at hw1
            subst w1
            have hop : nd.start.context.code.getOp nd.start.pc = some (.jump .jump) := by
              rw [hcode]; exact getOp_of_jumpAt hat
            obtain ⟨r', hj, hpc', hst'⟩ := parentNext_jumpOp hop hpn
            obtain ⟨hpc, -, pb⟩ := jump_run (by rw [hs]; rfl) hj
            have hs' : nx.start.state.stack = S0 ++ base := by
              rw [← hst']; exact tail_stack' hs pb
            have hpc0 : nx.start.pc = e.pc := by rw [← hpc', hpc, hepc]
            obtain ⟨g, hg⟩ := cert_prog_of_entry c k e hes
            have hcg := hc k e g hes hg
            have hsg := hK k hkK e g hes hg
            rw [herets, ← hpc0] at hcg
            rw [← hpc0] at hsg
            exact callOrigin_cons hsp hne
              (fun h => List.mem_cons_of_mem _ (ret_mem_of_gotoCompat hgoto h))
              (fun h => .jump tv hg hop hpn (by rw [← hst']; exact pb) h)
              (IH hcode' m e.frame g ρ S0 base hcg hs' (frameMatches_gotoCompat hgoto hm0) hsg)
        | [], _, hcheck => simp only [Bool.false_eq_true] at hcheck
        | .ret :: _, _, hcheck => simp only [Bool.false_eq_true] at hcheck
        | .unk :: _, _, hcheck => simp only [Bool.false_eq_true] at hcheck
    | callNext k f =>
      simp only [checkNode] at hcheck
      cases hes : c.entries[k]? with
      | none =>
        rw [hes] at hcheck
        rcases a with _ | ⟨_ | _ | _, _⟩ <;> cases f <;> simp only [Bool.false_eq_true] at hcheck
      | some e =>
        rw [hes] at hcheck
        match a, f, hm, hcheck, hscan with
        | .const tv :: a', .dest f0, hm, hcheck, hscan =>
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcheck
          obtain ⟨⟨⟨hat, hepc⟩, -⟩, hcall⟩ := hcheck
          simp only [callOriginScanB, hes, Bool.and_eq_true, List.contains_iff_mem] at hscan
          obtain ⟨⟨-, hkK⟩, hsc⟩ := hscan
          cases hm with
          | @cons _ w1 _ S0 hw1 hm0 =>
            simp only [AVal.Matches] at hw1
            subst w1
            have hop : nd.start.context.code.getOp nd.start.pc = some (.jump .jump) := by
              rw [hcode]; exact getOp_of_jumpAt hat
            obtain ⟨r', hj, hpc', hst'⟩ := parentNext_jumpOp hop hpn
            obtain ⟨hpc, -, pb⟩ := jump_run (by rw [hs]; rfl) hj
            have hs' : nx.start.state.stack = S0 ++ base := by
              rw [← hst']; exact tail_stack' hs pb
            have hpc0 : nx.start.pc = e.pc := by rw [← hpc', hpc, hepc]
            obtain ⟨g, hg⟩ := cert_prog_of_entry c k e hes
            have hcg := hc k e g hes hg
            have hsg := hK k hkK e g hes hg
            rw [← hpc0] at hcg hsg
            cases hidx : e.frame.findIdx? (· == .ret) with
            | none =>
              rw [hidx] at hcall
              obtain ⟨sf, sr, rfl, hmf, -⟩ := frameMatches_callCompat hcall hm0
              rcases IH hcode' e.rets e.frame g ρ sf (sr ++ base) hcg
                  (by rw [hs']; simp only [List.append_assoc])
                  (frameMatches_of_ret_not_mem hmf (ret_not_mem_of_findIdx_none hidx)) hsg with h | ⟨hret, -⟩
              · left
                intro x hx hxp
                rw [hsp] at hx
                rcases List.mem_cons.mp hx with rfl | hx
                · exact absurd hxp hne
                · exact callOriginWitness_mono hnxMem (h x hx hxp)
              · exact absurd hret (ret_not_mem_of_findIdx_none hidx)
            | some i =>
              rw [hidx] at hcall
              rw [hidx] at hsc
              cases hai : a'[i]? with
              | none => simp only [hai, Bool.false_eq_true] at hcall
              | some v =>
                cases v with
                | ret => simp only [hai, Bool.false_eq_true] at hcall
                | unk => simp only [hai, Bool.false_eq_true] at hcall
                | const rr =>
                  simp only [hai, Bool.and_eq_true] at hcall
                  dsimp only at hsc
                  rw [hai] at hsc
                  obtain ⟨hcc, hcont⟩ := hcall
                  obtain ⟨sf, sr, hsfsr, hmf, hmr⟩ := frameMatches_callCompat hcc hm0
                  have hlenf : sf.length = e.frame.length := (FrameMatches.length hmf).symm
                  have hsub : ∀ {mid : Frame.Run.Node} {S1 : List U256},
                      mid.start.state.stack = S1 ++ (sr ++ base) → S1.length = e.rets →
                      ∀ {endN}, SFunc.RunSpine c nx g (some mid) →
                        SFunc.RunSpine c mid (.dest f0) endN →
                        SFunc.RunSpine c nd (.callNext k (.dest f0)) endN := by
                    intro mid S1 hS1 hlen1 endN localRun continuation
                    refine .callRet tv hes hg hop hpn (by rw [← hst']; exact pb) localRun
                      ⟨S1, hlen1, ?_⟩ continuation
                    rw [hs', hsfsr, List.append_assoc, ← hlenf, List.drop_left]
                    exact hS1
                  rcases IH hcode' e.rets e.frame g rr sf (sr ++ base) hcg
                      (by rw [hs', hsfsr]; simp only [List.append_assoc]) hmf hsg with
                    h | ⟨-, mid, hmid, hmidpc, ⟨S1, hS1, hlen1⟩, localRun, hcov⟩
                  · left
                    intro x hx hxp
                    rw [hsp] at hx
                    rcases List.mem_cons.mp hx with rfl | hx
                    · exact absurd hxp hne
                    · exact callOriginWitness_mono hnxMem (h x hx hxp)
                  · have hmidN : mid ∈ Frame.Run.spine nd.run := by
                      rw [hsp]; exact List.mem_cons_of_mem _ hmid
                    have hlen2 : (Frame.Run.spine mid.run).length < N :=
                      Nat.lt_of_le_of_lt (spine_length_le_of_mem hmid) hlen
                    have hcodem : mid.start.context.code = code := by
                      rw [spine_context_of_mem hmidN]; exact hcode
                    have hm2 : FrameMatches ρ
                        (List.replicate e.rets .unk ++ a'.drop e.frame.length) (S1 ++ sr) := by
                      rw [← hlen1]
                      exact List.rel_append (frameMatches_unk_length S1) hmr
                    rw [← hmidpc] at hcont
                    by_cases hrr : rr.toNat = p
                    · simp only [hrr, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, List.contains_iff_mem] at hsc
                      obtain ⟨hcallSite, hsc0⟩ := hsc
                      have hmidWitness : CallOriginCalleeWitness c callSites nd mid :=
                        ⟨nd, spine_self_mem nd, k, nx, g, hcallSite, hpn, hg, localRun,
                          ⟨e, tv, hes, hpc0, hepc.symm, hop, by rw [← hst']; exact pb,
                            rr, sf, sr ++ base, hmidpc, by rw [hs', hsfsr, List.append_assoc], hmf⟩,
                          ⟨.const tv :: a', ρ, tv :: S0, base, hs,
                            .cons (show AVal.Matches ρ (.const tv) tv from rfl) hm0⟩⟩
                      simp only [checkNode, Bool.and_eq_true] at hcont
                      obtain ⟨hat2, hcont0⟩ := hcont
                      rcases hpn2 : mid.parentNext with _ | nx2
                      · left
                        intro x hx hxp
                        rw [hsp] at hx
                        rcases List.mem_cons.mp hx with rfl | hx
                        · exact absurd hxp hne
                        · rcases hcov x hx hxp with hw | hw
                          · exact callOriginWitness_mono hnxMem hw
                          · rw [spine_of_parentNext_none hpn2, List.mem_singleton] at hw
                            subst hw
                            exact hmidWitness
                      · have hsp2 := spine_of_parentNext_some hpn2
                        have hnx2Mem : nx2 ∈ Frame.Run.spine nd.run :=
                          spine_mem_spine_trans hmidN (by rw [hsp2]; exact List.mem_cons_of_mem _ (spine_self_mem nx2))
                        have hop2 : mid.start.context.code.getOp mid.start.pc = some (.jump .jumpdest) := by
                          rw [hcodem]; exact getOp_of_jumpAt hat2
                        obtain ⟨r2', hj2, hpc2', hst2'⟩ := parentNext_jumpOp hop2 hpn2
                        obtain ⟨hpc2, -, hb2⟩ := jumpdest_run hj2
                        have hs2' : nx2.start.state.stack = (S1 ++ sr) ++ base := by
                          have hb2s : r2'.state.stack = mid.start.state.stack := hb2.machine.stack.symm
                          rw [← hst2', hb2s, hS1, List.append_assoc]
                        have hpc20 : nx2.start.pc = p + 1 := by
                          rw [← hpc2', hpc2, hmidpc, hrr]
                        have hlen2' : (Frame.Run.spine nx2.run).length < N := by
                          have hlt := spine_length_le_of_mem hmid
                          rw [hsp2, List.length_cons] at hlt
                          omega
                        have hcode2 : nx2.start.context.code = code := by
                          rw [(parentNext_context hpn2).1]; exact hcodem
                        have hcont0' : checkNode code c.entries m nx2.start.pc
                            (List.replicate e.rets .unk ++ a'.drop e.frame.length) f0 = true := by
                          rwa [hpc20, ← hrr, ← hmidpc]
                        rcases callOrigin_prefix hc hK N nx2 hlen2' hcode2 m _ f0 ρ (S1 ++ sr) base
                            hcont0' hs2' hm2 (by rw [hpc20]; exact hsc0) with
                          h2 | ⟨hret2, mid2, hmid2, hP2, hS2, continuation0, hcov2⟩
                        · left
                          intro x hx hxp
                          rw [hsp] at hx
                          rcases List.mem_cons.mp hx with rfl | hx
                          · exact absurd hxp hne
                          · rcases hcov x hx hxp with hw | hw
                            · exact callOriginWitness_mono hnxMem hw
                            · rw [hsp2] at hw
                              rcases List.mem_cons.mp hw with rfl | hw
                              · exact hmidWitness
                              · exact callOriginWitness_mono hnx2Mem (h2 x hw hxp)
                        · right
                          refine ⟨ret_mem_of_return' hret2, mid2, spine_mem_spine_trans hnx2Mem hmid2,
                            hP2, hS2, hsub hS1 hlen1 localRun (.dest hop2 hpn2 (by rw [← hst2']; exact hb2) continuation0),
                            fun x hx hxp => ?_⟩
                          rw [hsp] at hx
                          rcases List.mem_cons.mp hx with rfl | hx
                          · exact absurd hxp hne
                          · rcases hcov x hx hxp with hw | hw
                            · exact .inl (callOriginWitness_mono hnxMem hw)
                            · rw [hsp2] at hw
                              rcases List.mem_cons.mp hw with rfl | hw
                              · exact .inl hmidWitness
                              · exact (hcov2 x hw hxp).imp_left (callOriginWitness_mono hnx2Mem)
                    · simp only [hrr, beq_iff_eq, ↓reduceIte] at hsc
                      rw [← hmidpc] at hsc
                      have hsc' : callOriginScanB c.entries p callSites K mid.start.pc
                          (List.replicate e.rets .unk ++ a'.drop e.frame.length) (.dest f0) = true := by
                        simp only [callOriginScanB]
                        exact hsc
                      rcases callOrigin_prefix hc hK N mid hlen2 hcodem m _ (.dest f0) ρ (S1 ++ sr) base
                          hcont (by rw [hS1]; simp only [List.append_assoc]) hm2 hsc' with
                        h2 | ⟨hret2, mid2, hmid2, hP2, hS2, continuation, hcov2⟩
                      · left
                        intro x hx hxp
                        rw [hsp] at hx
                        rcases List.mem_cons.mp hx with rfl | hx
                        · exact absurd hxp hne
                        · rcases hcov x hx hxp with hw | hw
                          · exact callOriginWitness_mono hnxMem hw
                          · exact callOriginWitness_mono hmidN (h2 x hw hxp)
                      · right
                        refine ⟨ret_mem_of_return' hret2, mid2, spine_mem_spine_trans hmidN hmid2,
                          hP2, hS2, hsub hS1 hlen1 localRun continuation, fun x hx hxp => ?_⟩
                        rw [hsp] at hx
                        rcases List.mem_cons.mp hx with rfl | hx
                        · exact absurd hxp hne
                        · rcases hcov x hx hxp with hw | hw
                          · exact .inl (callOriginWitness_mono hnxMem hw)
                          · exact (hcov2 x hw hxp).imp_left (callOriginWitness_mono hmidN)
        | [], _, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
        | .ret :: _, _, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
        | .unk :: _, _, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
        | .const _ :: _, .branch _ _, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
        | .const _ :: _, .branchTo _ _, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
        | .const _ :: _, .last _, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
        | .const _ :: _, .next _ _, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
        | .const _ :: _, .jump _, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
        | .const _ :: _, .callNext _ _, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
        | .const _ :: _, .ret, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
        | .const _ :: _, .pcAt _ _, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
        | .const _ :: _, .undefined, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
    | ret =>
      simp only [checkNode] at hcheck
      match a, hm, hcheck with
      | .ret :: a', hm, hcheck =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hcheck
        obtain ⟨hat, hlenm⟩ := hcheck
        cases hm with
        | @cons _ w _ S0 hw hm0 =>
          simp only [AVal.Matches] at hw
          subst w
          have hop : nd.start.context.code.getOp nd.start.pc = some (.jump .jump) := by
            rw [hcode]; exact getOp_of_jumpAt hat
          obtain ⟨r', hj, hpc', hst'⟩ := parentNext_jumpOp hop hpn
          obtain ⟨hpc, -, pb⟩ := jump_run (by rw [hs]; rfl) hj
          have hs' : nx.start.state.stack = S0 ++ base := by
            rw [← hst']; exact tail_stack' hs pb
          right
          refine ⟨List.mem_cons_self, nx, hnxMem, by rw [← hpc', hpc],
            ⟨S0, hs', by rw [← hlenm]; exact (FrameMatches.length hm0).symm⟩,
            .ret ρ hop hpn (by rw [← hst']; exact pb), fun x hx hxp => ?_⟩
          rw [hsp] at hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact absurd hxp hne
          · exact .inr hx
      | [], _, hcheck => simp only [Bool.false_eq_true] at hcheck
      | .const _ :: _, _, hcheck => simp only [Bool.false_eq_true] at hcheck
      | .unk :: _, _, hcheck => simp only [Bool.false_eq_true] at hcheck
    | pcAt _ f =>
      simp only [checkNode, Bool.and_eq_true, beq_iff_eq] at hcheck
      obtain ⟨⟨hat, rfl⟩, hrest⟩ := hcheck
      simp only [callOriginScanB, Bool.and_eq_true] at hscan
      have hop : nd.start.context.code.getOp nd.start.pc = some (.next (.plain .pc)) := by
        rw [hcode]; exact getOp_of_nextAt hat
      obtain ⟨hrun, hpc, hstep⟩ := parentNext_nextOp hop hpn
      have hstep' : NextOp.step ⟨nd.start.pc, nd.start.context, nd.start.state⟩ (.plain .pc) =
          .next nx.start.pc nx.start.state := by
        rcases hstep with h | ⟨c', p', h⟩
        · exact h
        · exact absurd h ofHalt_ne_spawn
      have hs' : nx.start.state.stack = nd.start.pc.toU256 :: S ++ base := by
        rw [pc_step_stack hstep', hs]; rfl
      have hpc0 : nx.start.pc = nd.start.pc + 1 := hpc
      rw [← hpc0] at hrest
      exact callOrigin_cons hsp hne (fun h => by simpa only [List.mem_cons, reduceCtorEq, false_or] using h)
        (fun h => .pcAt hop hrun.toNextOpRun hpn (step_of_next hop) (by rw [← hpc0]; exact hstep') h)
        (IH hcode' m _ f ρ (nd.start.pc.toU256 :: S) base hrest hs' (List.Forall₂.cons rfl hm)
          (by rw [hpc0]; exact hscan.2))
    | undefined =>
      simp only [checkNode, Option.isNone_iff_eq_none] at hcheck
      have hop : nd.start.context.code.getOp nd.start.pc = none := by rw [hcode]; exact hcheck
      rw [parentNext_undefined hop] at hpn
      cases hpn

/-- **The `callNext`-continuation origin theorem**: in any run of a frame entered at pc `0`, if
every entry of `K ∋ 0` passes `callOriginScanB` at `p` and `callSites`, then any spine node `x`
at `p` comes from a call node `call` in `callSites` whose callee entry `sub` has a certified
`SFunc.RunSpine` reaching `x`. -/
theorem spine_callNext_origin_callee {code : ByteArray} {c : Cert} (hc : Cert.check code c = true)
    {p : Nat} {callSites : List (Nat × Nat)} {K : List Nat}
    (hK : CallOriginClosed c p callSites K) (h0 : 0 ∈ K)
    {F x : Frame.Run.Node} (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = p) :
    CallOriginCalleeWitness c callSites F x := by
  match c, hc, hK with
  | (e, f) :: rest, hc, hK =>
    have hhead : e.pc = 0 ∧ e.frame = [] := by
      simp only [Cert.check, Bool.and_eq_true, beq_iff_eq] at hc
      exact hc.1
    have hchk := Cert.checked_of_check hc
    have hcg := hchk 0 e f rfl rfl
    have hsg := hK 0 h0 e f rfl rfl
    rw [hhead.1, hhead.2, ← hpc] at hcg hsg
    rcases callOrigin_prefix hchk hK _ F (Nat.lt_succ_self _) hcode e.rets [] f 0 [] F.start.state.stack
        hcg rfl .nil hsg with h | ⟨hret, -⟩
    · exact h x hx hxp
    · exact absurd hret List.not_mem_nil

theorem spine_callNext_origin {code : ByteArray} {c : Cert} (hc : Cert.check code c = true)
    {p : Nat} {callSites : List (Nat × Nat)} {K : List Nat}
    (hK : CallOriginClosed c p callSites K) (h0 : 0 ∈ K)
    {F x : Frame.Run.Node} (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = p) :
    CallOriginWitness c callSites F x := by
  obtain ⟨call, hcall, k, sub, g, hsite, hsub, hg, hrun,
    ⟨e, dest, he, hpcSub, hdest, hop, hpop, -⟩, hframe⟩ :=
      spine_callNext_origin_callee hc hK h0 hcode hpc hx hxp
  exact ⟨call, hcall, k, sub, g, hsite, hsub, hg, hrun,
    ⟨e, dest, he, hpcSub, hdest, hop, hpop⟩, hframe⟩

end Blanc.Lift

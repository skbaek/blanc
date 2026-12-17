import Blanc.Lift.Sound

/-!
# The lifting theorem for every frame: a certified run's spine, up to where the frame stopped

`lift_sound_spine` (`Blanc/Lift/Sound.lean`) gives `SFunc.RunSpine c F f none` only for a frame that
**stops** (`Stops`: it finishes or reverts). A frame that ends in an exceptional halt (out of gas,
an invalid operation, a stack overflow) or in a fault, or whose last step is a call whose
resumption fails, ends mid-tree: its spine is a prefix of a certified run, and it has no
`RunSpine`.

`SFunc.RunPrefix` is `RunSpine` with one more constructor, `cut`: a node with no continuation in
its frame (`parentNext = none`) running the operation the tree names at its head
(`SFunc.headOp`), wherever it lies in the tree. The end marker of a cut is `none`: the frame
stopped there, and no function returns. Every other constructor is `RunSpine`'s, with the same
name and the same arguments, so a walk written over `RunSpine` transfers by renaming the relation
and handling `cut` where the walk's own lemmas take a run apart.

* `SFunc.RunSpine.toPrefix`: a run of a stopping frame is a prefix run.
* `lift_prefix_spine` / `lift_prefix_node`: **the generic lift**. Every run of certified bytes from
  pc `0`, whatever its exit, is a prefix run of the certificate's entry tree. No `Stops`, and no
  `ProgMessageLaw` (`messageStackLaw_all` holds on every fork).
* `SFunc.RunPrefix.end_context`: a returned function resumes in its caller's context.

The recursion is `node_sound_spine`'s, with the frame's exit left free: at each step either the
node has a continuation (and the step facts are those `node_sound_spine` uses) or it is the
frame's last node, and the tree position is a `cut`. -/

namespace Blanc.Lift

open Jaune

/-- The operation a tree position runs first: what `checkNode` checks at its program counter. -/
def SFunc.headOp : SFunc → Option Op
  | .next n _ => some (.next n)
  | .pcAt _ _ => some (.next (.plain .pc))
  | .dest _ => some (.jump .jumpdest)
  | .branch .. => some (.jump .jumpi)
  | .branchTo .. => some (.jump .jumpi)
  | .jump _ => some (.jump .jump)
  | .callNext .. => some (.jump .jump)
  | .ret => some (.jump .jump)
  | .last l => some (.halt l)
  | .undefined => none

/-- **A prefix of a certified run**: `SFunc.RunSpine`, and a `cut` where the frame stopped. -/
inductive SFunc.RunPrefix (c : Cert) : Frame.Run.Node → SFunc → Option Frame.Run.Node → Prop
  | zero {nd nx : Frame.Run.Node} {f g : SFunc} {endN : Option Frame.Run.Node} (d : U256) :
      nd.start.context.code.getOp nd.start.pc = some (.jump .jumpi) →
      nd.parentNext = some nx →
      PopBurn [d, 0] nd.start.state nx.start.state →
      SFunc.RunPrefix c nx f endN →
      SFunc.RunPrefix c nd (.branch f g) endN
  | succ {nd nx : Frame.Run.Node} {f g : SFunc} {endN : Option Frame.Run.Node} (d w : U256) :
      w ≠ 0 →
      nd.start.context.code.getOp nd.start.pc = some (.jump .jumpi) →
      nd.parentNext = some nx →
      PopBurn [d, w] nd.start.state nx.start.state →
      SFunc.RunPrefix c nx g endN →
      SFunc.RunPrefix c nd (.branch f g) endN
  | toZero {nd nx : Frame.Run.Node} {f : SFunc} {k : Nat} {endN : Option Frame.Run.Node}
      (d : U256) :
      nd.start.context.code.getOp nd.start.pc = some (.jump .jumpi) →
      nd.parentNext = some nx →
      PopBurn [d, 0] nd.start.state nx.start.state →
      SFunc.RunPrefix c nx f endN →
      SFunc.RunPrefix c nd (.branchTo f k) endN
  | toSucc {nd nx : Frame.Run.Node} {f g : SFunc} {k : Nat} {endN : Option Frame.Run.Node}
      (d w : U256) :
      w ≠ 0 →
      c.prog[k]? = some g →
      nd.start.context.code.getOp nd.start.pc = some (.jump .jumpi) →
      nd.parentNext = some nx →
      PopBurn [d, w] nd.start.state nx.start.state →
      SFunc.RunPrefix c nx g endN →
      SFunc.RunPrefix c nd (.branchTo f k) endN
  | last {nd : Frame.Run.Node} {l : HaltOp} {ex : Frame.Exit} :
      HaltOp.At nd.start.context.code nd.start.pc l →
      HaltOp.step nd.start.context nd.start.state l = .ok ex →
      nd.parentNext = none →
      nd.exit = .ok ex →
      SFunc.RunPrefix c nd (.last l) none
  | next {nd nx : Frame.Run.Node} {n : NextOp} {f : SFunc} {endN : Option Frame.Run.Node} :
      NextOp.At nd.start.context.code nd.start.pc n →
      NextOp.Run nd.start.context nd.start.state n nx.start.state →
      nd.parentNext = some nx →
      step nd.start = .ok (NextOp.step nd.start n) →
      SFunc.RunPrefix c nx f endN →
      SFunc.RunPrefix c nd (.next n f) endN
  | dest {nd nx : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node} :
      nd.start.context.code.getOp nd.start.pc = some (.jump .jumpdest) →
      nd.parentNext = some nx →
      Burn nd.start.state nx.start.state →
      SFunc.RunPrefix c nx f endN →
      SFunc.RunPrefix c nd (.dest f) endN
  | jump {nd nx : Frame.Run.Node} {k : Nat} {f : SFunc} {endN : Option Frame.Run.Node}
      (d : U256) :
      c.prog[k]? = some f →
      nd.start.context.code.getOp nd.start.pc = some (.jump .jump) →
      nd.parentNext = some nx →
      PopBurn [d] nd.start.state nx.start.state →
      SFunc.RunPrefix c nx f endN →
      SFunc.RunPrefix c nd (.jump k) endN
  | ret {nd nx : Frame.Run.Node} (d : U256) :
      nd.start.context.code.getOp nd.start.pc = some (.jump .jump) →
      nd.parentNext = some nx →
      PopBurn [d] nd.start.state nx.start.state →
      SFunc.RunPrefix c nd .ret (some nx)
  | callHalt {nd nx : Frame.Run.Node} {k : Nat} {f g : SFunc} (d : U256) :
      c.prog[k]? = some g →
      nd.start.context.code.getOp nd.start.pc = some (.jump .jump) →
      nd.parentNext = some nx →
      PopBurn [d] nd.start.state nx.start.state →
      SFunc.RunPrefix c nx g none →
      SFunc.RunPrefix c nd (.callNext k f) none
  | callRet {nd nx mid : Frame.Run.Node} {k : Nat} {e : Entry} {f g : SFunc}
      {endN : Option Frame.Run.Node} (d : U256) :
      c.entries[k]? = some e →
      c.prog[k]? = some g →
      nd.start.context.code.getOp nd.start.pc = some (.jump .jump) →
      nd.parentNext = some nx →
      PopBurn [d] nd.start.state nx.start.state →
      SFunc.RunPrefix c nx g (some mid) →
      (∃ S1, S1.length = e.rets ∧ mid.start.state.stack = S1 ++ nx.start.state.stack.drop e.frame.length) →
      SFunc.RunPrefix c mid f endN →
      SFunc.RunPrefix c nd (.callNext k f) endN
  | pcAt {nd nx : Frame.Run.Node} {p : Nat} {f : SFunc} {endN : Option Frame.Run.Node} :
      NextOp.At nd.start.context.code nd.start.pc (.plain .pc) →
      NextOp.Run nd.start.context nd.start.state (.plain .pc) nx.start.state →
      nd.parentNext = some nx →
      step nd.start = .ok (NextOp.step nd.start (.plain .pc)) →
      NextOp.step ⟨p, nd.start.context, nd.start.state⟩ (.plain .pc) = .next (p + 1) nx.start.state →
      SFunc.RunPrefix c nx f endN →
      SFunc.RunPrefix c nd (.pcAt p f) endN
  /-- **The frame stopped here**: the node runs the tree's head operation and has no continuation
  in its frame (an exceptional halt, a fault, or a call whose resumption failed). -/
  | cut {nd : Frame.Run.Node} {f : SFunc} :
      nd.start.context.code.getOp nd.start.pc = f.headOp →
      nd.parentNext = none →
      SFunc.RunPrefix c nd f none

/-- Whole-frame prefix run from entry `0`. -/
def SProg.RunPrefix (c : Cert) (nd : Frame.Run.Node) : Prop :=
  ∃ f, c.prog[0]? = some f ∧ SFunc.RunPrefix c nd f none

/-- A run of a frame that stops is a prefix run. -/
theorem SFunc.RunSpine.toPrefix {c : Cert} {nd : Frame.Run.Node} {f : SFunc}
    {endN : Option Frame.Run.Node} (hs : SFunc.RunSpine c nd f endN) : SFunc.RunPrefix c nd f endN := by
  induction hs with
  | zero d hop hpn pb _ ih => exact .zero d hop hpn pb ih
  | succ d w hw hop hpn pb _ ih => exact .succ d w hw hop hpn pb ih
  | toZero d hop hpn pb _ ih => exact .toZero d hop hpn pb ih
  | toSucc d w hw hg hop hpn pb _ ih => exact .toSucc d w hw hg hop hpn pb ih
  | last hop hrun hpn hex => exact .last hop hrun hpn hex
  | next hop hrun hpn hstep _ ih => exact .next hop hrun hpn hstep ih
  | dest hop hpn hb _ ih => exact .dest hop hpn hb ih
  | jump d hg hop hpn pb _ ih => exact .jump d hg hop hpn pb ih
  | ret d hop hpn pb => exact .ret d hop hpn pb
  | callHalt d hg hop hpn pb _ ih => exact .callHalt d hg hop hpn pb ih
  | callRet d he hg hop hpn pb _ hstack _ ih1 ih2 => exact .callRet d he hg hop hpn pb ih1 hstack ih2
  | pcAt hop hrun hpn hstep hpc _ ih => exact .pcAt hop hrun hpn hstep hpc ih

/-- A whole-frame run of a frame that stops is a whole-frame prefix run. -/
theorem SProg.RunSpine.toPrefix {c : Cert} {nd : Frame.Run.Node} (hs : SProg.RunSpine c nd) :
    SProg.RunPrefix c nd := by
  obtain ⟨f, hf, run⟩ := hs
  exact ⟨f, hf, run.toPrefix⟩

/-- A function that returns resumes in its caller's frame. -/
theorem SFunc.RunPrefix.end_context {c : Cert} {nd mid : Frame.Run.Node} {f : SFunc}
    (hs : SFunc.RunPrefix c nd f (some mid)) :
    mid.start.context = nd.start.context ∧ mid.exit = nd.exit := by
  generalize hend : (some mid : Option Frame.Run.Node) = endN at hs
  induction hs generalizing mid with
  | zero _ _ hpn _ _ ih =>
    obtain ⟨hc, he⟩ := parentNext_context hpn
    obtain ⟨ihc, ihe⟩ := ih hend
    exact ⟨ihc.trans hc, ihe.trans he⟩
  | succ _ _ _ _ hpn _ _ ih =>
    obtain ⟨hc, he⟩ := parentNext_context hpn
    obtain ⟨ihc, ihe⟩ := ih hend
    exact ⟨ihc.trans hc, ihe.trans he⟩
  | toZero _ _ hpn _ _ ih =>
    obtain ⟨hc, he⟩ := parentNext_context hpn
    obtain ⟨ihc, ihe⟩ := ih hend
    exact ⟨ihc.trans hc, ihe.trans he⟩
  | toSucc _ _ _ _ _ hpn _ _ ih =>
    obtain ⟨hc, he⟩ := parentNext_context hpn
    obtain ⟨ihc, ihe⟩ := ih hend
    exact ⟨ihc.trans hc, ihe.trans he⟩
  | last => cases hend
  | next _ _ hpn _ _ ih =>
    obtain ⟨hc, he⟩ := parentNext_context hpn
    obtain ⟨ihc, ihe⟩ := ih hend
    exact ⟨ihc.trans hc, ihe.trans he⟩
  | dest _ hpn _ _ ih =>
    obtain ⟨hc, he⟩ := parentNext_context hpn
    obtain ⟨ihc, ihe⟩ := ih hend
    exact ⟨ihc.trans hc, ihe.trans he⟩
  | jump _ _ _ hpn _ _ ih =>
    obtain ⟨hc, he⟩ := parentNext_context hpn
    obtain ⟨ihc, ihe⟩ := ih hend
    exact ⟨ihc.trans hc, ihe.trans he⟩
  | ret _ _ hpn _ =>
    cases hend
    exact parentNext_context hpn
  | callHalt => cases hend
  | callRet _ _ _ _ hpn _ _ _ _ ih1 ih2 =>
    obtain ⟨hc, he⟩ := parentNext_context hpn
    obtain ⟨ihc1, ihe1⟩ := ih1 rfl
    obtain ⟨ihc2, ihe2⟩ := ih2 hend
    exact ⟨ihc2.trans (ihc1.trans hc), ihe2.trans (ihe1.trans he)⟩
  | pcAt _ _ hpn _ _ _ ih =>
    obtain ⟨hc, he⟩ := parentNext_context hpn
    obtain ⟨ihc, ihe⟩ := ih hend
    exact ⟨ihc.trans hc, ihe.trans he⟩
  | cut => cases hend

/-! ### One step of any run -/

/-- A run at a non-jump operation either ends at this node or takes the lifted step and goes on
with fewer own steps. -/
theorem prefix_of_nextOp {r : Frame.Running} {n : NextOp} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (hs : step r = .ok (NextOp.step r n)) :
    Frame.Run.Node.parentNext ⟨r, out, t⟩ = none ∨
    ∃ s', NodeRun r.context r.state n s' ∧
      (NextOp.step r n = .next (r.pc + n.size) s' ∨
        ∃ c p, NextOp.step r n = .spawn c p (r.pc + n.size)) ∧
      ∃ rest : Frame.Run ⟨r.pc + n.size, r.context, s'⟩ (.exit out),
        ownSteps rest < ownSteps t ∧
        Frame.Run.Node.parentNext ⟨r, out, t⟩ = some ⟨_, _, rest⟩ := by
  rcases r with ⟨pc0, ctx, st⟩
  cases t with
  | halt _ => exact .inl rfl
  | next h rest =>
    rw [hs] at h
    simp only [Except.ok.injEq] at h
    rcases nextOp_step_cases ⟨pc0, ctx, st⟩ n with ⟨s, h'⟩ | ⟨c, p, h'⟩ | ⟨e, s, h'⟩
    · rw [h'] at h
      cases h
      exact .inr ⟨_, .next pc0 h', .inl h', rest, by simp only [ownSteps, lt_add_iff_pos_right,
        zero_lt_one], rfl⟩
    · rw [h'] at h; cases h
    · rw [h'] at h; cases h
  | callDone h he hr rest =>
    rw [hs] at h
    simp only [Except.ok.injEq] at h
    rcases nextOp_step_cases ⟨pc0, ctx, st⟩ n with ⟨s, h'⟩ | ⟨c, p, h'⟩ | ⟨e, s, h'⟩
    · rw [h'] at h; cases h
    · rw [h'] at h
      cases h
      exact .inr ⟨_, .callDone pc0 h' he hr, .inr ⟨_, _, h'⟩, rest, by simp only [ownSteps,
        lt_add_iff_pos_right, zero_lt_one], rfl⟩
    · rw [h'] at h; cases h
  | callRan h he child hr rest =>
    rw [hs] at h
    simp only [Except.ok.injEq] at h
    rcases nextOp_step_cases ⟨pc0, ctx, st⟩ n with ⟨s, h'⟩ | ⟨c, p, h'⟩ | ⟨e, s, h'⟩
    · rw [h'] at h; cases h
    · rw [h'] at h
      cases h
      exact .inr ⟨_, .callRan pc0 h' he ⟨child⟩ hr, .inr ⟨_, _, h'⟩, rest, by simp only [ownSteps,
        lt_add_iff_pos_right, zero_lt_one], rfl⟩
    · rw [h'] at h; cases h
  | callDoneEnd _ _ _ => exact .inl rfl
  | callRanEnd _ _ _ _ => exact .inl rfl

/-- A run at a jump operation either ends at this node or jumps and goes on with fewer own
steps. -/
theorem prefix_of_jump {r : Frame.Running} {j : JumpOp} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (hs : step r = .ok (Step.ofJump (JumpOp.step r j))) :
    Frame.Run.Node.parentNext ⟨r, out, t⟩ = none ∨
    ∃ r', JumpOp.step r j = .ok r' ∧
      ∃ rest : Frame.Run ⟨r'.pc, r.context, r'.state⟩ (.exit out),
        ownSteps rest < ownSteps t ∧
        Frame.Run.Node.parentNext ⟨r, out, t⟩ = some ⟨_, _, rest⟩ := by
  cases t with
  | halt _ => exact .inl rfl
  | next h rest =>
    rw [hs] at h
    simp only [Except.ok.injEq] at h
    unfold Step.ofJump at h
    split at h
    · cases h
    · rename_i r' hj
      cases h
      exact .inr ⟨r', hj, rest, by simp only [ownSteps, lt_add_iff_pos_right, zero_lt_one], rfl⟩
  | callDone h =>
    rw [hs] at h; simp only [Except.ok.injEq] at h; unfold Step.ofJump at h; split at h <;> cases h
  | callRan h =>
    rw [hs] at h; simp only [Except.ok.injEq] at h; unfold Step.ofJump at h; split at h <;> cases h
  | callDoneEnd _ _ _ => exact .inl rfl
  | callRanEnd _ _ _ _ => exact .inl rfl

/-- A run at a halting operation ends at this node, with that operation's exit. -/
theorem prefix_of_halt {r : Frame.Running} {l : HaltOp} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (hs : step r = (HaltOp.step r.context r.state l).map Step.exit) :
    Frame.Run.Node.parentNext ⟨r, out, t⟩ = none ∧ out = HaltOp.step r.context r.state l := by
  cases t with
  | halt h =>
    refine ⟨rfl, ?_⟩
    rw [hs] at h
    cases hh : HaltOp.step r.context r.state l with
    | error e =>
      rw [hh] at h
      cases out with
      | error e' =>
        simp only [Except.map, Except.error.injEq] at h
        rw [h]
      | ok x => cases h
    | ok e =>
      rw [hh] at h
      cases out with
      | error e' => cases h
      | ok x =>
        simp only [Except.map, Except.ok.injEq, Step.exit.injEq] at h
        rw [h]
  | next h =>
    rw [hs] at h; cases hh : HaltOp.step r.context r.state l <;> rw [hh] at h <;> cases h
  | callDone h =>
    rw [hs] at h; cases hh : HaltOp.step r.context r.state l <;> rw [hh] at h <;> cases h
  | callRan h =>
    rw [hs] at h; cases hh : HaltOp.step r.context r.state l <;> rw [hh] at h <;> cases h
  | callDoneEnd h =>
    rw [hs] at h; cases hh : HaltOp.step r.context r.state l <;> rw [hh] at h <;> cases h
  | callRanEnd h =>
    rw [hs] at h; cases hh : HaltOp.step r.context r.state l <;> rw [hh] at h <;> cases h

/-- A run whose first step exits ends at this node. -/
theorem prefix_of_exit {r : Frame.Running} {e : Frame.Exit} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (hs : step r = .ok (.exit e)) :
    Frame.Run.Node.parentNext ⟨r, out, t⟩ = none := by
  cases t with
  | halt _ => rfl
  | next h => rw [hs] at h; cases h
  | callDone h => rw [hs] at h; cases h
  | callRan h => rw [hs] at h; cases h
  | callDoneEnd _ _ _ => rfl
  | callRanEnd _ _ _ _ => rfl

/-! ### The recursion -/

/-- The recursion invariant for `node_prefix_spine`: `NodeSpineClaim` with the exit left free. -/
def NodePrefixClaim (code : ByteArray) (c : Cert) {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) : Prop :=
  r.context.code = code →
  ∀ (m : Nat) (a : List AVal) (f : SFunc) (ρ : U256) (S base : List U256),
    checkNode code c.entries m r.pc a f = true →
    r.state.stack = S ++ base → FrameMatches ρ a S →
    SFunc.RunPrefix c ⟨r, out, t⟩ f none ∨
    (AVal.ret ∈ a ∧ ∃ (s' : Frame.State) (S' : List U256)
      (t' : Frame.Run ⟨ρ.toNat, r.context, s'⟩ (.exit out)),
      ownSteps t' < ownSteps t ∧
      SFunc.RunPrefix c ⟨r, out, t⟩ f (some ⟨⟨ρ.toNat, r.context, s'⟩, out, t'⟩) ∧
      s'.stack = S' ++ base ∧ S'.length = m)

private theorem popBurn_stack {xs : List U256} {s s' : Frame.State} (h : PopBurn xs s s') :
    s.stack = xs ++ s'.stack := h.machine.stack

private theorem burn_stack {s s' : Frame.State} (h : Burn s s') : s'.stack = s.stack :=
  h.machine.stack.symm

theorem node_prefix_spine {code : ByteArray} {c : Cert} (hc : Cert.Checked code c) :
    ∀ (N : Nat) {r : Frame.Running} {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out)),
      ownSteps t < N → NodePrefixClaim code c t
  | 0, _, _, _, hN => absurd hN (Nat.not_lt_zero _)
  | N + 1, r, out, t, hN => by
    have IH : ∀ {r' : Frame.Running} (t' : Frame.Run r' (.exit out)),
        ownSteps t' < ownSteps t → NodePrefixClaim code c t' :=
      fun t' h => node_prefix_spine hc N t' (by omega)
    intro hcode m a f ρ S base hcheck hs hm
    cases f with
    | next n f =>
      simp only [checkNode, Bool.and_eq_true] at hcheck
      obtain ⟨⟨hat, -⟩, hrest⟩ := hcheck
      cases ha : absNext n a with
      | none => rw [ha] at hrest; cases hrest
      | some a' =>
        rw [ha] at hrest
        have hop : NextOp.At r.context.code r.pc n := by
          show r.context.code.getOp r.pc = _; rw [hcode]; exact getOp_of_nextAt hat
        rcases prefix_of_nextOp t (step_of_next hop) with hpn | ⟨s', hrun, -, rest, hlt, hpn⟩
        · exact .inl (.cut hop hpn)
        obtain ⟨b, hb, hbr, S', hs', hm'⟩ :=
          nextFrames_sound (fun x _ => messageStackLaw_all _ x) ha hm hs hrun f
        rcases IH rest hlt hcode m b f ρ S' base (List.all_eq_true.mp hrest b hb) hs' hm' with h | ⟨hret, s'', S'', t', hlt', hr, hs'', hlen⟩
        · exact .inl (.next hop hrun.toNextOpRun hpn (step_of_next hop) h)
        · exact .inr ⟨hbr hret, s'', S'', t', by omega, .next hop hrun.toNextOpRun hpn (step_of_next hop) hr, hs'', hlen⟩
    | last l =>
      simp only [checkNode] at hcheck
      have hop : HaltOp.At r.context.code r.pc l := by
        show r.context.code.getOp r.pc = _; rw [hcode]; exact getOp_of_haltAt hcheck
      obtain ⟨hpn, hout⟩ := prefix_of_halt t (step_of_halt hop)
      cases hh : HaltOp.step r.context r.state l with
      | ok ex => exact .inl (.last hop hh hpn (hout.trans hh))
      | error _ => exact .inl (.cut hop hpn)
    | dest f =>
      simp only [checkNode, Bool.and_eq_true] at hcheck
      obtain ⟨hat, hrest⟩ := hcheck
      have hop : r.context.code.getOp r.pc = some (.jump .jumpdest) := by
        rw [hcode]; exact getOp_of_jumpAt hat
      rcases prefix_of_jump t (step_of_jumpOp hop) with hpn | ⟨r', hj, rest, hlt, hpn⟩
      · exact .inl (.cut hop hpn)
      obtain ⟨hpc, -, hb⟩ := jumpdest_run hj
      have hs' : r'.state.stack = S ++ base := by rw [burn_stack hb, hs]
      rw [← hpc] at hrest
      rcases IH rest hlt hcode m a f ρ S base hrest hs' hm with h | ⟨hret, s'', S'', t', hlt', hr, hs'', hlen⟩
      · exact .inl (.dest hop hpn hb h)
      · exact .inr ⟨hret, s'', S'', t', by omega, .dest hop hpn hb hr, hs'', hlen⟩
    | branch f g =>
      simp only [checkNode] at hcheck
      match a, hm, hcheck with
      | .const tv :: v :: a', hm, hcheck =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcheck
        obtain ⟨⟨hat, hf⟩, hg⟩ := hcheck
        cases hm with
        | @cons _ w1 _ S1 hw1 hm1 =>
          cases hm1 with
          | @cons _ w2 _ S0 hw2 hm0 =>
            simp only [AVal.Matches] at hw1
            subst w1
            have hop : r.context.code.getOp r.pc = some (.jump .jumpi) := by
              rw [hcode]; exact getOp_of_jumpAt hat
            rcases prefix_of_jump t (step_of_jumpOp hop) with hpn | ⟨r', hj, rest, hlt, hpn⟩
            · exact .inl (.cut hop hpn)
            obtain ⟨hpc, -, pb⟩ := jumpi_run (by rw [hs]; rfl) hj
            have hs' : r'.state.stack = S0 ++ base := by
              have := popBurn_stack pb
              rw [hs] at this
              simpa only [List.cons_append, List.nil_append, List.cons.injEq, true_and] using
                this.symm
            by_cases hw : w2 = 0
            · subst hw
              have hf' : checkNode code c.entries m (r.pc + 1) a' f = true := by
                rcases hf with h | h
                · cases v <;> simp_all only [AVal.jumps?, Bool.true_and, List.cons_append, ↓reduceIte, Option.some.injEq, bne_eq_false_iff_eq, AVal.Matches, bne_self_eq_false, Bool.false_eq_true, reduceCtorEq, false_or, ne_eq, not_true_eq_false]
                · exact h
              simp only [↓reduceIte] at hpc
              rw [← hpc] at hf'
              rcases IH rest hlt hcode m a' f ρ S0 base hf' hs' hm0 with h | ⟨hret, s'', S'', t', hlt', hr, hs'', hlen⟩
              · exact .inl (.zero tv hop hpn pb h)
              · exact .inr ⟨by simp only [List.mem_cons, reduceCtorEq, hret, or_true], s'', S'', t', by omega, .zero tv hop hpn pb hr, hs'', hlen⟩
            · have hg' : checkNode code c.entries m tv.toNat a' g = true := by
                rcases hg with h | h
                · cases v <;> simp_all only [AVal.jumps?, Bool.true_and, List.cons_append, ↓reduceIte, Option.some.injEq, bne_iff_ne, ne_eq, AVal.Matches, bne_eq_false_iff_eq, not_true_eq_false, reduceCtorEq, false_or]
                · exact h
              simp only [hw, ↓reduceIte] at hpc
              rw [← hpc] at hg'
              rcases IH rest hlt hcode m a' g ρ S0 base hg' hs' hm0 with h | ⟨hret, s'', S'', t', hlt', hr, hs'', hlen⟩
              · exact .inl (.succ tv w2 hw hop hpn pb h)
              · exact .inr ⟨by simp only [List.mem_cons, reduceCtorEq, hret, or_true], s'', S'', t', by omega, .succ tv w2 hw hop hpn pb hr, hs'', hlen⟩
      | [], _, hcheck => simp only [Bool.false_eq_true] at hcheck
      | [_], _, hcheck => simp only [Bool.false_eq_true] at hcheck
      | .ret :: _ :: _, _, hcheck => simp only [Bool.false_eq_true] at hcheck
      | .unk :: _ :: _, _, hcheck => simp only [Bool.false_eq_true] at hcheck
      | .nonzero :: _ :: _, _, hcheck => simp only [Bool.false_eq_true] at hcheck
    | branchTo f k =>
      simp only [checkNode] at hcheck
      cases hes : c.entries[k]? with
      | none => rw [hes] at hcheck; split at hcheck <;> simp_all only [reduceCtorEq, getElem?_eq_none_iff, not_lt, implies_true, Bool.false_eq_true]
      | some e =>
        rw [hes] at hcheck
        match a, hm, hcheck with
        | .const tv :: v :: a', hm, hcheck =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcheck
          obtain ⟨⟨hat, hto⟩, hf⟩ := hcheck
          cases hm with
          | @cons _ w1 _ S1 hw1 hm1 =>
            cases hm1 with
            | @cons _ w2 _ S0 hw2 hm0 =>
              simp only [AVal.Matches] at hw1
              subst w1
              have hop : r.context.code.getOp r.pc = some (.jump .jumpi) := by
                rw [hcode]; exact getOp_of_jumpAt hat
              rcases prefix_of_jump t (step_of_jumpOp hop) with hpn | ⟨r', hj, rest, hlt, hpn⟩
              · exact .inl (.cut hop hpn)
              obtain ⟨hpc, -, pb⟩ := jumpi_run (by rw [hs]; rfl) hj
              have hs' : r'.state.stack = S0 ++ base := by
                have := popBurn_stack pb
                rw [hs] at this
                simpa only [List.cons_append, List.nil_append, List.cons.injEq, true_and] using
                  this.symm
              by_cases hw : w2 = 0
              · subst hw
                have hf' : checkNode code c.entries m (r.pc + 1) a' f = true := by
                  rcases hf with h | h
                  · cases v <;> simp_all only [Bool.true_and, AVal.jumps?, List.cons_append, ↓reduceIte, AVal.Matches, bne_self_eq_false, Option.some.injEq, Bool.false_eq_true, reduceCtorEq, ne_eq, not_true_eq_false]
                  · exact h
                simp only [↓reduceIte] at hpc
                rw [← hpc] at hf'
                rcases IH rest hlt hcode m a' f ρ S0 base hf' hs' hm0 with h | ⟨hret, s'', S'', t', hlt', hr, hs'', hlen⟩
                · exact .inl (.toZero tv hop hpn pb h)
                · exact .inr ⟨by simp only [List.mem_cons, reduceCtorEq, hret, or_true], s'', S'', t', by omega, .toZero tv hop hpn pb hr, hs'', hlen⟩
              · obtain ⟨⟨hepc, herets⟩, hgoto⟩ := taken_succ hw2 hw hto
                simp only [hw, ↓reduceIte] at hpc
                obtain ⟨g, hg⟩ := cert_prog_of_entry c k e hes
                have hcg := hc k e g hes hg
                rw [herets, hepc, ← hpc] at hcg
                rcases IH rest hlt hcode m e.frame g ρ S0 base hcg hs'
                    (frameMatches_gotoCompat hgoto hm0) with h | ⟨hret, s'', S'', t', hlt', hr, hs'', hlen⟩
                · exact .inl (.toSucc tv w2 hw hg hop hpn pb h)
                · exact .inr ⟨by simp only [List.mem_cons, reduceCtorEq,
                  ret_mem_of_gotoCompat hgoto hret, or_true], s'', S'', t', by omega,
                    .toSucc tv w2 hw hg hop hpn pb hr, hs'', hlen⟩
        | [], _, hcheck => simp only [Bool.false_eq_true] at hcheck
        | [_], _, hcheck => simp only [Bool.false_eq_true] at hcheck
        | .ret :: _ :: _, _, hcheck => simp only [Bool.false_eq_true] at hcheck
        | .unk :: _ :: _, _, hcheck => simp only [Bool.false_eq_true] at hcheck
        | .nonzero :: _ :: _, _, hcheck => simp only [Bool.false_eq_true] at hcheck
    | jump k =>
      simp only [checkNode] at hcheck
      cases hes : c.entries[k]? with
      | none => rw [hes] at hcheck; split at hcheck <;> simp_all only [reduceCtorEq, getElem?_eq_none_iff, not_lt, implies_true, Bool.false_eq_true]
      | some e =>
        rw [hes] at hcheck
        match a, hm, hcheck with
        | .const tv :: a', hm, hcheck =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hcheck
          obtain ⟨⟨⟨hat, hepc⟩, herets⟩, hgoto⟩ := hcheck
          cases hm with
          | @cons _ w1 _ S0 hw1 hm0 =>
            simp only [AVal.Matches] at hw1
            subst w1
            have hop : r.context.code.getOp r.pc = some (.jump .jump) := by
              rw [hcode]; exact getOp_of_jumpAt hat
            rcases prefix_of_jump t (step_of_jumpOp hop) with hpn | ⟨r', hj, rest, hlt, hpn⟩
            · exact .inl (.cut hop hpn)
            obtain ⟨hpc, -, pb⟩ := jump_run (by rw [hs]; rfl) hj
            have hs' : r'.state.stack = S0 ++ base := by
              have := popBurn_stack pb
              rw [hs] at this
              simpa only [List.cons_append, List.nil_append, List.cons.injEq, true_and] using
                this.symm
            obtain ⟨g, hg⟩ := cert_prog_of_entry c k e hes
            have hcg := hc k e g hes hg
            rw [herets, hepc, ← hpc] at hcg
            rcases IH rest hlt hcode m e.frame g ρ S0 base hcg hs'
                (frameMatches_gotoCompat hgoto hm0) with h | ⟨hret, s'', S'', t', hlt', hr, hs'', hlen⟩
            · exact .inl (.jump tv hg hop hpn pb h)
            · exact .inr ⟨by simp only [List.mem_cons, reduceCtorEq,
              ret_mem_of_gotoCompat hgoto hret, or_true], s'', S'', t', by omega,
                .jump tv hg hop hpn pb hr, hs'', hlen⟩
        | [], _, hcheck => simp only [Bool.false_eq_true] at hcheck
        | .ret :: _, _, hcheck => simp only [Bool.false_eq_true] at hcheck
        | .unk :: _, _, hcheck => simp only [Bool.false_eq_true] at hcheck
        | .nonzero :: _, _, hcheck => simp only [Bool.false_eq_true] at hcheck
    | callNext k f =>
      simp only [checkNode] at hcheck
      cases hes : c.entries[k]? with
      | none => rw [hes] at hcheck; split at hcheck <;> simp_all only [reduceCtorEq, getElem?_eq_none_iff, not_lt, implies_true, Bool.false_eq_true]
      | some e =>
        rw [hes] at hcheck
        match a, f, hm, hcheck with
        | .const tv :: a', .dest f0, hm, hcheck =>
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcheck
          obtain ⟨⟨⟨hat, hepc⟩, hlenle⟩, hcall⟩ := hcheck
          cases hm with
          | @cons _ w1 _ S0 hw1 hm0 =>
            simp only [AVal.Matches] at hw1
            subst w1
            have hop : r.context.code.getOp r.pc = some (.jump .jump) := by
              rw [hcode]; exact getOp_of_jumpAt hat
            rcases prefix_of_jump t (step_of_jumpOp hop) with hpn | ⟨r', hj, rest, hlt, hpn⟩
            · exact .inl (.cut hop hpn)
            obtain ⟨hpc, -, pb⟩ := jump_run (by rw [hs]; rfl) hj
            have hs' : r'.state.stack = S0 ++ base := by
              have := popBurn_stack pb
              rw [hs] at this
              simpa only [List.cons_append, List.nil_append, List.cons.injEq, true_and] using
                this.symm
            obtain ⟨g, hg⟩ := cert_prog_of_entry c k e hes
            have hcg := hc k e g hes hg
            rw [hepc, ← hpc] at hcg
            cases hidx : e.frame.findIdx? (· == .ret) with
            | none =>
              rw [hidx] at hcall
              obtain ⟨sf, sr, rfl, hmf, -⟩ := frameMatches_callCompat hcall hm0
              rcases IH rest hlt hcode e.rets e.frame g 0 sf (sr ++ base) hcg
                  (by rw [hs']; simp only [List.append_assoc]) hmf with h | ⟨hret, -⟩
              · exact .inl (.callHalt tv hg hop hpn pb h)
              · exact absurd hret (ret_not_mem_of_findIdx_none hidx)
            | some i =>
              rw [hidx] at hcall
              dsimp only at hcall
              split at hcall
              · rename_i rr _
                simp only [Bool.and_eq_true] at hcall
                obtain ⟨hcc, hcont⟩ := hcall
                obtain ⟨sf, sr, hsfsr, hmf, hmr⟩ := frameMatches_callCompat hcc hm0
                rw [hsfsr] at hm0
                rcases IH rest hlt hcode e.rets e.frame g rr sf (sr ++ base) hcg
                    (by rw [hs', hsfsr]; simp only [List.append_assoc]) hmf with h | ⟨-, s1, S1, t1, hlt1, hr1, hs1, hlen1⟩
                · exact .inl (.callHalt tv hg hop hpn pb h)
                · have hm2 : FrameMatches ρ (List.replicate e.rets .unk ++ a'.drop e.frame.length)
                      (S1 ++ sr) := by
                    rw [← hlen1]
                    exact List.rel_append (frameMatches_unk_length S1) hmr
                  have hmidStack : s1.stack = S1 ++ r'.state.stack.drop e.frame.length := by
                    rw [hs1, hs', hsfsr, List.append_assoc, hmf.length, List.drop_left]
                  rcases IH t1 (by omega) hcode m _ (.dest f0) ρ (S1 ++ sr) base hcont
                      (by rw [hs1]; simp only [List.append_assoc]) hm2 with h | ⟨hret, s'', S'', t', hlt', hr, hs'', hlen⟩
                  · exact .inl (.callRet tv hes hg hop hpn pb hr1 ⟨S1, hlen1, hmidStack⟩ h)
                  · refine .inr ⟨?_, s'', S'', t', by omega, .callRet tv hes hg hop hpn pb hr1 ⟨S1, hlen1, hmidStack⟩ hr, hs'', hlen⟩
                    rcases List.mem_append.mp hret with h | h
                    · simp only [List.mem_replicate, ne_eq, reduceCtorEq, and_false] at h
                    · exact List.mem_cons_of_mem _ (List.mem_of_mem_drop h)
              · simp only [Bool.false_eq_true] at hcall
        | [], _, _, hcheck => simp only [Bool.false_eq_true] at hcheck
        | .ret :: _, _, _, hcheck => simp only [Bool.false_eq_true] at hcheck
        | .unk :: _, _, _, hcheck => simp only [Bool.false_eq_true] at hcheck
        | .nonzero :: _, _, _, hcheck => simp only [Bool.false_eq_true] at hcheck
        | .const _ :: _, .branch _ _, _, hcheck => simp only [Bool.false_eq_true] at hcheck
        | .const _ :: _, .branchTo _ _, _, hcheck => simp only [Bool.false_eq_true] at hcheck
        | .const _ :: _, .last _, _, hcheck => simp only [Bool.false_eq_true] at hcheck
        | .const _ :: _, .next _ _, _, hcheck => simp only [Bool.false_eq_true] at hcheck
        | .const _ :: _, .jump _, _, hcheck => simp only [Bool.false_eq_true] at hcheck
        | .const _ :: _, .callNext _ _, _, hcheck => simp only [Bool.false_eq_true] at hcheck
        | .const _ :: _, .ret, _, hcheck => simp only [Bool.false_eq_true] at hcheck
        | .const _ :: _, .pcAt _ _, _, hcheck => simp only [Bool.false_eq_true] at hcheck
        | .const _ :: _, .undefined, _, hcheck => simp only [Bool.false_eq_true] at hcheck
    | ret =>
      simp only [checkNode] at hcheck
      match a, hm, hcheck with
      | .ret :: a', hm, hcheck =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hcheck
        obtain ⟨hat, hlen⟩ := hcheck
        cases hm with
        | @cons _ w _ S0 hw hm0 =>
          simp only [AVal.Matches] at hw
          subst w
          have hop : r.context.code.getOp r.pc = some (.jump .jump) := by
            rw [hcode]; exact getOp_of_jumpAt hat
          rcases prefix_of_jump t (step_of_jumpOp hop) with hpn | ⟨r', hj, rest, hlt, hpn⟩
          · exact .inl (.cut hop hpn)
          obtain ⟨hpc, -, pb⟩ := jump_run (by rw [hs]; rfl) hj
          rcases r' with ⟨pc', ctx', st'⟩
          simp only at hpc pb rest hlt hpn
          subst hpc
          have hs' : st'.stack = S0 ++ base := by
            have := popBurn_stack pb
            rw [hs] at this
            simpa only [List.cons_append, List.nil_append, List.cons.injEq, true_and] using
              this.symm
          refine .inr ⟨List.mem_cons_self, st', S0, rest, hlt, .ret ρ hop hpn pb, hs', ?_⟩
          rw [← hlen]; exact (FrameMatches.length hm0).symm
      | [], _, hcheck => simp only [Bool.false_eq_true] at hcheck
      | .const _ :: _, _, hcheck => simp only [Bool.false_eq_true] at hcheck
      | .unk :: _, _, hcheck => simp only [Bool.false_eq_true] at hcheck
      | .nonzero :: _, _, hcheck => simp only [Bool.false_eq_true] at hcheck
    | pcAt p f =>
      simp only [checkNode, Bool.and_eq_true, beq_iff_eq] at hcheck
      obtain ⟨⟨hat, rfl⟩, hrest⟩ := hcheck
      have hop : NextOp.At r.context.code r.pc (.plain .pc) := by
        show r.context.code.getOp r.pc = _; rw [hcode]; exact getOp_of_nextAt hat
      rcases prefix_of_nextOp t (step_of_next hop) with hpn | ⟨s', hrun, hstep, rest, hlt, hpn⟩
      · exact .inl (.cut hop hpn)
      have hstep' : NextOp.step ⟨r.pc, r.context, r.state⟩ (.plain .pc) = .next (r.pc + 1) s' := by
        rcases hstep with h | ⟨c', p', h⟩
        · exact h
        · exact absurd h ofHalt_ne_spawn
      have hs' : s'.stack = r.pc.toU256 :: S ++ base := by rw [pc_step_stack hstep', hs]; rfl
      rcases IH rest hlt hcode m _ f ρ (r.pc.toU256 :: S) base hrest hs'
          (List.Forall₂.cons rfl hm) with h | ⟨hret, s'', S'', t', hlt', hr, hs'', hlen⟩
      · exact .inl (.pcAt hop hrun.toNextOpRun hpn (step_of_next hop) hstep' h)
      · refine .inr ⟨?_, s'', S'', t', by omega, .pcAt hop hrun.toNextOpRun hpn (step_of_next hop) hstep' hr, hs'', hlen⟩
        simpa only [List.mem_cons, reduceCtorEq, false_or] using hret
    | undefined =>
      simp only [checkNode, Option.isNone_iff_eq_none] at hcheck
      have hnone : r.context.code.getOp r.pc = none := by rw [hcode]; exact hcheck
      exact .inl (.cut hnone (prefix_of_exit t (step_of_getOp_none hnone)))

/-! ### The lifting theorem for every frame -/

/-- **The generic prefix lift.** A run `t` of certified bytes from pc `0`, whatever its exit
(finished, reverted, exceptionally halted, faulted, or ended by a call whose resumption failed),
is a prefix run of the certificate's entry tree: `SFunc.RunSpine` up to the node where the frame
stopped, marked there by `cut`. On every fork, with any initial stack. -/
theorem lift_prefix_spine {code : ByteArray} {c : Cert} (hc : Cert.check code c = true)
    {r : Frame.Running} {out : Except Fault Frame.Exit} (hcode : r.context.code = code)
    (hpc : r.pc = 0) (t : Frame.Run r (.exit out)) :
    SProg.RunPrefix c ⟨r, out, t⟩ := by
  cases c with
  | nil => simp only [Cert.check, List.all_nil, Bool.and_true, Bool.false_eq_true] at hc
  | cons p c' =>
    rcases p with ⟨e, f⟩
    have hstart : e.pc = 0 ∧ e.frame = [] := by
      simp only [Cert.check, Bool.and_eq_true, beq_iff_eq, List.beq_nil_eq,
        List.isEmpty_iff] at hc
      exact hc.1
    have hck := Cert.checked_of_check hc 0 e f rfl rfl
    rw [hstart.1, hstart.2, ← hpc] at hck
    rcases node_prefix_spine (Cert.checked_of_check hc) (ownSteps t + 1) t (by omega)
        hcode e.rets [] f 0 [] r.state.stack hck rfl .nil with h | ⟨hret, -⟩
    · exact ⟨f, rfl, h⟩
    · simp only [List.not_mem_nil] at hret

/-- `lift_prefix_spine` for a frame node: every frame of certified bytes entered at pc `0`. -/
theorem lift_prefix_node {code : ByteArray} {c : Cert} (hc : Cert.check code c = true)
    {F : Frame.Run.Node} (hcode : F.start.context.code = code) (hpc : F.start.pc = 0) :
    SProg.RunPrefix c F := by
  rcases F with ⟨r, out, t⟩
  exact lift_prefix_spine hc hcode hpc t

end Blanc.Lift

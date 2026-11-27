import Blanc.Lift.Sound
import Jaune.FrameRun.EnteredRoots
import Jaune.FrameRun.CallsHistory
import Jaune.FrameRun.Adequacy

/-!
# The lifted program at a frame of a kept history

The seam with Jaune's frame runs. `lift_sound` is stated over one `Frame.Run`; a statement about
deployed code is about the frames of a chain's history. Jaune's kept histories
(`KeptHistory`, `FrameRun/Facts.lean`) list every top-level root of every block, each with its
complete ordered frame run, and every frame start of a root's run is entered at pc `0`
(`KeptHistory.frames_entered`). So any frame of a kept history that runs certified code and stops
is a run of the certified program, on every fork, with no premise about how the frame was
reached; and the frame is the root's own or the run of one of the history's calls
(`Frame.Run.frames_eq_calls`, `KeptHistory.mem_calls`), so a theorem about the lifted program
is a theorem about that call.
-/

namespace Blanc.Lift

open Jaune

/-- **A lifted step is a step of the root run, and a lifted call step is one of its calls.**
A step located in `T` either went on in place, or opened a child: then it is the site of one of
`T`'s calls (`Frame.Run.calls`), whose caller runs in `ctx` from `s` with the instruction `n`,
whose child is the frame the step opened, and whose result is what the caller resumed from to
reach `s'`. The call's `ran` is the child frame's own run, when it ran code. -/
theorem StepIn.next_or_call {T : Frame.Run.Node} {ctx : CallContext} {s s' : Frame.State}
    {n : NextOp} (h : StepIn T ctx s n s') :
    (∃ pc pc', NextOp.step ⟨pc, ctx, s⟩ n = .next pc' s') ∨
      ∃ c ∈ Frame.Run.calls T.run, c.site.node.start.context = ctx ∧
        c.site.node.start.state = s ∧
        ∃ pending pc', NextOp.step c.site.node.start n = .spawn c.child pending pc' ∧
          resumeCaller ctx.block.rules c.child pending c.result = .ok s' := by
  obtain ⟨-, nd, ⟨v, hv, rfl⟩, hctx, hs, hstep, nx, hpn, hnx⟩ := h
  obtain ⟨⟨st, out, run⟩, path, kept, fs, enc⟩ := v
  simp only at hctx hs hstep hpn
  rcases st with ⟨pc0, ctx0, s0⟩
  simp only at hctx hs
  subst hctx hs
  cases run with
  | halt h => simp only [Frame.Run.Node.parentNext, reduceCtorEq] at hpn
  | next h rest =>
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at hpn
    subst hpn
    simp only at hnx
    subst hnx
    rw [hstep] at h
    exact .inl ⟨pc0, _, Except.ok.inj h⟩
  | @callDone _ child pending pc result state _ h he hr rest =>
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at hpn
    subst hpn
    simp only at hnx
    subst hnx
    obtain ⟨c, hc, hsite, hchild⟩ := Frame.Run.calls_of_visit_spawn hv h
    refine .inr ⟨c, hc, by rw [hsite], by rw [hsite], pending, pc, ?_, ?_⟩
    · rw [hsite, hchild, ← Except.ok.inj (hstep.symm.trans h)]
    · obtain ⟨-, hval⟩ := Frame.Run.calls_valid hc
      rw [hchild] at hval ⊢
      cases hran : c.ran with
      | none =>
        rw [hran] at hval
        have : result = c.result := by
          have := he.symm.trans hval
          injection this
        rw [← this]
        exact hr
      | some nd =>
        rw [hran] at hval
        rw [he] at hval
        cases hval.1
  | @callRan _ child pending pc cr raw state _ h he childRun hr rest =>
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at hpn
    subst hpn
    simp only at hnx
    subst hnx
    obtain ⟨c, hc, hsite, hchild⟩ := Frame.Run.calls_of_visit_spawn hv h
    refine .inr ⟨c, hc, by rw [hsite], by rw [hsite], pending, pc, ?_, ?_⟩
    · rw [hsite, hchild, ← Except.ok.inj (hstep.symm.trans h)]
    · obtain ⟨-, hval⟩ := Frame.Run.calls_valid hc
      rw [hchild] at hval ⊢
      cases hran : c.ran with
      | none =>
        rw [hran] at hval
        rw [he] at hval
        cases hval
      | some nd =>
        rw [hran] at hval
        obtain ⟨hen, hres⟩ := hval
        obtain ⟨st', ex', run'⟩ := nd
        rw [he] at hen
        injection hen with hcr
        subst hcr
        have hraw : raw = ex' := Frame.Run.exit_unique childRun run'
        subst hraw
        rw [hres]
        exact hr
  | callDoneEnd h he hr => simp only [Frame.Run.Node.parentNext, reduceCtorEq] at hpn
  | callRanEnd h he child hr => simp only [Frame.Run.Node.parentNext, reduceCtorEq] at hpn

/-- A frame of a run is one of its visits. -/
theorem VisitOf.of_frames {T n : Frame.Run.Node} (hn : n ∈ Frame.Run.frames T.run) :
    VisitOf T n := by
  simp only [Frame.Run.frames, List.mem_map, List.mem_filter] at hn
  obtain ⟨v, ⟨hv, -⟩, rfl⟩ := hn
  exact ⟨v, hv, rfl⟩

/-- **A frame of a kept history running certified code is a run of the certified program, with
every lifted step located in its root's run.** Any frame of any root of any block, at any depth,
that runs certified code and stops. -/
theorem kept_frame_lift_in {cfg : ChainConfig} {start post : BlockChain}
    {blocks : List KeptBlock} (history : KeptHistory cfg start blocks post) {block : KeptBlock}
    (hb : block ∈ blocks) {root : Root} (hr : root ∈ block.run.roots) {n : Frame.Run.Node}
    (hn : n ∈ Frame.Run.frames root.run)
    {code : ByteArray} {c : Cert} (hc : Cert.check code c = true)
    (hlaw : ProgMessageLaw n.start.context.block.rules c.prog)
    (hcode : n.start.context.code = code) {ex : Frame.Exit} (hex : n.exit = .ok ex)
    (hstops : Stops ex) :
    SProg.RunP (StepIn ⟨root.running, root.outcome, root.run⟩) c.prog n.start.context
      n.start.state ex := by
  have entered := KeptHistory.frames_entered history hb hr hn
  have hloc : VisitOf ⟨root.running, root.outcome, root.run⟩ n := VisitOf.of_frames hn
  rcases n with ⟨st, out, t⟩
  simp only at hex hcode entered hloc hlaw ⊢
  subst hex
  exact lift_sound_in hc hlaw hcode entered.pc hstops t hloc

/-- **A lifted call step of a kept history is one of the history's calls**, with the child frame
it opened and the result its caller resumed from. -/
theorem StepIn.kept_call {blocks : List KeptBlock} {block : KeptBlock} (hb : block ∈ blocks)
    {root : Root} (hr : root ∈ block.run.roots) {ctx : CallContext} {s s' : Frame.State}
    {n : NextOp} (h : StepIn ⟨root.running, root.outcome, root.run⟩ ctx s n s') :
    (∃ pc pc', NextOp.step ⟨pc, ctx, s⟩ n = .next pc' s') ∨
      ∃ call ∈ KeptHistory.calls blocks, call.site.node.start.context = ctx ∧
        call.site.node.start.state = s ∧
        ∃ pending pc', NextOp.step call.site.node.start n = .spawn call.child pending pc' ∧
          resumeCaller ctx.block.rules call.child pending call.result = .ok s' := by
  rcases h.next_or_call with h | ⟨call, hc, rest⟩
  · exact .inl h
  · exact .inr ⟨call, KeptHistory.mem_calls.mpr ⟨block, hb, root, hr, hc⟩, rest⟩

/-- **A frame of a kept history running certified code is a run of the certified program**, and
it is the history's root frame or the run of one of the history's calls. -/
theorem kept_frame_lift {cfg : ChainConfig} {start post : BlockChain} {blocks : List KeptBlock}
    (history : KeptHistory cfg start blocks post) {block : KeptBlock} (hb : block ∈ blocks)
    {root : Root} (hr : root ∈ block.run.roots) {n : Frame.Run.Node}
    (hn : n ∈ Frame.Run.frames root.run)
    {code : ByteArray} {c : Cert} (hc : Cert.check code c = true)
    (hlaw : ProgMessageLaw n.start.context.block.rules c.prog)
    (hcode : n.start.context.code = code) {ex : Frame.Exit} (hex : n.exit = .ok ex)
    (hstops : Stops ex) :
    SProg.Run c.prog n.start.context n.start.state ex ∧
      (n = ⟨root.running, root.outcome, root.run⟩ ∨
        ∃ call ∈ KeptHistory.calls blocks, call.ran = some n) := by
  refine ⟨(kept_frame_lift_in history hb hr hn hc hlaw hcode hex hstops).mono StepIn.run, ?_⟩
  rw [Frame.Run.frames_eq_calls] at hn
  rcases List.mem_cons.mp hn with h | h
  · exact .inl h
  · obtain ⟨call, hcall, hran⟩ := List.mem_filterMap.mp h
    exact .inr ⟨call, KeptHistory.mem_calls.mpr ⟨block, hb, root, hr, hcall⟩, hran⟩

end Blanc.Lift

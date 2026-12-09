import Blanc.Chain.CodeHistoryInterior

/-! The raw and settled markers of a root, and a cut anywhere in its point list. -/

namespace Blanc.Chain

open Jaune Blanc.Lift

variable {a : Address} {code : ByteArray}

variable [SteadyCode code]

def rawPoint (b : Nat) (root : TopLevel.Execution) : Point :=
  { world := (exitWorld? root.outcome).getD root.running.state.world, block := b,
    kept := Frame.settlementCommits root.frame root.outcome,
    deleting := ((exitState? root.outcome).map selfDestructsOf).getD [] }

def settledPoint (b : Nat) (root : TopLevel.Execution) : Point :=
  { world := settledWorld root, block := b,
    restored := !Frame.settlementCommits root.frame root.outcome, deleting := settledDeleting root }

theorem rootPoints_eq (b : Nat) (root : TopLevel.Execution) :
    rootPoints b root =
      eventPoints b (Frame.settlementCommits root.frame root.outcome) [] root.run.events ++
        [rawPoint b root, settledPoint b root] := rfl

omit [SteadyCode code] in
/-- An observation with no visit needs only the stored code assertion. -/
theorem pointCode_of_noVisit {pt : Point} (hv : pt.visit = none)
    (hc : pt.world.state.getCode a = code) : PointCode a code pt :=
  ⟨hc, fun _ h => by rw [hv] at h; cases h⟩

omit [SteadyCode code] in
private theorem root_marker_code (b : Nat) (root : TopLevel.Execution)
    (hn : root.frame.message.context.block.rules.stateGas = none)
    (hcommit : Frame.settlementCommits root.frame root.outcome = true)
    (hdep : root.frame.message.kind = .call ∨ root.frame.message.context.recipient ≠ a)
    (hraw : RawCode a code root.outcome) :
    CodePoints a code [rawPoint b root, settledPoint b root] ∧
      (settledWorld root).state.getCode a = code ∧
      a ∉ settledDeleting root := by
  obtain ⟨bytes, gas, meter, world, sub, trail, hs⟩ := Frame.settlementCommits_iff.mp hcommit
  change root.settled = _ at hs
  obtain ⟨e, he, hsettle⟩ := Except.bind_eq_ok hs
  obtain ⟨hcode, hdel⟩ := hraw e he
  have hw : (settledWorld root).state.getCode a = code := by
    unfold settledWorld
    rw [hs]
    exact ((settle_world hsettle).2 a hdep).code.trans hcode
  have hd : a ∉ settledDeleting root := by
    unfold settledDeleting
    rw [hs]
    change a ∉ sub.selfDestructs.toList
    rw [Std.HashSet.mem_toList, settle_success_deletions hn hsettle]
    exact hdel
  have hpoint : (rawPoint b root).world.state.getCode a = code := by
    unfold rawPoint
    dsimp only
    rw [he]
    cases e <;> exact hcode
  exact ⟨codePoints_cons (pointCode_of_noVisit rfl hpoint)
    (codePoints_cons (pointCode_of_noVisit rfl hw) (fun _ h => nomatch h)), hw, hd⟩

/-- Starting from a coded, quiet point of the root's event list or raw/settled markers, its
remaining points and returned world have the code at `a`. The raw-marker case uses the fact that a
creation has no code at its own address until its deposit. -/
theorem root_quiet_code_suffix (b : Nat) (root : TopLevel.Execution)
    (hctx : root.running.context = root.frame.message.context)
    (hn : root.running.context.block.rules.stateGas = none)
    (creation : root.frame.message.kind = .create → ∀ e, root.outcome = .ok e →
      (e.state.world.state.getCode root.frame.message.context.recipient).size = 0)
    {i : Nat} {pt : Point} (hi : (rootPoints b root)[i]? = some pt)
    (hq : Quiet a pt) (hc : pt.world.state.getCode a = code) :
    CodePoints a code ((rootPoints b root).drop i) ∧
      (settledWorld root).state.getCode a = code ∧
      a ∉ settledDeleting root := by
  have hfn : root.frame.message.context.block.rules.stateGas = none := hctx ▸ hn
  rw [rootPoints_eq] at hi ⊢
  rcases drop_at_append hi with ⟨hi', hd⟩ | ⟨hi', hd⟩
  · obtain ⟨hcommit, hcontexts, _, hraw, hpts⟩ :=
      frame_quiet_code_suffix root.run hn b (Frame.settlementCommits root.frame root.outcome)
        [] [] true true [] 0 (fun h => Frame.raw_commits_of_settlementCommits h) hi' hq hc
    have hdep : root.frame.message.kind = .call ∨ root.frame.message.context.recipient ≠ a :=
      .inr (by rw [← hctx]; exact hcontexts _ List.mem_cons_self)
    obtain ⟨hmarks, hw, hdel⟩ := root_marker_code b root hfn hcommit hdep hraw
    rw [hd]
    exact ⟨codePoints_append hpts hmarks, hw, hdel⟩
  · rw [hd]
    generalize hj : i - (eventPoints b (Frame.settlementCommits root.frame root.outcome) [] root.run.events).length = j at hi' ⊢
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi'
      subst pt
      have hcommit : Frame.settlementCommits root.frame root.outcome = true := hq.1
      obtain ⟨bytes, gas, meter, world, sub, trail, hs⟩ := Frame.settlementCommits_iff.mp hcommit
      obtain ⟨e, he, _⟩ := Except.bind_eq_ok hs
      have hc' : e.state.world.state.getCode a = code := by
        unfold rawPoint at hc
        dsimp only at hc
        rw [he] at hc
        cases e <;> exact hc
      have hd' : a ∉ e.state.selfDestructs := by
        have ht := hq.2.2
        unfold rawPoint at ht
        dsimp only at ht
        rw [he] at ht
        cases e <;> exact fun h => ht (Std.HashSet.mem_toList.mpr h)
      have hdep : root.frame.message.kind = .call ∨ root.frame.message.context.recipient ≠ a := by
        cases hk : root.frame.message.kind with
        | call => exact .inl rfl
        | create =>
          refine .inr fun ha => (SteadyCode.size_ne (code := code)) ?_
          have hzero := creation hk e he
          rwa [ha, hc'] at hzero
      exact root_marker_code b root hfn hcommit hdep
        (fun e' he' => (Except.ok.inj (he.symm.trans he')) ▸ ⟨hc', hd'⟩)
    | succ j =>
      cases j with
      | zero =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi'
        subst pt
        exact ⟨codePoints_cons (pointCode_of_noVisit rfl hc) (fun _ h => nomatch h),
          hc, hq.2.2⟩
      | succ j => simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at hi'

end Blanc.Chain

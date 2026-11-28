import Blanc.Chain.CodeHistoryTopCut
import Blanc.Chain.CodeHistoryEffects
import Blanc.Uniswap.V4.Proof.OwedCodeRootCut

/-! From a native message's input, checkpoint, or quiet recorded point to its actual settlement. -/

namespace Blanc.V4.Proof.Owed

open Jaune Blanc.Chain Blanc.Lift

private theorem accepted_top_frame {input : TopLevel.Input} {f : Frame} {refund : Nat} {top : Frame.TopRun}
    (h : TopLevel.run input = .ok (.frame f refund top)) :
    TopLevel.prepare input = .ok (.frame f.message f.checkpoint refund) ∧ f.runTopWithRoot = .ok top := by
  unfold TopLevel.run at h
  obtain ⟨prep, hp, h⟩ := Except.bind_eq_ok h
  cases prep with
  | refused => cases h
  | frame m cp auth =>
    change Except.map (TopLevel.Run.frame ⟨m, cp⟩ auth) (Frame.mk m cp).runTopWithRoot = _ at h
    obtain ⟨value, hv, h⟩ := map_ok_source h
    cases h
    exact ⟨hp, hv⟩

private theorem frameEffects_noStateGas {input : TopLevel.Input} {f : Frame} {refund : Nat}
    {top : Frame.TopRun} {world : World} {dels : List Address}
    (hn : input.message.context.block.rules.stateGas = none)
    (hw : resultWorld f top.result = world)
    (hd : (match top.result with
      | .success _ _ _ _ sub _ => sub.selfDestructs.toList
      | _ => []) = dels) :
    ((TopLevel.Run.frame f refund top).settlement input).state = world.state ∧
      ((TopLevel.Run.frame f refund top).settlement input).accountsToDelete.toList = dels := by
  cases hr : top.result <;>
    simp only [TopLevel.Run.settlement, resultWorld, hn, hr, Option.map_none, Option.getD_none,
      Std.HashSet.toList_emptyWithCapacity] at hw hd ⊢ <;>
    exact ⟨congrArg World.state hw, hd⟩

private theorem rootEffects_noStateGas {input : TopLevel.Input} {f : Frame} {refund : Nat}
    {top : Frame.TopRun} {r : Frame.Running}
    (hn : input.message.context.block.rules.stateGas = none)
    (h : (Root.ofEntry f r).settled = .ok top.result) :
    ((TopLevel.Run.frame f refund top).settlement input).state = (settledWorld (Root.ofEntry f r)).state ∧
      ((TopLevel.Run.frame f refund top).settlement input).accountsToDelete.toList =
        settledDeleting (Root.ofEntry f r) := by
  unfold settledWorld settledDeleting
  rw [h]
  apply frameEffects_noStateGas hn <;> cases top.result <;> rfl

private theorem atEntry_code_after_checkpoint {input : TopLevel.Input} {f : Frame} {refund : Nat}
    {top : Frame.TopRun}
    (hn : input.message.context.block.rules.stateGas = none)
    (hin : InputCodeOK input) (hinit : manager ∉ input.checkpoint.selfDestructs)
    (hc : f.checkpoint.world.state.getCode manager = managerCode)
    (hp : TopLevel.prepare input = .ok (.frame f.message f.checkpoint refund))
    (htop : f.runTopWithRoot = .ok top) (hr : top.root = none) :
    (resultWorld f top.result).state.getCode manager = managerCode ∧
      manager ∉ ((TopLevel.Run.frame f refund top).settlement input).accountsToDelete := by
  obtain ⟨_, hdep⟩ := prepare_checkpoint_code hn hin managerCode_size_ne managerCode_not_designator hc hp
  have hfn : f.message.context.block.rules.stateGas = none := by
    rw [prepare_checkpoint_block hn hp]; exact hn
  have hcheck := prepare_deletions_noStateGas hn hp
  have hentry := Frame.runTopWithRoot_root htop
  rw [hr] at hentry
  cases he : enterWith f f.checkpoint with
  | run r => rw [he] at hentry; cases hentry
  | done res =>
    unfold Frame.runTopWithRoot at htop
    rw [he] at htop
    obtain ⟨fin, hf, htop⟩ := map_ok_source htop
    cases htop
    cases fin with
    | halt | revert => exact ⟨hc, by simp only [TopLevel.Run.settlement, hn]; exact Std.HashSet.not_mem_emptyWithCapacity⟩
    | success out gas meter w sub trail =>
      rw [hf] at he
      have hdel := enterWith_done_success_deletions hfn he
      refine ⟨enterWith_done_code managerCode_size_ne hc hdep he, ?_⟩
      simp only [TopLevel.Run.settlement, hn]
      change manager ∉ sub.selfDestructs
      rw [hdel, hcheck]
      exact hinit

/-- From a message's prepared checkpoint carrying manager code, its whole top-level trace and
its actual settlement carry manager code, and the reported deletion set excludes the manager. -/
theorem top_frame_manager_from_checkpoint {input : TopLevel.Input} {f : Frame}
    {refund : Nat} {top : Frame.TopRun} (b : Nat)
    (hn : input.message.context.block.rules.stateGas = none)
    (hin : InputCodeOK input) (hinit : manager ∉ input.checkpoint.selfDestructs)
    (hc : f.checkpoint.world.state.getCode manager = managerCode)
    (h : TopLevel.run input = .ok (.frame f refund top)) :
    ManagerCodePoints (topPoints b (.frame f refund top)) ∧
      ((TopLevel.Run.frame f refund top).settlement input).state.getCode manager = managerCode ∧
      manager ∉ ((TopLevel.Run.frame f refund top).settlement input).accountsToDelete := by
  obtain ⟨hp, htop⟩ := accepted_top_frame h
  have hprefix := pointManagerCode_of_noVisit (pt := {world := f.checkpoint.world, block := b}) rfl hc
  cases hr : top.root with
  | none =>
    obtain ⟨hw, hd⟩ := atEntry_code_after_checkpoint hn hin hinit hc hp htop hr
    refine ⟨?_, ?_, hd⟩
    · simp only [topPoints, hr]
      exact managerCodePoints_cons hprefix
        (managerCodePoints_cons (pointManagerCode_of_noVisit rfl hw) (fun _ h => nomatch h))
    · have he := (frameEffects_noStateGas (f := f) (refund := refund) (top := top) hn rfl rfl).1
      rw [he]
      exact hw
  | some running =>
    let root := Root.ofEntry f running
    have hr' : (TopLevel.Run.frame f refund top).enteredRoot = some root := by
      simp only [TopLevel.Run.enteredRoot, hr, Option.map_some, root]
    obtain ⟨_, he⟩ := topLevel_root_prepared h hr'
    obtain ⟨hctx, hnf⟩ := topLevel_root_context hn h hr'
    obtain ⟨hm, hdep⟩ := prepare_checkpoint_code hn hin managerCode_size_ne managerCode_not_designator hc hp
    have hexec : root.running.context.recipient = manager → root.running.context.code = managerCode := by
      rw [hctx]
      exact hm
    have hcode : RootCodeAt root manager managerCode :=
      ⟨hc, enterWith_keeps_code managerCode_size_ne hc hdep he, hexec, hdep,
        (Frame.enterWith_run he).1, hnf⟩
    have hdeletions : manager ∉ root.running.state.selfDestructs := by
      change manager ∉ root.running.state.substate.selfDestructs
      rw [enterWith_selfDestructs he]
      change manager ∉ f.checkpoint.selfDestructs
      rw [prepare_deletions_noStateGas hn hp]
      exact hinit
    have hpoints := root_points_keep_code root b managerCode_size_ne hc hcode.entry hdep
    have hraw := frame_raw_noDeletion root.run hnf hdeletions [] true true [] 0
      (fun v hv hva => (manager_code_in_root hcode (List.mem_filterMap.mpr ⟨_, hv, rfl⟩)
        (beq_iff_eq.mpr hva)).2.1)
    have hsettled : root.settled = .ok top.result := Frame.runTopWithRoot_settled htop hr
    obtain ⟨hs, hd⟩ := rootEffects_noStateGas (refund := refund) hn hsettled
    have hdel : manager ∉ settledDeleting root := by
      unfold settledDeleting
      rw [hsettled]
      cases hfin : top.result with
      | halt | revert => exact List.not_mem_nil
      | success out gas meter w sub trail =>
        rw [hfin] at hsettled
        obtain ⟨e, he, hset⟩ := Except.bind_eq_ok hsettled
        have hfn : f.message.context.block.rules.stateGas = none := hctx ▸ hnf
        rw [Std.HashSet.mem_toList, settle_success_deletions hfn hset]
        exact hraw _ he
    have hm : settledPoint b root ∈ rootPoints b root := by
      rw [rootPoints_eq]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    have hw := hpoints _ hm
    refine ⟨?_, ?_, fun ha => hdel (hd ▸ Std.HashSet.mem_toList.mpr ha)⟩
    · simp only [topPoints, hr]
      apply managerCodePoints_cons hprefix
      intro pt hpt
      refine ⟨hpoints _ hpt, ?_⟩
      intro v hv ha
      exact manager_code_in_root hcode (topPoint_visit_mem_root hpt hv) ha
    · rw [hs]
      exact hw
where
  topPoint_visit_mem_root {root : Root} {b : Nat} {p : Point} {v : Frame.Run.Visit}
      (h : p ∈ rootPoints b root) (hv : p.visit = some v) : v ∈ root.run.visits := by
    rw [rootPoints_eq] at h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp h
      obtain ⟨_, e, he, rfl⟩ := eventPoints_getElem _ _ _ _ _ _ hi
      cases e with
      | visit u =>
        change some u = some v at hv
        cases hv
        exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? he, rfl⟩
      | exit u =>
        unfold eventPoint at hv
        dsimp only at hv
        split at hv <;> cases hv
    · rw [List.mem_cons] at h
      rcases h with rfl | h
      · cases hv
      · rcases List.mem_singleton.mp h with rfl
        cases hv

/-- From a real message input holding manager code, all points and its returned world carry
that code and its deletion set excludes the manager. -/
theorem top_manager_from_input {input : TopLevel.Input} {run : TopLevel.Run} (b : Nat)
    (hn : input.message.context.block.rules.stateGas = none) (hin : InputCodeOK input)
    (hinit : manager ∉ input.checkpoint.selfDestructs)
    (hc : input.checkpoint.world.state.getCode manager = managerCode)
    (h : TopLevel.run input = .ok run) :
    ManagerCodePoints (topPoints b run) ∧
      (run.settlement input).state.getCode manager = managerCode ∧
      manager ∉ (run.settlement input).accountsToDelete := by
  cases run with
  | refused refusal =>
    cases refusal <;> exact ⟨(fun _ h => nomatch h), hc, Std.HashSet.not_mem_emptyWithCapacity⟩
  | frame f refund top =>
    obtain ⟨hp, _⟩ := accepted_top_frame h
    have hck := (prepare_code_noStateGas managerCode_size_ne managerCode_not_designator hn hin hc hp).1
    exact top_frame_manager_from_checkpoint b hn hin hinit hck h

/-- Starting at any quiet point of a top-level run's recorded points, code and the pending
deletion condition reach its actual settlement. -/
theorem top_manager_quiet_suffix {input : TopLevel.Input} {run : TopLevel.Run} (b : Nat)
    (hn : input.message.context.block.rules.stateGas = none) (hin : InputCodeOK input)
    (hinit : manager ∉ input.checkpoint.selfDestructs)
    (h : TopLevel.run input = .ok run) {i : Nat} {pt : Point}
    (hi : (topPoints b run)[i]? = some pt) (hq : Quiet manager pt)
    (hc : pt.world.state.getCode manager = managerCode) :
    ManagerCodePoints ((topPoints b run).drop i) ∧
      (run.settlement input).state.getCode manager = managerCode ∧
      manager ∉ (run.settlement input).accountsToDelete := by
  cases run with
  | refused => simp only [topPoints, List.getElem?_nil, reduceCtorEq] at hi
  | frame f refund top =>
    cases i with
    | zero =>
      simp only [topPoints, List.getElem?_cons_zero, Option.some.injEq] at hi
      subst pt
      exact top_frame_manager_from_checkpoint b hn hin hinit hc h
    | succ i =>
      obtain ⟨_, htop⟩ := accepted_top_frame h
      simp only [topPoints, List.getElem?_cons_succ, List.drop_succ_cons] at hi ⊢
      cases hr : top.root with
      | none =>
        rw [hr] at hi
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst pt
          obtain ⟨he, hd⟩ := frameEffects_noStateGas (f := f) (refund := refund) (top := top) hn rfl rfl
          refine ⟨managerCodePoints_cons (pointManagerCode_of_noVisit rfl hc) (fun _ h => nomatch h), ?_, ?_⟩
          · rw [he]
            exact hc
          · -- A frame finishing at entry never schedules a deletion.
            have hentry := Frame.runTopWithRoot_root htop
            rw [hr] at hentry
            cases hen : enterWith f f.checkpoint with
            | run r => rw [hen] at hentry; cases hentry
            | done res =>
              unfold Frame.runTopWithRoot at htop
              rw [hen] at htop
              obtain ⟨fin, hf, htop⟩ := map_ok_source htop
              cases htop
              cases fin with
              | halt | revert => simp only [TopLevel.Run.settlement, hn]; exact Std.HashSet.not_mem_emptyWithCapacity
              | success out gas meter w sub trail =>
                obtain ⟨hp, _⟩ := accepted_top_frame h
                have hfn : f.message.context.block.rules.stateGas = none := by rw [prepare_checkpoint_block hn hp]; exact hn
                rw [hf] at hen
                simp only [TopLevel.Run.settlement, hn]
                change manager ∉ sub.selfDestructs
                rw [enterWith_done_success_deletions hfn hen, prepare_deletions_noStateGas hn hp]
                exact hinit
        | succ i => simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at hi
      | some running =>
        rw [hr] at hi
        let root := Root.ofEntry f running
        have hr' : (TopLevel.Run.frame f refund top).enteredRoot = some root := by
          simp only [TopLevel.Run.enteredRoot, hr, Option.map_some, root]
        obtain ⟨hctx, hnf⟩ := topLevel_root_context hn h hr'
        obtain ⟨hpts, hw, hd⟩ := root_quiet_manager_suffix b root hctx hnf
          (topLevel_create_raw_empty h hr' hnf) hi hq hc
        obtain ⟨he, he'⟩ := rootEffects_noStateGas (refund := refund) hn (Frame.runTopWithRoot_settled htop hr)
        exact ⟨hpts, by rw [he]; exact hw, fun ha => hd (he' ▸ Std.HashSet.mem_toList.mpr ha)⟩

end Blanc.V4.Proof.Owed

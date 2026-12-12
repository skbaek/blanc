import Blanc.Uniswap.V4.Proof.FeesOwedSnapshot
import Blanc.Uniswap.V4.Proof.F7SkipCore
import Blanc.Composition.Uniswap.V4.Headline.IntegrityAdditions

/-!
# Where the manager took the snapshot, on the frame's spine

The additions and removals headlines read a liquidity call's fee snapshot at `snapshotWorld liq`,
off the call view: the world the hook's after-callback starts in when that callback is the last
call the manager's code made, and otherwise the world the call returns to. F7 reads it at the
updated node `m` (`liquidityUpdatedNode`), the first call or finish after the update. This file
joins the two for a manager frame the call view shows.

* `callsAmong_nodeRawItems_quiet`, `callsAmong_nodeRawItems_call`: the calls among one spine
  node's own items.
* `liquidityCall_only_before`: when the updated node finishes the frame, the frame's only call is
  its before-callback.
* `snapshotWorld_sload_updated`, `snapshotWorld_growth_updated`: the snapshot world and the
  updated node's world hold the same manager words, so the same growth inside any range, given the
  F7 walk's fact that an after-callback at `m` is the frame's last call (`afterLast`) and that the
  world `liq` returns to holds the frame's exit words (`afterWords`).
* `seeded_resumeStep`: a call the frame resumes from carries the books and an `OpChain`.
* `positionLast_after_updated_of`, `updated_books_quiet`, `positionLast_after_updated`: the
  position's snapshot after the call is its snapshot at `m`, when no operation inside the
  after-callback's call is a liquidity call on it.
* `positionLast_after_eq_snapshotGrowth`: the snapshot conjunct of `FeesSettled` and
  `FeesSettledOnRemoval`, at the manager's call: the fees owed count afresh.
* `liquidity_afterLast_of_updated`: `afterLast`, from F7's walk (`liquidity_afterLast`);
  `callRan_afterWords`: `afterWords` for the call item of a node that called and resumed;
  `positionLast_after_eq_snapshotGrowth_ofWalk`: the consequence without `afterLast`.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Proof Blanc.Lift
open Blanc.Lift.UniswapV4.PoolManager

/-- Looking up the last call agrees with the frame's ordered list of calls. -/
theorem lastCall?_eq (items : List Item) :
    lastCall? items = (callsAmong items).getLast?.map CallMade.call := by
  rw [lastCall?, callsAmong, List.getLast?_filterMap, List.map_findSome?,
    List.findSomeRev?_eq_findSome?_reverse]
  congr 1
  funext item
  cases item <;> rfl

/-- The calls among a concatenation are those of each part. -/
theorem callsAmong_append (a b : List Item) : callsAmong (a ++ b) = callsAmong a ++ callsAmong b :=
  List.filterMap_append

/-- A node whose step is not a call contributes no call. -/
theorem callsAmong_nodeRawItems_quiet {n : Frame.Run.Node} (quiet : IsCallNode n = false) :
    callsAmong (nodeRawItems n) = [] := by
  rcases n with ⟨r, out, run⟩
  cases run with
  | halt =>
    simp only [nodeRawItems, Frame.Run.Node.head, did, List.take_succ_cons, List.take_zero, callsAmong,
      List.filterMap_cons, List.filterMap_nil]
  | next =>
    simp only [nodeRawItems, Frame.Run.Node.head, did, List.take_succ_cons, List.take_zero, callsAmong,
      List.filterMap_cons, List.filterMap_nil]
  | callDone | callRan | callDoneEnd | callRanEnd =>
    simp only [IsCallNode, Frame.Run.Node.head, Frame.Run.Head.spawned?, Option.isSome_some,
      Bool.true_eq_false] at quiet

/-- Nodes none of which calls contribute no call. -/
theorem callsAmong_flatMap_quiet {l : List Frame.Run.Node} (quiet : ∀ x ∈ l, IsCallNode x = false) :
    callsAmong (l.flatMap nodeRawItems) = [] := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.flatMap_cons, callsAmong_append, callsAmong_nodeRawItems_quiet (quiet a List.mem_cons_self),
      ih fun x hx => quiet x (List.mem_cons_of_mem _ hx), List.nil_append]

/-- A call node the caller resumes from contributes its call: the spawned message, started in a
world with the manager's words at the node. -/
theorem callsAmong_nodeRawItems_call {m u : Frame.Run.Node} (next : m.parentNext = some u)
    (call : IsCallNode m = true) (coded : ((nodeWorldN m).state.get manager).code.size ≠ 0) :
    ∃ s, nodeSpawn m = some s ∧ ∃ c, callsAmong (nodeRawItems m) = [c] ∧
      c.call.message = s.child.message ∧ ∀ k, sload manager c.call.start k = sload manager (nodeWorldN m) k := by
  rcases m with ⟨r, out, run⟩
  cases run with
  | halt | next =>
    simp only [IsCallNode, Frame.Run.Node.head, Frame.Run.Head.spawned?, Option.isSome_none,
      Bool.false_eq_true] at call
  | callDoneEnd | callRanEnd => simp only [Frame.Run.Node.parentNext, reduceCtorEq] at next
  | @callDone _ f pending pc res state _ stepped entered returned rest =>
    have items : callsAmong (nodeRawItems ⟨r, out, .callDone stepped entered returned rest⟩) =
        [⟨⟨some r.context, f.message, false, f.enteredWorld, res⟩, [], state.world⟩] := by
      simp only [nodeRawItems, Frame.Run.Node.head, did, List.take_succ_cons, List.take_zero, callsAmong,
        List.filterMap_cons, List.filterMap_nil]
    exact ⟨⟨f, res, true, false⟩, rfl, _, items, rfl,
      callDone_entry_words (n := ⟨r, out, .callDone stepped entered returned rest⟩) rfl⟩
  | @callRan _ f pending pc cr raw state _ stepped entered child returned rest =>
    have items : callsAmong (nodeRawItems ⟨r, out, .callRan stepped entered child returned rest⟩) =
        [⟨⟨some r.context, f.message, true, cr.state.world, raw >>= settle f⟩,
          if succeeded (raw >>= settle f) then did child else [], state.world⟩] := by
      simp only [nodeRawItems, Frame.Run.Node.head, did, List.take_succ_cons, List.take_zero, callsAmong,
        List.filterMap_cons, List.filterMap_nil]
    exact ⟨⟨f, raw >>= settle f, false, Frame.settlementCommits f raw⟩, rfl, _, items, rfl,
      (callRan_entry_words (n := ⟨r, out, .callRan stepped entered child returned rest⟩) rfl coded).1⟩

/-- A call among nodes' items is among one node's items. -/
theorem mem_callsAmong_flatMap {l : List Frame.Run.Node} {c : CallMade}
    (member : c ∈ callsAmong (l.flatMap nodeRawItems)) : ∃ x ∈ l, c ∈ callsAmong (nodeRawItems x) := by
  induction l with
  | nil => cases member
  | cons a t ih =>
    rw [List.flatMap_cons, callsAmong_append] at member
    rcases List.mem_append.mp member with here | later
    · exact ⟨a, List.mem_cons_self, here⟩
    · obtain ⟨x, hx, hc⟩ := ih later
      exact ⟨x, List.mem_cons_of_mem _ hx, hc⟩

/-- The before-callback's spawn selects the selector asked. -/
theorem beforeCall_spawn {F c : Frame.Run.Node} {sel : Nat} (hbc : beforeCall F sel = some c) :
    ∃ s, nodeSpawn c = some s ∧ calldataSelector s.child.message.context.calldata = sel := by
  unfold beforeCall at hbc
  split at hbc
  · split at hbc
    · rename_i s hs
      split at hbc
      · rename_i hsel
        cases hbc
        exact ⟨s, hs, hsel⟩
      · cases hbc
    · cases hbc
  · cases hbc

/-- The frame's spine runs, without a call, to its before-callback. -/
theorem spine_of_beforeCall {F c : Frame.Run.Node} {sel : Nat} (hbc : beforeCall F sel = some c) :
    ∃ before, Frame.Run.spine F.run = before ++ Frame.Run.spine c.run ∧ ∀ x ∈ before, IsCallNode x = false := by
  have first := firstCallNode_of_beforeCall hbc
  unfold firstCallNode at first
  obtain ⟨_, before, after, split, quiet⟩ := List.find?_eq_some_iff_append.mp first
  have atC : (Frame.Run.spine F.run)[before.length]? = some c := by
    rw [split, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  have spineC : Frame.Run.spine c.run = c :: after := by
    rw [spine_drop F.run _ c atC, split, List.drop_left]
  exact ⟨before, by rw [spineC, split], fun x hx => (Bool.not_eq_true' _).mp (quiet x hx)⟩

/-- The update node lies on the frame's spine. -/
theorem liquidityUpdateNode_mem {F u : Frame.Run.Node} (hu : liquidityUpdateNode F = some u) :
    u ∈ Frame.Run.spine F.run := by
  unfold liquidityUpdateNode updateNode at hu
  cases hbc : beforeCall F (liquidityBeforeSel F) with
  | none =>
    rw [hbc] at hu
    rw [spine_of_parentNext_some hu]
    exact List.mem_cons_of_mem _ (spine_self_mem u)
  | some c =>
    rw [hbc] at hu
    have cF : c ∈ Frame.Run.spine F.run := List.mem_of_find?_eq_some (firstCallNode_of_beforeCall hbc)
    refine mem_spine_trans cF ?_
    rw [spine_of_parentNext_some hu]
    exact List.mem_cons_of_mem _ (spine_self_mem u)

/-- The before-callback selectors are neither after-callback selector. -/
theorem liquidityBeforeSel_ne_afterSels (F : Frame.Run.Node) :
    liquidityBeforeSel F ≠ selAfterAdd ∧ liquidityBeforeSel F ≠ selAfterRemove := by
  unfold liquidityBeforeSel
  split <;> exact ⟨by decide +kernel, by decide +kernel⟩

/-- **When the updated node finishes the frame, the frame's only call is its before-callback**:
nothing from the update node to the finish calls, and before the update node the only call is the
before-callback (if made). -/
theorem liquidityCall_only_before {F u m : Frame.Run.Node} (frame : ManagerFrame F)
    (hu : liquidityUpdateNode F = some u) (hm : firstBoundary u = some m) (fin : IsFinishNode m = true) :
    ∀ x ∈ Frame.Run.spine F.run, IsCallNode x = true → beforeCall F (liquidityBeforeSel F) = some x := by
  have quietU : ∀ x ∈ Frame.Run.spine u.run, IsCallNode x = false := by
    intro x hx
    unfold firstBoundary at hm
    obtain ⟨_, before, after, split, quiet⟩ := List.find?_eq_some_iff_append.mp hm
    obtain ⟨P, hP⟩ := Keys.spine_split_of_mem (List.mem_of_find?_eq_some hm)
    have path : QuietPrefix u m :=
      quietPrefix_of_firstBoundary split (fun y hy => (Bool.not_eq_true' _).mp (quiet y hy)) ⟨P, hP.symm⟩
        (spine_self_mem m)
    cases hc : IsCallNode x with
    | false => rfl
    | true =>
      exfalso
      have inM := path.boundary hx (by rw [hc, Bool.true_or])
      rw [spine_of_parentNext_none (finishNode_shape fin).1, List.mem_singleton] at inM
      subst inM
      rw [(finishNode_shape fin).2] at hc
      cases hc
  intro x hx hcall
  unfold liquidityUpdateNode updateNode at hu
  cases hbc : beforeCall F (liquidityBeforeSel F) with
  | none =>
    rw [hbc] at hu
    rw [spine_of_parentNext_some hu] at hx
    rcases List.mem_cons.mp hx with rfl | later
    · rw [managerFrame_entry_not_call frame] at hcall; cases hcall
    · rw [quietU x later] at hcall; cases hcall
  | some c =>
    rw [hbc] at hu
    obtain ⟨before, split, quiet⟩ := spine_of_beforeCall hbc
    rw [split, spine_of_parentNext_some hu] at hx
    rcases List.mem_append.mp hx with early | late
    · rw [quiet x early] at hcall; cases hcall
    · rcases List.mem_cons.mp late with rfl | later
      · rfl
      · rw [quietU x later] at hcall; cases hcall

/-- A call node of a finished frame's spine is resumed from. -/
theorem callNode_resumes {F m : Frame.Run.Node} (finished : Frame.rawFinished F.exit = true)
    (mF : m ∈ Frame.Run.spine F.run) (mCall : IsCallNode m = true) : ∃ u, m.parentNext = some u := by
  obtain ⟨_, sameExit, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F m).mpr mF
  cases hn : m.parentNext with
  | some u => exact ⟨u, rfl⟩
  | none =>
    exfalso
    obtain ⟨last, atEnd, atFinish⟩ := spine_last_finish m.run (sameExit ▸ finished)
    rw [spine_of_parentNext_none hn, List.getLast?_singleton, Option.some.injEq] at atEnd
    subst last
    rw [(finishNode_shape atFinish).2] at mCall
    cases mCall

/-- The updated node is the first boundary from the update node. -/
theorem liquidityUpdatedNode_spec {F m : Frame.Run.Node} (updated : liquidityUpdatedNode F = some m) :
    ∃ u, liquidityUpdateNode F = some u ∧ firstBoundary u = some m := by
  unfold liquidityUpdatedNode at updated
  cases h : liquidityUpdateNode F with
  | none => rw [h] at updated; cases updated
  | some u => rw [h] at updated; exact ⟨u, rfl, updated⟩

/-- **The snapshot world holds the updated node's manager words.** For a manager frame `F` the
call view `liq` shows, with updated node `m`: if `m` is a call, it is the after-callback and the
frame makes no call after it (`afterLast`, the F7 walk's fact); and the world `liq` returns to holds
the manager words of the frame's exit (`afterWords`). Then `snapshotWorld liq` and the world at `m`
hold the same manager words. When `m` is the frame's `RETURN`, the frame's only call is its
before-callback, whose selector is no after-callback's. -/
theorem snapshotWorld_sload_updated {liq : CallMade} {F m : Frame.Run.Node}
    (view : ManagerCallOnView liq.call F) (facts : FrameEntryFacts F) (inside : liq.inside = did F.run)
    (updated : liquidityUpdatedNode F = some m)
    (afterLast : IsCallNode m = true → liquidityAfterCall F = some m ∧
      ∀ x ∈ Frame.Run.spine m.run, x ≠ m → IsCallNode x = false)
    (afterWords : ∀ e, F.exit = .ok e → ∀ k, sload manager liq.after k = sload manager e.state.world k) :
    ∀ k, sload manager (snapshotWorld liq) k = sload manager (nodeWorldN m) k := by
  obtain ⟨u, hu, hm⟩ := liquidityUpdatedNode_spec updated
  have uF : u ∈ Frame.Run.spine F.run := liquidityUpdateNode_mem hu
  have mU : m ∈ Frame.Run.spine u.run := List.mem_of_find?_eq_some hm
  have mF : m ∈ Frame.Run.spine F.run := mem_spine_trans uF mU
  have bound : (IsCallNode m || IsFinishNode m) = true :=
    List.find?_some (p := fun x => IsCallNode x || IsFinishNode x) hm
  obtain ⟨e, exited⟩ := rawFinished_ok view.finished
  have didSpine := did_eq_spine_flatMap F.run
  cases mCall : IsCallNode m with
  | true =>
    obtain ⟨afterSome, quietAfter⟩ := afterLast mCall
    obtain ⟨u', hu'⟩ := callNode_resumes view.finished mF mCall
    obtain ⟨s, hs, c, hc, msg, words⟩ := callsAmong_nodeRawItems_call hu' mCall (facts.spineHasCode' mF)
    obtain ⟨P, hP⟩ := Keys.spine_split_of_mem mF
    have restQuiet : ∀ x ∈ Frame.Run.spine u'.run, IsCallNode x = false := fun x hx =>
      quietAfter x (by rw [spine_of_parentNext_some hu']; exact List.mem_cons_of_mem _ hx)
        (fun eq => not_mem_next hu' (eq ▸ hx))
    have lastCall : (callsAmong liq.inside).getLast? = some c := by
      rw [inside, didSpine, hP, spine_of_parentNext_some hu', List.flatMap_append, List.flatMap_cons,
        callsAmong_append, callsAmong_append, callsAmong_flatMap_quiet restQuiet, hc, List.append_nil]
      exact List.getLast?_concat
    have sel : calldataSelector c.call.message.context.calldata = liquidityAfterSel F := by
      have test := List.find?_some (show (Frame.Run.spine F.run).find? (afterCallTest F) = some m from afterSome)
      unfold afterCallTest at test
      rw [mCall, hs, Bool.true_and, decide_eq_true_iff] at test
      rw [msg]
      exact test
    have isAfter : calldataSelector c.call.message.context.calldata = selAfterAdd ∨
        calldataSelector c.call.message.context.calldata = selAfterRemove := by
      rw [sel]
      unfold liquidityAfterSel
      split
      · exact Or.inl rfl
      · exact Or.inr rfl
    intro k
    unfold snapshotWorld
    rw [lastCall?_eq, lastCall]
    simp only [Option.map_some, ite_eq_left isAfter]
    exact words k
  | false =>
    have fin : IsFinishNode m = true := by rw [mCall, Bool.false_or] at bound; exact bound
    have only := liquidityCall_only_before view.frame hu hm fin
    have notAfter : ∀ c ∈ callsAmong liq.inside,
        ¬ (calldataSelector c.call.message.context.calldata = selAfterAdd ∨
          calldataSelector c.call.message.context.calldata = selAfterRemove) := by
      intro c hc
      rw [inside, didSpine] at hc
      obtain ⟨x, hx, hcx⟩ := mem_callsAmong_flatMap hc
      have xCall : IsCallNode x = true := by
        cases h : IsCallNode x with
        | true => rfl
        | false => rw [callsAmong_nodeRawItems_quiet h] at hcx; cases hcx
      have hb := only x hx xCall
      have hxu : x.parentNext = some u := by
        unfold liquidityUpdateNode updateNode at hu
        rw [hb] at hu
        exact hu
      obtain ⟨s, hs, c', hc', msg, -⟩ := callsAmong_nodeRawItems_call hxu xCall (facts.spineHasCode' hx)
      rw [hc', List.mem_singleton] at hcx
      subst hcx
      obtain ⟨s', hs', sel⟩ := beforeCall_spawn hb
      rw [hs, Option.some.injEq] at hs'
      subst hs'
      rw [msg, sel]
      rintro (h | h)
      · exact (liquidityBeforeSel_ne_afterSels F).1 h
      · exact (liquidityBeforeSel_ne_afterSels F).2 h
    have snap : snapshotWorld liq = liq.after := by
      unfold snapshotWorld
      rw [lastCall?_eq]
      cases h : (callsAmong liq.inside).getLast? with
      | none => rfl
      | some last =>
        simp only [Option.map_some, ite_eq_right (notAfter last (List.mem_of_getLast? h))]
    intro k
    rw [snap, afterWords e exited k]
    exact (finishNode_managerKept' facts mF fin exited).sload_eq k

/-- **The growth inside a range at the snapshot world is the growth at the updated node**
(`snapshotWorld_sload_updated`, read by the fee-growth reader). -/
theorem snapshotWorld_growth_updated {liq : CallMade} {F m : Frame.Run.Node}
    (view : ManagerCallOnView liq.call F) (facts : FrameEntryFacts F) (inside : liq.inside = did F.run)
    (updated : liquidityUpdatedNode F = some m)
    (afterLast : IsCallNode m = true → liquidityAfterCall F = some m ∧
      ∀ x ∈ Frame.Run.spine m.run, x ≠ m → IsCallNode x = false)
    (afterWords : ∀ e, F.exit = .ok e → ∀ k, sload manager liq.after k = sload manager e.state.world k)
    (key : PoolKey) (i : Fin 2) (lo hi : Int) :
    feeGrowthInsideAt (snapshotWorld liq) key i lo hi = feeGrowthInsideAt (nodeWorldN m) key i lo hi :=
  feeGrowthInsideAt_congr (snapshotWorld_sload_updated view facts inside updated afterLast afterWords) key i lo hi

/-! ## The position's snapshot from the updated node to the call's return -/

/-- **A call the frame resumes from carries the books and the fee chain, over seeds**: for a seeded
frame `F` and a call node `m` of its spine whose child ran code, books at `m` give books at the
node `u` the frame resumes at, the tracked prices kept, and an `OpChain` from `m` to `u` over the
operations of the child's call. (The step `seededFrame_opChain` takes at each such call.) -/
theorem seeded_resumeStep {S₀ listed : List Bytes} (apart : PreApart (S₀ ++ listed ++ constantPres))
    {key : PoolKey} (idListed : key.idPre ∈ listed) {F : Frame.Run.Node} (facts : FrameEntryFacts F)
    (seeded : HashedAmong S₀ (did F.run)) :
    ∀ m ∈ Frame.Run.spine F.run, ∀ u, m.parentNext = some u → IsRanCall m = true →
      ∀ G, RelOn (S₀ ++ listed) (nodeWorldN m) G →
        (∃ G', RelOn (S₀ ++ listed) (nodeWorldN u) G' ∧
          KeepsPoolPrices (S₀ ++ listed) (nodeWorldN m) (nodeWorldN u)) ∧
        OpChain (S₀ ++ listed) key (nodeWorldN m) (nodeWorldN u) (opsOf key (nodeRawItems m)) := by
  let S := S₀ ++ listed
  intro m onSpine u resumes ran GM atM
  have code := facts.spineHasCode' onSpine
  rcases m with ⟨running, out, run⟩
  cases run with
  | halt | callDoneEnd | callRanEnd => cases resumes
  | next | callDone => cases ran
  | @callRan _ f pending pc cr raw state _ stepped entered child returned rest =>
    let m : Frame.Run.Node := ⟨running, out, .callRan stepped entered child returned rest⟩
    let c : Frame.Run.Node := ⟨cr, raw, child⟩
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at resumes
    subst u
    have head : m.head = .callRan f cr raw pc state := rfl
    by_cases commits : Frame.settlementCommits f raw = true
    · obtain ⟨bytes, gas, sg, world, sub, trail, result⟩ := Frame.settlementCommits_iff.mp commits
      have ok : succeeded (raw >>= settle f) = true := by rw [result]; rfl
      have childRetained : HashedAmong S₀ (did child) :=
        seeded.of_subset fun item seen => everywhere_of_spine F.run onSpine item
          (everywhere_of_keptChild stepped entered child returned rest ok item seen)
      have entryWords := (callRan_entry_words (a := manager) head code).1
      have childFacts := facts.childAt onSpine child stepped entered
      have childFinishes := Frame.finished_of_settlementCommits commits
      obtain ⟨ex, rawExit, _⟩ := Except.bind_eq_ok result
      have startsRelated : RelOn S cr.state.world GM := relOn_sload entryWords atM
      obtain ⟨G', books, prices⟩ := seededFrame_poolBooks apart c childFacts
        childFinishes childRetained GM startsRelated ex rawExit
      have exitKept := (return_keeps manager m f cr raw pc state head).1 ex rawExit commits
        (create_recipient_ne stepped code)
      have childPrice : KeepsPoolPrices S (nodeWorldN m) state.world :=
        keepsPoolPrices_trans (keepsPoolPrices_trans (keepsPoolPrices_of_sload entryWords) prices)
          (keepsPoolPrices_of_sload exitKept.sload_eq)
      refine ⟨⟨G', relOn_sload exitKept.sload_eq books, childPrice⟩, ?_⟩
      let item : Call := ⟨some running.context, f.message, true, cr.state.world, raw >>= settle f⟩
      have childReply : ∀ out' sf', c.exit = .ok (.finished out' sf') → replyBytes? item.result = some out' :=
        fun _ _ hex => settle_call_output hex ok
      have chain := seededFrame_opChain apart idListed c childFacts childFinishes childRetained GM startsRelated
        item state.world (Frame.enter_run_context entered).symm rfl rfl ok childReply ex rawExit
      have shifted := chain.extendWords entryWords exitKept.sload_eq
      simpa only [nodeRawItems, Frame.Run.Node.head, did, List.take_succ_cons, List.take_zero,
        opsOf_step, ok, ↓reduceIte, item, c, m, nodeWorldN] using shifted
    · have rollback := (undo_world_all m f cr raw pc state head (Bool.eq_false_iff.mpr commits)).2 manager
      have words : ∀ k, sload manager state.world k = sload manager (nodeWorldN m) k := by
        intro k; unfold nodeWorldN sload; rw [rollback.1]
      have failed : succeeded (raw >>= settle f) = false := by
        apply Bool.eq_false_iff.mpr; intro ok; exact commits ok
      have notOp : isOpOn key ⟨some running.context, f.message, true, cr.state.world, raw >>= settle f⟩ = false := by
        simp only [isOpOn, failed, Bool.false_eq_true, false_and, and_false, decide_false]
      have hEmpty : opsOf key (nodeRawItems m) = [] := by
        simp only [m, nodeRawItems, Frame.Run.Node.head, did, List.take_succ_cons, List.take_zero,
          opsOf_step, failed, Bool.false_eq_true, ↓reduceIte, opsOf_nonOp_call key notOp, opsOf_nil]
      rw [hEmpty]
      exact ⟨⟨GM, relOn_sload words atM, keepsPoolPrices_of_sload words⟩, .quiet (.of_sload words)⟩

/-- **The position's snapshot after the call is its snapshot at the updated node.** For a seeded
manager frame `F` the call view `liq` shows, with updated node `m`, under `snapshotWorld_sload_updated`'s
two walk facts, with books at `m` (`booksM`) and no manager store from `m` on (`quietM`): a tracked
position `p` on `key` that no operation inside the after-callback's call names as a liquidity call
(`untouched`) has, in the world `liq` returns to, the snapshot it has at `m`. -/
theorem positionLast_after_updated_of {S₀ listed : List Bytes}
    (apart : PreApart (S₀ ++ listed ++ constantPres)) {key : PoolKey} (idListed : key.idPre ∈ listed)
    {liq : CallMade} {F m : Frame.Run.Node}
    (view : ManagerCallOnView liq.call F) (facts : FrameEntryFacts F) (seeded : HashedAmong S₀ (did F.run))
    (updated : liquidityUpdatedNode F = some m)
    (afterLast : IsCallNode m = true → liquidityAfterCall F = some m ∧
      ∀ x ∈ Frame.Run.spine m.run, x ≠ m → IsCallNode x = false)
    (afterWords : ∀ e, F.exit = .ok e → ∀ k, sload manager liq.after k = sload manager e.state.world k)
    (booksM : ∃ G, RelOn (S₀ ++ listed) (nodeWorldN m) G)
    (quietM : SpineSStoreP m (fun _ => False))
    {p : Pos} (keyed : p.key = key) (tracked : ∀ b ∈ p.readPre, b ∈ S₀ ++ listed)
    (untouched : ∀ op ∈ opsOf key (nodeRawItems m), ¬ op.IsLiquidityCallOn p) (i : Fin 2) :
    positionLast liq.after p i = positionLast (nodeWorldN m) p i := by
  obtain ⟨u, hu, hm⟩ := liquidityUpdatedNode_spec updated
  have mF : m ∈ Frame.Run.spine F.run := mem_spine_trans (liquidityUpdateNode_mem hu) (List.mem_of_find?_eq_some hm)
  have bound : (IsCallNode m || IsFinishNode m) = true :=
    List.find?_some (p := fun x => IsCallNode x || IsFinishNode x) hm
  obtain ⟨e, exited⟩ := rawFinished_ok view.finished
  have toExit : positionLast liq.after p i = positionLast e.state.world p i := by
    unfold positionLast; rw [afterWords e exited]
  rw [toExit]
  cases mCall : IsCallNode m with
  | false =>
    have fin : IsFinishNode m = true := by rw [mCall, Bool.false_or] at bound; exact bound
    unfold positionLast
    rw [(finishNode_managerKept' facts mF fin exited).sload_eq]
  | true =>
    have quietAfter := (afterLast mCall).2
    obtain ⟨u', hu'⟩ := callNode_resumes view.finished mF mCall
    have u'M : u' ∈ Frame.Run.spine m.run := by
      rw [spine_of_parentNext_some hu']; exact List.mem_cons_of_mem _ (spine_self_mem u')
    have u'F : u' ∈ Frame.Run.spine F.run := mem_spine_trans mF u'M
    have restQuiet : ∀ x ∈ Frame.Run.spine u'.run, IsCallNode x = false := fun x hx =>
      quietAfter x (mem_spine_trans u'M hx) (fun eq => not_mem_next hu' (eq ▸ hx))
    obtain ⟨_, sameExit, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F u').mpr u'F
    obtain ⟨fin, atEnd, finFin⟩ := spine_last_finish u'.run (sameExit ▸ view.finished)
    have finU : fin ∈ Frame.Run.spine u'.run := List.mem_of_getLast? atEnd
    have finF : fin ∈ Frame.Run.spine F.run := mem_spine_trans u'F finU
    have seg : SegEndN u' fin := by
      refine ⟨finU, by rw [finFin, Bool.or_true], fun _ => ?_, fun x hx hfx hne => Or.inl ?_⟩
      · cases hd : IsDoneCall fin with
        | false => rfl
        | true =>
          have notCall := (finishNode_shape finFin).2
          rw [isDoneCall_isCall hd] at notCall
          cases notCall
      · rw [restQuiet x hx, Bool.false_or]
        cases hf : IsFinishNode x with
        | false => rfl
        | true =>
          rw [spine_of_parentNext_none (finishNode_shape hf).1, List.mem_singleton] at hfx
          exact absurd hfx.symm hne
    have quietU' : SpineSStoreP u' (fun _ => False) := fun w hw store => quietM w (mem_spine_trans u'M hw) store
    have tail : ∀ k < 2 ^ 256, sload manager (nodeWorldN fin) k = sload manager (nodeWorldN u') k :=
      fun k hk => sload_after_quiet seg (facts.spineHasCode' u'F) (spine_self_mem u') finU quietU' hk
    have child : positionLast (nodeWorldN u') p i = positionLast (nodeWorldN m) p i := by
      cases ran : IsRanCall m with
      | true =>
        obtain ⟨G, books⟩ := booksM
        have chain := (seeded_resumeStep apart idListed facts seeded m mF u' hu' ran G books).2
        exact (chain.position_untouched keyed tracked untouched).2 i
      | false =>
        rcases parentNext_head hu' with ⟨pc, st, head, _⟩ | ⟨f, res, pc, st, head, _⟩ |
          ⟨f, cr, raw, pc, st, head, _⟩
        · unfold IsCallNode at mCall; rw [head] at mCall; cases mCall
        · have done : IsDoneCall m = true := by rw [IsDoneCall, head]
          unfold positionLast
          exact (parentNext_done_keeps done hu' (protected_of_code (facts.spineHasCode' mF))).sload_eq _
        · rw [IsRanCall, head] at ran; cases ran
    rw [← child]
    unfold positionLast
    rw [(finishNode_managerKept' facts finF finFin exited).sload_eq]
    exact tail _ (hashSlot_lt _ _)

/-- A segment that does not start at a call finished at entry ends at the first boundary from its
start. -/
theorem firstBoundary_of_segEnd {n m : Frame.Run.Node} (finish : SegEndN n m) (notDone : IsDoneCall n = false) :
    firstBoundary n = some m := by
  obtain ⟨b, before, after, split, isB, quiet, mB⟩ := firstBoundary_split finish.1 finish.2.1
  have found : firstBoundary n = some b := by
    unfold firstBoundary
    rw [split]
    exact List.find?_eq_some_iff_append.mpr ⟨isB, before, after, rfl, fun x hx => by
      rw [quiet x hx]; rfl⟩
  have bN : b ∈ Frame.Run.spine n.run := by
    rw [split]; exact List.mem_append_right _ List.mem_cons_self
  by_cases same : b = m
  · rw [← same]; exact found
  · rcases finish.2.2.2 b bN mB same with q | ⟨rfl, done⟩
    · rw [isB] at q; cases q
    · rw [notDone] at done; cases done

/-- The first segment of a segment walk. -/
theorem RelatedSegments.head {S : List Bytes} {F : Frame.Run.Node} {prev : Option Frame.Run.Node}
    {n last : Frame.Run.Node} (walk : RelatedSegments S F prev n last) : ∃ m, RelatedSegment S F prev n m := by
  cases walk with
  | finish seg _ => exact ⟨_, seg⟩
  | next seg _ _ => exact ⟨_, seg⟩

/-- **Books at the updated node, no manager store from it on, and the snapshot there**, for a seeded manager frame that
ran `modifyLiquidity` and returned, entered with books over the seeds: the seeded segment walk
(`seededManager_spineWalk`) has a segment ending at the updated node, at whose ends it carries the
books, and the update segment's step (`updateSegment_opStep_modify`) leaves the rest of the spine
storing nothing of the manager; the position the call names is on `key` with its preimages
tracked, and, while it holds liquidity, its snapshot at `m` is the growth inside its range there. -/
theorem updated_books_quiet {S₀ listed : List Bytes}
    (apart : PreApart (S₀ ++ listed ++ constantPres)) {key : PoolKey} (idListed : key.idPre ∈ listed)
    {made : Call} {F m : Frame.Run.Node} {G₀ : Ghost}
    (view : ManagerCallOnView made F) (facts : FrameEntryFacts F)
    (ctxEq : made.message.context = F.start.context)
    (reply : ∀ out sf, F.exit = .ok (.finished out sf) → replyBytes? made.result = some out)
    (seeded : HashedAmong S₀ (did F.run)) (hpoolId : (frameKey F).id = key.id)
    (hsel : calldataSelector F.start.context.calldata = selModifyLiquidity)
    (initial : RelOn (S₀ ++ listed) F.start.state.world G₀)
    (updated : liquidityUpdatedNode F = some m) :
    (∃ G, RelOn (S₀ ++ listed) (nodeWorldN m) G) ∧ SpineSStoreP m (fun _ => False) ∧
      (positionNamed made).key = key ∧ (∀ b ∈ (positionNamed made).readPre, b ∈ S₀ ++ listed) ∧
      (0 < positionLiquidity (nodeWorldN m) (positionNamed made) → ∀ i : Fin 2,
        positionLast (nodeWorldN m) (positionNamed made) i =
          feeGrowthInsideAt (nodeWorldN m) key i (positionNamed made).lo.val (positionNamed made).hi.val) := by
  let S := S₀ ++ listed
  have step := seeded_resumeStep apart idListed facts seeded
  obtain ⟨last, -, -, -, -, -, walk⟩ := seededManager_spineWalk apart facts view.frame view.finished seeded
    (fun m hm u hu ran G b => (step m hm u hu ran G b).1) initial
  obtain ⟨u, hu, hm⟩ := liquidityUpdatedNode_spec updated
  have hBeforeSel := beforeSelOf_eq_modify view.calldata hsel
  have selW : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda :=
    managerSelectorWord_of_selector (by decide) (hsel.trans selModifyLiquidity_eq)
  have updNode : updateNode F (liquidityBeforeSel F) = some u := hu
  cases hbc : beforeCall F (liquidityBeforeSel F) with
  | none =>
    have hu' : F.parentNext = some u := by
      unfold liquidityUpdateNode updateNode at hu; rw [hbc] at hu; exact hu
    obtain ⟨m₀, seg⟩ := walk.head
    have notDoneF : IsDoneCall F = false := by
      cases hd : IsDoneCall F with
      | false => rfl
      | true => have c := isDoneCall_isCall hd; rw [managerFrame_entry_not_call view.frame] at c; cases c
    have same : firstBoundary F = firstBoundary u := by
      unfold firstBoundary
      rw [spine_of_parentNext_some hu', List.find?_cons_of_neg (by
        rw [managerFrame_entry_not_call view.frame, managerFrame_entry_not_finish view.frame]; decide)]
    have eq : m₀ = m := Option.some.inj ((firstBoundary_of_segEnd seg.finish notDoneF).symm.trans (same.trans hm))
    subst eq
    have updStart : IsUpdateStart F (liquidityBeforeSel F) (feeSegmentPrev F none) F := by
      simp only [IsUpdateStart, hbc, feeSegmentPrev]
      split <;> exact ⟨rfl, trivial⟩
    obtain ⟨Gs, bs⟩ := seg.atStart
    obtain ⟨Ge, be⟩ := seg.atEnd
    have r := updateSegment_opStep_modify (resumed := made.start) apart view facts ctxEq reply seeded
      idListed hpoolId hBeforeSel seg.start seg.finish updStart updNode bs be (fun _ _ h => h) hsel
    exact ⟨⟨Ge, be⟩, r.2, r.1.1, r.1.2.1, r.1.2.2.2.1⟩
  | some c =>
    have hFirst : firstCallNode F = some c := firstCallNode_of_beforeCall hbc
    have hcNext : c.parentNext = some u := by
      unfold liquidityUpdateNode updateNode at hu; rw [hbc] at hu; exact hu
    have hcMem : c ∈ Frame.Run.spine F.run := List.mem_of_find?_eq_some hFirst
    have hcCall : IsCallNode c = true := List.find?_some hFirst
    obtain ⟨hworld, hcRan⟩ := modifyLiquidity_beforeCall_world_ran view.frame view.finished facts.sized' selW
      hbc hcNext
    cases walk with
    | finish seg₀ fin₀ =>
      exfalso
      have eq : last = c := segEnd_eq_firstCall view.frame hFirst seg₀.finish
      subst eq
      have term := finishNode_shape fin₀
      rw [hcCall] at term
      cases term.2
    | @next _ _ m₀ u₀ _ seg₀ adv₀ rest₀ =>
      have eq : c = m₀ := (segEnd_eq_firstCall view.frame hFirst seg₀.finish).symm
      subst m₀
      rcases adv₀ with ⟨_, hcDone⟩ | ⟨hcRes, _⟩
      · rw [(isRanCall_isCallNode hcRan).2] at hcDone; cases hcDone
      have huEq : u₀ = u := Option.some.inj (hcRes.symm.trans hcNext)
      subst huEq
      obtain ⟨Ge₀, be₀⟩ := seg₀.atEnd
      obtain ⟨⟨_, _, price⟩, _⟩ := step c hcMem u₀ hcNext hcRan Ge₀ be₀
      have hNotCallU : IsCallNode u₀ = false :=
        managerFrame_resume_not_call view.frame c hcMem hcCall u₀ hcNext
      have hNotDoneU : IsDoneCall u₀ = false := by
        cases hd : IsDoneCall u₀ with
        | false => rfl
        | true => rw [isDoneCall_isCall hd] at hNotCallU; cases hNotCallU
      obtain ⟨m₁, seg⟩ := rest₀.head
      have eq : m₁ = m := Option.some.inj ((firstBoundary_of_segEnd seg.finish hNotDoneU).symm.trans hm)
      subst eq
      have updStart : IsUpdateStart F (liquidityBeforeSel F) (feeSegmentPrev u₀ (some c)) u₀ := by
        simp only [IsUpdateStart, hbc, hcRan, ↓reduceIte, feeSegmentPrev, hNotDoneU, Bool.false_eq_true]
        exact ⟨trivial, hcNext⟩
      have keep : KeepsPoolPrices S (nodeWorldN F) (nodeWorldN u₀) := fun k hk nz =>
        price k hk (by rw [hworld]; exact nz)
      obtain ⟨Gs, bs⟩ := seg.atStart
      obtain ⟨Ge, be⟩ := seg.atEnd
      have r := updateSegment_opStep_modify (resumed := made.start) apart view facts ctxEq reply seeded
        idListed hpoolId hBeforeSel seg.start seg.finish updStart updNode bs be keep hsel
      exact ⟨⟨Ge, be⟩, r.2, r.1.1, r.1.2.1, r.1.2.2.2.1⟩

/-- **The position's snapshot after the call is its snapshot at the updated node**, for a seeded
manager frame that ran `modifyLiquidity` and returned, entered with books over the seeds
(`positionLast_after_updated_of` with `updated_books_quiet`). -/
theorem positionLast_after_updated {S₀ listed : List Bytes}
    (apart : PreApart (S₀ ++ listed ++ constantPres)) {key : PoolKey} (idListed : key.idPre ∈ listed)
    {liq : CallMade} {F m : Frame.Run.Node} {G₀ : Ghost}
    (view : ManagerCallOnView liq.call F) (facts : FrameEntryFacts F)
    (ctxEq : liq.call.message.context = F.start.context)
    (reply : ∀ out sf, F.exit = .ok (.finished out sf) → replyBytes? liq.call.result = some out)
    (seeded : HashedAmong S₀ (did F.run)) (hpoolId : (frameKey F).id = key.id)
    (hsel : calldataSelector F.start.context.calldata = selModifyLiquidity)
    (initial : RelOn (S₀ ++ listed) F.start.state.world G₀)
    (updated : liquidityUpdatedNode F = some m)
    (afterLast : IsCallNode m = true → liquidityAfterCall F = some m ∧
      ∀ x ∈ Frame.Run.spine m.run, x ≠ m → IsCallNode x = false)
    (afterWords : ∀ e, F.exit = .ok e → ∀ k, sload manager liq.after k = sload manager e.state.world k)
    {p : Pos} (keyed : p.key = key) (tracked : ∀ b ∈ p.readPre, b ∈ S₀ ++ listed)
    (untouched : ∀ op ∈ opsOf key (nodeRawItems m), ¬ op.IsLiquidityCallOn p) (i : Fin 2) :
    positionLast liq.after p i = positionLast (nodeWorldN m) p i := by
  obtain ⟨books, quiet, -⟩ := updated_books_quiet apart idListed view facts ctxEq reply seeded hpoolId hsel
    initial updated
  exact positionLast_after_updated_of apart idListed view facts seeded updated afterLast afterWords books quiet
    keyed tracked untouched i

/-- **The fees owed count afresh after a liquidity call**: for a seeded manager frame that ran
`modifyLiquidity` and returned, shown as `liq`, with updated node `m` and the F7 walk's two facts
(`afterLast`, `afterWords`), if no operation inside the after-callback's call is a liquidity call on
the position `liq` names and the position holds liquidity at `m`, then on each side its snapshot
in the world `liq` returns to is the growth inside its range at `snapshotWorld liq`. This is the
snapshot conjunct of `FeesSettled` and `FeesSettledOnRemoval`, read at the manager's call. -/
theorem positionLast_after_eq_snapshotGrowth {S₀ listed : List Bytes}
    (apart : PreApart (S₀ ++ listed ++ constantPres)) {key : PoolKey} (idListed : key.idPre ∈ listed)
    {liq : CallMade} {F m : Frame.Run.Node} {G₀ : Ghost}
    (view : ManagerCallOnView liq.call F) (facts : FrameEntryFacts F) (inside : liq.inside = did F.run)
    (ctxEq : liq.call.message.context = F.start.context)
    (reply : ∀ out sf, F.exit = .ok (.finished out sf) → replyBytes? liq.call.result = some out)
    (seeded : HashedAmong S₀ (did F.run)) (hpoolId : (frameKey F).id = key.id)
    (hsel : calldataSelector F.start.context.calldata = selModifyLiquidity)
    (initial : RelOn (S₀ ++ listed) F.start.state.world G₀)
    (updated : liquidityUpdatedNode F = some m)
    (afterLast : IsCallNode m = true → liquidityAfterCall F = some m ∧
      ∀ x ∈ Frame.Run.spine m.run, x ≠ m → IsCallNode x = false)
    (afterWords : ∀ e, F.exit = .ok e → ∀ k, sload manager liq.after k = sload manager e.state.world k)
    (untouched : ∀ op ∈ opsOf key (nodeRawItems m), ¬ op.IsLiquidityCallOn (positionNamed liq.call))
    (holds : 0 < positionLiquidity (nodeWorldN m) (positionNamed liq.call)) (i : Fin 2) :
    positionLast liq.after (positionNamed liq.call) i =
      feeGrowthInsideAt (snapshotWorld liq) (positionNamed liq.call).key i
        (positionNamed liq.call).lo (positionNamed liq.call).hi := by
  obtain ⟨books, quiet, keyed, tracked, snap⟩ := updated_books_quiet apart idListed view facts ctxEq reply
    seeded hpoolId hsel initial updated
  rw [positionLast_after_updated_of apart idListed view facts seeded updated afterLast afterWords books quiet
    keyed tracked untouched i, snap holds i,
    snapshotWorld_growth_updated view facts inside updated afterLast afterWords, keyed]

/-! ## The two walk facts, proved -/

/-- **`afterLast` at the updated node** (`liquidity_afterLast`): for a returning manager frame
whose calldata selects `modifyLiquidity`, if the updated node `m` is a call, it is the
after-callback and the frame makes no call after it. The update segment starts at the entry, or at
the node resuming from a before-callback, which ran code (`modifyLiquidity_beforeCall_world_ran`). -/
theorem liquidity_afterLast_of_updated {F m : Frame.Run.Node} (frame : ManagerFrame F)
    (finished : Frame.rawFinished F.exit = true) (sized : FrameSized F)
    (hsel : calldataSelector F.start.context.calldata = selModifyLiquidity)
    (updated : liquidityUpdatedNode F = some m) :
    IsCallNode m = true → liquidityAfterCall F = some m ∧
      ∀ x ∈ Frame.Run.spine m.run, x ≠ m → IsCallNode x = false := by
  obtain ⟨u, hu, hm⟩ := liquidityUpdatedNode_spec updated
  have mU : m ∈ Frame.Run.spine u.run := List.mem_of_find?_eq_some hm
  have bound : (IsCallNode m || IsFinishNode m) = true :=
    List.find?_some (p := fun x => IsCallNode x || IsFinishNode x) hm
  have selW : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda :=
    managerSelectorWord_of_selector (by decide) (hsel.trans selModifyLiquidity_eq)
  cases hbc : beforeCall F (liquidityBeforeSel F) with
  | none =>
    have hu' : F.parentNext = some u := by
      unfold liquidityUpdateNode updateNode at hu; rw [hbc] at hu; exact hu
    have start : IsUpdateStart F (liquidityBeforeSel F) none F := by
      simp only [IsUpdateStart, hbc]
      exact ⟨trivial, trivial⟩
    refine liquidity_afterLast frame finished sized selW start ?_ bound
    rw [spine_of_parentNext_some hu']
    exact List.mem_cons_of_mem _ mU
  | some c =>
    have hcNext : c.parentNext = some u := by
      unfold liquidityUpdateNode updateNode at hu; rw [hbc] at hu; exact hu
    obtain ⟨-, ran⟩ := modifyLiquidity_beforeCall_world_ran frame finished sized selW hbc hcNext
    have start : IsUpdateStart F (liquidityBeforeSel F) (some c) u := by
      simp only [IsUpdateStart, hbc, ran, ↓reduceIte]
      exact ⟨trivial, hcNext⟩
    exact liquidity_afterLast frame finished sized selW start mU bound

/-- **`afterWords` for a call a frame made and resumed from**: at a node `n` whose step is a call
that ran code (`.callRan f cr raw pc s`), at an account `a` holding code where `n` starts, the call
item of `n`, when it succeeded, returns to a world holding `a`'s words as the child frame's exit
left them (`return_keeps`). -/
theorem callRan_afterWords {a : Address} {n : Frame.Run.Node} {f : Frame} {cr : Frame.Running}
    {raw : Except Fault Frame.Exit} {pc : Nat} {s : Frame.State} (head : n.head = .callRan f cr raw pc s)
    (code : ((nodeWorldN n).state.get a).code.size ≠ 0)
    {liq : CallMade} (made : liq ∈ callsAmong (nodeRawItems n)) (success : succeeded liq.call.result = true) :
    ∀ e, raw = .ok e → ∀ k, sload a liq.after k = sload a e.state.world k := by
  intro e hraw k
  rcases n with ⟨running, out, run⟩
  cases run with
  | halt | next | callDone | callDoneEnd | callRanEnd =>
    simp only [Frame.Run.Node.head, reduceCtorEq] at head
  | @callRan _ f' pending pc' cr' raw' state _ stepped entered child returned rest =>
    simp only [Frame.Run.Node.head, Frame.Run.Head.callRan.injEq] at head
    obtain ⟨hf, hcr, hr, hpc, hs⟩ := head
    subst hf hcr hr hpc hs
    simp only [nodeRawItems, Frame.Run.Node.head, did, List.take_succ_cons, List.take_zero, callsAmong,
      List.filterMap_cons, List.filterMap_nil, List.mem_singleton] at made
    subst made
    have commits : Frame.settlementCommits f' raw' = true := by
      unfold Frame.settlementCommits
      dsimp only at success
      revert success
      generalize raw' >>= settle f' = r
      cases r with
      | error => intro h; cases h
      | ok v => cases v <;> first | (intro _; rfl) | (intro h; cases h)
    have kept := (return_keeps a ⟨running, out, .callRan stepped entered child returned rest⟩ f' cr' raw' pc' state rfl).1 e hraw commits
      (create_recipient_ne stepped code)
    exact kept.sload_eq k

/-- **The fees owed count afresh after a liquidity call, with the F7 walk's fact proved**:
`positionLast_after_eq_snapshotGrowth` with `afterLast` from `liquidity_afterLast_of_updated`. -/
theorem positionLast_after_eq_snapshotGrowth_ofWalk {S₀ listed : List Bytes}
    (apart : PreApart (S₀ ++ listed ++ constantPres)) {key : PoolKey} (idListed : key.idPre ∈ listed)
    {liq : CallMade} {F m : Frame.Run.Node} {G₀ : Ghost}
    (view : ManagerCallOnView liq.call F) (facts : FrameEntryFacts F) (inside : liq.inside = did F.run)
    (ctxEq : liq.call.message.context = F.start.context)
    (reply : ∀ out sf, F.exit = .ok (.finished out sf) → replyBytes? liq.call.result = some out)
    (seeded : HashedAmong S₀ (did F.run)) (hpoolId : (frameKey F).id = key.id)
    (hsel : calldataSelector F.start.context.calldata = selModifyLiquidity)
    (initial : RelOn (S₀ ++ listed) F.start.state.world G₀)
    (updated : liquidityUpdatedNode F = some m)
    (afterWords : ∀ e, F.exit = .ok e → ∀ k, sload manager liq.after k = sload manager e.state.world k)
    (untouched : ∀ op ∈ opsOf key (nodeRawItems m), ¬ op.IsLiquidityCallOn (positionNamed liq.call))
    (holds : 0 < positionLiquidity (nodeWorldN m) (positionNamed liq.call)) (i : Fin 2) :
    positionLast liq.after (positionNamed liq.call) i =
      feeGrowthInsideAt (snapshotWorld liq) (positionNamed liq.call).key i
        (positionNamed liq.call).lo (positionNamed liq.call).hi :=
  positionLast_after_eq_snapshotGrowth apart idListed view facts inside ctxEq reply seeded hpoolId hsel initial
    updated (liquidity_afterLast_of_updated view.frame view.finished facts.sized' hsel updated) afterWords
    untouched holds i

end Blanc.V4.Headline

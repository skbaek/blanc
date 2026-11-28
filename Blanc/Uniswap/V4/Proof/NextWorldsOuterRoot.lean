import Blanc.Chain.WordsHistoryTrace
import Blanc.Chain.WordsHistoryMessage
import Blanc.Uniswap.V4.Proof.OwedCodeRootCut

/-! The top-level entry and the raw/settled marker edges at their actual recorded indices. -/

namespace Blanc.V4.Proof.Owed

open Jaune Blanc.Chain

private theorem eventPoint_not_plain {b : Nat} {c : Bool} {o : List (List Address)}
    (ev : Frame.Run.Event) : ¬ Plain (eventPoint b c o ev).1 := by
  cases ev with
  | visit v => exact fun h => nomatch h.1
  | exit v =>
    unfold eventPoint
    dsimp only
    split <;> exact fun h => nomatch h.2.2.2.1

private theorem eventPoint_not_outer_destination {b : Nat} {c : Bool} {o : List (List Address)}
    (ev : Frame.Run.Event) :
    ¬ ((eventPoint b c o ev).1.visit = none ∧ (eventPoint b c o ev).1.closes = false) := by
  cases ev with
  | visit v => exact fun h => nomatch h.1
  | exit v =>
    unfold eventPoint
    dsimp only
    split <;> exact fun h => nomatch h.2

private theorem eventPairs_outer {a : Address} {code : ByteArray} (b : Nat) (c : Bool)
    (o : List (List Address)) (events : List Frame.Run.Event) :
    OuterPairs a code (eventPoints b c o events) := by
  intro i p q hp hq _ _ _ _ _ edge
  obtain ⟨pOuter, pe, _, rfl⟩ := eventPoints_getElem b c events o i p hp
  obtain ⟨qOuter, qe, _, rfl⟩ := eventPoints_getElem b c events o (i + 1) q hq
  exact False.elim (edge.elim (eventPoint_not_outer_destination qe) (eventPoint_not_plain pe))

private theorem finalEvent_head_halt {out : Except Fault Frame.Exit} {v : Frame.Run.Visit}
    (h : LastShape out (.visit v)) (hfin : Frame.rawFinished out = true) :
    v.node.head = .halt out := by
  change StaysIn v.node = false ∧ _ at h
  have hspawn : spawnOf v = none := h.2.2.resolve_right (fun he => by rw [hfin] at he; cases he)
  cases hh : v.node.head with
  | halt x => exact congrArg Frame.Run.Head.halt (h.2.1 x hh)
  | next | callDone =>
    have hf := h.1
    simp only [StaysIn, hh, reduceCtorEq] at hf
  | callRan | callDoneEnd | callRanEnd =>
    simp only [spawnOf, hh, reduceCtorEq] at hspawn

private theorem rawFinished_form {out : Except Fault Frame.Exit} (h : Frame.rawFinished out = true) :
    ∃ bytes s, out = .ok (.finished bytes s) := by
  cases out with
  | error => cases h
  | ok e =>
    cases e with
    | finished bytes s => exact ⟨bytes, s, rfl⟩
    | halted | reverted => cases h

private theorem root_raw_to_settled {a : Address} {code : ByteArray} (b : Nat) (root : Root)
    (hsize : code.size ≠ 0)
    (creation : root.frame.message.kind = .create → ∀ e, root.outcome = .ok e →
      (e.state.world.state.getCode root.frame.message.context.recipient).size = 0) :
    OuterPair a code (rawPoint b root) (settledPoint b root) := by
  intro hkept _ hc _ _ _
  have hcmt : Frame.settlementCommits root.frame root.outcome = true := hkept
  obtain ⟨out, gas, m, w, sub, trail, h⟩ := Frame.settlementCommits_iff.mp hcmt
  obtain ⟨e, he, hs⟩ := Except.bind_eq_ok h
  have hraw : (rawPoint b root).world = e.state.world := by
    unfold rawPoint
    dsimp only
    rw [he]
    cases e <;> rfl
  have hdep : root.frame.message.kind = .call ∨ root.frame.message.context.recipient ≠ a := by
    cases hk : root.frame.message.kind with
    | call => exact .inl rfl
    | create =>
      refine .inr fun ha => hsize ?_
      have hzero := creation hk e he
      rw [hraw] at hc
      rwa [ha, hc] at hzero
  have hset : (settledPoint b root).world = w := by
    change root.settled = _ at h
    change settledWorld root = w
    unfold settledWorld
    rw [h]
  apply OuterWordsMove.of_kept
  rw [hraw, hset]
  exact (settle_world hs).2 a hdep

/-- The edges from an actual root's last event to its raw outcome, and from that raw outcome
to its committed settlement, retain the protected account's words. -/
theorem root_outerPairs {a : Address} {code : ByteArray} (b : Nat) (root : Root)
    (hsize : code.size ≠ 0)
    (creation : root.frame.message.kind = .create → ∀ e, root.outcome = .ok e →
      (e.state.world.state.getCode root.frame.message.context.recipient).size = 0) :
    OuterPairs a code (rootPoints b root) := by
  rw [rootPoints_eq]
  have hmarkers : OuterPairs a code [rawPoint b root, settledPoint b root] :=
    outerPairs_append (outerPairs_single _) (outerPairs_single _) fun p q hp hq => by
      cases hp
      cases hq
      exact root_raw_to_settled b root hsize creation
  apply outerPairs_append (eventPairs_outer _ _ _ _) hmarkers
  intro p q hp hq hkp _ hc _ hsafe _
  obtain ⟨ev, hev, _, hlast, _⟩ := eventsFrom_last root.run root.outcome rfl [] true true [] 0
  obtain ⟨o, ho⟩ := eventPoints_getLast? b (Frame.settlementCommits root.frame root.outcome) [] hev
  change (eventPoints b (Frame.settlementCommits root.frame root.outcome) []
    (Frame.Run.eventsFrom root.run [] true true [] 0)).getLast? = some p at hp
  rw [ho, Option.some.injEq] at hp
  subst p
  cases hq
  rw [lastPoint_kept b _ o hlast] at hkp
  have hfin := Frame.raw_commits_of_settlementCommits (Bool.and_eq_true_iff.mp hkp).2
  cases ev with
  | exit v =>
    have hn := hlast.2
    rw [hfin] at hn
    cases hn
  | visit v =>
    obtain ⟨out, s, hs⟩ := rawFinished_form hfin
    have hh := finalEvent_head_halt hlast hfin
    rw [hs] at hh
    have hraw : (rawPoint b root).world = s.world := by
      unfold rawPoint
      dsimp only
      rw [hs]
      rfl
    apply OuterWordsMove.of_kept
    rw [hraw]
    exact finished_node_keeps_account (Or.inr (by
      change (v.node.start.state.world.state.getCode a).size ≠ 0
      change v.node.start.state.world.state.getCode a = code at hc
      rwa [hc])) (hsafe v rfl) hh

/-- The very first point of an entered native root is its running world's first visit. -/
theorem root_first_world {root : Root} (b : Nat) {pt : Point}
    (h : (rootPoints b root).head? = some pt) : pt.world = root.running.state.world := by
  obtain ⟨events, he⟩ := eventsFrom_head root.run [] true true [] 0
  rw [rootPoints_eq, Frame.Run.events, he, List.head?_append, eventPoints_head?, Option.some_or,
    Option.some.injEq] at h
  rw [← h]
  rfl

end Blanc.V4.Proof.Owed

namespace Blanc.V4.Proof.Owed

open Jaune Blanc.Chain

private theorem authorizationStep_transient {auth : Authorization} {input prepared : TopLevel.Input}
    {refund refund' : U256} (h : TopLevel.authorizationStep auth input refund = .ok (prepared, refund')) :
    prepared.checkpoint.world.transientStorage = input.checkpoint.world.transientStorage := by
  unfold TopLevel.authorizationStep at h
  dsimp only at h
  split_ifs at h
  · cases h; rfl
  · cases h; rfl
  · split at h
    · cases h; rfl
    · cases h
    · split_ifs at h <;> cases h <;> rfl

private theorem authorizationLoop_transient {auths : List Authorization} {input prepared : TopLevel.Input}
    {refund refund' : U256} (h : TopLevel.authorizationLoop auths input refund = .ok (prepared, refund')) :
    prepared.checkpoint.world.transientStorage = input.checkpoint.world.transientStorage := by
  induction auths generalizing input refund with
  | nil => cases h; rfl
  | cons auth rest ih =>
    unfold TopLevel.authorizationLoop at h
    obtain ⟨⟨mid, _⟩, hstep, hrem⟩ := Except.bind_eq_ok h
    exact (ih hrem).trans (authorizationStep_transient hstep)

private theorem prepare_top_transient {input : TopLevel.Input} {m : Message} {cp : Frame.State}
    {refund : Nat} (hn : input.message.context.block.rules.stateGas = none)
    (h : TopLevel.prepare input = .ok (.frame m cp refund)) :
    cp.world.transientStorage = input.checkpoint.world.transientStorage := by
  simp only [TopLevel.prepare, hn, TopLevel.prepareWithoutStateGas] at h
  split at h
  · split at h <;> cases h
    rfl
  · obtain ⟨⟨authorized, _⟩, ha, h⟩ := Except.bind_eq_ok h
    cases h
    have hτ : authorized.checkpoint.world.transientStorage = input.checkpoint.world.transientStorage := by
      unfold TopLevel.applyAuthorizations at ha
      split at ha
      · cases ha; rfl
      · obtain ⟨⟨mid, _⟩, hl, ha⟩ := Except.bind_eq_ok ha
        dsimp only at ha
        split at ha
        · cases ha
        · cases ha
          show mid.checkpoint.world.transientStorage = _
          exact authorizationLoop_transient hl
    unfold TopLevel.resolveCodeDelegation
    dsimp only
    split <;> exact hτ

private theorem topRun_frame_sources {input : TopLevel.Input} {f : Frame} {refund : Nat} {top : Frame.TopRun}
    (h : TopLevel.run input = .ok (.frame f refund top)) :
    TopLevel.prepare input = .ok (.frame f.message f.checkpoint refund) ∧ f.runTopWithRoot = .ok top := by
  unfold TopLevel.run at h
  obtain ⟨p, hp, hr⟩ := Except.bind_eq_ok h
  cases p with
  | refused => cases hr
  | frame m cp refund =>
    change Except.map (TopLevel.Run.frame ⟨m, cp⟩ refund) (Frame.mk m cp).runTopWithRoot = _ at hr
    obtain ⟨value, hv, h⟩ := map_ok_source hr
    cases h
    exact ⟨hp, hv⟩

private theorem topSettlement_state (input : TopLevel.Input) (f : Frame) (refund : Nat) (top : Frame.TopRun) :
    ((TopLevel.Run.frame f refund top).settlement input).state = (resultWorld f top.result).state := by
  unfold TopLevel.Run.settlement
  dsimp only
  cases input.message.context.block.rules.stateGas <;> cases top.result <;> rfl

private theorem entry_to_done_words {a : Address} {f : Frame} {root : Frame.TopRun}
    (hp : f.checkpoint.world.state.Protected a) (hdep : f.message.kind = .call ∨ f.message.context.recipient ≠ a)
    (htop : f.runTopWithRoot = .ok root) (he : root.root = none) (h : root.result.failed = false) :
    AccountKept a f.checkpoint.world (resultWorld f root.result) := by
  have ht := Frame.runTopWithRoot_root htop
  rw [he] at ht
  cases hen : enterWith f f.checkpoint with
  | run r => rw [hen] at ht; cases ht
  | done res =>
    unfold Frame.runTopWithRoot at htop
    rw [hen] at htop
    obtain ⟨res, hr, heq⟩ := map_ok_source htop
    cases heq
    rw [hr] at hen
    cases res with
    | halt | revert => cases h
    | success bytes gas m w sub trail => exact (enterWith_keeps_account a f f.checkpoint hp hdep).2 _ _ _ _ _ _ hen

/-- The actual top-level trace begins at a prepared checkpoint on the same transient context,
preserves words across native entry and the two exit markers, and ends on the reported
settlement state. -/
theorem top_outerTrace {input : TopLevel.Input} {run : TopLevel.Run} (a : Address) (code : ByteArray)
    (b : Nat) (hsize : code.size ≠ 0) (hnd : ¬ isValidDelegation code)
    (hn : input.message.context.block.rules.stateGas = none)
    (hempty : input.checkpoint.world.transientStorage = .empty)
    (h : TopLevel.run input = .ok run) :
    OuterTrace a code input.checkpoint.world.state (run.settlement input).state (topPoints b run) := by
  cases run with
  | refused rf => cases rf <;> exact OuterTrace.nil _ _ _
  | frame f refund top =>
    obtain ⟨hp, htop⟩ := topRun_frame_sources h
    let checkpoint : Point := {world := f.checkpoint.world, block := b}
    have hfirst p (hp' : (topPoints b (.frame f refund top)).head? = some p) :
        Plain p ∧ p.world.transientStorage = .empty ∧
          (input.checkpoint.world.state.getCode a = code → StorageUnchanged a input.checkpoint.world.state p.world.state) := by
      change some checkpoint = some p at hp'
      cases hp'
      refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, (prepare_top_transient hn hp).trans hempty, ?_⟩
      intro hc
      have hcode : HoldsContractCode input.checkpoint.world a := by
        change (input.checkpoint.world.state.getCode a).size ≠ 0 ∧
          ¬ isValidDelegation (input.checkpoint.world.state.getCode a)
        rw [hc]
        exact ⟨hsize, hnd⟩
      exact (prepare_accountKept hcode hn hp).storage
    have hnonempty : topPoints b (.frame f refund top) ≠ [] := by
      intro he
      change checkpoint :: _ = [] at he
      cases he
    cases hr : top.root with
    | none =>
      refine ⟨?_, hfirst, ?_, fun h => (hnonempty h).elim⟩
      · simp only [topPoints, hr]
        apply outerPairs_append (xs := [checkpoint]) (outerPairs_single _) (outerPairs_single _)
        intro p q hp' hq' _ hrest hc _ _ _
        cases hp'
        cases hq'
        have hsize' : (f.checkpoint.world.state.getCode a).size ≠ 0 := by
          change f.checkpoint.world.state.getCode a = code at hc
          rwa [hc]
        exact OuterWordsMove.of_kept (entry_to_done_words (Or.inr hsize') (prepared_deposit_other hsize' hp)
          htop hr hrest)
      · intro p hp'
        simp only [topPoints, hr, List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hp'
        subst p
        exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, (topSettlement_state input f refund top).symm⟩
    | some r =>
      let root := Root.ofEntry f r
      have hent : (TopLevel.Run.frame f refund top).enteredRoot = some root := by
        simp only [TopLevel.Run.enteredRoot, hr, Option.map_some, root]
      obtain ⟨_, hen⟩ := topLevel_root_prepared h hent
      obtain ⟨_, hnr⟩ := topLevel_root_context hn h hent
      refine ⟨?_, hfirst, ?_, fun h => (hnonempty h).elim⟩
      · simp only [topPoints, hr]
        apply outerPairs_append (xs := [checkpoint]) (ys := rootPoints b root) (outerPairs_single _)
          (root_outerPairs b root hsize (topLevel_create_raw_empty h hent hnr))
        intro p q hp' hq' _ _ hc _ _ _
        cases hp'
        have hw := root_first_world b hq'
        have hsize' : (f.checkpoint.world.state.getCode a).size ≠ 0 := by
          change f.checkpoint.world.state.getCode a = code at hc
          rwa [hc]
        apply OuterWordsMove.of_kept
        rw [hw]
        exact (enterWith_keeps_account a f f.checkpoint (Or.inr hsize')
          (prepared_deposit_other hsize' hp)).1 _ hen
      · intro p hp'
        simp only [topPoints, hr, rootPoints_eq, ← List.cons_append, List.getLast?_append,
          List.getLast?_cons_cons, List.getLast?_singleton, Option.some_or, Option.some.injEq] at hp'
        subst p
        have hset : root.settled = .ok top.result := Frame.runTopWithRoot_settled htop hr
        refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
        change (settledWorld root).state = _
        unfold settledWorld
        rw [hset, topSettlement_state]
        cases top.result <;> rfl

end Blanc.V4.Proof.Owed

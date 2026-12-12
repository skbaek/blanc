import Blanc.Uniswap.V4.Proof.SegmentSwapRules
import Blanc.Uniswap.V4.Proof.SegmentStretch
import Blanc.Uniswap.V4.Proof.SegmentEndFacts
import Blanc.Uniswap.V4.Proof.PriorStartsWalk
import Blanc.Uniswap.V4.Proof.SegmentSyncDeployed
import Blanc.Uniswap.V4.Proof.OwedUpdatePrefix
import Blanc.Uniswap.V4.Proof.SegmentFeeConfig
import Blanc.Lift.UniswapV4.PoolManager.SwapStoreOrigin

/-!
# Every segment of a public `swap` obeys the accounting rule

A finished public `swap` frame has at most three segments: from the entry to the `beforeSwap` call
when the hook is called (`swap_entry_rule`); the update segment, from the entry or from the
resumption after `beforeSwap` to the `afterSwap` call or to the frame's `RETURN`
(`swap_update_rule`); and, when `afterSwap` is called, the posting segment from its resumption to
the `RETURN` (`swap_posting_rule`). The walk from the entry (`swap_walk_fromEntry`), located at the
first call or finish after the update segment's start, places every call of the frame; each
segment is then classified by where it starts.

The walk needs the pool's stored view sane where the update starts. At the entry this is the
`entrySane` premise of `segmentRulesAt_swap_of`, which `segmentRulesAt_swap` discharges from the
segment's ghost (at the entry segment) or from `PriorStartsRelated` at the entry (later). After a
`beforeSwap` call that ran code it is `PriorStartsRelated` at the resumption; after one that
finished at entry the manager's words are those of the entry, which needs the manager protected at
the call (`RecipientOK F.start`).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager Blanc.V4

/-! ## Spine facts -/

/-- A node is not on the spine of the node after it. -/
private theorem not_mem_after {c r : Frame.Run.Node} (next : c.parentNext = some r) :
    c ∉ Frame.Run.spine r.run := fun h => by
  have back : r ∈ Frame.Run.spine c.run := by
    rw [spine_of_parentNext_some next]
    exact List.mem_cons_of_mem _ (spine_self_mem r)
  have same := spine_mem_antisymm h back
  subst same
  have len := congrArg List.length (spine_of_parentNext_some next)
  rw [List.length_cons] at len
  omega

/-- A quiet prefix to `c` is quiet up to every node between. -/
private theorem quietPrefix_between {a b c : Frame.Run.Node} (q : QuietPrefix a c)
    (hb : b ∈ Frame.Run.spine a.run) (hc : c ∈ Frame.Run.spine b.run) : QuietPrefix a b := by
  obtain ⟨pre, eq, quiet⟩ := q
  obtain ⟨P, hP⟩ := Keys.spine_split_of_mem hb
  obtain ⟨Q, hQ⟩ := Keys.spine_split_of_mem hc
  have same : pre = P ++ Q := List.append_cancel_right
    (by rw [eq, hP, hQ, List.append_assoc] : pre ++ Frame.Run.spine c.run = (P ++ Q) ++ Frame.Run.spine c.run)
  exact ⟨P, hP.symm, fun x hx => quiet x (same ▸ List.mem_append_left _ hx)⟩

/-- A call or finish reached quietly from `r` before a node whose spine is itself is that node. -/
private theorem boundary_eq_last {r last x : Frame.Run.Node} (q : QuietPrefix r last)
    (single : Frame.Run.spine last.run = [last]) (hx : x ∈ Frame.Run.spine r.run)
    (bound : (IsCallNode x || IsFinishNode x) = true) : x = last := by
  have h := q.boundary hx bound
  rw [single, List.mem_singleton] at h
  exact h

/-- The spine of a frame splits at a later node `n`, and so do the hashes up to a later `m`. -/
theorem segPreN_split {F n m : Frame.Run.Node} (hn : n ∈ Frame.Run.spine F.run)
    (hm : m ∈ Frame.Run.spine n.run) :
    ∃ P, Frame.Run.spine F.run = P ++ Frame.Run.spine n.run ∧
      segPreN F m = P.filterMap (fun w => hashedAt? (bare w)) ++ segPreN n m := by
  obtain ⟨pre, eq⟩ := Keys.spine_split_of_mem hn
  obtain ⟨tail, eqM⟩ := Keys.spine_split_of_mem hm
  have le : (Frame.Run.spine m.run).length ≤ (Frame.Run.spine n.run).length := by
    rw [eqM, List.length_append]; omega
  refine ⟨pre, eq, ?_⟩
  unfold segPreN segNodes
  rw [eq, List.length_append, show pre.length + (Frame.Run.spine n.run).length - (Frame.Run.spine m.run).length + 1 =
    pre.length + ((Frame.Run.spine n.run).length - (Frame.Run.spine m.run).length + 1) by omega,
    List.take_length_add_append, List.filterMap_append]

/-- The hashes from the entry to `m` are those before the segment start `n` and the segment's. -/
private theorem mem_fromEntry {F n m : Frame.Run.Node} {S : List Bytes} (hn : n ∈ Frame.Run.spine F.run)
    (hm : m ∈ Frame.Run.spine n.run) (prior : PriorFrameHashes F n S) :
    ∀ x ∈ S ++ segPreN F m, x ∈ S ++ segPreN n m := by
  obtain ⟨P, hP, split⟩ := segPreN_split hn hm
  intro x hx
  rw [split, ← List.append_assoc, List.mem_append, List.mem_append] at hx
  rcases hx with (inS | inP) | inSeg
  · exact List.mem_append_left _ inS
  · exact List.mem_append_left _ (prior P hP x inP)
  · exact List.mem_append_right _ inSeg

/-- The segment's hashes are among those from the entry. -/
private theorem mem_toEntry {F n m : Frame.Run.Node} {S : List Bytes} (hn : n ∈ Frame.Run.spine F.run)
    (hm : m ∈ Frame.Run.spine n.run) : ∀ x ∈ S ++ segPreN n m, x ∈ S ++ segPreN F m := by
  intro x hx
  rcases List.mem_append.mp hx with inS | inSeg
  · exact List.mem_append_left _ inS
  · exact List.mem_append_right _ (segPreN_subset hn hm inSeg)

/-- The separation of a segment's hashes covers those from the entry to an earlier node `b`. -/
private theorem apart_fromEntry {F n m b : Frame.Run.Node} {S : List Bytes} (hn : n ∈ Frame.Run.spine F.run)
    (hm : m ∈ Frame.Run.spine n.run) (hb : m ∈ Frame.Run.spine b.run) (prior : PriorFrameHashes F n S)
    (apart : PreApart (S ++ segPreN n m ++ constantPres)) : PreApart (S ++ segPreN F b ++ constantPres) := by
  refine preApart_sub apart fun x hx => ?_
  rcases List.mem_append.mp hx with inT | inC
  · refine List.mem_append_left _ (mem_fromEntry hn hm prior x ?_)
    rcases List.mem_append.mp inT with inS | inB
    · exact List.mem_append_left _ inS
    · exact List.mem_append_right _ (segPreN_subset_end hb inB)
  · exact List.mem_append_right _ inC

/-- A call node hashes nothing. -/
private theorem hashedAt_call {w : Frame.Run.Node} (call : IsCallNode w = true) : hashedAt? (bare w) = none := by
  obtain ⟨op, hop⟩ := isCallNode_getOp call
  unfold hashedAt? bare Frame.Run.Node.start Frame.Running.getOp at *
  dsimp only at hop ⊢
  rw [hop]

/-- The hashes from the entry through a call that starts a segment are hashed before it. -/
private theorem prior_through_call {F c : Frame.Run.Node} {S : List Bytes} (hc : c ∈ Frame.Run.spine F.run)
    (call : IsCallNode c = true) (prior : PriorFrameHashes F c S) : ∀ x ∈ segPreN F c, x ∈ S := by
  obtain ⟨P, hP, split⟩ := segPreN_split hc (spine_self_mem c)
  obtain ⟨tl, htl⟩ : ∃ tl, Frame.Run.spine c.run = c :: tl := by
    have zero := Blanc.Chain.spine_zero c.run
    cases h : Frame.Run.spine c.run with
    | nil => rw [h] at zero; cases zero
    | cons a tl =>
      rw [h] at zero
      cases zero
      exact ⟨tl, rfl⟩
  have own : segPreN c c = [] := by
    unfold segPreN segNodes
    rw [htl, Nat.sub_self, Nat.zero_add, List.take_succ_cons, List.take_zero, List.filterMap_cons,
      hashedAt_call call, List.filterMap_nil]
  intro x hx
  rw [split, own, List.append_nil] at hx
  exact prior P hP x hx

/-- Hashes before a later node include those before an earlier one. -/
private theorem PriorFrameHashes.earlier {F r n : Frame.Run.Node} {T : List Bytes}
    (nR : n ∈ Frame.Run.spine r.run) (prior : PriorFrameHashes F n T) : PriorFrameHashes F r T := by
  intro P hP x hx
  obtain ⟨R, hR⟩ := Keys.spine_split_of_mem nR
  refine prior (P ++ R) (by rw [hP, hR, List.append_assoc]) x ?_
  rw [List.filterMap_append]
  exact List.mem_append_left _ hx

/-- The spine before a node after a call contains the call. -/
private theorem prefix_through_call {F c r n : Frame.Run.Node} (hc : c ∈ Frame.Run.spine F.run)
    (next : c.parentNext = some r) (nR : n ∈ Frame.Run.spine r.run) :
    ∃ P, Frame.Run.spine F.run = P ++ Frame.Run.spine n.run ∧ c ∈ P := by
  obtain ⟨Q, hQ⟩ := Keys.spine_split_of_mem hc
  obtain ⟨R, hR⟩ := Keys.spine_split_of_mem nR
  refine ⟨Q ++ c :: R, ?_, List.mem_append_right _ List.mem_cons_self⟩
  rw [hQ, spine_of_parentNext_some next, hR, List.append_assoc, List.cons_append]

/-- A call that resumes its caller ran code or finished at entry. -/
private theorem ran_or_done {c r : Frame.Run.Node} (call : IsCallNode c = true) (next : c.parentNext = some r) :
    IsRanCall c = true ∨ IsDoneCall c = true := by
  rcases c with ⟨st, out, run⟩
  cases run with
  | callRan => exact Or.inl rfl
  | callDone => exact Or.inr rfl
  | next => exact absurd call Bool.false_ne_true
  | halt | callDoneEnd | callRanEnd => cases next

/-- A call that ran code did not finish at entry. -/
private theorem ran_not_done {c : Frame.Run.Node} (ran : IsRanCall c = true) : IsDoneCall c = false := by
  rcases c with ⟨st, out, run⟩
  cases run <;> first | rfl | exact absurd ran Bool.false_ne_true

/-- The key's two preimages are hashed from the entry up to any call or finish of the frame. -/
private theorem key_hashed {F x : Frame.Run.Node} (frame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true)
    (sel : calldataSelector F.start.context.calldata = selSwap) (hx : x ∈ Frame.Run.spine F.run)
    (bound : (IsCallNode x || IsFinishNode x) = true) :
    ∀ T, (∀ y ∈ segPreN F x, y ∈ T) → frameKey F ∈ poolKeysOf T := fun _ sub =>
  mem_poolKeysOf_iff.mpr ⟨sub _ (managerFrame_swapKey_hashed frame finished sel hx bound),
    sub _ (managerFrame_swapPool_hashed frame finished sel hx bound)⟩

/-- A segment that starts at the frame's entry has no credit below zero. -/
private theorem creditStatic_entry_nonneg (F : Frame.Run.Node) (w₀ w₁ : World) (c : Address) :
    0 ≤ creditStatic F none F w₀ w₁ c := by
  unfold creditStatic startSpawnN
  simp only [Option.bind_none, ite_self, add_zero]
  split
  · exact_mod_cast Nat.zero_le _
  · exact le_refl 0

/-- A segment resumed from nothing has nothing posted by a resumed call. -/
private theorem pendingOf_none (c : Address) (ctx : CallContext) : pendingOf c ctx (startSpawnN none) = 0 := rfl

/-! ## The segments after the update starts -/

private theorem selAfterSwap_ne_transfer : selAfterSwap ≠ selTransfer := by decide +kernel

/-- **The update and posting segments, from the walk at the first boundary `b` after the update's
start `u0`.** A segment starts either at `u0` (or at a call that finished at entry and resumes at
`u0`), on `u0`'s words, and is the update segment; or it resumes from a call after `u0`, which is
the `afterSwap` call, and is the posting segment. -/
private theorem swap_after_update {F u0 b n m : Frame.Run.Node} {S : List Bytes} {prev : Option Frame.Run.Node}
    {G : Ghost} (frame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true)
    (sel : calldataSelector F.start.context.calldata = selSwap)
    (start : SegStartDone F prev n) (finish : SegEndN n m) (prior : PriorFrameHashes F n S)
    (unlockKeep : PriorCallsKeepUnlocked F prev n) (keep : PriorKeepsPrice F n S)
    (code : ((nodeWorldN n).state.get manager).code.size ≠ 0)
    (apart : PreApart (S ++ segPreN n m ++ constantPres))
    (fresh : FreshZero S (segPreN n m) (nodeWorldN n))
    (parse : ParseZero S (S ++ segPreN n m) (nodeWorldN n)) (related : RelOn S (nodeWorldN n) G)
    (entry : sqrtPrice F.start.state.world (frameKey F) ≠ 0)
    (u0F : u0 ∈ Frame.Run.spine F.run) (u0quiet : IsCallNode u0 = false)
    (qb : QuietPrefix u0 b) (bb : (IsCallNode b || IsFinishNode b) = true)
    (walk : SwapUpdateTail (S ++ segPreN F b) F u0 (nodeWorldN u0) b)
    (unlocked0 : Unlocked (nodeWorldN u0)) (price0 : sqrtPrice (nodeWorldN u0) (frameKey F) ≠ 0)
    (place : (WordsEq (nodeWorldN n) (nodeWorldN u0) ∧ (n = u0 ∨ IsDoneCall n = true ∧ n.parentNext = some u0) ∧
        (∀ c, pendingOf c F.start.context (startSpawnN prev) = 0) ∧
        (∀ c, 0 ≤ creditStatic F prev n (nodeWorldN n) (nodeWorldN m) c)) ∨
      ∃ c, prev = some c ∧ c ∈ Frame.Run.spine u0.run) :
    (∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧ SessionEffect F S prev n m G G') ∧
      SwapFeeStep F S prev n m := by
  obtain ⟨event, q, res, cur, eventU, bEvent, upd, tail⟩ := walk
  have nF := start.mem
  have mF : m ∈ Frame.Run.spine F.run := mem_spine_trans nF finish.1
  have recipient : F.start.context.recipient = manager := eq_of_beq frame.runsAs
  have qe : QuietPrefix u0 event := quietPrefix_between qb eventU bEvent
  have lastFacts {last : Frame.Run.Node} (run : SFunc.RunSpine cert last (.last .return_) none) :
      Frame.Run.spine last.run = [last] ∧ IsCallNode last = false ∧ nodeSpawn last = none := by
    obtain ⟨next, call, spawn⟩ := terminal_node_facts run
    exact ⟨spine_of_parentNext_none next, call, spawn⟩
  rcases place with ⟨words, pos, pend0, credit0⟩ | ⟨c, hprev, cU⟩
  · -- The update segment.
    have uN : u0 ∈ Frame.Run.spine n.run := by
      rcases pos with eqn | ⟨_, nx⟩
      · rw [eqn]; exact spine_self_mem u0
      · rw [spine_of_parentNext_some nx]; exact List.mem_cons_of_mem _ (spine_self_mem u0)
    have mU : m ∈ Frame.Run.spine u0.run := by
      rcases pos with eqn | ⟨done, nx⟩
      · rw [← eqn]; exact finish.1
      · have h := finish.1
        rw [spine_of_parentNext_some nx, List.mem_cons] at h
        refine h.resolve_left fun e => ?_
        have f := finish.2.2.1 e
        rw [e, done] at f
        cases f
    have bU : b ∈ Frame.Run.spine u0.run := qb.suffix.subset (spine_self_mem b)
    have mb : m = b := by
      have mInB := qb.boundary mU finish.2.1
      by_contra ne
      have bN : b ∈ Frame.Run.spine n.run := mem_spine_trans uN bU
      rcases finish.2.2.2 b bN mInB (Ne.symm ne) with quietB | ⟨eqb, doneB⟩
      · rw [bb] at quietB; cases quietB
      · rcases pos with eqn | ⟨_, nx⟩
        · have call := isDoneCall_isCall doneB
          rw [eqb, eqn, u0quiet] at call
          cases call
        · exact not_mem_after nx (eqb ▸ bU)
    subst mb
    have sub := mem_fromEntry (S := S) nF finish.1 prior
    have sub' := mem_toEntry (S := S) nF finish.1
    have unlockedN : Unlocked (nodeWorldN n) := by
      unfold Unlocked
      rw [← words.2]
      exact unlocked0
    have priceN : sqrtPrice (nodeWorldN n) (frameKey F) ≠ 0 := by
      have p := price0
      unfold sqrtPrice slot0 at p ⊢
      rwa [← words.1]
    have listedEnd : frameKey F ∈ poolKeysOf (S ++ segPreN n m) :=
      key_hashed frame finished sel mF finish.2.1 _ fun y hy => sub y (List.mem_append_right _ hy)
    have rel0 := (extend_segment_book_of_words fresh parse related (WordsEq.refl _)).1
    have ord := (RelOn.frameKey_initialized (F := F) rel0 (fun _ _ => priceN) entry listedEnd).2.2
    have distinct : (frameKey F).currency0 ≠ (frameKey F).currency1 := fun h => by
      rw [h] at ord
      exact lt_irrefl _ ord
    have persistent := swap_segment_persistentFrame frame finished sel start finish prior code
    have initialized : (poolView (nodeWorldN u0) (frameKey F)).sqrtPrice ≠ 0 := by
      rw [poolView_sqrtPrice]; exact price0
    rcases tail with ⟨first, last, hD, cD, hook, c0, c1, q1, q2, halt, sum, posted, cur0, cur1⟩ |
      ⟨site, sp, resumed, first, last, hD, cD, hook, c0, c1, q0, siteWorld, spawn, value, selA, w1, w2, w9,
        next, result, q1, q2, halt, sum, posted, cur0, cur1⟩
    · obtain ⟨single, _, lastSpawn⟩ := lastFacts halt
      obtain rfl : m = last := boundary_eq_last (q1.trans q2) single bEvent finish.2.1
      have firstN : first ∈ Frame.Run.spine n.run :=
        mem_spine_trans uN (mem_spine_trans eventU (q1.suffix.subset (spine_self_mem first)))
      obtain ⟨chain, listedL⟩ := SwapPosted.postings (T := S) posted cur0 cur1 recipient firstN finish.2.1 apart
      refine swap_update_rule words sub sub' upd listedEnd distinct initialized chain listedL le_rfl unlockedN
        (fun c => ?_) persistent apart fresh parse related
      rw [lastSpawn, postedSum_swapTail distinct upd.swapped sum c, pend0 c]
      have z1 : pendingOf c F.start.context none = 0 := rfl
      have z2 : openedAllow c F.start.context none = 0 := rfl
      rw [z1, z2, Int.cast_zero, Nat.cast_zero]
      linarith [credit0 c]
    · have siteCall : IsCallNode site = true := isCallNode_of_spawn (v := bare site) spawn
      have siteU : site ∈ Frame.Run.spine u0.run :=
        mem_spine_trans eventU (q0.suffix.subset (spine_self_mem site))
      have mSite : m ∈ Frame.Run.spine site.run := q0.boundary bEvent finish.2.1
      have siteM : site ∈ Frame.Run.spine m.run :=
        qb.boundary siteU (by rw [siteCall, Bool.true_or])
      obtain rfl : site = m := spine_mem_antisymm siteM mSite
      refine swap_update_rule (L := []) words sub sub' upd listedEnd distinct initialized siteWorld
        (fun p hp _ => nomatch hp) (by decide) unlockedN (fun c => ?_) persistent apart fresh parse related
      have z : postedSum [] c = 0 := rfl
      rw [z, spawn, pendingOf_afterSwap frame.runsAs upd.swapped selA w1 w2 w9 c,
        openedAllow_zero_of_value value (by rw [selA]; exact selAfterSwap_ne_transfer) c, pend0 c]
      rw [Int.cast_zero, Nat.cast_zero]
      linarith [credit0 c]
  · -- The posting segment.
    have cBound (call : IsCallNode c = true) : (IsCallNode c || IsFinishNode c) = true := by
      rw [call, Bool.true_or]
    have cCall : IsCallNode c = true := by
      rcases start with ⟨h, _⟩ | ⟨c', h, _, ran, _⟩ | ⟨h, _, done⟩
      · rw [hprev] at h; cases h
      · cases Option.some.inj (hprev.symm.trans h)
        exact (isRanCall_isCallNode ran).1
      · cases Option.some.inj (hprev.symm.trans h)
        exact isDoneCall_isCall done
    have cEvent := qe.boundary cU (cBound cCall)
    rcases tail with ⟨first, last, hD, cD, hook, c0, c1, q1, q2, halt, sum, posted, cur0, cur1⟩ |
      ⟨site, sp, resumed, first, last, hD, cD, hook, c0, c1, q0, siteWorld, spawn, value, selA, w1, w2, w9,
        next, result, q1, q2, halt, sum, posted, cur0, cur1⟩
    · obtain ⟨single, lastCall, _⟩ := lastFacts halt
      have := boundary_eq_last (q1.trans q2) single cEvent (cBound cCall)
      rw [this, lastCall] at cCall
      cases cCall
    · obtain ⟨single, lastCall, lastSpawn⟩ := lastFacts halt
      have siteCall : IsCallNode site = true := isCallNode_of_spawn (v := bare site) spawn
      have cSite := q0.boundary cEvent (cBound cCall)
      have cIsSite : c = site := by
        rw [spine_of_parentNext_some next, List.mem_cons] at cSite
        refine cSite.resolve_right fun inR => ?_
        have := boundary_eq_last (q1.trans q2) single inR (cBound cCall)
        rw [this, lastCall] at cCall
        cases cCall
      subst cIsSite
      have siteF : c ∈ Frame.Run.spine F.run := mem_spine_trans u0F cU
      have siteBound := cBound siteCall
      have resumedF : resumed ∈ Frame.Run.spine F.run := mem_spine_trans siteF (by
        rw [spine_of_parentNext_some next]; exact List.mem_cons_of_mem _ (spine_self_mem resumed))
      have unlockedSite : Unlocked (nodeWorldN c) := by
        unfold Unlocked nodeWorldN Blanc.Chain.tload
        rw [siteWorld, upd.transient]
        exact unlocked0
      -- The segment resumes at the resumption or at the call.
      obtain ⟨words, unlockedN, mR, firstN, listedS⟩ :
          WordsEq (nodeWorldN n) (nodeWorldN resumed) ∧ Unlocked (nodeWorldN n) ∧
            m ∈ Frame.Run.spine resumed.run ∧ first ∈ Frame.Run.spine n.run ∧ frameKey F ∈ poolKeysOf S := by
        rcases start with ⟨h, _⟩ | ⟨c', h, _, ran, next'⟩ | ⟨h, _, done⟩
        · rw [hprev] at h; cases h
        · cases Option.some.inj (hprev.symm.trans h)
          obtain rfl : n = resumed := Option.some.inj (next'.symm.trans next)
          obtain ⟨P, hP, inP⟩ := prefix_through_call siteF next (spine_self_mem n)
          obtain ⟨reply, g, meter, subs, trail, res⟩ := result
          exact ⟨WordsEq.refl _,
            (unlockKeep c (Or.inl ⟨P, hP, inP⟩) siteCall).1 sp reply g meter _ subs trail spawn res unlockedSite,
            finish.1, q1.suffix.subset (spine_self_mem first),
            key_hashed frame finished sel siteF siteBound S (segPreN_prior siteF next S prior)⟩
        · cases Option.some.inj (hprev.symm.trans h)
          have mR : m ∈ Frame.Run.spine resumed.run := by
            have hm := finish.1
            rw [spine_of_parentNext_some next, List.mem_cons] at hm
            refine hm.resolve_left fun e => ?_
            have f := finish.2.2.1 e
            rw [e, done] at f
            cases f
          refine ⟨WordsEq.of_kept (parentNext_done_keeps done next (protected_of_code code)), unlockedSite, mR,
            ?_, key_hashed frame finished sel siteF siteBound S (prior_through_call siteF siteCall prior)⟩
          rw [spine_of_parentNext_some next]
          exact List.mem_cons_of_mem _ (q1.suffix.subset (spine_self_mem first))
      obtain rfl : m = last := boundary_eq_last (q1.trans q2) single mR finish.2.1
      have ord := (RelOn.frameKey_initialized (F := F) related keep entry listedS).2.2
      have distinct : (frameKey F).currency0 ≠ (frameKey F).currency1 := fun h => by
        rw [h] at ord
        exact lt_irrefl _ ord
      exact swap_posting_rule frame words hprev spawn selA w1 w2 w9 upd.swapped distinct posted cur0 cur1 sum
        firstN finish.2.1 lastSpawn unlockedN apart fresh parse related

/-! ## The frame -/

private theorem beforeSwap_selectors :
    selBeforeSwap ≠ selAfterSwap ∧ selBeforeSwap ≠ selAfterAdd ∧ selBeforeSwap ≠ selAfterRemove ∧
      selBeforeSwap ≠ selBalanceOf := by
  decide +kernel

/-- **Every segment of a finished public swap**, given the sanity of the pool's stored view at the
entry and the manager's protection at every call of the frame. -/
private theorem swap_segment_of_sane {F n m : Frame.Run.Node} {S : List Bytes} {prev : Option Frame.Run.Node} {G : Ghost}
    (sel : calldataSelector F.start.context.calldata = selSwap)
    (frame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true) (sized : FrameSized F)
    (start : SegStartDone F prev n) (finish : SegEndN n m) (prior : PriorFrameHashes F n S)
    (unlockKeep : PriorCallsKeepUnlocked F prev n) (keep : PriorKeepsPrice F n S)
    (starts : PriorStartsRelated F n)
    (code : ((nodeWorldN n).state.get manager).code.size ≠ 0)
    (apart : PreApart (S ++ segPreN n m ++ constantPres))
    (fresh : FreshZero S (segPreN n m) (nodeWorldN n))
    (parse : ParseZero S (S ++ segPreN n m) (nodeWorldN n)) (related : RelOn S (nodeWorldN n) G)
    (entrySane : ViewSane (poolView F.start.state.world (frameKey F)))
    (protect : ∀ c sp, c ∈ Frame.Run.spine F.run → nodeSpawn c = some sp →
      c.start.state.world.state.Protected manager) :
    (∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧ SessionEffect F S prev n m G G') ∧
      SwapFeeStep F S prev n m := by
  have nF := start.mem
  have mF : m ∈ Frame.Run.spine F.run := mem_spine_trans nF finish.1
  obtain ⟨b, before, after, split, bb, quietB, mb⟩ := firstBoundary_split mF finish.2.1
  have bF : b ∈ Frame.Run.spine F.run := by
    rw [split]; exact List.mem_append_right _ List.mem_cons_self
  have qb : QuietPrefix F b := by
    obtain ⟨P, hP⟩ := Keys.spine_split_of_mem bF
    exact quietPrefix_of_firstBoundary split quietB ⟨P, hP.symm⟩ (spine_self_mem b)
  obtain ⟨-, -, -, -, -, -, -, -, -, entry, -⟩ := manager_swap_input frame finished sized sel bF bb
  have unl0 := manager_swap_unlocked frame finished sized sel
  have entryQuiet := managerFrame_entry_not_call frame
  rcases swap_walk_fromEntry frame finished sized sel bF bb (apart_fromEntry nF finish.1 mb prior apart) with
    ⟨_, walk⟩ | ⟨other, enabled, site, sp, resumed, ⟨preS, siteWorld, spawn, value, selB, next, result⟩, _, _⟩
  · -- `beforeSwap` is skipped: the update starts at the entry.
    refine swap_after_update frame finished sel start finish prior unlockKeep keep code apart fresh parse related
      entry (spine_self_mem F) entryQuiet qb bb (walk entrySane) unl0 entry ?_
    rcases start with ⟨hp, hn⟩ | ⟨c, hprev, cF, _, _⟩ | ⟨hprev, nF', _⟩
    · refine Or.inl ⟨by rw [hn]; exact WordsEq.refl _, Or.inl hn, fun c => ?_, fun c => ?_⟩
      · rw [hp]
        exact pendingOf_none c F.start.context
      · rw [hp, hn]
        exact creditStatic_entry_nonneg F _ _ c
    · exact Or.inr ⟨c, hprev, cF⟩
    · exact Or.inr ⟨n, hprev, nF'⟩
  · -- `beforeSwap` is called at `site`.
    have siteCall : IsCallNode site = true := isCallNode_of_spawn (v := bare site) spawn
    have siteF : site ∈ Frame.Run.spine F.run := preS.suffix.subset (spine_self_mem site)
    have siteBound : (IsCallNode site || IsFinishNode site) = true := by rw [siteCall, Bool.true_or]
    have resumedF : resumed ∈ Frame.Run.spine F.run := mem_spine_trans siteF (by
      rw [spine_of_parentNext_some next]; exact List.mem_cons_of_mem _ (spine_self_mem resumed))
    have callsInSite (c : Frame.Run.Node) (hc : c ∈ Frame.Run.spine F.run) (call : IsCallNode c = true) :
        c = site ∨ c ∈ Frame.Run.spine resumed.run := by
      have h := preS.boundary hc (by rw [call, Bool.true_or])
      rw [spine_of_parentNext_some next, List.mem_cons] at h
      exact h
    obtain ⟨n1, n2, n3, n4⟩ := beforeSwap_selectors
    have pendSite (c : Address) : pendingOf c F.start.context (startSpawnN (some site)) = 0 := by
      change pendingOf c _ (nodeSpawn site) = 0
      rw [spawn]
      exact pendingOf_zero_of_selector (by rw [selB]; exact n1) (by rw [selB]; exact n2) (by rw [selB]; exact n3) c
    have creditSite (n' : Frame.Run.Node) (w₀ w₁ : World) (c : Address) :
        0 ≤ creditStatic F (some site) n' w₀ w₁ c :=
      le_of_eq (creditStatic_zero_of_resumed F n' w₀ w₁ c rfl spawn (by rw [selB]; exact n4)).symm
    by_cases atEntry : prev = none ∧ n = F
    · -- The entry segment ends at the call.
      obtain ⟨rfl, rfl⟩ := atEntry
      have mSite := preS.boundary finish.1 finish.2.1
      have endSite : m = site := by
        by_contra ne
        rcases finish.2.2.2 site siteF mSite (fun e => ne e.symm) with q | ⟨e, _⟩
        · rw [siteBound] at q; cases q
        · rw [e, entryQuiet] at siteCall; cases siteCall
      rw [endSite]
      exact ⟨swap_entry_rule siteWorld spawn value selB (endSite ▸ fresh) (endSite ▸ parse) related,
        .unchanged fun c => congrArg (fun w => protocolFeesAccrued w c) siteWorld⟩
    · -- Every later segment lies after the resumption.
      have later : (n = resumed ∧ IsRanCall site = true ∧ prev = some site) ∨
          (n = site ∧ IsDoneCall site = true ∧ prev = some site) ∨
          (∃ c, prev = some c ∧ c ∈ Frame.Run.spine resumed.run ∧ n ∈ Frame.Run.spine resumed.run) := by
        rcases start with h | ⟨c, hprev, cF, ran, nx⟩ | ⟨hprev, nF', done⟩
        · exact absurd h atEntry
        · rcases callsInSite c cF (isRanCall_isCallNode ran).1 with rfl | cR
          · exact Or.inl ⟨Option.some.inj (nx.symm.trans next), ran, hprev⟩
          · refine Or.inr (Or.inr ⟨c, hprev, cR, mem_spine_trans cR ?_⟩)
            rw [spine_of_parentNext_some nx]
            exact List.mem_cons_of_mem _ (spine_self_mem n)
        · rcases callsInSite n nF' (isDoneCall_isCall done) with rfl | nR
          · exact Or.inr (Or.inl ⟨rfl, done, hprev⟩)
          · exact Or.inr (Or.inr ⟨n, hprev, nR, nR⟩)
      have mR : m ∈ Frame.Run.spine resumed.run := by
        rcases later with ⟨rfl, _, _⟩ | ⟨rfl, done, _⟩ | ⟨_, _, _, nR⟩
        · exact finish.1
        · have hm := finish.1
          rw [spine_of_parentNext_some next, List.mem_cons] at hm
          refine hm.resolve_left fun e => ?_
          have f := finish.2.2.1 e
          rw [e, done] at f
          cases f
        · exact mem_spine_trans nR finish.1
      obtain ⟨b₂, before₂, after₂, split₂, bb₂, quietB₂, mb₂⟩ := firstBoundary_split mR finish.2.1
      have b₂R : b₂ ∈ Frame.Run.spine resumed.run := by
        rw [split₂]; exact List.mem_append_right _ List.mem_cons_self
      have qb₂ : QuietPrefix resumed b₂ := by
        obtain ⟨P, hP⟩ := Keys.spine_split_of_mem b₂R
        exact quietPrefix_of_firstBoundary split₂ quietB₂ ⟨P, hP.symm⟩ (spine_self_mem b₂)
      have b₂F := mem_spine_trans resumedF b₂R
      rcases swap_walk_fromEntry frame finished sized sel b₂F bb₂ (apart_fromEntry nF finish.1 mb₂ prior apart) with
        ⟨skipB, _⟩ | ⟨_, _, site', sp', resumed', ⟨preS', _, spawn', _, _, next', _⟩, _, later'⟩
      · rcases skipB with h | h
        · exact absurd h other
        · exact absurd h enabled
      have site'Call : IsCallNode site' = true := isCallNode_of_spawn (v := bare site') spawn'
      have site'F : site' ∈ Frame.Run.spine F.run := preS'.suffix.subset (spine_self_mem site')
      have same : site' = site := spine_mem_antisymm
        (preS.boundary site'F (by rw [site'Call, Bool.true_or])) (preS'.boundary siteF siteBound)
      subst same
      obtain rfl : resumed' = resumed := Option.some.inj (next'.symm.trans next)
      obtain ⟨_, tailOf⟩ := later' fun e => not_mem_after next (e ▸ b₂R)
      have resumeQuiet := solvency_resumeNotCall F frame site' siteF siteCall resumed' next
      obtain ⟨sane, price0, unlocked0, place⟩ :
          ViewSane (poolView resumed'.start.state.world (frameKey F)) ∧
            sqrtPrice (nodeWorldN resumed') (frameKey F) ≠ 0 ∧ Unlocked (nodeWorldN resumed') ∧
            ((WordsEq (nodeWorldN n) (nodeWorldN resumed') ∧
                (n = resumed' ∨ IsDoneCall n = true ∧ n.parentNext = some resumed') ∧
                (∀ c, pendingOf c F.start.context (startSpawnN prev) = 0) ∧
                (∀ c, 0 ≤ creditStatic F prev n (nodeWorldN n) (nodeWorldN m) c)) ∨
              ∃ c, prev = some c ∧ c ∈ Frame.Run.spine resumed'.run) := by
        rcases ran_or_done siteCall next with ran | done
        · -- The hook ran code: the resumption is a segment start related by a ghost.
          have nR : n ∈ Frame.Run.spine resumed'.run := by
            rcases later with ⟨rfl, _, _⟩ | ⟨_, done, _⟩ | ⟨_, _, _, nR⟩
            · exact spine_self_mem _
            · rw [ran_not_done ran] at done; cases done
            · exact nR
          obtain ⟨S₀, G₀, prior₀, keep₀, rel₀, -⟩ :=
            starts (some site') resumed' (Or.inr (Or.inl ⟨site', rfl, siteF, ran, next⟩)) nR
          have listed₀ := key_hashed frame finished sel siteF siteBound S₀ (segPreN_prior siteF next S₀ prior₀)
          have price0 := keep₀.price listed₀ entry
          obtain ⟨hk, hp⟩ := mem_poolKeysOf_iff.mp listed₀
          obtain ⟨P, hP, inP⟩ := prefix_through_call siteF next nR
          obtain ⟨reply, g, meter, subs, trail, res⟩ := result
          have unlockedSite : Unlocked (nodeWorldN site') := by
            unfold nodeWorldN; rw [siteWorld]; exact unl0
          refine ⟨viewSane_of_relOn hk hp rel₀ (by rw [poolView_sqrtPrice]; exact price0), price0,
            (unlockKeep site' (Or.inl ⟨P, hP, inP⟩) siteCall).1 sp reply g meter _ subs trail spawn res unlockedSite,
            ?_⟩
          rcases later with ⟨rfl, _, hprev⟩ | ⟨_, done, _⟩ | ⟨c, hprev, cR, _⟩
          · refine Or.inl ⟨WordsEq.refl _, Or.inl rfl, ?_, ?_⟩
            · rw [hprev]; exact pendSite
            · rw [hprev]; exact creditSite _ _ _
          · rw [ran_not_done ran] at done; cases done
          · exact Or.inr ⟨c, hprev, cR⟩
        · -- The hook finished at entry: the resumption has the entry's manager words.
          have words := WordsEq.of_kept (parentNext_done_keeps done next (protect site' sp siteF spawn))
          have toEntry (k : Nat) : sload manager (nodeWorldN resumed') k = sload manager F.start.state.world k :=
            (words.1 k).trans (congrArg (fun w => sload manager w k) siteWorld)
          have price0 : sqrtPrice (nodeWorldN resumed') (frameKey F) ≠ 0 := by
            have p := entry
            unfold sqrtPrice slot0 at p ⊢
            rwa [toEntry]
          have unlocked0 : Unlocked (nodeWorldN resumed') := by
            unfold Unlocked nodeWorldN
            rw [words.2, siteWorld]
            exact unl0
          have viewEq : poolView resumed'.start.state.world (frameKey F) =
              poolView F.start.state.world (frameKey F) := poolView_congr toEntry _
          refine ⟨by rw [viewEq]; exact entrySane, price0, unlocked0, ?_⟩
          rcases later with ⟨_, ran, _⟩ | ⟨rfl, _, hprev⟩ | ⟨c, hprev, cR, _⟩
          · rw [ran_not_done ran] at done; cases done
          · refine Or.inl ⟨words, Or.inr ⟨done, next⟩, ?_, ?_⟩
            · rw [hprev]; exact pendSite
            · rw [hprev]; exact creditSite _ _ _
          · exact Or.inr ⟨c, hprev, cR⟩
      exact swap_after_update frame finished sel start finish prior unlockKeep keep code apart fresh parse related
        entry resumedF resumeQuiet qb₂ bb₂ (tailOf sane) unlocked0 price0 place

/-- The swap selector word names `swap`. -/
private theorem swap_selector {F : Frame.Run.Node}
    (sel : managerSelectorWord F.start.context = Nat.toU256 0xf3cd914c) :
    calldataSelector F.start.context.calldata = selSwap :=
  (calldataSelector_eq_of_managerSelectorWord (by decide) sel).trans selSwap_eq.symm

/-- Under the recipient invariant every call of a manager frame is made with the manager
protected. -/
private theorem call_protected {F : Frame.Run.Node} (frame : ManagerFrame F) (recipients : RecipientOK F.start)
    (c : Frame.Run.Node) (sp : Spawn) (hc : c ∈ Frame.Run.spine F.run) (spawn : nodeSpawn c = some sp) :
    c.start.state.world.state.Protected manager := by
  obtain ⟨_, _, hs⟩ := spawnOf_step spawn
  have hctx := spine_context F.run c hc
  rw [← (eq_of_beq frame.runsAs : F.start.context.recipient = manager), ← hctx]
  exact spawner_protected hs (spine_recipientOK recipients hc)

/-- **Every segment of the deployed manager's public `swap` obeys the accounting rule**, given the
sanity of the pool's stored view at the frame's entry wherever its stored price is nonzero. The
recipient invariant (for a `beforeSwap` call that finishes at entry) is a premise of
`SessionRulesAt`. -/
theorem segmentRulesAt_swap_of {F : Frame.Run.Node}
    (entrySane : sqrtPrice F.start.state.world (frameKey F) ≠ 0 →
      ViewSane (poolView F.start.state.world (frameKey F)))
    (sel : managerSelectorWord F.start.context = Nat.toU256 0xf3cd914c) : SessionRulesAt F := by
  intro S prev n m G frame finished _ sized start finish prior unlockKeep keep starts recipients code apart fresh parse related
  have selS := swap_selector sel
  have mF : m ∈ Frame.Run.spine F.run := mem_spine_trans start.mem finish.1
  obtain ⟨-, -, -, -, -, -, -, -, -, entry, -⟩ := manager_swap_input frame finished sized selS mF finish.2.1
  exact (swap_segment_of_sane selS frame finished sized start finish prior unlockKeep keep starts code apart fresh parse
    related (entrySane entry) (call_protected frame recipients)).1

/-- The stronger session rule names the update that contributes the protocol share. -/
def SwapRulesAt (F : Frame.Run.Node) : Prop :=
  ∀ (S : List Bytes) (prev : Option Frame.Run.Node) (n m : Frame.Run.Node) (G : Ghost),
    ManagerFrame F → Frame.rawFinished F.exit = true → AllStaticProtectedKept F → FrameSized F →
    SegStartDone F prev n → SegEndN n m →
    PriorFrameHashes F n S → PriorCallsKeepUnlocked F prev n → PriorKeepsPrice F n S →
    PriorStartsRelated F n → RecipientOK F.start →
    ((nodeWorldN n).state.get manager).code.size ≠ 0 →
    PreApart (S ++ segPreN n m ++ constantPres) →
    FreshZero S (segPreN n m) (nodeWorldN n) →
    ParseZero S (S ++ segPreN n m) (nodeWorldN n) →
    RelOn S (nodeWorldN n) G →
    (∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧ SessionEffect F S prev n m G G') ∧
      SwapFeeStep F S prev n m

/-- **Every segment of the deployed manager's public `swap` obeys the accounting rule**. The pool's stored view at the entry is sane: at the entry segment from the
segment's own ghost, the key being hashed before the segment ends; at a later segment from the
ghost `PriorStartsRelated` relates at the entry, the key being hashed before the segment starts. -/
theorem swapRulesAt_deployed {F : Frame.Run.Node}
    (sel : managerSelectorWord F.start.context = Nat.toU256 0xf3cd914c) : SwapRulesAt F := by
  intro S prev n m G frame finished static sized start finish prior unlockKeep keep starts recipients code apart
    fresh parse related
  have selS := swap_selector sel
  have nF := start.mem
  have mF : m ∈ Frame.Run.spine F.run := mem_spine_trans nF finish.1
  obtain ⟨-, -, -, -, -, -, -, -, -, entry, -⟩ := manager_swap_input frame finished sized selS mF finish.2.1
  have entrySane : ViewSane (poolView F.start.state.world (frameKey F)) := by
    by_cases atEntry : n = F
    · have rel0 := (extend_segment_book_of_words fresh parse related (WordsEq.refl _)).1
      have listed := key_hashed frame finished selS mF finish.2.1 (S ++ segPreN n m)
        (fun y hy => List.mem_append_right _ (by rw [atEntry]; exact hy))
      obtain ⟨hk, hp⟩ := mem_poolKeysOf_iff.mp listed
      have sane := viewSane_of_relOn hk hp rel0 (by rw [poolView_sqrtPrice, atEntry]; exact entry)
      rw [atEntry] at sane
      exact sane
    · have hashedN : ∀ T, PriorFrameHashes F n T → frameKey F ∈ poolKeysOf T := by
        rcases start with ⟨_, h⟩ | ⟨c, _, cF, ran, nx⟩ | ⟨_, nF', done⟩
        · exact absurd h atEntry
        · exact fun T pr => key_hashed frame finished selS cF
            (by rw [(isRanCall_isCallNode ran).1, Bool.true_or]) T (segPreN_prior cF nx T pr)
        · exact fun T pr => key_hashed frame finished selS nF'
            (by rw [isDoneCall_isCall done, Bool.true_or]) T (prior_through_call nF' (isDoneCall_isCall done) pr)
      exact starts.viewSane_of_price (segStartDone_entry F) nF hashedN entry
  exact swap_segment_of_sane selS frame finished sized start finish prior unlockKeep keep starts code apart fresh parse
    related entrySane (call_protected frame recipients)

/-- Project the ordinary session rule for the dispatch table. -/
theorem segmentRulesAt_swap {F : Frame.Run.Node}
    (sel : managerSelectorWord F.start.context = Nat.toU256 0xf3cd914c) : SessionRulesAt F := by
  intro S prev n m G frame finished static sized start finish prior unlockKeep keep starts recipients code apart
    fresh parse related
  exact (swapRulesAt_deployed sel S prev n m G frame finished static sized start finish prior unlockKeep
    keep starts recipients code apart fresh parse related).1

end Blanc.V4.Proof

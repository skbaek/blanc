import Blanc.Uniswap.V4.Proof.FeesOwedSnapshotJoin
import Blanc.Uniswap.V4.Proof.F7ReplyNoShare
import Blanc.Uniswap.V4.Proof.F7Assembly
import Blanc.Uniswap.V4.Proof.FeesOwedReadsPool
import Blanc.Uniswap.V4.Proof.FeesOwedReplyBridges
import Blanc.CL.PrincipalCases

/-!
# The manager's side of an addition or removal: the reply's net amounts, at the frame

Internal lemmas for `v4_adds_as_asked_headline` and `v4_removes_as_asked_headline` (package WP3 of
the proof plan), for a manager frame that ran `modifyLiquidity` and returned, entered with books
over seeds.

* `liquidity_updateSegment_books`: the frame's update segment, with the books where it starts and
  ends and the pool prices kept from the frame's entry to its start; its end is the updated node.
  `beforeCall_of_hookRunsBefore`: a before hook that runs is the frame's first call.
* `netOfFees_exact_frame`: when the hook may not adjust the delta, the reply's `netOfFees` is the
  signed principal where the call reads the pool (`f7_reply_noShare`, in each branch);
  `netOfFees_exact_add`, `netOfFees_exact_remove`: `Charged`'s and `Credited`'s second conjuncts.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline Blanc.Lift
open Blanc.Lift.UniswapV4.PoolManager

/-- **A before hook that runs is the frame's before-callback**: in a returning `modifyLiquidity`
frame of the manager whose before hook runs, the frame's first call is the before-callback. -/
theorem beforeCall_of_hookRunsBefore {F m : Frame.Run.Node} (frame : ManagerFrame F)
    (finished : Frame.rawFinished F.exit = true) (sized : FrameSized F)
    (sel : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda) (mF : m ∈ Frame.Run.spine F.run)
    (bound : (IsCallNode m || IsFinishNode m) = true) (runs : hookRunsBefore F) :
    ∃ site, beforeCall F (liquidityBeforeSel F) = some site := by
  obtain ⟨addr, -, -, -, -⟩ := manager_modifyLiquidity_before frame finished sized sel mF bound
  obtain ⟨other, enabled⟩ := (hookRunsBefore_iff addr).mp runs
  obtain ⟨_, _, _, skipped | ⟨_, _, child⟩⟩ :=
    manager_modifyLiquidity_firstChild frame finished sized sel mF bound
  · exact (skipped.1.elim other enabled).elim
  obtain ⟨site, sp, first, -, -, -, spawn, -, -, -, -, selector⟩ := child
  have isBefore : calldataSelector sp.child.message.context.calldata = liquidityBeforeSel F := by
    rw [selector]
    unfold liquidityBeforeSel liquidityAsked
    by_cases pos : 0 < (liquidityInputParams F.start.context.calldata).liquidityDelta.toInt
    · rw [ite_eq_left pos, decide_eq_true pos]; rfl
    · rw [ite_eq_right pos, decide_eq_false pos]; rfl
  refine ⟨site, ?_⟩
  unfold beforeCall
  rw [first]
  dsimp only
  rw [spawn]
  dsimp only
  rw [ite_eq_left isBefore]

/-- **The update segment of a seeded `modifyLiquidity` frame, with its books**: for a manager frame
that ran `modifyLiquidity` and returned, whose manager hashes are among the seeds `S₀`, entered with
books over `S₀ ++ listed`, the update segment runs from a start `n` (the entry, or the node resuming
from the before-callback) to the updated node `m`; the books hold at both ends, and the tracked pools'
prices that are nonzero at the entry are nonzero at `n`. -/
theorem liquidity_updateSegment_books {S₀ listed : List Bytes}
    (apart : PreApart (S₀ ++ listed ++ constantPres)) {key : PoolKey} (idListed : key.idPre ∈ listed)
    {made : Call} {F : Frame.Run.Node} {G₀ : Ghost}
    (view : ManagerCallOnView made F) (facts : FrameEntryFacts F)
    (seeded : HashedAmong S₀ (did F.run))
    (hsel : calldataSelector F.start.context.calldata = selModifyLiquidity)
    (initial : RelOn (S₀ ++ listed) F.start.state.world G₀) :
    ∃ (prev : Option Frame.Run.Node) (n m u : Frame.Run.Node) (Gs Ge : Ghost),
      SegStartDone F prev n ∧ SegEndN n m ∧
      IsUpdateStart F (liquidityBeforeSel F) (feeSegmentPrev n prev) n ∧
      liquidityUpdateNode F = some u ∧ nodeWorldN u = nodeWorldN n ∧ liquidityUpdatedNode F = some m ∧
      RelOn (S₀ ++ listed) (nodeWorldN n) Gs ∧ RelOn (S₀ ++ listed) (nodeWorldN m) Ge ∧
      KeepsPoolPrices (S₀ ++ listed) (nodeWorldN F) (nodeWorldN n) := by
  let S := S₀ ++ listed
  have step := seeded_resumeStep apart idListed facts seeded
  obtain ⟨last, -, -, -, -, -, walk⟩ := seededManager_spineWalk apart facts view.frame view.finished seeded
    (fun m hm u hu ran G b => (step m hm u hu ran G b).1) initial
  have selW : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda :=
    managerSelectorWord_of_selector (by decide) (hsel.trans selModifyLiquidity_eq)
  cases hbc : beforeCall F (liquidityBeforeSel F) with
  | none =>
    obtain ⟨m₀, seg⟩ := walk.head
    have notDoneF : IsDoneCall F = false := by
      cases hd : IsDoneCall F with
      | false => rfl
      | true => have c := isDoneCall_isCall hd; rw [managerFrame_entry_not_call view.frame] at c; cases c
    obtain ⟨u, hu'⟩ : ∃ u, F.parentNext = some u := by
      cases h : F.parentNext with
      | none =>
        exfalso
        have member := seg.finish.1
        have bound := seg.finish.2.1
        rw [spine_of_parentNext_none h, List.mem_singleton] at member
        rw [member, managerFrame_entry_not_call view.frame, managerFrame_entry_not_finish view.frame] at bound
        cases bound
      | some u => exact ⟨u, rfl⟩
    have hu : liquidityUpdateNode F = some u := by
      unfold liquidityUpdateNode updateNode; rw [hbc]; exact hu'
    have same : firstBoundary F = firstBoundary u := by
      unfold firstBoundary
      rw [spine_of_parentNext_some hu', List.find?_cons_of_neg (by
        rw [managerFrame_entry_not_call view.frame, managerFrame_entry_not_finish view.frame]; decide)]
    have updated : liquidityUpdatedNode F = some m₀ := by
      unfold liquidityUpdatedNode
      rw [hu, Option.bind_some, ← same]
      exact firstBoundary_of_segEnd seg.finish notDoneF
    have updStart : IsUpdateStart F (liquidityBeforeSel F) (feeSegmentPrev F none) F := by
      simp only [IsUpdateStart, hbc, feeSegmentPrev]
      split <;> exact ⟨rfl, trivial⟩
    have skipWorld : nodeWorldN u = nodeWorldN F := by
      obtain ⟨-, -, -, entryWorld⟩ := liquidity_skip_update view.frame view.finished facts.sized' selW
        (liquidity_skip_of_not_before view.frame view.finished facts.sized' selW updStart seg.finish
          fun runs => by
            obtain ⟨site, hs⟩ := beforeCall_of_hookRunsBefore view.frame view.finished facts.sized' selW
              seg.finish.1 seg.finish.2.1 runs
            rw [hbc] at hs
            cases hs) updStart
      exact entryWorld u hu'
    obtain ⟨Gs, bs⟩ := seg.atStart
    obtain ⟨Ge, be⟩ := seg.atEnd
    exact ⟨none, F, m₀, u, Gs, Ge, seg.start, seg.finish, updStart, hu, skipWorld, updated, bs, be,
      fun _ _ h => h⟩
  | some c =>
    have hFirst : firstCallNode F = some c := firstCallNode_of_beforeCall hbc
    have hcMem : c ∈ Frame.Run.spine F.run := List.mem_of_find?_eq_some hFirst
    have hcCall : IsCallNode c = true := List.find?_some hFirst
    obtain ⟨u, hcNext⟩ := callNode_resumes view.finished hcMem hcCall
    have hu : liquidityUpdateNode F = some u := by
      unfold liquidityUpdateNode updateNode; rw [hbc]; exact hcNext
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
      have updated : liquidityUpdatedNode F = some m₁ := by
        unfold liquidityUpdatedNode
        rw [hu, Option.bind_some]
        exact firstBoundary_of_segEnd seg.finish hNotDoneU
      have updStart : IsUpdateStart F (liquidityBeforeSel F) (feeSegmentPrev u₀ (some c)) u₀ := by
        simp only [IsUpdateStart, hbc, hcRan, ↓reduceIte, feeSegmentPrev, hNotDoneU, Bool.false_eq_true]
        exact ⟨trivial, hcNext⟩
      have keep : KeepsPoolPrices S (nodeWorldN F) (nodeWorldN u₀) := fun k hk nz =>
        price k hk (by rw [hworld]; exact nz)
      obtain ⟨Gs, bs⟩ := seg.atStart
      obtain ⟨Ge, be⟩ := seg.atEnd
      exact ⟨some c, u₀, m₁, u₀, Gs, Ge, seg.start, seg.finish, updStart, hu, rfl, updated, bs, be, keep⟩

/-- **The reply's net amounts are the specification's when the hook can take no share**: for a
seeded manager frame `F` that ran `modifyLiquidity` and returned, shown as `liq`, entered with books
over the seeds, if the hook may not adjust the call's delta, then on each side the reply's
`callerDelta - feesAccrued` (`netOfFees`) is the signed principal of the asked change over the
position's range at the pool's price and tick where `liq` reads the pool (`readsPoolIn`). -/
theorem netOfFees_exact_frame {S₀ listed : List Bytes}
    (apart : PreApart (S₀ ++ listed ++ constantPres)) {key : PoolKey} (idListed : key.idPre ∈ listed)
    {liq : CallMade} {F : Frame.Run.Node} {G₀ : Ghost}
    (view : ManagerCallOnView liq.call F) (facts : FrameEntryFacts F) (inside : liq.inside = did F.run)
    (ctxEq : liq.call.message.context = F.start.context)
    (reply : ∀ out sf, F.exit = .ok (.finished out sf) → replyBytes? liq.call.result = some out)
    (seeded : HashedAmong S₀ (did F.run))
    (hsel : calldataSelector F.start.context.calldata = selModifyLiquidity)
    (initial : RelOn (S₀ ++ listed) F.start.state.world G₀) (noShare : ¬ hookMayAdjust F)
    {out : Bytes} (replied : replyBytes? liq.call.result = some out) (side : Side) :
    netOfFees out side = Blanc.CL.principalSigned side.idx
      (⟨liq.call, liq.inside, liq.after⟩ : PoolOp).liquidityAsked
      (positionNamed liq.call).lo.val (positionNamed liq.call).hi.val
      (sqrtPrice (readsPoolIn liq.call liq.inside) (positionNamed liq.call).key)
      (tick (readsPoolIn liq.call liq.inside) (positionNamed liq.call).key) := by
  let S := S₀ ++ listed
  have frame := view.frame
  have finished := view.finished
  have sized := facts.sized'
  have selW : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda :=
    managerSelectorWord_of_selector (by decide) (hsel.trans selModifyLiquidity_eq)
  obtain ⟨prev, n, m, u, Gs, -, segStart, finish, updStart, hu, hwu, -, bs, -, keep⟩ :=
    liquidity_updateSegment_books apart idListed view facts seeded hsel initial
  have track : ∀ b ∈ segPreN n m, b ∈ S := fun b hb => by
    obtain ⟨w, within, hashed⟩ := List.mem_filterMap.mp hb
    exact List.mem_append_left _ (spine_hashes_mem_seeds seeded frame.runsAs w
      (mem_spine_trans segStart.mem (List.mem_of_mem_take within)) b hashed)
  have apartM : PreApart (S ++ segPreN n m ++ constantPres) := preApart_sub apart fun b hb => by
    rcases List.mem_append.mp hb with left | c
    · exact List.mem_append_left _ ((List.mem_append.mp left).elim id (track b))
    · exact List.mem_append_right _ c
  have freshM : FreshZero S (segPreN n m) (nodeWorldN n) :=
    fun b hb absent => (absent (track b hb)).elim
  have parseM : ParseZero S (S ++ segPreN n m) (nodeWorldN n) := by
    have same (b : Bytes) : b ∈ S ++ segPreN n m ↔ b ∈ S :=
      ⟨fun h => (List.mem_append.mp h).elim id (track b), List.mem_append_left _⟩
    exact ⟨fun a ha new => (new (mem_claimHoldersOf_iff.mpr ((same _).mp (mem_claimHoldersOf_iff.mp ha)))).elim,
      fun k hk new => (new ((mem_poolKeysOf_congr same k).mp hk)).elim,
      fun _ _ _ _ new hm => (new ((same _).mp hm)).elim⟩
  have prior : PriorFrameHashes F n S := priorFrameHashes_of_seeds seeded frame.runsAs listed
  have keepPrice : PriorKeepsPrice F n S := fun hb nz => keep (frameKey F) hb nz
  have exact : ∀ i : Fin 2,
      liquidityReturned F 0 i =
          Blanc.CL.principalSigned i (liquidityAsked F) (liquidityPos F).lo.val (liquidityPos F).hi.val
            (sqrtPrice (nodeWorldN u) (frameKey F)) (tick (nodeWorldN u) (frameKey F)) +
            (feesOwedToPosition (nodeWorldN u) (sideCurrency (frameKey F) i) (liquidityPos F) : Int) ∧
        liquidityReturned F 1 i =
          (feesOwedToPosition (nodeWorldN u) (sideCurrency (frameKey F) i) (liquidityPos F) : Int) := by
    intro i
    by_cases runs : hookRunsBefore F
    · obtain ⟨site, siteF, siteBound, next, resumedF, rcx, -, -, -, ne, nf, nj, r, off, len, lq, c0, c1, x, y,
          z, pd, Wf, Wc, J⟩ := beforeHook_join frame finished sized selW updStart finish.1 finish.2.1 runs
      obtain ⟨-, idSite, baseSite, -, -⟩ := manager_modifyLiquidity_before frame finished sized selW siteF siteBound
      have beforeS : ∀ x ∈ segPreN F site, x ∈ S := PriorFrameHashes.segPreN_of_call siteF next prior
      exact f7_reply_noShare frame finished sized selW resumedF rcx (Or.inr ⟨site, siteF, siteBound, next⟩) J
        hwu finish prior keepPrice apartM freshM parseM bs
        (mem_poolKeysOf_iff.mpr ⟨List.mem_append_left _ (beforeS _ idSite),
          List.mem_append_left _ (beforeS _ baseSite)⟩)
        (fun nz => keepPrice (beforeS _ baseSite) nz) noShare i
    · have skip := liquidity_skip_of_not_before frame finished sized selW updStart finish runs
      obtain ⟨-, hn, -, -⟩ := liquidity_skip_update frame finished sized selW skip updStart
      subst n
      obtain ⟨-, idSeen, baseSeen, -, -⟩ := manager_modifyLiquidity_before frame finished sized selW finish.1
        finish.2.1
      obtain ⟨_, _, _, B⟩ := manager_modifyLiquidity_body frame finished sized selW finish.1 finish.2.1 skip
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, J⟩ := B.join finish.1 finish.2.1
      exact f7_reply_noShare frame finished sized selW (spine_self_mem F) rfl (Or.inl rfl) J hwu finish prior
        keepPrice apartM freshM parseM bs
        (mem_poolKeysOf_iff.mpr ⟨List.mem_append_right _ idSeen, List.mem_append_right _ baseSeen⟩) id
        noShare i
  obtain ⟨x, hx⟩ := rawFinished_ok finished
  cases x with
  | finished out' sf =>
    have same : out' = out := Option.some.inj ((reply out' sf hx).symm.trans replied)
    subst same
    obtain ⟨e0, e1⟩ := exact side.idx
    have reads : readsPoolIn liq.call liq.inside = nodeWorldN u := by
      rw [inside]; exact readsPoolIn_eq_liquidityUpdateNode view hsel hu
    rw [positionNamed_eq_liquidityPos ctxEq, reads,
      show (⟨liq.call, liq.inside, liq.after⟩ : PoolOp).liquidityAsked = liquidityAsked F from
        liquidityAsked_eq view.calldata]
    unfold netOfFees
    unfold liquidityReturned at e0 e1
    rw [hx] at e0 e1
    dsimp only at e0 e1
    rw [e0, e1]
    exact Int.add_sub_cancel _ _
  | _ => rw [hx] at finished; cases finished

/-- **An addition's charge is the specification's when the hook can take no share**: under
`netOfFees_exact_frame`'s premises, for a call asking for the figure `figure` on a pool whose hook can
take no share of it (`HookTakesNoShare`), on each side the reply's charge net of fees is the
specification's amount, rounded up, at the pool where `liq` reads it: `Charged`'s second conjunct
for the position the call names. -/
theorem netOfFees_exact_add {S₀ listed : List Bytes}
    (apart : PreApart (S₀ ++ listed ++ constantPres)) {key : PoolKey} (idListed : key.idPre ∈ listed)
    {liq : CallMade} {F : Frame.Run.Node} {G₀ : Ghost}
    (view : ManagerCallOnView liq.call F) (facts : FrameEntryFacts F) (inside : liq.inside = did F.run)
    (ctxEq : liq.call.message.context = F.start.context)
    (reply : ∀ out sf, F.exit = .ok (.finished out sf) → replyBytes? liq.call.result = some out)
    (seeded : HashedAmong S₀ (did F.run))
    (hsel : calldataSelector F.start.context.calldata = selModifyLiquidity)
    (initial : RelOn (S₀ ++ listed) F.start.state.world G₀) {figure : Nat}
    (asked : (⟨liq.call, liq.inside, liq.after⟩ : PoolOp).liquidityAsked = (figure : Int))
    (noShare : HookTakesNoShare (positionNamed liq.call).key figure)
    {out : Bytes} (replied : replyBytes? liq.call.result = some out) (side : Side) :
    netOfFees out side = -(Blanc.CL.principalUp side.idx figure (positionNamed liq.call).lo
      (positionNamed liq.call).hi (sqrtPrice (readsPoolIn liq.call liq.inside) (positionNamed liq.call).key)
      (tick (readsPoolIn liq.call liq.inside) (positionNamed liq.call).key) : Int) := by
  have askedF : liquidityAsked F = figure := (liquidityAsked_eq view.calldata).symm.trans asked
  rw [positionNamed_eq_liquidityPos ctxEq] at noShare
  rw [netOfFees_exact_frame apart idListed view facts inside ctxEq reply seeded hsel initial
    (not_hookMayAdjust_of_noShare askedF noShare) replied side, asked, Blanc.CL.principalSigned_natCast]

/-- **A removal's credit is the specification's when the hook can take no share**: under
`netOfFees_exact_frame`'s premises, for a call asking to remove `figure` on a pool whose hook has the
after-remove returns-delta bit clear, on each side the reply's credit net of fees is the
specification's amount, rounded down, at the pool where `liq` reads it: `Credited`'s second
conjunct for the position the call names. -/
theorem netOfFees_exact_remove {S₀ listed : List Bytes}
    (apart : PreApart (S₀ ++ listed ++ constantPres)) {key : PoolKey} (idListed : key.idPre ∈ listed)
    {liq : CallMade} {F : Frame.Run.Node} {G₀ : Ghost}
    (view : ManagerCallOnView liq.call F) (facts : FrameEntryFacts F) (inside : liq.inside = did F.run)
    (ctxEq : liq.call.message.context = F.start.context)
    (reply : ∀ out sf, F.exit = .ok (.finished out sf) → replyBytes? liq.call.result = some out)
    (seeded : HashedAmong S₀ (did F.run))
    (hsel : calldataSelector F.start.context.calldata = selModifyLiquidity)
    (initial : RelOn (S₀ ++ listed) F.start.state.world G₀) {figure : Nat}
    (asked : (⟨liq.call, liq.inside, liq.after⟩ : PoolOp).liquidityAsked = -(figure : Int))
    (noShare : hookHas (positionNamed liq.call).key.hooks 0 = false)
    {out : Bytes} (replied : replyBytes? liq.call.result = some out) (side : Side) :
    netOfFees out side = (Blanc.CL.principalDown side.idx figure (positionNamed liq.call).lo
      (positionNamed liq.call).hi (sqrtPrice (readsPoolIn liq.call liq.inside) (positionNamed liq.call).key)
      (tick (readsPoolIn liq.call liq.inside) (positionNamed liq.call).key) : Int) := by
  have askedF : liquidityAsked F = -(figure : Int) := (liquidityAsked_eq view.calldata).symm.trans asked
  rw [positionNamed_eq_liquidityPos ctxEq] at noShare
  rw [netOfFees_exact_frame apart idListed view facts inside ctxEq reply seeded hsel initial
    (not_hookMayAdjust_of_removal (by omega) noShare) replied side, asked,
    Blanc.CL.principalSigned_neg_natCast]

end Blanc.V4.Proof

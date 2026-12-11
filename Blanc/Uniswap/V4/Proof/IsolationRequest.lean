import Blanc.Uniswap.V4.Proof.IsolationRecord
import Blanc.Uniswap.V4.Proof.IntegrityBlockCarry

/-!
# The request-isolation package (WP5): `request_isolated`

Goal `blanc-uniswap-line-v1`, WP5. For a kept request with one increase or decrease
(`a.code ≤ 0x01`) and a payment that only settles, carried to the position manager in a block after
the reading by a nonzero sender, and a token `t` under the headline's hash premise:

* the record carry (`IsolationRecord`) holds `t`'s position where the liquidity call `c` is sent,
  where `c` reads the pool, and where the request returns, as where it starts;
* the manager's words of that position are kept from the request's start to `c`'s node (the request's
  hops make no call before the callback; the action frame's calls before `c` run frames below the
  lock holder that make no `modifyLiquidity` of the position manager), and from where the action frame
  resumes after `c` to the request's end (`request_posWords_after`, `withoutUnlock_posWords_after`);
* the owner is two named hypotheses (item (c) of the isolation plan): `RequestKeepsOwnerBefore` up
  to the liquidity call, and `RequestKeepsOwnerAfter` where the request returns.

`request_isolated` gives the request's action frame and liquidity call with `request_spine`'s
conjuncts and these; `removalRequestIsolated_of` gives WP7's `RemovalRequestIsolated` form for any
such frame and call.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-- An action that settles, or an increase or decrease, neither mints nor burns. -/
theorem spares_of_request {pay : Payment} (settles : pay.Settles) {a : PosmAction}
    (low : a.code.toNat ≤ 0x01) : ∀ act ∈ pay.before ++ a :: pay.after, act.Spares := by
  have ofSettles : ∀ act : PosmAction, act.Settles → act.Spares := by
    intro act h
    obtain ⟨lo, -⟩ := h
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> rw [e] at lo <;> exact absurd lo (by decide)
  intro act mem
  simp only [List.mem_append, List.mem_cons] at mem
  rcases mem with b | rfl | b
  · exact ofSettles act (settles.1 act b)
  · refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> rw [e] at low <;> exact absurd low (by decide)
  · exact ofSettles act (settles.2 act b)

/-- The first call of a list of items is one of them. -/
theorem firstCall_mem {items : List Item} {call : Call} {after : World}
    (h : Headline.firstCall items = some (call, after)) : ∃ inside, Item.call call inside after ∈ items := by
  induction items with
  | nil => cases h
  | cons item rest ih =>
    cases item with
    | step b =>
      obtain ⟨inside, mem⟩ := ih h
      exact ⟨inside, List.mem_cons_of_mem _ mem⟩
    | call c i a =>
      simp only [Headline.firstCall, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨i, List.mem_cons_self⟩

/-- **Where a call reads the pool**: where it starts, or where one of the calls its code made
returned. -/
theorem readsPoolIn_cases (call : Call) (inside : List Item) :
    readsPoolIn call inside = call.start ∨
      ∃ c' ins after, Item.call c' ins after ∈ inside ∧ readsPoolIn call inside = after := by
  unfold readsPoolIn poolReadIn Headline.beforeCallback
  cases hf : Headline.firstCall inside with
  | none => cases beforeSelOf call <;> simp only [↓existsAndEq, and_true, true_or]
  | some p =>
    obtain ⟨c', after⟩ := p
    obtain ⟨ins, mem⟩ := firstCall_mem hf
    cases beforeSelOf call with
    | none => simp only [↓existsAndEq, and_true, true_or]
    | some sel =>
      by_cases h : calldataSelector c'.message.context.calldata = sel
      · simp only [h, if_true]
        exact .inr ⟨c', ins, after, mem, rfl⟩
      · simp only [h, ↓reduceIte, ↓existsAndEq, and_true, true_or]

section
variable {L : List Item}

/-- **Across a stretch with no call, `p`'s manager words stay if every plain step keeps them.** -/
theorem quietPrefix_posWords {p : Pos} {G site : Frame.Run.Node} (quiet : Blanc.Lift.QuietPrefix G site)
    (nextKeeps : ∀ {i : Nat} (c : NextAt G i), PosWordsAs p c.r.state.world c.state.world) :
    PosWordsAs p G.start.state.world site.start.state.world := by
  obtain ⟨pre, split, plain⟩ := quiet
  refine spine_prefix_of_edges (P := fun w => PosWordsAs p G.start.state.world w) pre split
    (fun _ _ => rfl) ?_
  intro w hw n next before
  have member : w ∈ Frame.Run.spine G.run := by
    rw [← split]
    exact List.mem_append_left _ hw
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp member
  have notCall := plain _ hw
  rcases w with ⟨r, out, run⟩
  cases run with
  | halt | callDoneEnd | callRanEnd =>
    simp only [Frame.Run.Node.parentNext, reduceCtorEq] at next
  | next stepped rest =>
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at next
    subst next
    exact fun m lt => ((nextKeeps ⟨r, _, _, out, stepped, rest, at_⟩) m lt).trans (before m lt)
  | callDone stepped entered returned rest =>
    simp only [IsCallNode, Frame.Run.Node.head, Frame.Run.Head.spawned?, Option.isSome_some,
      Bool.true_or, Bool.true_eq_false] at notCall
  | callRan stepped entered child returned rest =>
    simp only [IsCallNode, Frame.Run.Node.head, Frame.Run.Head.spawned?, Option.isSome_some,
      Bool.true_or, Bool.true_eq_false] at notCall

/-- **An action frame's rest after its liquidity call gives `TailHyps`**, from its kept calls being
walked (`quiet`) and `c` being its only `modifyLiquidity` (`once`). -/
theorem action_tailHyps {s : Address} {p : Pos} {A : Frame.Run.Node} (scope : ScopeFrame L A)
    (recipient : A.start.context.recipient = Posm.addr)
    (quiet : ∀ {k : Nat} (d : RanAt A k), succeeded d.made.result = true → QuietFrm L s d.childNode)
    {i : Nat} (c : RanAt A i)
    (once : ∀ x ∈ Frame.Run.spine A.run, ∀ sp, nodeSpawn x = some sp →
      calldataSelector sp.child.message.context.calldata = selModifyLiquidity → x = c.node) :
    TailHyps L s p c where
  scope := scope
  own := by
    intro k n _ m _
    let node : Frame.Run.Node := ⟨n.r, n.out, .next n.stepped n.rest⟩
    have member : node ∈ Frame.Run.spine A.run := List.mem_of_getElem? n.onSpine
    have ctx : n.r.context = A.start.context := spine_context A.run node member
    exact n.sload_other (scope.managerCoded member)
      (by rw [ctx, recipient]; exact CarryFrm.manager_ne_posm.symm) _
  child := by
    intro k d beyond kept
    have ctxChild : d.cr.context = d.f.message.context := Frame.enter_run_context d.entered
    refine ⟨quiet d kept,
      Frame.finished_of_settlementCommits ((succeeded_bind_settle d.f d.raw).symm.trans kept),
      fun _ sel _ => ?_⟩
    change calldataSelector d.cr.context.calldata = _ at sel
    rw [ctxChild] at sel
    have same := once d.node d.node_mem _ d.nodeSpawn sel
    have atC : (Frame.Run.spine A.run)[i]? = some d.node := by rw [same]; exact c.onSpine
    have := spine_index_unique A.run d.onSpine atC
    omega

/-- **From an action frame's start to its liquidity call, `p`'s manager words stay.** The frame
does not run as the manager; its calls before `c` are kept calls that run frames the words carry
walks (no `modifyLiquidity` of the position manager: `c` is the only one), or calls that do not
commit. -/
theorem action_prefix_posWords (runs : PosmCodeRunsIn L) (callsBack : ManagerCallsBackToUnlocker L)
    {s : Address} (nonzero : s ≠ 0) {p : Pos} (owner : p.owner = Posm.addr) (apart : ManagerApartIn L p)
    {A : Frame.Run.Node} (scope : ScopeFrame L A) (recipient : A.start.context.recipient = Posm.addr)
    (quiet : ∀ {k : Nat} (d : RanAt A k), succeeded d.made.result = true → QuietFrm L s d.childNode)
    {i : Nat} (c : RanAt A i)
    (once : ∀ x ∈ Frame.Run.spine A.run, ∀ sp, nodeSpawn x = some sp →
      calldataSelector sp.child.message.context.calldata = selModifyLiquidity → x = c.node) :
    PosWordsAs p A.start.state.world (nodeWorldN c.node) := by
  have tail := action_tailHyps (p := p) scope recipient quiet c once
  obtain ⟨pre, split⟩ := Blanc.Lift.spine_suffix_of_mem c.node_mem
  have nd := spine_nodup A.run
  rw [← split] at nd
  refine spine_prefix_of_edges (P := fun w => PosWordsAs p A.start.state.world w) pre split
    (fun _ _ => rfl) ?_
  intro w hw n next before
  have member : w ∈ Frame.Run.spine A.run := by
    rw [← split]
    exact List.mem_append_left _ hw
  obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp member
  have ctxW : w.start.context = A.start.context := spine_context A.run w member
  rcases w with ⟨r, out, run⟩
  cases run with
  | halt | callDoneEnd | callRanEnd =>
    simp only [Frame.Run.Node.parentNext, reduceCtorEq] at next
  | next stepped rest =>
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at next
    subst next
    let d : NextAt A k := ⟨r, _, _, out, stepped, rest, at_⟩
    change r.context = A.start.context at ctxW
    exact fun m lt => (d.sload_other (scope.managerCoded member)
      (by change r.context.recipient ≠ manager; rw [ctxW, recipient]; exact CarryFrm.manager_ne_posm.symm)
      _).trans (before m lt)
  | callDone stepped entered returned rest =>
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at next
    subst next
    let d : DoneAt A k := ⟨r, _, _, _, _, _, out, stepped, entered, returned, rest, at_⟩
    exact fun m lt => ((d.kept.2 manager (.inr (scope.managerCoded member))).sload_eq _).trans (before m lt)
  | callRan stepped entered child returned rest =>
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at next
    subst next
    let d : RanAt A k := ⟨r, _, _, _, _, _, _, out, stepped, entered, child, returned, rest, at_⟩
    by_cases kept : succeeded d.made.result = true
    · have ctxChild : d.cr.context = d.f.message.context := Frame.enter_run_context d.entered
      have notC : d.node ≠ c.node := by
        intro same
        have disj := (List.nodup_append.mp nd).2.2
        exact disj _ hw _ (Blanc.Lift.spine_self_mem _) same
      have frm : WordsFrm L s d.childNode := by
        refine ⟨quiet d kept,
          Frame.finished_of_settlementCommits ((succeeded_bind_settle d.f d.raw).symm.trans kept),
          fun _ sel _ => ?_⟩
        change calldataSelector d.cr.context.calldata = _ at sel
        rw [ctxChild] at sel
        exact notC (once d.node d.node_mem _ d.nodeSpawn sel)
      have entry : PosWordsAs p d.r.state.world d.cr.state.world := fun m _ =>
        (callRan_entry_words (n := d.node) rfl (scope.managerCoded d.node_mem)).1 _
      have below := ((wordsCarry runs callsBack nonzero owner apart d.cr.state.world tail).frame
        d.childNode (.inl frm) (fun _ _ => rfl)).2.1
      obtain ⟨e, rawEq, keptM⟩ := d.returned_kept (scope.managerCoded d.node_mem) kept
      have finished : Frame.rawFinished d.raw = true :=
        Frame.finished_of_settlementCommits ((succeeded_bind_settle d.f d.raw).symm.trans kept)
      exact fun m lt => (keptM.sload_eq _).trans ((below e rawEq finished m lt).trans
        ((entry m lt).trans (before m lt)))
    · obtain ⟨-, accounts⟩ := d.rollback_words (Bool.eq_false_iff.mpr kept)
      intro m lt
      unfold sload
      rw [(accounts manager).1]
      exact before m lt

/-- A frame running as the position manager keeps `p`'s manager words at a plain step. -/
theorem posm_next_posWords {p : Pos} {G : Frame.Run.Node} (scope : ScopeFrame L G)
    (recipient : G.start.context.recipient = Posm.addr) {i : Nat} (n : NextAt G i) :
    PosWordsAs p n.r.state.world n.state.world := by
  let node : Frame.Run.Node := ⟨n.r, n.out, .next n.stepped n.rest⟩
  have member : node ∈ Frame.Run.spine G.run := List.mem_of_getElem? n.onSpine
  have ctx : n.r.context = G.start.context := spine_context G.run node member
  exact fun _ _ => n.sload_other (scope.managerCoded member)
    (by rw [ctx, recipient]; exact CarryFrm.manager_ne_posm.symm) _

theorem PosWordsAs.trans' {p : Pos} {a b c : World} (ab : PosWordsAs p a b) (bc : PosWordsAs p b c) :
    PosWordsAs p a c := fun m lt => (bc m lt).trans (ab m lt)

end

/-- **What request isolation gives of the request's own liquidity call `c`**, with `p` the position
`t` names where the request returns (`after`): the record of `t` where `c` starts, where `c` reads
the pool and where the request starts is as where it returns (`RecordKept after t`); `p`'s manager
words where `c` is sent are as where the request starts; and where the request returns they are as
where the action frame resumed after `c`. -/
def OwnCallIsolated (made : Call) (after : World) (t : U256) {A : Frame.Run.Node} {i : Nat}
    (c : RanAt A i) : Prop :=
  RecordKept after t c.made.start ∧ RecordKept after t (readsPoolIn c.made (did c.child)) ∧
    RecordKept after t made.start ∧
    PosWordsAs (Lp.position after t) made.start (nodeWorldN c.node) ∧
    PosWordsAs (Lp.position after t) c.state.world after

/-- **Request isolation, for the request's own action frame and liquidity call.** From the shared
spine's premises for a request with one increase or decrease (`a.code ≤ 0x01`), and the headline's
hash premise for token `t` where the request returns: the action frame `A` and its liquidity call `c`
with `request_spine`'s conjuncts (the action frame of the scope, finished, its call to the manager's
`modifyLiquidity` kept, the request's liquidity calls `c` alone, every `modifyLiquidity` spawn of `A`
at `c`'s node), and `OwnCallIsolated`. Both entries. -/
theorem request_isolated_own {hist : History} {freshAt posmFreshAt readAt : Nat}
    (forks : UnderManagerForks hist) (placed : ContractsInPlaceBy hist freshAt posmFreshAt readAt)
    (rounds : LiquidityRoundCalls) {pay : Payment} (settles : pay.Settles) {a : PosmAction}
    (low : a.code.toNat ≤ 0x01) (entry : Entry)
    (short : (actionsRequest entry (pay.before ++ a :: pay.after)).length < 2 ^ 32)
    {blk : Block.Run hist.cfg} (member : blk ∈ hist.runs.drop (readAt + 1))
    {made : Call} {inside : List Item} {after : World}
    (hm : Item.call made inside after ∈ everywhere (blockDid blk))
    (posm : Lp.RunsPosm made.message.context)
    (request : made.message.context.calldata = actionsRequest entry (pay.before ++ a :: pay.after))
    (kept : succeeded made.result = true) (nonzero : sentBy made ≠ 0) {t : U256}
    (apartT : PositionSlotsApart hist after t (Lp.owner after t)) :
    ∃ A : Frame.Run.Node, ScopeFrame (blockDid blk) A ∧ PosmFrame A ∧
      Frame.rawFinished A.exit = true ∧
      ∃ (i : Nat) (c : RanAt A i), c.childNode.start.context.recipient = manager ∧
        calldataSelector c.made.message.context.calldata = selModifyLiquidity ∧
        succeeded c.made.result = true ∧
        liquidityCallsIn (.call made inside after) = [⟨c.made, did c.child, c.state.world⟩] ∧
        (∀ x ∈ Frame.Run.spine A.run, ∀ sx, nodeSpawn x = some sx →
          calldataSelector sx.child.message.context.calldata = selModifyLiquidity → x = c.node) ∧
        OwnCallIsolated made after t c := by
  have low2 : a.code.toNat ≤ 0x02 := by omega
  have spares := spares_of_request settles low
  have inHist : blk ∈ hist.runs := List.mem_of_mem_drop member
  obtain ⟨runs, -, reach⟩ := call_reached forks placed member
  have callsBack : ManagerCallsBackToUnlocker (blockDid blk) := by
    refine managerCallbackStatement hist freshAt posmFreshAt readAt forks placed blk ?_
    have split : hist.runs.drop (readAt + 1) = (hist.runs.drop (freshAt + 1)).drop (readAt - freshAt) := by
      rw [List.drop_drop]
      congr 1
      have := placed.2.1
      omega
    rw [split] at member
    exact List.mem_of_mem_drop member
  have apartRec : PosmRecordApartIn (blockDid blk) after t := fun F listed frame =>
    ⟨_, posmApart_of_block inHist F listed frame _ apartT.2⟩
  have apartM : ManagerApartIn (blockDid blk) (Lp.position after t) := managerApart_of_block inHist apartT.1
  have owner : (Lp.position after t).owner = Posm.addr := rfl
  have bounded : ∀ k ∈ ([] : List Nat), k < 2 ^ 256 := fun _ h => absurd h List.not_mem_nil
  have common : ∀ G, ReachedFrame (blockDid blk) made inside after G →
      G.start.context.recipient = Posm.addr ∧ senderOf G ≠ 0 ∧
      G.start.context.calldata = actionsRequest entry (pay.before ++ a :: pay.after) ∧
      liquidityCallsIn (.call made inside after) = ownLiq G := by
    intro G reached
    refine ⟨by rw [← reached.context]; exact posm.1, by unfold senderOf; rw [← reached.context]; exact nonzero,
      by rw [← reached.context]; exact request, ?_⟩
    rw [liquidityCallsIn_posm posm, reached.insideEq]
    rfl
  -- what the record carry gives at the end, from a frame of the carry entered at the request's start
  have finish : ∀ {s : Address} (nz : s ≠ 0) (G : Frame.Run.Node), ReachedFrame (blockDid blk) made inside after G →
      RecFrm (blockDid blk) s G →
      RecordKeptIn after t [] made.start G.start.state.world →
      RecordKeptIn after t [] made.start after := by
    intro s nz G reached recG startG
    have spared : QuietSpares (blockDid blk) s [] := fun _ _ _ _ _ h => absurd h List.not_mem_nil
    obtain ⟨e, exit, same⟩ := reached.returns
    have atE := (recordCarry runs callsBack apartRec nz bounded spared made.start).frame G recG startG
    exact (atE.2.1 e exit reached.finished).of_posm
      same.1
  -- what the record carry gives at the call, from the action frame of the carry
  have atCall : ∀ {s : Address} (nz : s ≠ 0) {A : Frame.Run.Node}, RecFrm (blockDid blk) s A →
      RecordKeptIn after t [] made.start A.start.state.world → ∀ {i : Nat} (c : RanAt A i),
      succeeded c.made.result = true →
      RecordKeptIn after t [] made.start c.made.start ∧
        RecordKeptIn after t [] made.start (readsPoolIn c.made (did c.child)) := by
    intro s nz A recA startA i c keptC
    have spared : QuietSpares (blockDid blk) s [] := fun _ _ _ _ _ h => absurd h List.not_mem_nil
    obtain ⟨recM, startM⟩ := recordChild runs callsBack apartRec nz bounded spared recA startA c keptC
    have seen := ((recordCarry runs callsBack apartRec nz bounded spared made.start).frame c.childNode
      recM startM).2.2
    refine ⟨startM, ?_⟩
    rcases readsPoolIn_cases c.made (did c.child) with h | ⟨c'', ins, aft, mem, h⟩
    · rw [h]; exact startM
    · rw [h]; exact seen _ (mem_everywhere mem) _ _ _ rfl
  have conclude : ∀ (G : Frame.Run.Node), ReachedFrame (blockDid blk) made inside after G →
      ∀ {A : Frame.Run.Node} {i : Nat} (c : RanAt A i),
      RecordKeptIn after t [] made.start after →
      RecordKeptIn after t [] made.start c.made.start ∧
        RecordKeptIn after t [] made.start (readsPoolIn c.made (did c.child)) →
      PosWordsAs (Lp.position after t) made.start (nodeWorldN c.node) →
      PosWordsAs (Lp.position after t) c.state.world after →
      OwnCallIsolated made after t c := by
    intro G _ A i c hAfter hc words1 words2
    exact ⟨hc.1.1.recordKept hAfter.1, hc.2.1.recordKept hAfter.1,
      (RecordAsUnder.refl after t made.start).recordKept hAfter.1, words1, words2⟩
  cases entry with
  | withoutUnlock =>
    obtain ⟨G, reached⟩ := reach made inside after hm (.inr posm.1) kept
    obtain ⟨recipient, nonzeroG, requestG, liqG⟩ := common G reached
    have frame := reached.scope.posmFrame recipient
    have sel : entrySelector G = selModifyLiquiditiesWithoutUnlock := by
      unfold entrySelector
      rw [requestG, actionsRequest,
        calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
      decide +kernel
    have shortG : G.start.context.calldata.length < 2 ^ 32 := by rw [requestG]; exact short
    have heldAll := shell_lockHeld runs reached.scope recipient
      (by rw [sel]; exact List.mem_cons_of_mem _ List.mem_cons_self) nonzeroG
    obtain ⟨i, c, toManager, selC, keptC, reply, done, own, only⟩ :=
      action_spine rounds runs callsBack reached.scope frame reached.finished settles low2 (.inl requestG)
        shortG nonzeroG heldAll
    have recG := withoutUnlock_recFrm runs reached.scope recipient nonzeroG requestG shortG spares
    have startG : RecordKeptIn after t [] made.start G.start.state.world := by
      rw [← reached.start]; exact ⟨RecordAsUnder.refl _ _ _, fun _ h => absurd h List.not_mem_nil⟩
    have words1 : PosWordsAs (Lp.position after t) made.start (nodeWorldN c.node) := by
      rw [reached.start]
      exact action_prefix_posWords runs callsBack nonzeroG owner apartM reached.scope recipient
        (fun d keptD => withoutUnlock_child_quiet runs reached.scope recipient sel nonzeroG d keptD) c only
    have words2 : PosWordsAs (Lp.position after t) c.state.world after := by
      obtain ⟨e, exit, same⟩ := reached.returns
      have inR := withoutUnlock_posWords_after runs callsBack owner apartM reached.scope recipient sel
        nonzeroG c only e exit reached.finished
      exact fun m lt => (same.2 _).trans (inR m lt)
    exact ⟨G, reached.scope, frame, reached.finished, i, c, toManager, selC, keptC, liqG.trans own, only,
      conclude G reached c (finish nonzeroG G reached recG startG) (atCall nonzeroG recG startG c keptC)
        words1 words2⟩
  | unlocking deadline =>
    obtain ⟨G, reached, frame, i, u, uRecipient, uCaller, uData, uKept, uDone, uScope, uFrame, j, cb,
      cbRecipient, -, -, cbData, cbKept, cbDone, cbScope, cbFrame⟩ :=
      request_reached forks placed member hm posm kept request
    obtain ⟨recipient, nonzeroG, requestG, liqG⟩ := common G reached
    have sel : entrySelector G = selModifyLiquidities := by
      unfold entrySelector
      rw [requestG, actionsRequest, List.append_assoc, List.append_assoc,
        calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
      decide +kernel
    have ctxU : u.childNode.start.context = u.f.message.context := enter_run_context u.entered
    have ctxA : cb.childNode.start.context = cb.f.message.context := enter_run_context cb.entered
    have dataA : cb.childNode.start.context.calldata = callbackRequest (pay.before ++ a :: pay.after) := by
      rw [ctxA]; exact cbData
    have shortA : cb.childNode.start.context.calldata.length < 2 ^ 32 := by
      rw [dataA]
      simp only [actionsRequest, callbackRequest, List.length_append, List.length_drop, wordOf,
        U256.length_toBytes] at short ⊢
      omega
    have held := shell_lockHeld runs reached.scope recipient (by rw [sel]; exact List.mem_cons_self) nonzeroG
    have heldAll : ∀ x ∈ everywhere (did cb.childNode.run), HeldSeen (senderOf G) x := fun x mem =>
      held x (u.child_mem uKept x (cb.child_mem cbKept x mem))
    obtain ⟨k, c, toManager, selC, keptC, reply, done, own, only⟩ :=
      action_spine rounds runs callsBack cbScope cbFrame cbDone settles low2 (.inr dataA) shortA nonzeroG heldAll
    have uNotMine : ¬ ByPosmToManager selModifyLiquidity u.made := by
      intro h
      have h2 : calldataSelector (unlockRequest (pay.before ++ a :: pay.after)) = selModifyLiquidity := by
        rw [← uData]; exact h.2.2
      rw [unlockRequest, List.append_assoc,
        calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])] at h2
      exact absurd h2 (by decide +kernel)
    have uOurs : Lp.Ours u.f.message.context := .inl ⟨uRecipient, by rw [← ctxU]; exact uFrame.code⟩
    have cbNotMine : ¬ ByPosmToManager selModifyLiquidity cb.made := fun h =>
      CarryFrm.manager_ne_posm (h.2.1.symm.trans cbRecipient)
    have cbOurs : Lp.Ours cb.f.message.context := .inr ⟨cbRecipient, by rw [← ctxA]; exact cbFrame.code⟩
    have dataU : u.childNode.start.context.calldata = unlockRequest (pay.before ++ a :: pay.after) := by
      rw [ctxU]; exact uData
    have liq : ownLiq G = ownLiq cb.childNode := by
      rw [ownLiq_of_onlySpawn u (modify_onlySpawn sel frame reached.scope.facts.frameSized_core u.node_mem
          u.nodeSpawn), liqHere_hop u uNotMine uOurs uKept,
        ownLiq_of_onlySpawn cb (unlock_onlySpawn uFrame uDone uScope.facts.frameSized_core dataU cb.node_mem
          cb.nodeSpawn), liqHere_hop cb cbNotMine cbOurs cbKept]
    -- the record
    obtain ⟨recG, recM, recA⟩ := modify_recFrm runs reached.scope recipient sel nonzeroG u uKept uData cb
      cbKept cbRecipient cbData spares
    have spared : QuietSpares (blockDid blk) (senderOf G) [] := fun _ _ _ _ _ h => absurd h List.not_mem_nil
    have startG : RecordKeptIn after t [] made.start G.start.state.world := by
      rw [← reached.start]; exact ⟨RecordAsUnder.refl _ _ _, fun _ h => absurd h List.not_mem_nil⟩
    have startM := (recordChild runs callsBack apartRec nonzeroG bounded spared recG startG u uKept).2
    have startA := (recordChild runs callsBack apartRec nonzeroG bounded spared recM startM cb cbKept).2
    -- the words, from the request's start to the call
    have mgrM : u.childNode.start.context.recipient = manager := by rw [ctxU]; exact uRecipient
    have finM : Frame.rawFinished u.childNode.exit = true := uDone
    have entryM : entrySelector u.childNode = selUnlockSent := by
      unfold entrySelector
      rw [dataU, unlockRequest, List.append_assoc,
        calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
      decide +kernel
    have otherM : u.childNode.start.context.recipient ≠ Posm.addr := by
      rw [mgrM]; exact CarryFrm.manager_ne_posm
    have heldU : locker (nodeWorldN u.node) = senderOf G :=
      modify_unlockCalls sel frame reached.scope.facts.frameSized_core u.node _ u.node_mem u.nodeSpawn
    have heldM : locker (nodeWorldN cb.node) = senderOf G := by
      have keptL := (scope_lock posmFrameRules runs u.childNode uScope).2.2 otherM cb.node cb.node_mem
      exact keptL.trans ((u.locker_entered reached.scope).trans heldU)
    have heldF : locker (nodeWorldN cb.childNode) = senderOf G := (cb.locker_entered uScope).trans heldM
    have recipientA : cb.childNode.start.context.recipient = Posm.addr := by rw [ctxA]; exact cbRecipient
    have entryA : entrySelector cb.childNode = selCallbackEntry := by
      unfold entrySelector
      rw [dataA, callbackRequest, List.append_assoc,
        calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
      decide +kernel
    have inR := quietPrefix_posWords (p := Lp.position after t)
      (u.modifyFirstCall reached.scope recipient sel).1 (posm_next_posWords reached.scope recipient)
    have enterM : PosWordsAs (Lp.position after t) (nodeWorldN u.node) u.childNode.start.state.world :=
      fun _ _ => (callRan_entry_words (n := u.node) rfl (reached.scope.managerCoded u.node_mem)).1 _
    have inM := quietPrefix_posWords (p := Lp.position after t)
      (unlock_call_quietPrefix uScope mgrM entryM finM cb)
      (manager_next_posWords owner apartM uScope mgrM finM
        (fun selM => absurd (entryM.symm.trans selM) (by decide +kernel)))
    have enterA : PosWordsAs (Lp.position after t) (nodeWorldN cb.node) cb.childNode.start.state.world :=
      fun _ _ => (callRan_entry_words (n := cb.node) rfl (uScope.managerCoded cb.node_mem)).1 _
    have inA := action_prefix_posWords runs callsBack nonzeroG owner apartM cbScope recipientA
      (fun d keptD => callback_child_quiet runs nonzeroG cbScope recipientA entryA heldF d keptD) c only
    have words1 : PosWordsAs (Lp.position after t) made.start (nodeWorldN c.node) := by
      rw [reached.start]
      exact ((((inR.trans' enterM).trans' inM).trans' enterA).trans' inA)
    have words2 : PosWordsAs (Lp.position after t) c.state.world after := by
      obtain ⟨e, exit, same⟩ := reached.returns
      have inG := request_posWords_after runs callsBack owner apartM reached.scope recipient sel nonzeroG
        u uKept cb cbKept cbRecipient
        (by rw [cbData, callbackRequest, List.append_assoc,
          calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
            decide +kernel) c only e exit reached.finished
      exact fun m lt => (same.2 _).trans (inG m lt)
    exact ⟨cb.childNode, cbScope, cbFrame, cbDone, k, c, toManager, selC, keptC,
      liqG.trans (liq.trans own), only,
      conclude G reached c (finish nonzeroG G reached recG startG) (atCall nonzeroG recA startA c keptC)
        words1 words2⟩

/-- Worlds with the position manager's words alike name one position for every token. -/
theorem Lp.position_of_posm {w w' : World} (h : ∀ k, sload Posm.addr w k = sload Posm.addr w' k)
    (t : U256) : Lp.position w t = Lp.position w' t :=
  Lp.position_eq_of_recordKept ⟨by
    show sload Posm.addr w (tokenSlot t Posm.infoBase) / 2 ^ 8 = sload Posm.addr w' (tokenSlot t Posm.infoBase) / 2 ^ 8
    rw [h], fun _ _ => h _⟩

/-- **A fact of every request's action frame, liquidity call and token**: for a kept request with
one increase or decrease as `RemovalRequestIsolated` takes it (carried to the position manager in a
block after the reading, by a nonzero sender), every action frame `A` of it with its liquidity call
`c` (`request_spine`'s conjuncts), and every token `t`, `Q made after A i c t`. -/
def RequestOwnerFact
    (Q : Call → World → (A : Frame.Run.Node) → (i : Nat) → RanAt A i → U256 → Prop) : Prop :=
  ∀ (hist : History) (freshAt posmFreshAt readAt : Nat), UnderManagerForks hist →
    ContractsInPlaceBy hist freshAt posmFreshAt readAt →
    ∀ (entry : Entry) (pay : Payment) (a : PosmAction), pay.Settles → a.code.toNat ≤ 0x01 →
    (actionsRequest entry (pay.before ++ a :: pay.after)).length < 2 ^ 32 →
    ∀ blk ∈ hist.runs.drop (readAt + 1), ∀ (made : Call) (inside : List Item) (after : World),
    Item.call made inside after ∈ everywhere (blockDid blk) → Lp.RunsPosm made.message.context →
    made.message.context.calldata = actionsRequest entry (pay.before ++ a :: pay.after) →
    succeeded made.result = true → sentBy made ≠ 0 →
    ∀ (A : Frame.Run.Node) (i : Nat) (c : RanAt A i), ScopeFrame (blockDid blk) A → PosmFrame A →
    Frame.rawFinished A.exit = true →
    c.childNode.start.context.recipient = manager →
    calldataSelector c.made.message.context.calldata = selModifyLiquidity →
    succeeded c.made.result = true →
    liquidityCallsIn (.call made inside after) = [⟨c.made, did c.child, c.state.world⟩] →
    ∀ t : U256, Q made after A i c t

/-- **The owner word of the request's tokens, from its start to its liquidity call** (named
hypothesis, item (c) of the isolation plan, the part clause 7 of the removals/additions headlines
takes): at every node of the action frame `A`'s spine up to `c`'s node (index at most `i`; `c`'s node
is where the call is sent, before the manager runs), the owner of every token `t` is as where the
request starts. WSL's guard node, where the handler checks the sender's right to the token, is such
a node.

Not proved here, and not provable without the transfer guard: the settling actions before the
liquidity action (`pay.before`, codes `0x0b`..`0x16`) run in `A` before `c`, and they call outside
code (`SETTLE` calls the currency's token or Permit2, `TAKE` has the manager call the token, `SWEEP`
calls the token). The record carry walks the frames that code runs (`QuietFrm`), and those may enter
the position manager's transfers (row B2c), which store the owner word after the sender's check and
are refused only by the deployed `onlyIfPoolManagerLocked` check, whose flag the lift hands on
unconstrained (`TransferKit.lockCheck`). Once the frames the request's kept calls walk spare the
owner word, the record carry with the owner word as its extra slot (`recordCarry`, `QuietSpares`)
carries it: the request's hops (the shells, the manager's `unlock`) and the action frame store
nothing. -/
def RequestKeepsOwnerBefore : Prop :=
  RequestOwnerFact fun made _ A i _ t => ∀ (k : Nat) (g : Frame.Run.Node),
    (Frame.Run.spine A.run)[k]? = some g → k ≤ i → Lp.owner (nodeWorldN g) t = Lp.owner made.start t

/-- **The owner word of the request's tokens where it returns** (named hypothesis, item (c) of the
isolation plan; owed). The owner of every token `t` where the request returns is as where it starts.
It serves only the same-owner clause of the removals/additions headlines, whose keep-now/defer
decision is the user's. Beyond what `RequestKeepsOwnerBefore` crosses it crosses the liquidity call's
hooks, the subscriber's notification and the settling actions after the liquidity action; it needs
the transfer guard as `RequestKeepsOwnerBefore` does: the manager is unlocked wherever outside code
runs in the request, so the position manager's transfers there are refused. -/
def RequestKeepsOwnerAfter : Prop :=
  RequestOwnerFact fun made after _ _ _ t => Lp.owner after t = Lp.owner made.start t

/-- **The owner word of the request's tokens is kept** (named hypothesis, item (c) of the isolation
plan; the two parts are `RequestKeepsOwnerBefore` and `RequestKeepsOwnerAfter`, which
`request_isolated` takes; this one is kept for `request_isolated_keepsOwner`). For a request with one
increase or decrease as `RemovalRequestIsolated` takes it, its action frame `A` and liquidity call
`c`, and every token `t`: the owner of `t` at every node of `A`'s spine and where the request returns
is as where it starts.

Why it holds, and what remains to prove it: the record carry (`recordCarry`) walks every frame the
request runs; among them only a frame of the position manager can store the owner word. The
request's own frames store nothing (`request_spares_noSStore`, `withoutUnlock_spares_noSStore`). Of
the entries a walked frame can take, rows B2a, B2b, B2d, B2g and B2h store no owner word (their store
classifications refute it as they refute the record's, not yet exported); row B2c (the transfers)
stores it after the sender's check, and is refused only by the deployed `onlyIfPoolManagerLocked`
check, whose flag the lift hands on unconstrained (`TransferKit.lockCheck`). Proving that the manager
is unlocked wherever outside code runs in the request is item (c) proper. -/
def RequestKeepsOwner : Prop :=
  ∀ (hist : History) (freshAt posmFreshAt readAt : Nat), UnderManagerForks hist →
    ContractsInPlaceBy hist freshAt posmFreshAt readAt →
    ∀ (entry : Entry) (pay : Payment) (a : PosmAction), pay.Settles → a.code.toNat ≤ 0x01 →
    (actionsRequest entry (pay.before ++ a :: pay.after)).length < 2 ^ 32 →
    ∀ blk ∈ hist.runs.drop (readAt + 1), ∀ (made : Call) (inside : List Item) (after : World),
    Item.call made inside after ∈ everywhere (blockDid blk) → Lp.RunsPosm made.message.context →
    made.message.context.calldata = actionsRequest entry (pay.before ++ a :: pay.after) →
    succeeded made.result = true → sentBy made ≠ 0 →
    ∀ (A : Frame.Run.Node) (i : Nat) (c : RanAt A i), ScopeFrame (blockDid blk) A → PosmFrame A →
    Frame.rawFinished A.exit = true →
    c.childNode.start.context.recipient = manager →
    calldataSelector c.made.message.context.calldata = selModifyLiquidity →
    succeeded c.made.result = true →
    liquidityCallsIn (.call made inside after) = [⟨c.made, did c.child, c.state.world⟩] →
    ∀ t : U256,
      (∀ g ∈ Frame.Run.spine A.run, Lp.owner (nodeWorldN g) t = Lp.owner made.start t) ∧
        Lp.owner after t = Lp.owner made.start t

/-- `RequestKeepsOwner` gives its part up to the liquidity call. -/
theorem RequestKeepsOwner.before (owners : RequestKeepsOwner) : RequestKeepsOwnerBefore := by
  intro hist freshAt posmFreshAt readAt forks placed entry pay a settles low short blk member made
    inside after hm posm request kept nonzero A i c scopeA frameA finA toManager selC keptC liq t k g
    at_ _
  exact (owners hist freshAt posmFreshAt readAt forks placed entry pay a settles low short blk member
    made inside after hm posm request kept nonzero A i c scopeA frameA finA toManager selC keptC liq
    t).1 g (List.mem_of_getElem? at_)

/-- `RequestKeepsOwner` gives its part where the request returns. -/
theorem RequestKeepsOwner.after (owners : RequestKeepsOwner) : RequestKeepsOwnerAfter := by
  intro hist freshAt posmFreshAt readAt forks placed entry pay a settles low short blk member made
    inside after hm posm request kept nonzero A i c scopeA frameA finA toManager selC keptC liq t
  exact (owners hist freshAt posmFreshAt readAt forks placed entry pay a settles low short blk member
    made inside after hm posm request kept nonzero A i c scopeA frameA finA toManager selC keptC liq
    t).2

/-- **Request isolation, in the removal assembly's form** (verbatim the conclusion of WP7's
`RemovalRequestIsolated`, `Proof/RemovesAsAsked.lean` on `claude/v4-wp7` 152a2eda7), with the owner
at the nodes of the action frame up to the liquidity call added: for any action frame `A` and
liquidity call `c` of the request with `request_spine`'s conjuncts, the record of `t` names one
position where `c` is sent, where it reads the pool, where the request returns and where it starts;
the owner where it returns is as where it starts (the only conjunct taking
`RequestKeepsOwnerAfter`); the position's liquidity where `c` is sent is as where the request starts;
its three manager words where the request returns are as where `A` resumed after `c`; and the owner
at every node of `A` up to `c`'s node is as where the request starts (the only conjunct taking
`RequestKeepsOwnerBefore`). -/
theorem request_isolated (rounds : LiquidityRoundCalls) (ownersBefore : RequestKeepsOwnerBefore)
    (ownersAfter : RequestKeepsOwnerAfter)
    {hist : History} {freshAt posmFreshAt readAt : Nat} (forks : UnderManagerForks hist)
    (placed : ContractsInPlaceBy hist freshAt posmFreshAt readAt)
    (entry : Entry) (pay : Payment) (a : PosmAction) (settles : pay.Settles) (low : a.code.toNat ≤ 0x01)
    (short : (actionsRequest entry (pay.before ++ a :: pay.after)).length < 2 ^ 32)
    (blk : Block.Run hist.cfg) (member : blk ∈ hist.runs.drop (readAt + 1))
    (made : Call) (inside : List Item) (after : World)
    (hm : Item.call made inside after ∈ everywhere (blockDid blk))
    (posm : Lp.RunsPosm made.message.context)
    (request : made.message.context.calldata = actionsRequest entry (pay.before ++ a :: pay.after))
    (kept : succeeded made.result = true) (nonzero : sentBy made ≠ 0)
    (A : Frame.Run.Node) (i : Nat) (c : RanAt A i) (scopeA : ScopeFrame (blockDid blk) A)
    (frameA : PosmFrame A) (finA : Frame.rawFinished A.exit = true)
    (toManager : c.childNode.start.context.recipient = manager)
    (selC : calldataSelector c.made.message.context.calldata = selModifyLiquidity)
    (keptC : succeeded c.made.result = true)
    (liq : liquidityCallsIn (.call made inside after) = [⟨c.made, did c.child, c.state.world⟩])
    (t : U256) (apartT : PositionSlotsApart hist after t (Lp.owner after t)) :
    Lp.position (nodeWorldN c.node) t = Lp.position made.start t ∧
      Lp.position (readsPoolIn c.made (did c.child)) t = Lp.position made.start t ∧
      Lp.position after t = Lp.position made.start t ∧
      Lp.owner after t = Lp.owner made.start t ∧
      positionLiquidity (nodeWorldN c.node) (Lp.position made.start t) =
        positionLiquidity made.start (Lp.position made.start t) ∧
      (∀ j < 3, sload manager after (hashSlot (positionPre (Lp.position made.start t)) j) =
        sload manager c.state.world (hashSlot (positionPre (Lp.position made.start t)) j)) ∧
      ∀ (k : Nat) (g : Frame.Run.Node), (Frame.Run.spine A.run)[k]? = some g → k ≤ i →
        Lp.owner (nodeWorldN g) t = Lp.owner made.start t := by
  obtain ⟨A', scopeA', -, -, i', c', -, -, -, liq', -, iso⟩ :=
    request_isolated_own forks placed rounds settles low entry short member hm posm request kept nonzero
      apartT
  have same := liq.symm.trans liq'
  simp only [List.cons.injEq, and_true, CallMade.mk.injEq] at same
  obtain ⟨hmade, hdid, hstate⟩ := same
  have own := ownersBefore hist freshAt posmFreshAt readAt forks placed entry pay a settles low
    short blk member made inside after hm posm request kept nonzero A i c scopeA frameA finA toManager
    selC keptC liq t
  have ownerAfter := ownersAfter hist freshAt posmFreshAt readAt forks placed entry pay a settles low
    short blk member made inside after hm posm request kept nonzero A i c scopeA frameA finA toManager
    selC keptC liq t
  have posmEntry : ∀ k, sload Posm.addr (nodeWorldN c.node) k = sload Posm.addr c.made.start k := fun k =>
    ((callRan_entry_words (n := c.node) rfl (scopeA.posmCoded c.node_mem)).1 k).symm
  have mgrEntry : ∀ k, sload manager (nodeWorldN c.node) k = sload manager c.made.start k := fun k =>
    ((callRan_entry_words (n := c.node) rfl (scopeA.managerCoded c.node_mem)).1 k).symm
  have mgrEntry' : ∀ k, sload manager (nodeWorldN c'.node) k = sload manager c'.made.start k := fun k =>
    ((callRan_entry_words (n := c'.node) rfl (scopeA'.managerCoded c'.node_mem)).1 k).symm
  have startEq : c.made.start = c'.made.start := by rw [hmade]
  have hpos : Lp.position made.start t = Lp.position after t := Lp.position_eq_of_recordKept iso.2.2.1
  refine ⟨(Lp.position_of_posm posmEntry t).trans (by
      rw [startEq]; exact (Lp.position_eq_of_recordKept iso.1).trans hpos.symm), by
      rw [hmade, hdid]; exact (Lp.position_eq_of_recordKept iso.2.1).trans hpos.symm, hpos.symm,
    ownerAfter, ?_, fun j lt => by rw [hpos, hstate]; exact iso.2.2.2.2 j lt, own⟩
  rw [hpos]
  unfold positionLiquidity
  rw [mgrEntry, startEq, ← mgrEntry', iso.2.2.2.1 0 (by decide)]

/-- **Request isolation under `RequestKeepsOwner`** (the earlier form of `request_isolated`: the owner
at every node of the action frame). -/
theorem request_isolated_keepsOwner (rounds : LiquidityRoundCalls) (owners : RequestKeepsOwner)
    {hist : History} {freshAt posmFreshAt readAt : Nat} (forks : UnderManagerForks hist)
    (placed : ContractsInPlaceBy hist freshAt posmFreshAt readAt)
    (entry : Entry) (pay : Payment) (a : PosmAction) (settles : pay.Settles) (low : a.code.toNat ≤ 0x01)
    (short : (actionsRequest entry (pay.before ++ a :: pay.after)).length < 2 ^ 32)
    (blk : Block.Run hist.cfg) (member : blk ∈ hist.runs.drop (readAt + 1))
    (made : Call) (inside : List Item) (after : World)
    (hm : Item.call made inside after ∈ everywhere (blockDid blk))
    (posm : Lp.RunsPosm made.message.context)
    (request : made.message.context.calldata = actionsRequest entry (pay.before ++ a :: pay.after))
    (kept : succeeded made.result = true) (nonzero : sentBy made ≠ 0)
    (A : Frame.Run.Node) (i : Nat) (c : RanAt A i) (scopeA : ScopeFrame (blockDid blk) A)
    (frameA : PosmFrame A) (finA : Frame.rawFinished A.exit = true)
    (toManager : c.childNode.start.context.recipient = manager)
    (selC : calldataSelector c.made.message.context.calldata = selModifyLiquidity)
    (keptC : succeeded c.made.result = true)
    (liq : liquidityCallsIn (.call made inside after) = [⟨c.made, did c.child, c.state.world⟩])
    (t : U256) (apartT : PositionSlotsApart hist after t (Lp.owner after t)) :
    Lp.position (nodeWorldN c.node) t = Lp.position made.start t ∧
      Lp.position (readsPoolIn c.made (did c.child)) t = Lp.position made.start t ∧
      Lp.position after t = Lp.position made.start t ∧
      Lp.owner after t = Lp.owner made.start t ∧
      positionLiquidity (nodeWorldN c.node) (Lp.position made.start t) =
        positionLiquidity made.start (Lp.position made.start t) ∧
      (∀ j < 3, sload manager after (hashSlot (positionPre (Lp.position made.start t)) j) =
        sload manager c.state.world (hashSlot (positionPre (Lp.position made.start t)) j)) ∧
      ∀ g ∈ Frame.Run.spine A.run, Lp.owner (nodeWorldN g) t = Lp.owner made.start t := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := request_isolated rounds owners.before owners.after forks placed
    entry pay a settles low short blk member made inside after hm posm request kept nonzero A i c scopeA
    frameA finA toManager selC keptC liq t apartT
  exact ⟨h1, h2, h3, h4, h5, h6, (owners hist freshAt posmFreshAt readAt forks placed entry pay a
    settles low short blk member made inside after hm posm request kept nonzero A i c scopeA frameA finA
    toManager selC keptC liq t).1⟩

end Blanc.V4.Proof

import Blanc.Composition.Uniswap.V4.Proof.IsolationUntouched

/-!
# Below a request, nothing changes the position manager's `nextTokenId` (WP5, slot 8)

Goal `blanc-uniswap-line-v1`, WP5 (request isolation), part (i). While a nonzero holder holds the
position manager's lock, a frame the untouched carry walks (`QuietFrm`: entered with that holder,
running no shell, no `unlockCallback` the manager sent, no `unlock` the position manager sent)
keeps `nextTokenId` (slot 8) at every node of its spine and at its finished exit:

* a frame of the position manager there is entered outside the request's row, or with
  `unlockCallback` by an account other than the manager; the first stores nothing to slot 8 under
  the hash premise for its own preimages (`posm_sparesNextId_off_requests`), the second stores
  nothing at all (`callback_noSStore_of_notManager`);
* a frame of any other account cannot write the position manager's storage.

`nextIdCarry` is the `SpineCarry`; `nextId_below` its conclusion for a frame that is not the
position manager's, and `RanAt.nextId_kept` its use across one call.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-- **`nextTokenId` reads `v`** in world `w`. -/
def NextIdIs (v : Nat) (w : World) : Prop := sload Posm.addr w Posm.nextTokenIdSlot = v

/-- **The hash premise for the frames of the position manager a list of items lists**, for their
own preimages: the form `FiledHyps.posmApart` gives with the watched preimages dropped. -/
def PosmOwnApartIn (L : List Item) : Prop :=
  ∀ F, Listed L F → PosmFrame F → PosmPreApart (ownHashes F)

/-- The hash premise in `FiledHyps`'s form (as the headlines' `PosmSlotsApart` supplies it) gives
it for the frames' own preimages. -/
theorem PosmOwnApartIn.of_filed {hist : History} {run : List Item} {read : World} {t : U256}
    {L : List Item} (ownerApart : PosmSlotsApart hist read t (Lp.owner read t) run)
    (posmApart : ∀ F, Listed L F → PosmFrame F → ∀ a, PosmSlotsApart hist read t a run →
      PosmPreApart (ownHashes F ++ watchedPre read t a)) : PosmOwnApartIn L :=
  fun F listed frame => (posmApart F listed frame _ ownerApart).left_part

section
variable {L : List Item}

/-- **A frame of the position manager the untouched carry walks stores nothing to
`nextTokenId`.** -/
theorem QuietFrm.sparesNextId {s : Address} {F : Frame.Run.Node} (frm : QuietFrm L s F)
    (apart : PosmOwnApartIn L) (recipient : F.start.context.recipient = Posm.addr) :
    SparesNextId F := by
  have frame := frm.scope.posmFrame recipient
  by_cases callback : entrySelector F = selCallbackEntry
  · intro w store
    exact callback_noSStore_of_notManager callback frame frm.scope.facts.frameSized_core
      (frm.callback recipient callback) w store.1 store.2.1
  · refine posm_sparesNextId_off_requests F ?_ frame (apart F frm.scope.listed frame)
    intro row
    simp only [rowB2ef, List.mem_cons, List.not_mem_nil, or_false] at row
    rcases row with entry | entry | entry
    · exact frm.notShell ⟨recipient, by
        change entrySelector F ∈ shellSelectors
        simp only [shellSelectors, List.mem_cons, List.not_mem_nil, or_false]
        exact .inl entry⟩
    · exact frm.notShell ⟨recipient, by
        change entrySelector F ∈ shellSelectors
        simp only [shellSelectors, List.mem_cons, List.not_mem_nil, or_false]
        exact .inr entry⟩
    · exact callback entry

/-- **The `nextTokenId` carry**: the untouched carry's frames, with `nextTokenId` kept. -/
theorem nextIdCarry (runs : PosmCodeRunsIn L) (callsBack : ManagerCallsBackToUnlocker L)
    (apart : PosmOwnApartIn L) {s : Address} (nonzero : s ≠ 0) (v : Nat) :
    SpineCarry (QuietFrm L s) (fun _ => False) (NextIdIs v) (fun _ => True) where
  instruction _ _ _ := trivial
  next := by
    intro F i c frm upTo
    let node : Frame.Run.Node := ⟨c.r, c.out, .next c.stepped c.rest⟩
    have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
    have kept : NextIdIs v c.r.state.world := upTo i (Nat.le_refl i) node c.onSpine
    have ctx : c.r.context = F.start.context := spine_context F.run node member
    by_cases recipient : F.start.context.recipient = Posm.addr
    · rcases PosmFrame.next_word (frm.scope.posmFrame recipient) frm.scope.posmCodedStart c
          (k := Posm.nextTokenIdSlot) (by decide) with same | ⟨store, -⟩
      · exact same.trans kept
      · exact absurd store (frm.sparesNextId apart recipient node)
    · exact (c.sload_other (frm.scope.posmCoded member) (by rw [ctx]; exact recipient) _).trans kept
  halt := by
    intro F i c frm upTo e out finished
    let node : Frame.Run.Node := ⟨c.r, c.out, .halt c.stepped⟩
    have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
    have kept : NextIdIs v c.r.state.world := upTo i (Nat.le_refl i) node c.onSpine
    have ctx : c.r.context = F.start.context := spine_context F.run node member
    have safe : c.r.context.recipient ≠ Posm.addr ∨ c.r.getOp ≠ some (.halt .selfdestruct) := by
      by_cases recipient : F.start.context.recipient = Posm.addr
      · exact .inr ((frm.scope.posmFrame recipient).not_selfdestruct member)
      · exact .inl (by rw [ctx]; exact recipient)
    have storage := c.storage_kept (protected_of_code (frm.scope.posmCoded member)) safe e out finished
    change sload Posm.addr _ _ = v
    unfold sload
    rw [storage]
    exact kept
  callDone := by
    intro F i c frm upTo
    let node : Frame.Run.Node := ⟨c.r, c.out, .callDone c.stepped c.entered c.returned c.rest⟩
    have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
    have kept : NextIdIs v c.r.state.world := upTo i (Nat.le_refl i) node c.onSpine
    exact ⟨((c.kept.2 Posm.addr (.inr (frm.scope.posmCoded member))).sload_eq _).trans kept, trivial⟩
  enter := by
    intro F i c frm upTo
    have kept : NextIdIs v c.r.state.world := upTo i (Nat.le_refl i) c.node c.onSpine
    exact ((callRan_entry_words (n := c.node) rfl (frm.scope.posmCoded c.node_mem)).1 _).trans kept
  rollback := by
    intro F i c frm upTo failed
    have kept : NextIdIs v c.r.state.world := upTo i (Nat.le_refl i) c.node c.onSpine
    obtain ⟨-, accounts⟩ := c.rollback_words failed
    change sload Posm.addr _ _ = v
    unfold sload
    rw [(accounts Posm.addr).1]
    exact kept
  jumped _ _ jump := jump.elim
  descend c frm _ entry kept notJumped :=
    (untouchedCarry runs callsBack nonzero).descend c frm (fun _ _ _ _ => trivial) trivial kept
      notJumped
  returned := by
    intro F i c frm upTo kept _ exits
    obtain ⟨e, rawEq, keptA⟩ := c.returned_kept (frm.scope.posmCoded c.node_mem) kept
    exact (keptA.sload_eq _).trans (exits e rawEq)
  callSeen _ _ _ _ _ := trivial

/-- **Below a frame the untouched carry walks, `nextTokenId` stays.** For a frame of the scope
that is not the position manager's, entered with a nonzero holder, and not the manager's `unlock`
sent by the position manager: at a finished exit, `nextTokenId` reads as where the frame started. -/
theorem nextId_below (runs : PosmCodeRunsIn L) (callsBack : ManagerCallsBackToUnlocker L)
    (apart : PosmOwnApartIn L) {G : Frame.Run.Node} (scope : ScopeFrame L G)
    (notPosm : G.start.context.recipient ≠ Posm.addr) (nonzero : locker (nodeWorldN G) ≠ 0)
    (notUnlock : G.start.context.recipient = manager → entrySelector G = selUnlockSent →
      senderOf G ≠ Posm.addr) :
    ∀ e, G.exit = .ok e → Frame.rawFinished G.exit = true →
      sload Posm.addr e.state.world Posm.nextTokenIdSlot =
        sload Posm.addr G.start.state.world Posm.nextTokenIdSlot :=
  ((nextIdCarry runs callsBack apart nonzero _).frame G
    ⟨scope, rfl, fun shell => notPosm shell.1, fun posm => absurd posm notPosm,
      fun posm => absurd posm notPosm, notUnlock⟩ rfl).2.1

/-- **A call to an account other than the position manager keeps `nextTokenId`**, made by a frame
of the scope while a nonzero holder holds the lock, unless it is the manager's `unlock` sent by
the position manager: where the caller resumes, `nextTokenId` reads as where the call was made. -/
theorem _root_.Blanc.Chain.CallView.RanAt.nextId_kept (runs : PosmCodeRunsIn L)
    (callsBack : ManagerCallsBackToUnlocker L) (apart : PosmOwnApartIn L) {F : Frame.Run.Node}
    {i : Nat} (c : RanAt F i) (scope : ScopeFrame L F)
    (notPosm : c.f.message.context.recipient ≠ Posm.addr) (held : locker (nodeWorldN c.node) ≠ 0)
    (notUnlock : c.f.message.context.recipient = manager →
      calldataSelector c.f.message.context.calldata = selUnlockSent →
      c.f.message.context.caller ≠ Posm.addr) :
    sload Posm.addr c.state.world Posm.nextTokenIdSlot =
      sload Posm.addr c.r.state.world Posm.nextTokenIdSlot := by
  have ctx : c.cr.context = c.f.message.context := Frame.enter_run_context c.entered
  have entry : sload Posm.addr c.cr.state.world Posm.nextTokenIdSlot =
      sload Posm.addr c.r.state.world Posm.nextTokenIdSlot :=
    (callRan_entry_words (n := c.node) rfl (scope.posmCoded c.node_mem)).1 _
  by_cases kept : succeeded c.made.result = true
  · obtain ⟨e, rawEq, keptA⟩ := c.returned_kept (scope.posmCoded c.node_mem) kept
    have finished : Frame.rawFinished c.raw = true :=
      Frame.finished_of_settlementCommits ((succeeded_bind_settle c.f c.raw).symm.trans kept)
    have below := nextId_below runs callsBack apart (scope.child runs c kept)
      (by change c.cr.context.recipient ≠ _; rw [ctx]; exact notPosm)
      (by
        change locker c.cr.state.world ≠ 0
        rw [c.locker_entered scope]
        exact held)
      (by
        intro mgr sel
        change c.cr.context.caller ≠ _
        rw [ctx]
        exact notUnlock (by rw [← ctx]; exact mgr) (by
          change calldataSelector c.cr.context.calldata = _ at sel
          rw [← ctx]; exact sel))
      e rawEq finished
    exact (keptA.sload_eq _).trans (below.trans entry)
  · obtain ⟨-, accounts⟩ := c.rollback_words (Bool.eq_false_iff.mpr kept)
    unfold sload
    rw [(accounts Posm.addr).1]

end

end Blanc.V4.Proof

import Blanc.Composition.Uniswap.V4.Proof.IntegrityBlockCarryConduct
import Blanc.Composition.Uniswap.V4.Proof.IntegrityHeadline
import Blanc.Composition.Uniswap.V4.Proof.IntegrityManagerForwards
import Blanc.Composition.Uniswap.V4.Proof.ConductWalkEntries
import Blanc.Composition.Uniswap.V4.Proof.ConductWalkRequests

/-!
# The one conduct premise gives integrity's (the conduct connectors, assembled)

Goal `blanc-uniswap-line-v1`, section 8 ("The chain connects"): `v4_conduct_gives_kept`
(`Headline/Conduct.lean`), from the carry over the owner's side's calls
(`Proof/IntegrityBlockCarryConduct.lean`, `integrityCarryW`) with W1 (`posm_token_entries_name`)
and W2 (`posm_requests_name`) discharged.

`KeptBy` speaks of each call relative to the world the call starts in, while the carry's invariant
is relative to the reading. So each call is examined twice:

* **The carry, relative to the reading** (`IntegrityInvIn hist run read t`), as `integrityCarryW`
  runs it, nothing jumped. It gives the weak invariant `Wk` where each call starts.
* **The same carry rebased at the call's start** `s` (`CarryHypsW.rebase`, `CarryFrmW.rebase`):
  `Wk` at `s` makes every word the carry watches the reading's and turns the conduct premise about
  the accounts that may act at the reading into the same about those that may act at `s`. Run over
  the call's own frame, it gives the invariant relative to `s` where the call's caller resumes and
  where each call nested in it starts: the call leaves the position the same and lets nobody in,
  relative to its own start (`KeptCall`), for every call, whoever sends it.

`keptCarry` is `integrityCarryW` with that observation (`KSeen`); the block carry
(`blockKeptCarry`) runs it over a recorded block, and `v4_conduct_gives_kept_proved` joins the
blocks after the reading as `v4_position_kept_of_pieces` does.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-! ## 1. One call kept, relative to its own start -/

/-- **A call leaves position `t` the same and lets nobody in, relative to its own start**: the
position is the same where its caller resumes as where it started, and an account whose operator
word is kept apart (from the reading's words, over `run`) that may act where its caller resumes,
or where a call nested in it starts, could where it started. It is `KeptBy`'s conclusion for one
call. -/
def KeptCall (hist : History) (read : World) (t : U256) (run : List Item) (made : Call)
    (inside : List Item) (after : World) : Prop :=
  SamePosition t made.start after ∧
    (∀ account, PosmSlotsApart hist read t account run →
      Lp.ApprovedOrOwner after account t → Lp.ApprovedOrOwner made.start account t) ∧
    ∀ nested nestedInside nestedAfter, Item.call nested nestedInside nestedAfter ∈ everywhere inside →
      ∀ account, PosmSlotsApart hist read t account run →
        Lp.ApprovedOrOwner nested.start account t → Lp.ApprovedOrOwner made.start account t

/-- **What the kept carry observes of a call**: the invariant where it starts and where its caller
resumes, and the call kept relative to its own start. -/
def KSeen (hist : History) (run : List Item) (read : World) (t : U256) : Item → Prop
  | .call made inside after => IntegrityInvIn hist run read t made.start ∧
      IntegrityInvIn hist run read t after ∧ KeptCall hist read t run made inside after
  | .step _ => True

/-- Every call kept, over a list of items, gives `KeptBy` over it. -/
theorem keptBy_of_kSeen {hist : History} {run : List Item} {read : World} {t : U256} {L : List Item}
    (seen : ∀ x ∈ everywhere L, KSeen hist run read t x) : KeptBy hist read t run L :=
  fun made inside after member _ _ => (seen _ member).2.2

/-- Two worlds with the same books, read the other way. -/
theorem SameBooks.flip {w w' : World} (same : SameBooks w w') : SameBooks w' w :=
  ⟨fun k => (same.1 k).symm, fun k => (same.2 k).symm⟩

/-- **The invariant rebased at `s` holds where `w` has `s`'s books.** -/
theorem integrityInvIn_of_books {hist : History} {run : List Item} {t : U256} {s w : World}
    (same : SameBooks s w) : IntegrityInvIn hist run s t w :=
  (integrityInvIn_read hist run s t).of_sameBooks same

/-- **The invariant rebased at a call's start, where its caller resumes, gives the call kept**,
given the invariant rebased there at every nested call's start. -/
theorem keptCall_of_rebased {hist : History} {run : List Item} {read : World} {t : U256}
    {made : Call} {inside : List Item} {after : World} (wk : Wk hist run read t made.start)
    (atAfter : IntegrityInvIn hist run made.start t after)
    (nestedAt : ∀ nested nestedInside nestedAfter,
      Item.call nested nestedInside nestedAfter ∈ everywhere inside →
        IntegrityInvIn hist run made.start t nested.start) :
    KeptCall hist read t run made inside after :=
  ⟨atAfter.1.1, fun account apart may => atAfter.1.2.2 account ((wk.slotsApart_iff account run).mpr apart) may,
    fun nested nestedInside nestedAfter member account apart may =>
      (nestedAt nested nestedInside nestedAfter member).1.2.2 account
        ((wk.slotsApart_iff account run).mpr apart) may⟩

/-! ## 2. The carry rebased at a world where the weak invariant holds -/

/-- A stranger at the reading is a stranger at a world where the weak invariant holds. -/
theorem StrangerIn.rebase {hist : History} {run : List Item} {read : World} {t : U256} {s : World}
    {x : Address} (wk : Wk hist run read t s) (stranger : StrangerIn hist run read t x) :
    StrangerIn hist run s t x :=
  ⟨stranger.1, (wk.slotsApart_iff x run).mpr stranger.2.1,
    fun may => stranger.2.2 (wk.2.2.2 x stranger.2.1 may)⟩

/-- **The carry's hypotheses, rebased at `s`.** -/
theorem CarryHypsW.rebase {hist : History} {run : List Item} {read : World} {t : U256} {L : List Item}
    {s : World} (h : CarryHypsW hist run read t L) (wk : Wk hist run read t s) :
    CarryHypsW hist run s t L where
  rules := h.rules
  runs := h.runs
  keyFiled := wk.keyFiled h.keyFiled
  ownerApart := by rw [wk.1]; exact (wk.slotsApart_iff _ run).mpr h.ownerApart
  posmApart := fun F listed frame a apart => by
    rw [wk.watchedPre_eq]
    exact h.posmApart F listed frame a ((wk.slotsApart_iff a run).mp apart)
  exists_ := by rw [wk.1]; exact h.exists_
  w1 := h.w1
  w2 := h.w2
  unlockEntry := h.unlockEntry
  unlockForwards := h.unlockForwards
  conduct := by
    intro m i a member runs
    have q := h.conduct m i a member runs
    refine ⟨fun ok may => q.1 ok (wk.2.2.2 _ (h.callers m i a member runs) may), fun ok sent => ?_, ?_⟩
    · exact q.2.1 ok (sent.trans wk.1)
    · have owner : Lp.ownerAt s.state t = Lp.ownerAt read.state t := wk.1
      rw [owner]
      exact q.2.2
  noZero := h.noZero
  callers := fun m i a member runs => (wk.slotsApart_iff _ run).mpr (h.callers m i a member runs)
  callsBack := h.callsBack
  forwards := h.forwards
  managerApart := fun F listed frame finished sized => by
    rw [wk.position_eq]
    exact h.managerApart F listed frame finished sized

/-- **A frame the carry examines, rebased at `s`.** -/
theorem CarryFrmW.rebase {hist : History} {run : List Item} {read : World} {t : U256} {L : List Item}
    {s : World} {F : Frame.Run.Node} (frm : CarryFrmW hist run read t L F) (wk : Wk hist run read t s) :
    CarryFrmW hist run s t L F where
  scope := frm.scope
  finished := frm.finished
  own := frm.own
  notMulticall := frm.notMulticall
  callback := fun recipient sel sender =>
    (frm.callback recipient sel sender).imp (StrangerIn.rebase wk) id
  unlockLock := fun recipient sel sender =>
    (frm.unlockLock recipient sel sender).imp (StrangerIn.rebase wk) id
  notLiquidity := frm.notLiquidity

/-! ## 3. The kept carry -/

namespace CarryFrmW

variable {hist : History} {run : List Item} {read : World} {t : U256} {L : List Item}
  {F : Frame.Run.Node}

/-- **A call that ran code is kept, relative to its own start**: rebased at its start, the carry
runs over the child's frame if the call is kept; if not, the caller resumes with the books of the
call site, and nothing is listed inside. -/
theorem keptCall_ran (h : CarryHypsW hist run read t L) (frm : CarryFrmW hist run read t L F) {i : Nat}
    (c : RanAt F i) (upTo : SpineUpTo (IntegrityInvIn hist run read t) F i)
    (entry : IntegrityInvIn hist run read t c.cr.state.world) :
    KeptCall hist read t run c.made (if succeeded c.made.result then did c.child else []) c.state.world := by
  have wk : Wk hist run read t c.made.start := Wk.of_inv entry
  by_cases kept : succeeded c.made.result = true
  · have frmC := (frm.descend h c upTo kept).rebase wk
    obtain ⟨exits, seen⟩ := integrityCarryW_frame (h.rebase wk) c.childNode frmC
      (integrityInvIn_read hist run c.made.start t)
    have atAfter : IntegrityInvIn hist run c.made.start t c.state.world :=
      frm.scope.returned c kept exits
    refine keptCall_of_rebased wk atAfter fun nested nestedInside nestedAfter member => ?_
    rw [if_pos kept] at member
    exact (seen nested nestedInside nestedAfter member).1
  · have failed : succeeded c.made.result = false := Bool.eq_false_iff.mpr kept
    have entered : SameBooks c.r.state.world c.cr.state.world :=
      ⟨(callRan_entry_words (n := c.node) rfl (frm.scope.posmCoded c.node_mem)).1,
        (callRan_entry_words (n := c.node) rfl (frm.scope.managerCoded c.node_mem)).1⟩
    have atAfter : IntegrityInvIn hist run c.made.start t c.state.world :=
      c.rollback_of_words (integrityInvIn_readsWords hist run c.made.start t) failed
        (integrityInvIn_of_books entered.flip)
    refine keptCall_of_rebased wk atAfter fun nested nestedInside nestedAfter member => ?_
    rw [if_neg kept, everywhere] at member
    cases member

/-- **A call that ran no code is kept, relative to its own start**: the caller resumes with the
books of the call site, which are the books where the call entered. -/
theorem keptCall_done (frm : CarryFrmW hist run read t L F) {i : Nat} (c : DoneAt F i)
    (upTo : SpineUpTo (IntegrityInvIn hist run read t) F i) :
    KeptCall hist read t run ⟨some c.r.context, c.f.message, false, c.f.enteredWorld, c.result⟩ []
      c.state.world := by
  let node : Frame.Run.Node := ⟨c.r, c.out, .callDone c.stepped c.entered c.returned c.rest⟩
  have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
  obtain ⟨-, keptWords⟩ := c.kept
  have kp := keptWords Posm.addr (.inr (frm.scope.posmCoded member))
  have km := keptWords manager (.inr (frm.scope.managerCoded member))
  have entered : SameBooks c.r.state.world c.f.enteredWorld :=
    ⟨callDone_entry_words (a := Posm.addr) (n := node) rfl,
      callDone_entry_words (a := manager) (n := node) rfl⟩
  have resumed : SameBooks c.r.state.world c.state.world := .of_storage kp.storage km.storage
  have inv : IntegrityInvIn hist run read t c.r.state.world := upTo i (Nat.le_refl i) node c.onSpine
  have wk : Wk hist run read t c.f.enteredWorld := Wk.of_inv (inv.of_sameBooks entered)
  exact keptCall_of_rebased wk ((integrityInvIn_of_books entered.flip).of_sameBooks resumed)
    fun _ _ _ none => by rw [everywhere] at none; cases none

end CarryFrmW

/-- **The kept carry**: `integrityCarryW`, observing at each call the invariant at its two ends and
the call kept relative to its own start (`KSeen`). -/
theorem keptCarry {hist : History} {run : List Item} {read : World} {t : U256} {L : List Item}
    (h : CarryHypsW hist run read t L) :
    SpineCarry (CarryFrmW hist run read t L) (fun _ => False) (IntegrityInvIn hist run read t)
      (KSeen hist run read t) where
  instruction := fun _ _ _ => trivial
  next := (integrityCarryW h).next
  halt := (integrityCarryW h).halt
  callDone := by
    intro F i c frm upTo
    obtain ⟨inv, seen⟩ := (integrityCarryW h).callDone c frm upTo
    unfold DoneAt.item at seen ⊢
    exact ⟨inv, seen.1, seen.2, frm.keptCall_done c upTo⟩
  enter := (integrityCarryW h).enter
  rollback := (integrityCarryW h).rollback
  jumped := fun _ _ jump => jump.elim
  descend := (integrityCarryW h).descend
  returned := (integrityCarryW h).returned
  callSeen := by
    intro F i c frm upTo entry after
    unfold RanAt.item
    exact ⟨entry, after, frm.keptCall_ran h c upTo entry⟩

/-- **The kept carry, on one frame**: in a frame the carry examines, entered where the invariant
holds, the invariant holds at its finished exit, and every call of what it did is observed. -/
theorem keptCarry_frame {hist : History} {run : List Item} {read : World} {t : U256} {L : List Item}
    (h : CarryHypsW hist run read t L) (G : Frame.Run.Node) (frm : CarryFrmW hist run read t L G)
    (start : IntegrityInvIn hist run read t G.start.state.world) :
    (∀ e, G.exit = .ok e → IntegrityInvIn hist run read t e.state.world) ∧
      ∀ x ∈ everywhere (did G.run), KSeen hist run read t x := by
  obtain ⟨-, exits, seen⟩ := (keptCarry h).frame G frm start
  exact ⟨fun e exitEq => exits e exitEq frm.finished, seen⟩

/-! ## 4. Over a recorded block -/

/-- **The kept carry over one root**: the root is examined (nothing is jumped); a kept root's
frame is one the carry admits, its sender being neither contract, given that it is a frame of
the scope and its call is listed; and the root's own call is kept relative to its start, by the
carry rebased there over the root's frame. -/
theorem keptRootStep {hist : History} {run : List Item} {read : World} {t : U256} {L : List Item}
    (h : CarryHypsW hist run read t L) {root : TopLevel.Execution}
    (scopeOf : succeeded root.settled = true → ScopeFrame L (rootNode root))
    (ownOf : succeeded root.settled = true →
      Item.call ⟨none, root.frame.message, true, root.running.state.world, root.settled⟩ (did root.run)
        (settledWorld root) ∈ everywhere L)
    (codeP : RootCodeAt root Posm.addr Posm.code) (codeM : RootCodeAt root manager managerCode)
    (entry : enterWith root.frame root.frame.checkpoint = .run root.running)
    (notP : root.frame.message.context.caller ≠ Posm.addr)
    (notM : root.frame.message.context.caller ≠ manager)
    (atCheckpoint : IntegrityInvIn hist run read t root.frame.checkpoint.world) :
    IntegrityInvIn hist run read t (settledWorld root) ∧
      ∀ x ∈ everywhere [executionDid root], KSeen hist run read t x := by
  obtain ⟨atEntry, settles⟩ := root_books codeP codeM entry
  have ctx : root.running.context = root.frame.message.context := (Frame.enterWith_run entry).2.1
  have sender : senderOf (rootNode root) = root.frame.message.context.caller := by
    change root.running.context.caller = _
    rw [ctx]
  have frmOf : succeeded root.settled = true →
      CarryFrmW hist run read t L (rootNode root) := fun kept =>
    { scope := scopeOf kept
      finished := root_finished kept
      own := ⟨⟨none, root.frame.message, true, root.running.state.world, root.settled⟩, did root.run,
        settledWorld root, ownOf kept, ctx.symm, kept⟩
      notMulticall := fun _ isManager => absurd (sender.symm.trans isManager) notM
      callback := fun _ _ isManager => absurd (sender.symm.trans isManager) notM
      unlockLock := fun _ _ isPosm => absurd (sender.symm.trans isPosm) notP
      notLiquidity := fun _ isPosm _ => absurd (sender.symm.trans isPosm) notP }
  refine (keptCarry h).rootKept root frmOf atCheckpoint (fun inv => inv.of_sameBooks atEntry)
    (fun kept exits => by
      obtain ⟨e, out, same⟩ := settles kept
      exact (exits e out).of_sameBooks same)
    (fun started settled => ?_)
  unfold executionDid
  refine ⟨started, settled, ?_⟩
  have wk : Wk hist run read t root.running.state.world := Wk.of_inv started
  by_cases kept : succeeded root.settled = true
  · obtain ⟨exits, seen⟩ := integrityCarryW_frame (h.rebase wk) (rootNode root) ((frmOf kept).rebase wk)
      (integrityInvIn_read hist run root.running.state.world t)
    obtain ⟨e, out, same⟩ := settles kept
    refine keptCall_of_rebased wk ((exits e out).of_sameBooks same) fun n ni na member => ?_
    rw [if_pos kept] at member
    exact (seen n ni na member).1
  · have failed : Frame.settlementCommits root.frame root.outcome = false := by
      rw [← succeeded_bind_settle]
      exact Bool.eq_false_iff.mpr kept
    have atAfter : IntegrityInvIn hist run root.running.state.world t (settledWorld root) := by
      rw [settledWorld_of_not_commits failed]
      exact integrityInvIn_of_books atEntry.flip
    refine keptCall_of_rebased wk atAfter fun n ni na member => ?_
    rw [if_neg kept, everywhere] at member
    cases member

/-- **The kept carry over a recorded root** (`keptRootStep`, for a root of a block of the
history). -/
theorem keptRootRule {hist : History} {run : List Item} {read : World} {t : U256}
    {block : Block.Run hist.cfg} (inHistory : block ∈ hist.runs)
    (h : CarryHypsW hist run read t (blockDid block)) :
    RootRule block (IntegrityInvIn hist run read t)
      fun root => ∀ x ∈ everywhere [executionDid root], KSeen hist run read t x :=
  fun _ inBlock codeP codeM entry notP notM atCheckpoint =>
    keptRootStep h (fun kept => ScopeFrame.ofRoot inHistory inBlock codeP codeM kept)
      (root_mem_blockDid inBlock) codeP codeM entry notP notM atCheckpoint

/-- **The kept carry over one block**: with the frame rules, the code, callback and forwarding
facts, W1 and W2, and the filed key, if the invariant holds at the end of block `n` (no earlier
than the reading) and in block `n + 1` the owner's side sends nothing about the position, no call
comes from the zero address and the callers' slots are apart, then the invariant holds at the end
of block `n + 1` and every call of that block is kept relative to its own start. -/
theorem blockKeptCarry (rules : PosmFrameRules) (hist : History) (run : List Item)
    (freshAt posmFreshAt readAt : Nat) (t : U256) (read : World) (n : Nat)
    (inHist : n + 1 < hist.runs.length) (forks : UnderManagerForks hist)
    (inPlace : ContractsInPlaceBy hist freshAt posmFreshAt readAt)
    (exists_ : ExistsAtBlockEnd hist readAt t read)
    (runs : ∀ blk ∈ hist.runs.drop (posmFreshAt + 1), PosmCodeRunsIn (blockDid blk))
    (callsBack : ∀ blk ∈ hist.runs.drop (freshAt + 1), ManagerCallsBackToUnlocker (blockDid blk))
    (forwards : ∀ blk ∈ hist.runs.drop (freshAt + 1), ManagerForwardsTo (blockDid blk))
    (keyFiled : KeyFiled read t) (slotsApart : WithdrawalSlotsApart hist read t (Lp.owner read t) run)
    (readLe : readAt ≤ n) (quiet : OwnersSideSendsNothing read t (blockDid hist.runs[n + 1]))
    (noZero : NoCallFromZero (blockDid hist.runs[n + 1]))
    (callers : CallersSlotsApartIn hist read t run (blockDid hist.runs[n + 1]))
    (before : IntegrityInvIn hist run read t
      (stateWorld (hist.runs[n]'(Nat.lt_of_succ_lt inHist)).post.state)) :
    IntegrityInvIn hist run read t (stateWorld hist.runs[n + 1].post.state) ∧
      ∀ x ∈ everywhere (blockDid hist.runs[n + 1]), KSeen hist run read t x := by
  have inHistory : hist.runs[n + 1] ∈ hist.runs := List.getElem_mem _
  have persists : ∀ r ∈ hist.runs, CodePersistsFork r.fork :=
    fun r member => codePersistsFork_of_mem (forks r member)
  obtain ⟨⟨⟨freshIn, freshM⟩, ⟨posmIn, freshP⟩⟩, freshLe, posmLe⟩ := inPlace
  have codesN : CodesAt (hist.runs[n]'(Nat.lt_of_succ_lt inHist)).post.state :=
    ⟨(isHistory_code_cancun hist.isHistory persists Posm.code_size_ne Posm.code_not_designator
        posmFreshAt posmIn freshP.1).1 n _ (by omega),
      (isHistory_code_cancun hist.isHistory persists managerCode_size_ne Owed.managerCode_not_designator
        freshAt freshIn freshM.1).1 n _ (by omega)⟩
  have parent := consecutive_block_boundary hist.isHistory n inHist
  rw [parent] at codesN before
  have fork := persists _ inHistory
  have filedHyps : FiledHyps hist run read t (blockDid hist.runs[n + 1]) :=
    ⟨rules, runs _ (getElem_mem_drop inHist (by omega)), keyFiled, slotsApart.2,
      posmApart_of_block inHistory⟩
  have carryHyps : CarryHypsW hist run read t (blockDid hist.runs[n + 1]) :=
    { filedHyps with
      exists_ := exists_.2.1
      w1 := posm_token_entries_name
      w2 := posm_requests_name
      unlockEntry := posmUnlockEntry
      unlockForwards := posmUnlockForwards
      conduct := quiet
      noZero := noZero
      callers := callers
      callsBack := callsBack _ (getElem_mem_drop inHist (by omega))
      forwards := forwards _ (getElem_mem_drop inHist (by omega))
      managerApart := managerApart_of_block inHistory (WithdrawalSlotsApart.nil slotsApart).1 }
  obtain ⟨⟨-, inv⟩, roots⟩ := block_books fork (integrityInv_respect hist run read t)
    (keptRootRule inHistory carryHyps) ⟨codesN, before⟩
  exact ⟨inv, fun x member => seen_blockDid roots _ member⟩

end Blanc.V4.Proof

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Proof

private theorem keptAfter_of_read {hist : History} {freshAt posmFreshAt readAt : Nat} {t : U256}
    (read : World) (forks : UnderManagerForks hist)
    (placed : ContractsInPlaceBy hist freshAt posmFreshAt readAt)
    (existing : ExistsAtBlockEnd hist readAt t read) (quiet : OwnersSideQuietAfter hist readAt read t)
    (noZero : ∀ blk ∈ hist.runs.drop (readAt + 1), NoCallFromZero (blockDid blk))
    (slots : WithdrawalSlotsApart hist read t (Lp.owner read t) [])
    (callers : CallersSlotsApart hist readAt read t) : KeptAfter hist readAt t read.state := by
  have runs := codeStaysStatement posmDelegatesToSelf hist freshAt posmFreshAt readAt forks placed
    (posmCodeHeldStatement hist freshAt posmFreshAt readAt forks placed)
  have callsBack := managerCallbackStatement hist freshAt posmFreshAt readAt forks placed
  have forwards := managerForwards hist freshAt posmFreshAt readAt forks placed
  have filed : KeyFiled read t := keyFiled_of_poolKey rfl existing.2.2
  have step : ∀ (n : Nat) (inHist : n + 1 < hist.runs.length), readAt ≤ n →
      IntegrityInv hist read t (stateWorld (hist.runs[n]'(Nat.lt_of_succ_lt inHist)).post.state) →
      IntegrityInv hist read t (stateWorld hist.runs[n + 1].post.state) ∧
        ∀ x ∈ everywhere (blockDid hist.runs[n + 1]), KSeen hist [] read t x := by
    intro n inHist after before
    have member : hist.runs[n + 1] ∈ hist.runs.drop (readAt + 1) :=
      getElem_mem_drop inHist (Nat.succ_le_succ after)
    exact blockKeptCarry posmFrameRules hist [] freshAt posmFreshAt readAt t read n inHist forks placed
      existing runs callsBack forwards filed slots after (quiet _ member) (noZero _ member)
      (callers _ member) before
  have all : ∀ later : Nat, readAt ≤ later → ∀ inHist : later < hist.runs.length,
      IntegrityInv hist read t (stateWorld hist.runs[later].post.state) := by
    intro later le
    induction later, le using Nat.le_induction with
    | base =>
      intro inHist
      obtain ⟨_, eq⟩ := existing.1
      rw [← eq]
      exact integrityInv_read hist read t
    | succ n le ih =>
      intro inHist
      exact (step n inHist le (ih (Nat.lt_of_succ_lt inHist))).1
  refine ⟨fun blk member => ?_,
    fun blk member => noPermitAccepted_of_ownersSideSendsNothing (read := read) (quiet blk member), noZero⟩
  obtain ⟨j, inHist, le, rfl⟩ := exists_getElem_of_mem_drop member
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  exact keptBy_of_kSeen (step n inHist (by omega) (all n (by omega) (Nat.lt_of_succ_lt inHist))).2

/-- **The one conduct premise gives integrity's, all of it** (`v4_conduct_gives_kept`). By
induction on the blocks after the reading, the kept carry (`blockKeptCarry`, with W1 and W2
proved) takes the invariant from each block's end to the next and keeps every call of the block
relative to its own start, which is `KeptBy`; the signature part is the one premise's part 3, and
the zero-address part is a premise. -/
theorem v4_conduct_gives_kept_proved : v4_conduct_gives_kept := by
  intro hist freshAt posmFreshAt readAt t readIn readState forks placed observed quiet noZero slots callers
  exact keptAfter_of_read (t := t) (stateWorld readState) forks placed
    ⟨⟨readIn, rfl⟩, observed⟩ quiet noZero slots callers

end Blanc.V4.Headline

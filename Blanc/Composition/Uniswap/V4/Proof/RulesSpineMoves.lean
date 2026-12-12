import Blanc.Chain.DidCallSites
import Blanc.Chain.PlaceCarry
import Blanc.Chain.SpawnFinished
import Blanc.Composition.Uniswap.V4.Proof.RulesOverMoves

/-!
# Token rules from stores on committed frame spines

When a rule book reads only the token's storage, its move rules along a committed frame
follow from the rules at the token's `SSTORE` instructions. Entry, return, rollback, and
the final halt account for the worlds at the edges of the instruction list.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.Lift Blanc.V4

/-- Local obligations on the frames that `H` admits under the current token use. -/
structure SpineMoveRules (B : RuleBook) (H : Option Call → Frame.Run.Node → Prop) : Prop where
  finished : ∀ {use F}, H use F → Frame.rawFinished F.exit = true
  coded : ∀ {use F n}, H use F → n ∈ Frame.Run.spine F.run →
    (n.start.state.world.state.get B.token.addr).code.size ≠ 0
  sstore : ∀ {use F i} (c : NextAt F i), H use F → c.r.context.recipient = B.token.addr →
    IsSStoreNode (nextNode c) → MoveOK B ⟨c.r.state.world, c.state.world, use⟩
  halt : ∀ {use F i} (c : HaltAt F i), H use F →
    ∀ e, c.out = .ok e → Frame.rawFinished c.out = true →
      (e.state.world.state.get B.token.addr).storage = (c.r.state.world.state.get B.token.addr).storage
  descend : ∀ {use F i} (c : RanAt F i), H use F → succeeded c.made.result = true →
    H (if entersToken B.token.addr c.made then some c.made else use) c.childNode

/-- Agreement on the token's storage suffices for the move rules of a single-address rule book. -/
theorem MoveOK.of_words {B : RuleBook} {w w' : World} {use : Option Call}
    (reads : ∀ a ∈ B.readAccounts, a = B.token.addr)
    (same : wordsOf B.token.addr w' = wordsOf B.token.addr w) :
    MoveOK B ⟨w, w', use⟩ :=
  MoveOK.of_same
    (B.token.balance_local w' w fun a ha k => by
      rw [reads a (List.mem_append_left _ ha)]
      exact congrFun same k)
    (B.allowance_local w' w fun a ha k => by
      rw [reads a (List.mem_append_right _ ha)]
      exact congrFun same k)

private theorem move_of_sload {B : RuleBook} {w w' : World} {use : Option Call}
    (reads : ∀ a ∈ B.readAccounts, a = B.token.addr)
    (same : ∀ k, sload B.token.addr w' k = sload B.token.addr w k) :
    MoveOK B ⟨w, w', use⟩ := by
  apply MoveOK.of_words reads
  funext k
  have hk := same k.toNat
  rw [sload, sload, toU256_toNat] at hk
  exact U256.toNat_inj _ _ hk

private theorem SpineMoveRules.next {B : RuleBook} {H : Option Call → Frame.Run.Node → Prop}
    (rules : SpineMoveRules B H) (reads : ∀ a ∈ B.readAccounts, a = B.token.addr)
    {use F i} (c : NextAt F i) (frm : H use F) : MoveOK B ⟨c.r.state.world, c.state.world, use⟩ := by
  have coded : (c.r.state.world.state.get B.token.addr).code.size ≠ 0 :=
    rules.coded frm (List.mem_of_getElem? c.onSpine)
  by_cases rec : c.r.context.recipient = B.token.addr
  · by_cases store : IsSStoreNode (nextNode c)
    · exact rules.sstore c frm rec store
    · apply MoveOK.of_words reads
      funext k
      rcases nextAt_word c coded rec k with same | ⟨isStore, -, -⟩
      · exact same
      · exact absurd isStore store
  · exact MoveOK.of_words reads (words_eq_of_storage
      (step_keeps B.token.addr c.r (.next c.pc c.state) rec (protected_of_code coded) c.stepped).storage)

private def SpineMovesOK (B : RuleBook) (use : Option Call) (w : World)
    (items : List Item) (out : Except Fault Frame.Exit) : Prop :=
  let moves := movesFrom B.token.addr use w items
  (∀ m ∈ moves.1, MoveOK B m) ∧
    ∀ e, out = .ok e → wordsOf B.token.addr moves.2 = wordsOf B.token.addr e.state.world

private theorem SpineMovesOK.step {B : RuleBook} {use : Option Call} {w : World}
    {r : Frame.Running} {rest : List Item} {out : Except Fault Frame.Exit}
    (first : MoveOK B ⟨w, r.state.world, use⟩) (later : SpineMovesOK B use r.state.world rest out) :
    SpineMovesOK B use w (.step r :: rest) out := by
  obtain ⟨moves, final⟩ := later
  unfold SpineMovesOK
  rw [movesFrom_step]
  exact ⟨List.forall_mem_cons.mpr ⟨first, moves⟩, final⟩

private theorem SpineMovesOK.call {B : RuleBook} {use : Option Call}
    {w : World} {made : Call} {inside : List Item} {after : World} {rest : List Item}
    {out : Except Fault Frame.Exit}
    (entry : MoveOK B ⟨w, made.start, use⟩)
    (inner : ∀ m ∈ (movesFrom B.token.addr (if entersToken B.token.addr made then some made else use)
      made.start inside).1, MoveOK B m)
    (returned : MoveOK B ⟨(movesFrom B.token.addr
      (if entersToken B.token.addr made then some made else use) made.start inside).2, after, use⟩)
    (later : SpineMovesOK B use after rest out) :
    SpineMovesOK B use w (.call made inside after :: rest) out := by
  obtain ⟨moves, final⟩ := later
  unfold SpineMovesOK
  rw [movesFrom_call]
  refine ⟨fun m member => ?_, final⟩
  rcases List.mem_cons.mp member with rfl | member
  · exact entry
  rcases List.mem_append.mp member with member | member
  · exact inner m member
  rcases List.mem_cons.mp member with rfl | member
  · exact returned
  · exact moves m member

private theorem spineMoves_suffix {B : RuleBook} {H : Option Call → Frame.Run.Node → Prop}
    (rules : SpineMoveRules B H) (reads : ∀ a ∈ B.readAccounts, a = B.token.addr)
    {use F} (frm : H use F)
    (descend : ∀ {i} (c : RanAt F i), succeeded c.made.result = true →
      SpineMovesOK B (if entersToken B.token.addr c.made then some c.made else use)
        c.made.start (did c.child) c.raw)
    {r : Frame.Running} {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out))
    (member : (⟨r, out, t⟩ : Frame.Run.Node) ∈ Frame.Run.spine F.run)
    {w : World} (first : MoveOK B ⟨w, r.state.world, use⟩) :
    SpineMovesOK B use w (did t) out := by
  suffices aux : ∀ {r end_} (t : Frame.Run r end_) (out : Except Fault Frame.Exit)
      (exited : end_ = .exit out),
      (⟨r, out, exited ▸ t⟩ : Frame.Run.Node) ∈ Frame.Run.spine F.run →
      ∀ w, MoveOK B ⟨w, r.state.world, use⟩ → SpineMovesOK B use w (did t) out
    from aux t out rfl member w first
  intro r end_ t
  induction t with
  | stop => intro out exited; cases exited
  | @halt r out stepped =>
    intro exit exited member w first
    cases exited
    obtain ⟨i, onSpine⟩ := List.mem_iff_getElem?.mp member
    let c : HaltAt F i := ⟨r, out, stepped, onSpine⟩
    have finished := rules.finished frm
    rw [← spine_exit_eq member] at finished
    rw [did]
    apply SpineMovesOK.step first
    unfold SpineMovesOK
    rw [movesFrom_nil]
    exact ⟨fun _ h => False.elim (List.not_mem_nil h),
      fun e raw => (words_eq_of_storage (rules.halt c frm e raw finished)).symm⟩
  | @next r pc state end_ stepped rest ih =>
    intro out exited member w first
    cases exited
    obtain ⟨i, onSpine⟩ := List.mem_iff_getElem?.mp member
    let c : NextAt F i := ⟨r, pc, state, out, stepped, rest, onSpine⟩
    rw [did]
    exact SpineMovesOK.step first
      (ih out rfl (spine_mem_parentNext member rfl) r.state.world (rules.next reads c frm))
  | @callDone r f pending pc res state end_ stepped entered returned rest ih =>
    intro out exited member w first
    cases exited
    obtain ⟨i, onSpine⟩ := List.mem_iff_getElem?.mp member
    let n : Frame.Run.Node := ⟨r, out, .callDone stepped entered returned rest⟩
    let c : DoneAt F i := ⟨r, f, pending, pc, res, state, out, stepped, entered, returned, rest, onSpine⟩
    have entryWords := callDone_entry_words (a := B.token.addr) (n := n) rfl
    have resumed := c.kept.2 B.token.addr (protected_of_code (rules.coded frm member))
    have later := ih out rfl (spine_mem_parentNext member rfl) state.world
      (MoveOK.of_words reads rfl)
    rw [did]
    apply SpineMovesOK.step first
    refine SpineMovesOK.call (move_of_sload reads entryWords) ?_ ?_ later
    · rw [movesFrom_nil]
      exact fun _ h => False.elim (List.not_mem_nil h)
    · rw [movesFrom_nil]
      exact move_of_sload reads fun k => (resumed.sload_eq k).trans (entryWords k).symm
  | @callRan r f pending pc cr raw state end_ stepped entered child returned rest _ ih =>
    intro out exited member w first
    cases exited
    obtain ⟨i, onSpine⟩ := List.mem_iff_getElem?.mp member
    let c : RanAt F i := ⟨r, f, pending, pc, cr, raw, state, out, stepped, entered, child, returned, rest, onSpine⟩
    have coded : (r.state.world.state.get B.token.addr).code.size ≠ 0 := rules.coded frm member
    have entryWords := (callRan_entry_words (n := c.node) rfl coded).1
    have later := ih out rfl (spine_mem_parentNext member rfl) state.world
      (MoveOK.of_words reads rfl)
    let inside := if succeeded c.made.result then did c.child else []
    let inner := movesFrom B.token.addr (if entersToken B.token.addr c.made then some c.made else use)
      c.made.start inside
    have innerOK : (∀ m ∈ inner.1, MoveOK B m) ∧ MoveOK B ⟨inner.2, state.world, use⟩ := by
      by_cases kept : succeeded c.made.result = true
      · obtain ⟨childMoves, childFinal⟩ := descend c kept
        obtain ⟨e, rawEq, returnedKept⟩ := c.returned_kept coded kept
        unfold inner inside
        rw [ite_eq_left kept]
        exact ⟨childMoves, MoveOK.of_words reads
          ((words_eq_of_storage returnedKept.storage).trans (childFinal e rawEq).symm)⟩
      · have restored := (c.rollback_words (Bool.eq_false_iff.mpr kept)).2 B.token.addr
        unfold inner inside
        rw [ite_eq_right kept, movesFrom_nil]
        exact ⟨fun _ h => False.elim (List.not_mem_nil h), move_of_sload reads fun k => by
          change sload B.token.addr state.world k = sload B.token.addr cr.state.world k
          exact (congrArg (fun slots => (slots.get k.toU256).toNat) restored.1).trans (entryWords k).symm⟩
    rw [did]
    exact SpineMovesOK.step first (SpineMovesOK.call (made := c.made) (inside := inside)
      (move_of_sload reads entryWords) innerOK.1 innerOK.2 later)
  | callDoneEnd _ _ returned | callRanEnd _ _ _ returned =>
    intro out exited member _ _
    cases exited
    have finished := rules.finished frm
    rw [← spine_exit_eq member, resumeCaller_error_rawFinished returned] at finished
    cases finished

/-- Every move in a committed frame admitted by `H` satisfies the token's move rules.
The final world produced by `movesFrom` agrees with the successful exit on token storage. -/
theorem SpineMoveRules.movesFrom {B : RuleBook} {H : Option Call → Frame.Run.Node → Prop}
    (rules : SpineMoveRules B H) (reads : ∀ a ∈ B.readAccounts, a = B.token.addr)
    (F : Frame.Run.Node) {use : Option Call} (frm : H use F) :
    let moves := movesFrom B.token.addr use F.start.state.world (did F.run)
    (∀ m ∈ moves.1, MoveOK B m) ∧
      ∀ e, F.exit = .ok e → wordsOf B.token.addr moves.2 = wordsOf B.token.addr e.state.world := by
  revert use frm
  induction F using Frame.Run.Node.strongRec with
  | step F ih =>
    intro use frm
    exact spineMoves_suffix rules reads frm
      (fun c kept => ih c.childNode c.lt (rules.descend c frm kept))
      F.run (spine_self_mem F) (MoveOK.of_words reads rfl)

end Blanc.V4.Headline

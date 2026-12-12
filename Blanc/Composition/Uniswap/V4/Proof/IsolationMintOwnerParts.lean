import Blanc.Composition.Uniswap.V4.Proof.IsolationOwnerCarry
import Blanc.Composition.Uniswap.V4.Proof.MintSparesRequest
import Blanc.Composition.Uniswap.V4.Proof.IntegrityBridgeMint

/-!
# The owner word across a mint request's own frame (WP5, R6)

Goal `blanc-uniswap-line-v1`, WP5 (request isolation), items (c) and (e) for mints. The parts
`mintRequest_frame_owner` (`IsolationMintRequest`) assembles:

* `request_mintStores`: every store of a mint request's action frame is a `MintStore` (the mint's
  walk; the settling rounds' walks hold for every store obligation);
* `prefix_owner_of_unlocked`: in a frame of the position manager entered unlocked whose kept calls
  run quiet frames, the owner word of `t` stays from the frame's start to a node before which the
  frame stores nothing to it (the calls by the owner carry, `OwnerFrm.unlocked`);
* `owner_kept_of_mintStores`: in such a frame whose stores are all `MintStore`s, a token owned where
  the frame starts is owned by the same address at every node: the mint stores the owner word only
  after a check that it is zero (`mintStore_clauses`, `ALREADY_MINTED`), and the first such store
  would follow a check that reads the start's owner;
* `tailCarryOn`, `tail_recordOn`: `tailRecordCarry` and `tail_record` for any base carry, here the
  owner carry.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager.HandlerMint (MintStore)
open Blanc.Lift.UniswapV4.PositionManager.HandlerEntry (BodySpecR)

/-- **Every store of a mint request's action frame is a `MintStore`.** For a frame of the position
manager entered with a request `pay.before ++ a :: pay.after` (as `modifyLiquiditiesWithoutUnlock`,
or as `unlockCallback` called back with it) whose payment only settles and whose action `a` is a
mint: the mint's walk (`HandlerMintCall.mintSpec`) and the settling rounds' walks, which hold for
every store obligation. -/
theorem request_mintStores {F : Frame.Run.Node} (frame : PosmFrame F) (sized : FrameSized F)
    {pay : Payment} (settles : pay.Settles) {a : PosmAction} (mint : a.code = 0x02)
    (data : F.start.context.calldata = actionsRequest .withoutUnlock (pay.before ++ a :: pay.after) ∨
      F.start.context.calldata = callbackRequest (pay.before ++ a :: pay.after))
    (short : F.start.context.calldata.length < 2 ^ 32) :
    ∀ x ∈ Frame.Run.spine F.run, IsSStoreNode x → MintStore F x := by
  have safe : Blanc.Lift.UniswapV4.PositionManager.HandlerKit.SendsSafe (fun _ _ => True) :=
    fun _ _ _ _ _ _ => trivial
  have specs := fun r => MintSparesRequest.mintRoundSpecs
    (Rs := fun _ => Ahead F (MintStore F) (fun _ _ => True)) frame.noStateGas settles mint
    (fun _ => (Blanc.Lift.UniswapV4.PositionManager.HandlerMintCall.mintSpec frame.noStateGas
        (fun _ h => h) (fun _ _ _ _ _ _ _ _ _ _ _ => trivial)).mono fun _ h => by
      obtain ⟨_, _, _, lt, rfl⟩ := h.weak
      exact lt)
    (fun _ _ _ _ spec => spec _ _ safe) r
  have walk : Ahead F (MintStore F) (fun _ _ => True) F none := by
    rcases data with e | e
    · exact MintSparesRequest.withoutUnlock_rel frame sized specs e short
    · exact MintSparesRequest.callback_rel frame sized specs e short
  exact fun x hx => (walk List.suffix_rfl x hx).1

section
variable {L : List Item}

/-- The owner word's slot is a word index. -/
theorem ownerSlot_lt (t : U256) : tokenSlot t Posm.ownerOfBase < 2 ^ 256 := by
  unfold tokenSlot hashSlot
  exact Nat.mod_lt _ (by decide)

/-- **A kept call of a frame entered unlocked runs a frame of the owner carry**, if quiet. -/
theorem OwnerFrm.of_unlocked (runs : PosmCodeRunsIn L) (apartC : ManagerConstApartIn L) {s : Address}
    {F : Frame.Run.Node} {i : Nat} (c : RanAt F i) (scope : ScopeFrame L F)
    (fin : Frame.rawFinished F.exit = true) (unl : Unlocked F.start.state.world)
    (kept : succeeded c.made.result = true) (quiet : QuietFrm L s c.childNode) :
    OwnerFrm L s c.childNode :=
  have both := UnlockFrm.child runs apartC ⟨scope, fin⟩ unl c kept
  .unlocked (.quiet quiet) both.1.finished both.2

/-- **A kept quiet call of a frame entered unlocked keeps the record and the owner word as where it
was made.** -/
theorem _root_.Blanc.Chain.CallView.RanAt.ownerRecord_of_unlocked (runs : PosmCodeRunsIn L)
    (callsBack : ManagerCallsBackToUnlocker L) (apartC : ManagerConstApartIn L) {key : World} {t : U256}
    (apart : PosmRecordApartIn L key t) {s : Address} (nonzero : s ≠ 0) {F : Frame.Run.Node} {i : Nat}
    (c : RanAt F i) (scope : ScopeFrame L F) (fin : Frame.rawFinished F.exit = true)
    (unl : Unlocked F.start.state.world) (kept : succeeded c.made.result = true)
    (quiet : QuietFrm L s c.childNode) :
    RecordKeptIn key t [tokenSlot t Posm.ownerOfBase] c.made.start c.state.world := by
  have frm := OwnerFrm.of_unlocked runs apartC c scope fin unl kept quiet
  have entry : RecordKeptIn key t [tokenSlot t Posm.ownerOfBase] c.made.start c.made.start :=
    ⟨RecordAsUnder.refl _ _ _, fun _ _ => rfl⟩
  obtain ⟨e, rawEq, keptA⟩ := c.returned_kept (scope.posmCoded c.node_mem) kept
  have finished : Frame.rawFinished c.raw = true :=
    Frame.finished_of_settlementCommits ((succeeded_bind_settle c.f c.raw).symm.trans kept)
  exact (((ownerCarry runs callsBack apartC apart nonzero c.made.start).frame c.childNode frm
    entry).2.1 e rawEq finished).of_posm keptA.sload_eq

/-- **A call of a frame entered unlocked keeps the owner word**: kept, it runs a frame of the owner
carry (`OwnerFrm.unlocked`, the child entered unlocked by `UnlockFrm.child`). -/
theorem _root_.Blanc.Chain.CallView.RanAt.owner_kept_of_unlocked (runs : PosmCodeRunsIn L)
    (callsBack : ManagerCallsBackToUnlocker L) (apartC : ManagerConstApartIn L) {key : World} {t : U256}
    (apart : PosmRecordApartIn L key t) {s : Address} (nonzero : s ≠ 0) {F : Frame.Run.Node} {i : Nat}
    (c : RanAt F i) (scope : ScopeFrame L F) (fin : Frame.rawFinished F.exit = true)
    (unl : Unlocked F.start.state.world)
    (quiet : succeeded c.made.result = true → QuietFrm L s c.childNode) :
    sload Posm.addr c.state.world (tokenSlot t Posm.ownerOfBase) =
      sload Posm.addr c.r.state.world (tokenSlot t Posm.ownerOfBase) := by
  have coded := scope.posmCoded c.node_mem
  by_cases kept : succeeded c.made.result = true
  · obtain ⟨child, entered⟩ := UnlockFrm.child runs apartC ⟨scope, fin⟩ unl c kept
    have frm : OwnerFrm L s c.childNode := .unlocked (.quiet (quiet kept)) child.finished entered
    have entry : RecordKeptIn key t [tokenSlot t Posm.ownerOfBase] c.cr.state.world c.cr.state.world :=
      ⟨RecordAsUnder.refl _ _ _, fun _ _ => rfl⟩
    obtain ⟨e, rawEq, keptA⟩ := c.returned_kept coded kept
    have finished : Frame.rawFinished c.raw = true :=
      Frame.finished_of_settlementCommits ((succeeded_bind_settle c.f c.raw).symm.trans kept)
    have below := ((ownerCarry runs callsBack apartC apart nonzero c.cr.state.world).frame c.childNode frm
      entry).2.1 e rawEq finished
    exact (keptA.sload_eq _).trans ((below.2 _ List.mem_cons_self).trans
      ((callRan_entry_words (n := c.node) rfl coded).1 _))
  · obtain ⟨-, accounts⟩ := c.rollback_words (Bool.eq_false_iff.mpr kept)
    unfold sload
    rw [(accounts Posm.addr).1]

/-- **From a frame's start to a node before which it stores nothing to `t`'s owner word, the owner
word stays**, for a frame of the position manager in the scope, finished and entered unlocked,
whose kept calls all run frames the untouched carry walks for a nonzero holder `s`. -/
theorem prefix_owner_of_unlocked (runs : PosmCodeRunsIn L) (callsBack : ManagerCallsBackToUnlocker L)
    (apartC : ManagerConstApartIn L) {key : World} {t : U256} (apart : PosmRecordApartIn L key t)
    {s : Address} (nonzero : s ≠ 0) {F : Frame.Run.Node} (scope : ScopeFrame L F)
    (fin : Frame.rawFinished F.exit = true) (unl : Unlocked F.start.state.world)
    (recipient : F.start.context.recipient = Posm.addr)
    (quiet : ∀ {k : Nat} (d : RanAt F k), succeeded d.made.result = true → QuietFrm L s d.childNode)
    {y : Frame.Run.Node} (pre : List Frame.Run.Node)
    (split : pre ++ Frame.Run.spine y.run = Frame.Run.spine F.run)
    (spares : ∀ w ∈ pre, ¬ StoreTo F w (tokenSlot t Posm.ownerOfBase)) :
    sload Posm.addr y.start.state.world (tokenSlot t Posm.ownerOfBase) =
      sload Posm.addr F.start.state.world (tokenSlot t Posm.ownerOfBase) := by
  refine spine_prefix_of_edges (P := fun w => sload Posm.addr w (tokenSlot t Posm.ownerOfBase) =
    sload Posm.addr F.start.state.world (tokenSlot t Posm.ownerOfBase)) pre split rfl ?_
  intro w hw n next before
  have member : w ∈ Frame.Run.spine F.run := by
    rw [← split]
    exact List.mem_append_left _ hw
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp member
  rcases w with ⟨r, out, run⟩
  cases run with
  | halt | callDoneEnd | callRanEnd =>
    simp only [Frame.Run.Node.parentNext, reduceCtorEq] at next
  | next stepped rest =>
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at next
    subst next
    let c : NextAt F i := ⟨r, _, _, out, stepped, rest, at_⟩
    rcases PosmFrame.next_word (scope.posmFrame recipient) scope.posmCodedStart c (ownerSlot_lt t)
        with same | ⟨store, -⟩
    · exact same.trans before
    · exact absurd store (spares _ hw)
  | callDone stepped entered returned rest =>
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at next
    subst next
    let c : DoneAt F i := ⟨r, _, _, _, _, _, out, stepped, entered, returned, rest, at_⟩
    exact ((c.kept.2 Posm.addr (.inr (scope.posmCoded member))).sload_eq _).trans before
  | callRan stepped entered child returned rest =>
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at next
    subst next
    let c : RanAt F i := ⟨r, _, _, _, _, _, _, out, stepped, entered, child, returned, rest, at_⟩
    exact (c.owner_kept_of_unlocked runs callsBack apartC apart nonzero scope fin unl (quiet c)).trans before

/-- **A token owned where a frame whose stores are the mint's starts keeps its owner at every node
of the frame**, for a frame of the position manager in the scope, finished and entered unlocked,
whose kept calls all run frames the untouched carry walks for a nonzero holder `s`, under the hash
premise of the integrity rows. The mint stores the owner word of a token only after a check, with
no outside call between, that it reads zero (`mintStore_clauses`); before the first such store of
`t`'s word, the word is the start's, which is not zero. -/
theorem owner_kept_of_mintStores (runs : PosmCodeRunsIn L) (callsBack : ManagerCallsBackToUnlocker L)
    (apartC : ManagerConstApartIn L) {key : World} {t : U256} (apartRec : PosmRecordApartIn L key t)
    {s : Address} (nonzero : s ≠ 0) {F : Frame.Run.Node} (scope : ScopeFrame L F)
    (fin : Frame.rawFinished F.exit = true) (unl : Unlocked F.start.state.world) (frame : PosmFrame F)
    (quiet : ∀ {k : Nat} (d : RanAt F k), succeeded d.made.result = true → QuietFrm L s d.childNode)
    (stores : ∀ x ∈ Frame.Run.spine F.run, IsSStoreNode x → MintStore F x) {ref : World} {a : Address}
    (apart : PosmPreApart (ownHashes F ++ watchedPre ref t a))
    (owned : Lp.owner F.start.state.world t ≠ 0) :
    ∀ g ∈ Frame.Run.spine F.run, Lp.owner (nodeWorldN g) t = Lp.owner F.start.state.world t := by
  have recipient : F.start.context.recipient = Posm.addr := beq_iff_eq.mp frame.runsAs
  have toOwner : ∀ {w : World}, sload Posm.addr w (tokenSlot t Posm.ownerOfBase) =
      sload Posm.addr F.start.state.world (tokenSlot t Posm.ownerOfBase) →
      Lp.owner w t = Lp.owner F.start.state.world t := fun same => by
    unfold tokenSlot at same
    unfold Lp.owner
    rw [same]
  have noStore : ∀ m, ∀ x ∈ Frame.Run.spine F.run,
      (Frame.Run.spine F.run).length - (Frame.Run.spine x.run).length = m →
      ¬ StoreTo F x (tokenSlot t Posm.ownerOfBase) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro x xMem hm st
      obtain ⟨g, ⟨gMem, xInG⟩, -, unminted⟩ :=
        (mintStore_clauses frame apart (stores x xMem st.2.1)).owner st
      obtain ⟨preG, splitG⟩ := spine_suffix_of_mem gMem
      have lenX : (Frame.Run.spine x.run).length ≤ (Frame.Run.spine g.run).length :=
        (spine_suffix_of_mem xInG).length_le
      have lenF : (Frame.Run.spine F.run).length = preG.length + (Frame.Run.spine g.run).length := by
        rw [← splitG, List.length_append]
      have spares : ∀ w ∈ preG, ¬ StoreTo F w (tokenSlot t Posm.ownerOfBase) := by
        intro w hw
        obtain ⟨p, atP⟩ := List.mem_iff_getElem?.mp hw
        have lt : p < preG.length := (List.getElem?_eq_some_iff.mp atP).1
        have atF : (Frame.Run.spine F.run)[p]? = some w := by
          rw [← splitG, List.getElem?_append_left lt]
          exact atP
        have lenW : (Frame.Run.spine w.run).length = (Frame.Run.spine F.run).length - p := by
          rw [spine_drop F.run p w atF, List.length_drop]
        exact ih _ (by omega) w (List.mem_of_getElem? atF) rfl
      have same := prefix_owner_of_unlocked runs callsBack apartC apartRec nonzero scope fin unl recipient
        quiet preG splitG spares
      exact owned ((toOwner same).symm.trans unminted)
  intro g gMem
  obtain ⟨preG, splitG⟩ := spine_suffix_of_mem gMem
  refine toOwner (prefix_owner_of_unlocked runs callsBack apartC apartRec nonzero scope fin unl recipient
    quiet preG splitG fun w hw => ?_)
  have wMem : w ∈ Frame.Run.spine F.run := by
    rw [← splitG]
    exact List.mem_append_left _ hw
  exact noStore _ w wMem rfl

/-- A node of the spine of a node of the rest of `A`'s spine is a node of `A`'s spine. -/
theorem _root_.Blanc.Chain.CallView.RanAt.resumed_spine_mem {A : Frame.Run.Node} {i : Nat}
    (c : RanAt A i) {F n : Frame.Run.Node} (hF : F ∈ Frame.Run.spine c.resumed.run)
    (hn : n ∈ Frame.Run.spine F.run) : n ∈ Frame.Run.spine A.run := by
  obtain ⟨k, -, h⟩ := c.resumed_drop hF
  rw [h] at hn
  exact List.mem_of_mem_drop hn

/-- **What the rest of a frame `A` after its call `c` gives a record carry over frames `Frm`**: `A`
is a frame of the scope; its plain steps beyond `c` keep every word of the position manager; and
every kept call beyond `c` runs a frame of `Frm`. `TailRecHyps` is the instance for `RecFrm`. -/
structure TailHypsOn (L : List Item) (Frm : Frame.Run.Node → Prop) {A : Frame.Run.Node} {i : Nat}
    (c : RanAt A i) : Prop where
  scope : ScopeFrame L A
  own : ∀ {k : Nat} (n : NextAt A k), i < k →
    ∀ m, sload Posm.addr n.state.world m = sload Posm.addr n.r.state.world m
  child : ∀ {k : Nat} (d : RanAt A k), i < k → succeeded d.made.result = true → Frm d.childNode

/-- **A record carry over the rest of a frame after a call**, from a record carry `base` over frames
`Frm`: the frames of `Frm` and the rest of `A` after `c` keep `t`'s record and the words at `extra`
as in `ref`. `tailRecordCarry` is the instance for `recordCarry`. -/
theorem tailCarryOn {Frm : Frame.Run.Node → Prop} {key : World} {t : U256} {extra : List Nat}
    {ref : World}
    (base : SpineCarry Frm (fun _ => False) (RecordKeptIn key t extra ref) (RecordSeen key t extra ref))
    {A : Frame.Run.Node} {i : Nat} {c : RanAt A i} (tail : TailHypsOn L Frm c) :
    SpineCarry (fun F => Frm F ∨ F ∈ Frame.Run.spine c.resumed.run) (fun _ => False)
      (RecordKeptIn key t extra ref) (fun _ => True) where
  instruction _ _ _ := trivial
  next := by
    intro F j d frm upTo
    rcases frm with frm | hF
    · exact base.next d frm upTo
    · obtain ⟨k, beyond, h⟩ := c.resumed_drop hF
      let node : Frame.Run.Node := ⟨d.r, d.out, .next d.stepped d.rest⟩
      have inv : RecordKeptIn key t extra ref d.r.state.world := upTo j (Nat.le_refl j) node d.onSpine
      exact inv.of_posm (tail.own (d.liftTo h) (by omega))
  halt := by
    intro F j d frm upTo e out finished
    rcases frm with frm | hF
    · exact base.halt d frm upTo e out finished
    · let node : Frame.Run.Node := ⟨d.r, d.out, .halt d.stepped⟩
      have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? d.onSpine
      have memA := c.resumed_spine_mem hF member
      have inv : RecordKeptIn key t extra ref d.r.state.world := upTo j (Nat.le_refl j) node d.onSpine
      have ctx : d.r.context = A.start.context := spine_context A.run node memA
      have safe : d.r.context.recipient ≠ Posm.addr ∨ d.r.getOp ≠ some (.halt .selfdestruct) := by
        by_cases recipient : A.start.context.recipient = Posm.addr
        · exact .inr ((tail.scope.posmFrame recipient).not_selfdestruct memA)
        · exact .inl (by rw [ctx]; exact recipient)
      have storage := d.storage_kept (protected_of_code (tail.scope.posmCoded memA)) safe e out finished
      exact inv.of_posm fun k => by unfold sload; rw [storage]
  callDone := by
    intro F j d frm upTo
    rcases frm with frm | hF
    · exact ⟨(base.callDone d frm upTo).1, trivial⟩
    · let node : Frame.Run.Node := ⟨d.r, d.out, .callDone d.stepped d.entered d.returned d.rest⟩
      have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? d.onSpine
      have inv : RecordKeptIn key t extra ref d.r.state.world := upTo j (Nat.le_refl j) node d.onSpine
      have keptP := d.kept.2 Posm.addr (.inr (tail.scope.posmCoded (c.resumed_spine_mem hF member)))
      exact ⟨inv.of_posm keptP.sload_eq, trivial⟩
  enter := by
    intro F j d frm upTo
    rcases frm with frm | hF
    · exact base.enter d frm upTo
    · have inv : RecordKeptIn key t extra ref d.r.state.world := upTo j (Nat.le_refl j) d.node d.onSpine
      exact inv.of_posm (callRan_entry_words (n := d.node) rfl
        (tail.scope.posmCoded (c.resumed_spine_mem hF d.node_mem))).1
  rollback := by
    intro F j d frm upTo failed
    have inv : RecordKeptIn key t extra ref d.r.state.world := upTo j (Nat.le_refl j) d.node d.onSpine
    obtain ⟨-, accounts⟩ := d.rollback_words failed
    exact inv.of_posm fun k => by unfold sload; rw [(accounts Posm.addr).1]
  jumped _ _ jump := jump.elim
  descend := by
    intro F j d frm upTo entered kept notJumped
    rcases frm with frm | hF
    · exact .inl (base.descend d frm upTo entered kept notJumped)
    · obtain ⟨k, beyond, h⟩ := c.resumed_drop hF
      exact .inl (tail.child (d.liftTo h) (by omega) kept)
  returned := by
    intro F j d frm upTo kept notJumped exits
    rcases frm with frm | hF
    · exact base.returned d frm upTo kept notJumped exits
    · obtain ⟨e, rawEq, keptA⟩ := d.returned_kept
        (tail.scope.posmCoded (c.resumed_spine_mem hF d.node_mem)) kept
      exact (exits e rawEq).of_posm keptA.sload_eq
  callSeen _ _ _ _ _ := trivial

/-- **After a call, a frame's finished exit keeps the record as where it resumed**, from a record
carry `base` over frames `Frm` and the rest of the frame's `TailHypsOn`. -/
theorem tail_recordOn {Frm : Frame.Run.Node → Prop} {key : World} {t : U256} {extra : List Nat}
    {ref : World}
    (base : SpineCarry Frm (fun _ => False) (RecordKeptIn key t extra ref) (RecordSeen key t extra ref))
    {A : Frame.Run.Node} {i : Nat} {c : RanAt A i} (tail : TailHypsOn L Frm c)
    (start : RecordKeptIn key t extra ref c.state.world) :
    ∀ e, A.exit = .ok e → Frame.rawFinished A.exit = true → RecordKeptIn key t extra ref e.state.world := by
  intro e exit finished
  have same : c.resumed.exit = A.exit := (spine_exit_eq (F := A) (x := c.node) c.node_mem :)
  exact ((tailCarryOn base tail).frame c.resumed (.inr (Blanc.Lift.spine_self_mem _)) start).2.1 e
    (same.trans exit) (by rw [same]; exact finished)

end

end Blanc.V4.Proof

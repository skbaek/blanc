import Blanc.Uniswap.V4.Proof.IsolationRequest
import Blanc.Uniswap.V4.Proof.IsolationMintOwnerParts

/-!
# A mint request's action frame (WP5 twin for mints)

Goal `blanc-uniswap-line-v1`, the request-isolation facts a mint request needs. For a kept mint
request `pay.before ++ ⟨0x02, mintParams key lo hi owner ask⟩ :: pay.after`, whose payment only
settles, carried to the position manager in a block after the reading by a nonzero sender,
`mintRequest_frame_own` gives the request's own action frame `A` and liquidity call `c` with
`request_spine`'s conjuncts and `MintFrameFacts`:

* at every node `y` of `A` before which `A`'s own steps store nothing (the mint's first store, in
  WSL's `MintAtCall`), `nextTokenId` and token `t`'s record read as where the request starts: the
  request's hops keep them, and so does every kept call of `A` before `y`, a frame the untouched
  carry walks (`prefix_nextId_of_quiet`, `prefix_record_of_quiet`);
* the lock's holder where `c` is sent is the request's sender (`HeldFrm.locker_call`);
* the record where `c` reads the pool is as where `c` is sent (`RanAt.readsPool_record_of_quiet`);
* the record where the request returns is as where `c` is sent: across `c`'s child, the rest of `A`
  (which stores nothing, by the handler side's `MintAfterCallQuiet`, and whose kept calls run frames
  the untouched carry walks), and the hops' rests (`tail_record`, the record twin of
  `tail_posWords`);
* the manager's words of the position `t` names where the request returns are as where `A`
  resumed after `c` (`request_posWords_after`, `withoutUnlock_posWords_after`).

The form is existential in `A`, as `request_isolated_own` is: a frame is known to be the request's
own only by the route that reaches it.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

section
variable {L : List Item}

/-- **From a frame's start to a node before which it stores nothing to slot 8, `nextTokenId`
stays**, for a frame of the position manager in the scope whose kept calls all run frames the
untouched carry walks for a nonzero holder `s` (`callback_child_quiet`, `withoutUnlock_child_quiet`).
`callback_prefix_nextId` is the `unlockCallback` instance. -/
theorem prefix_nextId_of_quiet (runs : PosmCodeRunsIn L) (callsBack : ManagerCallsBackToUnlocker L)
    (apart : PosmOwnApartIn L) {s : Address} (nonzero : s ≠ 0) {F : Frame.Run.Node}
    (scope : ScopeFrame L F) (recipient : F.start.context.recipient = Posm.addr)
    (quiet : ∀ {k : Nat} (d : RanAt F k), succeeded d.made.result = true → QuietFrm L s d.childNode)
    {y : Frame.Run.Node} (pre : List Frame.Run.Node)
    (split : pre ++ Frame.Run.spine y.run = Frame.Run.spine F.run)
    (spares : ∀ w ∈ pre, ¬ StoreTo F w Posm.nextTokenIdSlot) :
    sload Posm.addr y.start.state.world Posm.nextTokenIdSlot =
      sload Posm.addr F.start.state.world Posm.nextTokenIdSlot := by
  refine spine_prefix_of_edges (P := fun w => sload Posm.addr w Posm.nextTokenIdSlot =
    sload Posm.addr F.start.state.world Posm.nextTokenIdSlot) pre split rfl ?_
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
    rcases PosmFrame.next_word (scope.posmFrame recipient) scope.posmCodedStart c
        (k := Posm.nextTokenIdSlot) (by decide) with same | ⟨store, -⟩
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
    exact (c.nextId_kept_of_quiet runs callsBack apart nonzero scope (quiet c)).trans before

/-- **Across a stretch with no call, a world property every plain step keeps holds.** -/
theorem quietPrefix_carry (P : World → Prop) {G site : Frame.Run.Node}
    (quiet : Blanc.Lift.QuietPrefix G site) (start : P G.start.state.world)
    (nextKeeps : ∀ {i : Nat} (c : NextAt G i), P c.r.state.world → P c.state.world) :
    P site.start.state.world := by
  obtain ⟨pre, split, plain⟩ := quiet
  refine spine_prefix_of_edges (P := P) pre split start ?_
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
    exact nextKeeps ⟨r, _, _, out, stepped, rest, at_⟩ before
  | callDone stepped entered returned rest =>
    simp only [IsCallNode, Frame.Run.Node.head, Frame.Run.Head.spawned?, Option.isSome_some,
      Bool.true_or, Bool.true_eq_false] at notCall
  | callRan stepped entered child returned rest =>
    simp only [IsCallNode, Frame.Run.Node.head, Frame.Run.Head.spawned?, Option.isSome_some,
      Bool.true_or, Bool.true_eq_false] at notCall

/-- **A plain step that executes no `SSTORE` keeps the record**, in a frame of the position
manager. -/
theorem recordKeptIn_next_of_noStore {key ref : World} {t : U256} {F : Frame.Run.Node}
    (frame : PosmFrame F) (coded : (F.start.state.world.state.get Posm.addr).code.size ≠ 0) {i : Nat}
    (c : NextAt F i) (noStore : ¬ Blanc.Lift.IsSStoreNode ⟨c.r, c.out, .next c.stepped c.rest⟩)
    (inv : RecordKeptIn key t [] ref c.r.state.world) : RecordKeptIn key t [] ref c.state.world := by
  refine ⟨⟨?_, fun j lt => ?_⟩, fun k hk => absurd hk List.not_mem_nil⟩
  · show sload Posm.addr c.state.world (tokenSlot t Posm.infoBase) / 2 ^ 8 = _
    rcases PosmFrame.next_word frame coded c (k := tokenSlot t Posm.infoBase)
        (Nat.mod_lt _ (by decide)) with same | ⟨st, -⟩
    · rw [same]; exact inv.1.1
    · exact absurd st.2.1 noStore
  · rcases PosmFrame.next_word frame coded c (k := filedSlot key t j) (Nat.mod_lt _ (by decide))
        with same | ⟨st, -⟩
    · exact same.trans (inv.1.2 j lt)
    · exact absurd st.2.1 noStore

/-- A frame of the scope not running as the position manager keeps its words at a plain step. -/
theorem ScopeFrame.posm_next_other {G : Frame.Run.Node} (scope : ScopeFrame L G)
    (other : G.start.context.recipient ≠ Posm.addr) {i : Nat} (c : NextAt G i) (k : Nat) :
    sload Posm.addr c.state.world k = sload Posm.addr c.r.state.world k := by
  let node : Frame.Run.Node := ⟨c.r, c.out, .next c.stepped c.rest⟩
  have member : node ∈ Frame.Run.spine G.run := List.mem_of_getElem? c.onSpine
  have ctx : c.r.context = G.start.context := spine_context G.run node member
  exact c.sload_other (scope.posmCoded member) (by rw [ctx]; exact other) _

/-- **A call keeps the record if, kept, it runs a frame the untouched carry walks**: where the
caller resumes, the record is as where the call was made (`recordCarry` on the child). -/
theorem _root_.Blanc.Chain.CallView.RanAt.record_kept_of_quiet (runs : PosmCodeRunsIn L)
    (callsBack : ManagerCallsBackToUnlocker L) {key : World} {t : U256}
    (apart : PosmRecordApartIn L key t) {s : Address} (nonzero : s ≠ 0) {F : Frame.Run.Node} {i : Nat}
    (c : RanAt F i) (scope : ScopeFrame L F)
    (quiet : succeeded c.made.result = true → QuietFrm L s c.childNode) {ref : World}
    (inv : RecordKeptIn key t [] ref c.r.state.world) : RecordKeptIn key t [] ref c.state.world := by
  have entry : RecordKeptIn key t [] ref c.cr.state.world :=
    inv.of_posm (callRan_entry_words (n := c.node) rfl (scope.posmCoded c.node_mem)).1
  by_cases kept : succeeded c.made.result = true
  · obtain ⟨e, rawEq, keptA⟩ := c.returned_kept (scope.posmCoded c.node_mem) kept
    have finished : Frame.rawFinished c.raw = true :=
      Frame.finished_of_settlementCommits ((succeeded_bind_settle c.f c.raw).symm.trans kept)
    have spared : QuietSpares L s [] := fun _ _ _ _ _ h => absurd h List.not_mem_nil
    have below := ((recordCarry runs callsBack apart nonzero (fun _ h => absurd h List.not_mem_nil) spared
      ref).frame c.childNode (.quiet (quiet kept)) entry).2.1 e rawEq finished
    exact below.of_posm keptA.sload_eq
  · obtain ⟨-, accounts⟩ := c.rollback_words (Bool.eq_false_iff.mpr kept)
    exact inv.of_posm fun k => by unfold sload; rw [(accounts Posm.addr).1]

/-- **From a frame's start to a node before which it executes no `SSTORE`, the record stays**, for
a frame of the position manager in the scope whose kept calls all run frames the untouched carry
walks for a nonzero holder `s`. -/
theorem prefix_record_of_quiet (runs : PosmCodeRunsIn L) (callsBack : ManagerCallsBackToUnlocker L)
    {key : World} {t : U256} (apart : PosmRecordApartIn L key t) {s : Address} (nonzero : s ≠ 0)
    {F : Frame.Run.Node} (scope : ScopeFrame L F) (recipient : F.start.context.recipient = Posm.addr)
    (quiet : ∀ {k : Nat} (d : RanAt F k), succeeded d.made.result = true → QuietFrm L s d.childNode)
    {ref : World} (start : RecordKeptIn key t [] ref F.start.state.world)
    {y : Frame.Run.Node} (pre : List Frame.Run.Node)
    (split : pre ++ Frame.Run.spine y.run = Frame.Run.spine F.run)
    (none : ∀ w ∈ pre, ¬ Blanc.Lift.IsSStoreNode w) :
    RecordKeptIn key t [] ref y.start.state.world := by
  refine spine_prefix_of_edges (P := RecordKeptIn key t [] ref) pre split start ?_
  intro w hw n next before
  have member : w ∈ Frame.Run.spine F.run := by
    rw [← split]
    exact List.mem_append_left _ hw
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp member
  have noStore := none _ hw
  rcases w with ⟨r, out, run⟩
  cases run with
  | halt | callDoneEnd | callRanEnd =>
    simp only [Frame.Run.Node.parentNext, reduceCtorEq] at next
  | next stepped rest =>
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at next
    subst next
    exact recordKeptIn_next_of_noStore (scope.posmFrame recipient) scope.posmCodedStart
      ⟨r, _, _, out, stepped, rest, at_⟩ noStore before
  | callDone stepped entered returned rest =>
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at next
    subst next
    let c : DoneAt F i := ⟨r, _, _, _, _, _, out, stepped, entered, returned, rest, at_⟩
    exact before.of_posm (c.kept.2 Posm.addr (.inr (scope.posmCoded member))).sload_eq
  | callRan stepped entered child returned rest =>
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at next
    subst next
    let c : RanAt F i := ⟨r, _, _, _, _, _, _, out, stepped, entered, child, returned, rest, at_⟩
    exact c.record_kept_of_quiet runs callsBack apart nonzero scope (quiet c) before

/-- Nodes that execute no `SSTORE` store to no slot. -/
theorem not_storeTo_of_noSStore {F : Frame.Run.Node} {pre : List Frame.Run.Node}
    (none : ∀ w ∈ pre, ¬ Blanc.Lift.IsSStoreNode w) (slot : Nat) : ∀ w ∈ pre, ¬ StoreTo F w slot :=
  fun w hw st => none w hw st.2.1

/-- **A plain step that executes no `SSTORE` keeps every word of the position manager.** -/
theorem _root_.Blanc.Chain.CallView.NextAt.posm_words_of_noStore {F : Frame.Run.Node} {i : Nat}
    (n : NextAt F i) (coded : (n.r.state.world.state.get Posm.addr).code.size ≠ 0)
    (noStore : ¬ Blanc.Lift.IsSStoreNode ⟨n.r, n.out, .next n.stepped n.rest⟩) (m : Nat) :
    sload Posm.addr n.state.world m = sload Posm.addr n.r.state.world m := by
  unfold sload
  exact congrArg U256.toNat
    (Blanc.Lift.next_sload_eq (.inl coded) n.stepped fun op _ _ => noStore ⟨op, _, _, rfl⟩)

/-- **What the rest of a frame `A` after its call `c` gives the record carry**: `A` is a frame of
the scope; its plain steps beyond `c` keep every word of the position manager; and every kept call
beyond `c` runs a frame of the record carry (`RecFrm`). The record twin of `TailHyps`. -/
structure TailRecHyps (L : List Item) (s : Address) {A : Frame.Run.Node} {i : Nat} (c : RanAt A i) :
    Prop where
  scope : ScopeFrame L A
  own : ∀ {k : Nat} (n : NextAt A k), i < k →
    ∀ m, sload Posm.addr n.state.world m = sload Posm.addr n.r.state.world m
  child : ∀ {k : Nat} (d : RanAt A k), i < k → succeeded d.made.result = true → RecFrm L s d.childNode

/-- **The record carry over the rest of a frame after a call**: the frames of `RecFrm` and the rest
of `A` after `c` keep `t`'s record and the words at `extra` as in `ref`. -/
theorem tailRecordCarry (runs : PosmCodeRunsIn L) (callsBack : ManagerCallsBackToUnlocker L)
    {key : World} {t : U256} (apart : PosmRecordApartIn L key t) {s : Address} (nonzero : s ≠ 0)
    {extra : List Nat} (bounded : ∀ k ∈ extra, k < 2 ^ 256) (spared : QuietSpares L s extra)
    (ref : World) {A : Frame.Run.Node} {i : Nat} {c : RanAt A i} (tail : TailRecHyps L s c) :
    SpineCarry (fun F => RecFrm L s F ∨ F ∈ Frame.Run.spine c.resumed.run) (fun _ => False)
      (RecordKeptIn key t extra ref) (fun _ => True) :=
  tailCarryOn (recordCarry runs callsBack apart nonzero bounded spared ref) ⟨tail.scope, tail.own, tail.child⟩

/-- **After a call, a frame's finished exit keeps the record as where it resumed**, given the
rest of the frame's `TailRecHyps`. -/
theorem tail_record (runs : PosmCodeRunsIn L) (callsBack : ManagerCallsBackToUnlocker L)
    {key : World} {t : U256} (apart : PosmRecordApartIn L key t) {s : Address} (nonzero : s ≠ 0)
    {extra : List Nat} (bounded : ∀ k ∈ extra, k < 2 ^ 256) (spared : QuietSpares L s extra)
    {A : Frame.Run.Node} {i : Nat} {c : RanAt A i} (tail : TailRecHyps L s c) {ref : World}
    (start : RecordKeptIn key t extra ref c.state.world) :
    ∀ e, A.exit = .ok e → Frame.rawFinished A.exit = true → RecordKeptIn key t extra ref e.state.world := by
  intro e exit finished
  have same : c.resumed.exit = A.exit := (spine_exit_eq (F := A) (x := c.node) c.node_mem :)
  exact ((tailRecordCarry runs callsBack apart nonzero bounded spared ref tail).frame c.resumed
    (.inr (Blanc.Lift.spine_self_mem _)) start).2.1 e (same.trans exit) (by rw [same]; exact finished)

/-- **Where a call that runs a frame the untouched carry walks reads the pool, the record is as
where the call was made** (`recordCarry` on the child, seen at its first call or its start). -/
theorem _root_.Blanc.Chain.CallView.RanAt.readsPool_record_of_quiet (runs : PosmCodeRunsIn L)
    (callsBack : ManagerCallsBackToUnlocker L) {key : World} {t : U256}
    (apart : PosmRecordApartIn L key t) {s : Address} (nonzero : s ≠ 0) {F : Frame.Run.Node} {i : Nat}
    (c : RanAt F i) (scope : ScopeFrame L F) (quiet : QuietFrm L s c.childNode) {ref : World}
    (inv : RecordKeptIn key t [] ref c.r.state.world) :
    RecordKeptIn key t [] ref (readsPoolIn c.made (did c.child)) := by
  have entry : RecordKeptIn key t [] ref c.cr.state.world :=
    inv.of_posm (callRan_entry_words (n := c.node) rfl (scope.posmCoded c.node_mem)).1
  have spared : QuietSpares L s [] := fun _ _ _ _ _ h => absurd h List.not_mem_nil
  have seen := ((recordCarry runs callsBack apart nonzero (fun _ h => absurd h List.not_mem_nil) spared
    ref).frame c.childNode (.quiet quiet) entry).2.2
  rcases readsPoolIn_cases c.made (did c.child) with h | ⟨c'', ins, aft, mem, h⟩
  · rw [h]; exact entry
  · rw [h]; exact seen _ (mem_everywhere mem) _ _ _ rfl

end

/-- `filedUnder` reads only the three words filed under its prefix. -/
theorem filedUnder_eq_of_slots {w w' : World} {pfx : Nat}
    (h : ∀ j < 3, sload Posm.addr w (hashSlot (mapPre (wordOf (pfx * 2 ^ 56)) Posm.poolKeysBase) j) =
      sload Posm.addr w' (hashSlot (mapPre (wordOf (pfx * 2 ^ 56)) Posm.poolKeysBase) j)) :
    filedUnder w pfx = filedUnder w' pfx := by
  have e : ∀ j, (hashSlot (mapPre (wordOf (pfx * 2 ^ 56)) Posm.poolKeysBase) 0 + j) % 2 ^ 256 =
      hashSlot (mapPre (wordOf (pfx * 2 ^ 56)) Posm.poolKeysBase) j := by
    intro j
    unfold hashSlot
    rw [Nat.add_zero, Nat.mod_add_mod]
  have h1 : ∀ v : World, sload Posm.addr v
      ((hashSlot (mapPre (wordOf (pfx * 2 ^ 56)) Posm.poolKeysBase) 0 + 1) % 2 ^ 256) =
      sload Posm.addr v (hashSlot (mapPre (wordOf (pfx * 2 ^ 56)) Posm.poolKeysBase) 1) := fun v => by
    rw [e 1]
  have h2 : ∀ v : World, sload Posm.addr v
      ((hashSlot (mapPre (wordOf (pfx * 2 ^ 56)) Posm.poolKeysBase) 0 + 2) % 2 ^ 256) =
      sload Posm.addr v (hashSlot (mapPre (wordOf (pfx * 2 ^ 56)) Posm.poolKeysBase) 2) := fun v => by
    rw [e 2]
  unfold filedUnder
  simp only [h1, h2, h 0 (by decide), h 1 (by decide), h 2 (by decide)]

/-- **The key named stays filed, or none filed, where the record of `t` is kept**, when `t`'s
record in the key world `after` carries the key's id prefix. -/
theorem keyFiledAsNamed_of_recordKept {key : PoolKey} {lo hi : TickIndex} {owner : Address}
    {after ref w : World} {t : U256} (kept : RecordKeptIn after t [] ref w)
    (names : bits (Posm.info after t) 56 200 = bits key.id 56 200)
    (filed : (Addition.mint key lo hi owner).KeyFiledAsNamed ref) :
    (Addition.mint key lo hi owner).KeyFiledAsNamed w := by
  have same : filedUnder w (bits key.id 56 200) = filedUnder ref (bits key.id 56 200) := by
    apply filedUnder_eq_of_slots
    intro j lt
    have := kept.1.2 j lt
    unfold filedSlot Posm.poolKeyPre at this
    rw [names] at this
    exact this
  simp only [Addition.KeyFiledAsNamed] at filed ⊢
  rw [same]
  exact filed

/-- **A mint stores nothing after its liquidity call** (proved as `mintAfterCallQuiet` in
`AddsAsAsked`, from WSL's `mint_noStoreFromCall`: the mint handler after `_modifyLiquidity` returns
only checks the maxima, and the settling actions after it store nothing). For a frame of the position manager holding code where it starts,
entered with a mint request's actions `pay.before ++ ⟨0x02, mintParams key lo hi owner ask⟩ ::
pay.after` (as `modifyLiquiditiesWithoutUnlock`, or as `unlockCallback` called back with them),
whose payment only settles, with call data shorter than `2^32` bytes, that finished: no node of its
spine beyond a spawn that selects the manager's `modifyLiquidity` executes `SSTORE`. -/
def MintAfterCallQuiet : Prop :=
  ∀ (F : Frame.Run.Node) (pay : Payment) (key : PoolKey) (lo hi : TickIndex) (owner : Address)
    (ask : AddAsk),
    PosmFrame F → FrameSized F → (F.start.state.world.state.get Posm.addr).code.size ≠ 0 →
    pay.Settles →
    (F.start.context.calldata =
        actionsRequest .withoutUnlock (pay.before ++ ⟨0x02, mintParams key lo hi owner ask⟩ :: pay.after) ∨
      F.start.context.calldata =
        callbackRequest (pay.before ++ ⟨0x02, mintParams key lo hi owner ask⟩ :: pay.after)) →
    F.start.context.calldata.length < 2 ^ 32 → Frame.rawFinished F.exit = true →
    ∀ (k : Nat) (x : Frame.Run.Node), (Frame.Run.spine F.run)[k]? = some x → ∀ s, nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = selModifyLiquidity →
      ∀ (k' : Nat) (w : Frame.Run.Node), (Frame.Run.spine F.run)[k']? = some w → k < k' →
        ¬ Blanc.Lift.IsSStoreNode w

/-- **What request isolation gives of a mint request's action frame `A` and its liquidity call `c`**:
at every node `y` of `A` before which `A`'s own steps execute no `SSTORE`, the next number is as
where the request starts (`made.start`), and so is token `t`'s record with the three words filed
under the id prefix its record holds in `after` (`RecordKeptIn after t []`;
`keyFiledAsNamed_of_recordKept` turns it into `KeyFiledAsNamed`); the lock's holder where `c` is sent
is the request's sender; the record where `c` reads the pool and where the request returns is as
where `c` is sent; and the manager's three words of the position `t`'s record names in `after` are,
where the request returns, as where `A` resumed after `c`. (`y := A` with `pre := []` gives the first
two at `A`'s start.) -/
def MintFrameFacts (made : Call) (after : World) (t : U256) (A : Frame.Run.Node) {i : Nat}
    (c : RanAt A i) : Prop :=
  (∀ (pre : List Frame.Run.Node) (y : Frame.Run.Node),
      pre ++ Frame.Run.spine y.run = Frame.Run.spine A.run →
      (∀ w ∈ pre, ¬ Blanc.Lift.IsSStoreNode w) →
      nextPositionNumber (nodeWorldN y) = nextPositionNumber made.start ∧
        RecordKeptIn after t [] made.start (nodeWorldN y)) ∧
    locker (nodeWorldN c.node) = sentBy made ∧
    RecordKeptIn after t [] (nodeWorldN c.node) (readsPoolIn c.made (did c.child)) ∧
    RecordKeptIn after t [] (nodeWorldN c.node) after ∧
    PosWordsAs (Lp.position after t) c.state.world after

/-- The next number at the action frame's start, from `MintFrameFacts`. -/
theorem MintFrameFacts.atStart {made : Call} {after : World} {t : U256} {A : Frame.Run.Node} {i : Nat}
    {c : RanAt A i} (h : MintFrameFacts made after t A c) :
    nextPositionNumber A.start.state.world = nextPositionNumber made.start :=
  (h.1 [] A rfl (fun _ h => absurd h List.not_mem_nil)).1

/-- **A mint request's own action frame.** From the shared spine's premises for a mint request
`pay.before ++ ⟨0x02, mintParams key lo hi owner ask⟩ :: pay.after`, the mint's quiet after its
liquidity call (`MintAfterCallQuiet`), and the headline's hash premise for token `t` where the
request returns: the action frame `A` and its liquidity call `c` with `request_spine`'s conjuncts
(the action frame of the scope, finished, entered with the request or its callback data, its call to
the manager's `modifyLiquidity` kept, the request's liquidity calls `c` alone, every
`modifyLiquidity` spawn of `A` at `c`'s node), and `MintFrameFacts`. Both entries. -/
theorem mintRequest_frame_owner {hist : History} {freshAt posmFreshAt readAt : Nat}
    (forks : UnderManagerForks hist) (placed : ContractsInPlaceBy hist freshAt posmFreshAt readAt)
    (rounds : LiquidityRoundCalls) (quietAfter : MintAfterCallQuiet) {pay : Payment}
    (settles : pay.Settles) {key : PoolKey} {lo hi : TickIndex} {owner : Address} {ask : AddAsk}
    (entry : Entry)
    (short : (actionsRequest entry (pay.before ++ ⟨0x02, mintParams key lo hi owner ask⟩ :: pay.after)).length <
      2 ^ 32)
    {blk : Block.Run hist.cfg} (member : blk ∈ hist.runs.drop (readAt + 1))
    {made : Call} {inside : List Item} {after : World}
    (hm : Item.call made inside after ∈ everywhere (blockDid blk))
    (posm : Lp.RunsPosm made.message.context)
    (request : made.message.context.calldata =
      actionsRequest entry (pay.before ++ ⟨0x02, mintParams key lo hi owner ask⟩ :: pay.after))
    (kept : succeeded made.result = true) (nonzero : sentBy made ≠ 0) {t : U256}
    (apartT : PositionSlotsApart hist after t (Lp.owner after t)) :
    ∃ A : Frame.Run.Node, ScopeFrame (blockDid blk) A ∧ PosmFrame A ∧
      Frame.rawFinished A.exit = true ∧
      (A.start.context.calldata =
          actionsRequest .withoutUnlock (pay.before ++ ⟨0x02, mintParams key lo hi owner ask⟩ :: pay.after) ∨
        A.start.context.calldata =
          callbackRequest (pay.before ++ ⟨0x02, mintParams key lo hi owner ask⟩ :: pay.after)) ∧
      A.start.context.calldata.length < 2 ^ 32 ∧
      ∃ (i : Nat) (c : RanAt A i), c.childNode.start.context.recipient = manager ∧
        calldataSelector c.made.message.context.calldata = selModifyLiquidity ∧
        succeeded c.made.result = true ∧
        liquidityCallsIn (.call made inside after) = [⟨c.made, did c.child, c.state.world⟩] ∧
        (∀ x ∈ Frame.Run.spine A.run, ∀ sx, nodeSpawn x = some sx →
          calldataSelector sx.child.message.context.calldata = selModifyLiquidity → x = c.node) ∧
        MintFrameFacts made after t A c ∧
        Lp.owner after t = Lp.owner c.made.start t ∧
        (Lp.owner made.start t ≠ 0 →
          ∀ g ∈ Frame.Run.spine A.run, Lp.owner (nodeWorldN g) t = Lp.owner made.start t) := by
  have low : (⟨0x02, mintParams key lo hi owner ask⟩ : PosmAction).code.toNat ≤ 0x02 := by
    show (0x02 : UInt8).toNat ≤ 0x02; decide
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
  have apartOwn : PosmOwnApartIn (blockDid blk) := fun F listed frame =>
    (posmApart_of_block inHist F listed frame _ apartT.2).left_part
  have apartRec : PosmRecordApartIn (blockDid blk) after t := fun F listed frame =>
    ⟨_, posmApart_of_block inHist F listed frame _ apartT.2⟩
  have apartM : ManagerApartIn (blockDid blk) (Lp.position after t) := managerApart_of_block inHist apartT.1
  have apartC : ManagerConstApartIn (blockDid blk) := managerConstApart_of_block inHist apartT.1
  have base : ∀ {s : Address} (_ : s ≠ 0) (ref : World), SpineCarry (OwnerFrm (blockDid blk) s)
      (fun _ => False) (RecordKeptIn after t [tokenSlot t Posm.ownerOfBase] ref)
      (RecordSeen after t [tokenSlot t Posm.ownerOfBase] ref) :=
    fun nz ref => ownerCarry runs callsBack apartC apartRec nz ref
  have ownerP : (Lp.position after t).owner = Posm.addr := rfl
  have bounded : ∀ k ∈ ([] : List Nat), k < 2 ^ 256 := fun _ h => absurd h List.not_mem_nil
  have refl : RecordKeptIn after t [] made.start made.start :=
    ⟨RecordAsUnder.refl _ _ _, fun _ h => absurd h List.not_mem_nil⟩
  have reflAt : ∀ w : World, RecordKeptIn after t [] w w := fun _ =>
    ⟨RecordAsUnder.refl _ _ _, fun _ h => absurd h List.not_mem_nil⟩
  have common : ∀ G, ReachedFrame (blockDid blk) made inside after G →
      G.start.context.recipient = Posm.addr ∧ senderOf G ≠ 0 ∧ senderOf G = sentBy made ∧
      G.start.context.calldata =
        actionsRequest entry (pay.before ++ ⟨0x02, mintParams key lo hi owner ask⟩ :: pay.after) ∧
      liquidityCallsIn (.call made inside after) = ownLiq G := by
    intro G reached
    refine ⟨by rw [← reached.context]; exact posm.1, by unfold senderOf; rw [← reached.context]; exact nonzero,
      by unfold senderOf sentBy; rw [← reached.context], by rw [← reached.context]; exact request, ?_⟩
    rw [liquidityCallsIn_posm posm, reached.insideEq]
    rfl
  have toNumber : ∀ {w w' : World}, sload Posm.addr w Posm.nextTokenIdSlot =
      sload Posm.addr w' Posm.nextTokenIdSlot → nextPositionNumber w = nextPositionNumber w' := by
    intro w w' h
    unfold nextPositionNumber
    rw [h]
  cases entry with
  | withoutUnlock =>
    obtain ⟨G, reached⟩ := reach made inside after hm (.inr posm.1) kept
    obtain ⟨recipient, nonzeroG, senderG, requestG, liqG⟩ := common G reached
    have frame := reached.scope.posmFrame recipient
    have sel : entrySelector G = selModifyLiquiditiesWithoutUnlock := by
      unfold entrySelector
      rw [requestG, actionsRequest,
        calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
      decide +kernel
    have shellG : entrySelector G ∈ shellSelectors := by
      rw [sel]; exact List.mem_cons_of_mem _ List.mem_cons_self
    have shortG : G.start.context.calldata.length < 2 ^ 32 := by rw [requestG]; exact short
    have heldAll := shell_lockHeld runs reached.scope recipient shellG nonzeroG
    obtain ⟨i, c, toManager, selC, keptC, -, -, own, only⟩ :=
      action_spine rounds runs callsBack reached.scope frame reached.finished settles low (.inl requestG)
        shortG nonzeroG heldAll
    have held : locker (nodeWorldN c.node) = sentBy made :=
      ((HeldFrm.mk reached.scope (.inl ⟨recipient, shellG, rfl⟩)).locker_call runs c).trans senderG
    have childQ : ∀ {k : Nat} (d : RanAt G k), succeeded d.made.result = true →
        QuietFrm (blockDid blk) (senderOf G) d.childNode := fun d keptD =>
      withoutUnlock_child_quiet runs reached.scope recipient sel nonzeroG d keptD
    -- the record, from `c`'s node to where the request returns
    have spared : QuietSpares (blockDid blk) (senderOf G) [] := fun _ _ _ _ _ h => absurd h List.not_mem_nil
    have read := c.readsPool_record_of_quiet runs callsBack apartRec nonzeroG reached.scope (childQ c keptC)
      (reflAt _)
    have atC := c.record_kept_of_quiet runs callsBack apartRec nonzeroG reached.scope (childQ c) (reflAt _)
    have tailG : TailRecHyps (blockDid blk) (senderOf G) c :=
      ⟨reached.scope, fun n beyond m => n.posm_words_of_noStore
        (reached.scope.posmCoded (List.mem_of_getElem? n.onSpine))
        (quietAfter G pay key lo hi owner ask frame reached.scope.facts.frameSized_core
          reached.scope.posmCodedStart settles (.inl requestG) shortG reached.finished i c.node c.onSpine _
          c.nodeSpawn selC _ _ n.onSpine beyond) m,
        fun d _ keptD => .quiet (childQ d keptD)⟩
    obtain ⟨e, exit, same⟩ := reached.returns
    have atAfter := (tail_record runs callsBack apartRec nonzeroG bounded spared tailG atC e exit
      reached.finished).of_posm same.1
    -- the owner word, from `c`'s call to where the request returns, and across `G`
    have unlA := entered_unlocked_of_modifyCall runs reached.scope reached.finished
      (fun h => CarryFrm.manager_ne_posm (h.symm.trans recipient)) c toManager selC keptC
    have tailO : TailHypsOn (blockDid blk) (OwnerFrm (blockDid blk) (senderOf G)) c :=
      ⟨reached.scope, tailG.own, fun d _ keptD =>
        OwnerFrm.of_unlocked runs apartC d reached.scope reached.finished unlA keptD (childQ d keptD)⟩
    have ownerAfter := owner_of_recordKeptIn ((tail_recordOn (base nonzeroG c.made.start) tailO
      (c.ownerRecord_of_unlocked runs callsBack apartC apartRec nonzeroG reached.scope reached.finished unlA
        keptC (childQ c keptC)) e exit reached.finished).of_posm same.1)
    have stores := request_mintStores frame reached.scope.facts.frameSized_core settles rfl (.inl requestG)
      shortG
    have ownedAll : Lp.owner made.start t ≠ 0 →
        ∀ g ∈ Frame.Run.spine G.run, Lp.owner (nodeWorldN g) t = Lp.owner made.start t := by
      intro owned g gm
      have kept := owner_kept_of_mintStores runs callsBack apartC apartRec nonzeroG reached.scope
        reached.finished unlA frame childQ stores
        (posmApart_of_block inHist G reached.scope.listed frame _ apartT.2) (by rw [← reached.start]; exact owned)
        g gm
      rw [← reached.start] at kept
      exact kept
    have words2 : PosWordsAs (Lp.position after t) c.state.world after := by
      have inR := withoutUnlock_posWords_after runs callsBack ownerP apartM reached.scope recipient sel
        nonzeroG c only e exit reached.finished
      exact fun m lt => (same.2 _).trans (inR m lt)
    refine ⟨G, reached.scope, frame, reached.finished, .inl requestG, shortG, i, c, toManager, selC, keptC,
      liqG.trans own, only, ⟨fun pre y split none => ⟨?_, ?_⟩, held, read, atAfter, words2⟩, ownerAfter,
      ownedAll⟩
    · rw [reached.start]
      exact toNumber (prefix_nextId_of_quiet runs callsBack apartOwn nonzeroG reached.scope recipient
        (fun d keptD => childQ d keptD) pre split (not_storeTo_of_noSStore none _))
    · exact prefix_record_of_quiet runs callsBack apartRec nonzeroG reached.scope recipient
        (fun d keptD => childQ d keptD) (by rw [← reached.start]; exact refl) pre split none
  | unlocking deadline =>
    obtain ⟨G, reached, frame, i, u, uRecipient, uCaller, uData, uKept, uDone, uScope, uFrame, j, cb,
      cbRecipient, -, -, cbData, cbKept, cbDone, cbScope, cbFrame⟩ :=
      request_reached forks placed member hm posm kept request
    obtain ⟨recipient, nonzeroG, senderG, requestG, liqG⟩ := common G reached
    have sel : entrySelector G = selModifyLiquidities := by
      unfold entrySelector
      rw [requestG, actionsRequest, List.append_assoc, List.append_assoc,
        calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
      decide +kernel
    have ctxU : u.childNode.start.context = u.f.message.context := enter_run_context u.entered
    have ctxA : cb.childNode.start.context = cb.f.message.context := enter_run_context cb.entered
    have dataA : cb.childNode.start.context.calldata =
        callbackRequest (pay.before ++ ⟨0x02, mintParams key lo hi owner ask⟩ :: pay.after) := by
      rw [ctxA]; exact cbData
    have shortA : cb.childNode.start.context.calldata.length < 2 ^ 32 := by
      rw [dataA]
      simp only [actionsRequest, callbackRequest, List.length_append, List.length_drop, wordOf,
        U256.length_toBytes] at short ⊢
      omega
    have heldR := shell_lockHeld runs reached.scope recipient (by rw [sel]; exact List.mem_cons_self) nonzeroG
    have heldAll : ∀ x ∈ everywhere (did cb.childNode.run), HeldSeen (senderOf G) x := fun x mem =>
      heldR x (u.child_mem uKept x (cb.child_mem cbKept x mem))
    obtain ⟨k, c, toManager, selC, keptC, -, -, own, only⟩ :=
      action_spine rounds runs callsBack cbScope cbFrame cbDone settles low (.inr dataA) shortA nonzeroG heldAll
    have uNotMine : ¬ ByPosmToManager selModifyLiquidity u.made := by
      intro h
      have h2 : calldataSelector
          (unlockRequest (pay.before ++ ⟨0x02, mintParams key lo hi owner ask⟩ :: pay.after)) =
          selModifyLiquidity := by
        rw [← uData]; exact h.2.2
      rw [unlockRequest, List.append_assoc,
        calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])] at h2
      exact absurd h2 (by decide +kernel)
    have uOurs : Lp.Ours u.f.message.context := .inl ⟨uRecipient, by rw [← ctxU]; exact uFrame.code⟩
    have cbNotMine : ¬ ByPosmToManager selModifyLiquidity cb.made := fun h =>
      CarryFrm.manager_ne_posm (h.2.1.symm.trans cbRecipient)
    have cbOurs : Lp.Ours cb.f.message.context := .inr ⟨cbRecipient, by rw [← ctxA]; exact cbFrame.code⟩
    have dataU : u.childNode.start.context.calldata =
        unlockRequest (pay.before ++ ⟨0x02, mintParams key lo hi owner ask⟩ :: pay.after) := by
      rw [ctxU]; exact uData
    have liq : ownLiq G = ownLiq cb.childNode := by
      rw [ownLiq_of_onlySpawn u (modify_onlySpawn sel frame reached.scope.facts.frameSized_core u.node_mem
          u.nodeSpawn), liqHere_hop u uNotMine uOurs uKept,
        ownLiq_of_onlySpawn cb (unlock_onlySpawn uFrame uDone uScope.facts.frameSized_core dataU cb.node_mem
          cb.nodeSpawn), liqHere_hop cb cbNotMine cbOurs cbKept]
    -- the holder, from the request's `unlock` call to the callback frame
    have mgrM : u.childNode.start.context.recipient = manager := by rw [ctxU]; exact uRecipient
    have otherM : u.childNode.start.context.recipient ≠ Posm.addr := by
      rw [mgrM]; exact CarryFrm.manager_ne_posm
    have entryM : entrySelector u.childNode = selUnlockSent := by
      unfold entrySelector
      rw [dataU, unlockRequest, List.append_assoc,
        calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
      decide +kernel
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
    have notShellA : ¬ ShellCall cb.childNode.start.context := by
      rintro ⟨-, shell⟩
      change entrySelector cb.childNode ∈ shellSelectors at shell
      rw [entryA] at shell
      exact absurd shell (by decide +kernel)
    have held : locker (nodeWorldN c.node) = sentBy made :=
      ((HeldFrm.mk cbScope (.inr ⟨notShellA, heldF⟩)).locker_call runs c).trans senderG
    have childQ : ∀ {k : Nat} (d : RanAt cb.childNode k), succeeded d.made.result = true →
        QuietFrm (blockDid blk) (senderOf G) d.childNode := fun d keptD =>
      callback_child_quiet runs nonzeroG cbScope recipientA entryA heldF d keptD
    have frameR := reached.scope.posmFrame recipient
    have word := Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector sel (by decide +kernel)
    rw [show selModifyLiquidities.toU256 =
      Blanc.Lift.UniswapV4.PositionManager.CallSites.modifyLiquiditiesSel by decide +kernel] at word
    -- the next number, from the request's start to the callback frame's start
    have enterF : sload Posm.addr cb.childNode.start.state.world Posm.nextTokenIdSlot =
        sload Posm.addr cb.r.state.world Posm.nextTokenIdSlot :=
      (callRan_entry_words (n := cb.node) rfl (uScope.posmCoded cb.node_mem)).1 _
    have inM := quietPrefix_nextId (unlock_call_quietPrefix uScope mgrM entryM uDone cb)
      (uScope.nextId_next_other otherM)
    have enterM : sload Posm.addr u.childNode.start.state.world Posm.nextTokenIdSlot =
        sload Posm.addr u.r.state.world Posm.nextTokenIdSlot :=
      (callRan_entry_words (n := u.node) rfl (reached.scope.posmCoded u.node_mem)).1 _
    have inR := quietPrefix_nextId (u.modifyFirstCall reached.scope recipient sel).1
      (modify_nextId_next reached.scope recipient sel)
    -- the record, from the request's start to the callback frame's start
    have recR := quietPrefix_carry (RecordKeptIn after t [] made.start)
      (u.modifyFirstCall reached.scope recipient sel).1 (by rw [← reached.start]; exact refl)
      (fun c inv => recordKeptIn_next_of_noStore frameR reached.scope.posmCodedStart c
        (Blanc.Lift.UniswapV4.PositionManager.ModifyStoreFree.modify_noSStore frameR.code
          frameR.entered.pc frameR.entered.stack word _ (List.mem_of_getElem? c.onSpine)) inv)
    have recU : RecordKeptIn after t [] made.start u.childNode.start.state.world :=
      recR.of_posm (callRan_entry_words (n := u.node) rfl (reached.scope.posmCoded u.node_mem)).1
    have recM := quietPrefix_carry (RecordKeptIn after t [] made.start)
      (unlock_call_quietPrefix uScope mgrM entryM uDone cb) recU
      (fun c inv => inv.of_posm (uScope.posm_next_other otherM c))
    have recA : RecordKeptIn after t [] made.start cb.childNode.start.state.world :=
      recM.of_posm (callRan_entry_words (n := cb.node) rfl (uScope.posmCoded cb.node_mem)).1
    -- the record, from `c`'s node to where the request returns
    have spared : QuietSpares (blockDid blk) (senderOf G) [] := fun _ _ _ _ _ h => absurd h List.not_mem_nil
    have read := c.readsPool_record_of_quiet runs callsBack apartRec nonzeroG cbScope (childQ c keptC)
      (reflAt _)
    have atC := c.record_kept_of_quiet runs callsBack apartRec nonzeroG cbScope (childQ c) (reflAt _)
    have tailA : TailRecHyps (blockDid blk) (senderOf G) c :=
      ⟨cbScope, fun n beyond m => n.posm_words_of_noStore (cbScope.posmCoded (List.mem_of_getElem? n.onSpine))
        (quietAfter cb.childNode pay key lo hi owner ask cbFrame cbScope.facts.frameSized_core
          cbScope.posmCodedStart settles (.inr dataA) shortA cbDone k c.node c.onSpine _ c.nodeSpawn selC _ _
          n.onSpine beyond) m,
        fun d _ keptD => .quiet (childQ d keptD)⟩
    obtain ⟨eF, rawF, keptF⟩ := cb.returned_kept (uScope.posmCoded cb.node_mem) cbKept
    have atCb := (tail_record runs callsBack apartRec nonzeroG bounded spared tailA atC eF rawF
      cbDone).of_posm keptF.sload_eq
    have tailM : TailRecHyps (blockDid blk) (senderOf G) cb :=
      ⟨uScope, fun n _ m => uScope.posm_next_other otherM n m,
        fun d beyond _ => absurd beyond
          (cb.not_beyond_of_quietPrefix d (unlock_call_quietPrefix uScope mgrM entryM uDone d))⟩
    obtain ⟨eM, rawM, keptM⟩ := u.returned_kept (reached.scope.posmCoded u.node_mem) uKept
    have atU := (tail_record runs callsBack apartRec nonzeroG bounded spared tailM atCb eM rawM
      uDone).of_posm keptM.sload_eq
    have tailR : TailRecHyps (blockDid blk) (senderOf G) u :=
      ⟨reached.scope, fun n _ m => n.posm_words_of_noStore
        (reached.scope.posmCoded (List.mem_of_getElem? n.onSpine))
        (Blanc.Lift.UniswapV4.PositionManager.ModifyStoreFree.modify_noSStore frameR.code
          frameR.entered.pc frameR.entered.stack word _ (List.mem_of_getElem? n.onSpine)) m,
        fun d beyond _ => absurd beyond
          (u.not_beyond_of_quietPrefix d (d.modifyFirstCall reached.scope recipient sel).1)⟩
    obtain ⟨e, exit, same⟩ := reached.returns
    have atAfter := (tail_record runs callsBack apartRec nonzeroG bounded spared tailR atU e exit
      reached.finished).of_posm same.1
    -- the owner word, from `c`'s call to where the request returns
    have unlA := entered_unlocked_of_modifyCall runs cbScope cbDone
      (fun h => CarryFrm.manager_ne_posm (h.symm.trans recipientA)) c toManager selC keptC
    have tailAO : TailHypsOn (blockDid blk) (OwnerFrm (blockDid blk) (senderOf G)) c :=
      ⟨cbScope, tailA.own, fun d _ keptD =>
        OwnerFrm.of_unlocked runs apartC d cbScope cbDone unlA keptD (childQ d keptD)⟩
    have ownCb := (tail_recordOn (base nonzeroG c.made.start) tailAO
      (c.ownerRecord_of_unlocked runs callsBack apartC apartRec nonzeroG cbScope cbDone unlA keptC
        (childQ c keptC)) eF rawF cbDone).of_posm keptF.sload_eq
    have tailMO : TailHypsOn (blockDid blk) (OwnerFrm (blockDid blk) (senderOf G)) cb :=
      ⟨uScope, tailM.own, fun d beyond _ => absurd beyond
          (cb.not_beyond_of_quietPrefix d (unlock_call_quietPrefix uScope mgrM entryM uDone d))⟩
    have ownU := (tail_recordOn (base nonzeroG c.made.start) tailMO ownCb eM rawM uDone).of_posm
      keptM.sload_eq
    have tailRO : TailHypsOn (blockDid blk) (OwnerFrm (blockDid blk) (senderOf G)) u :=
      ⟨reached.scope, tailR.own, fun d beyond _ => absurd beyond
          (u.not_beyond_of_quietPrefix d (d.modifyFirstCall reached.scope recipient sel).1)⟩
    have ownerAfter := owner_of_recordKeptIn ((tail_recordOn (base nonzeroG c.made.start) tailRO ownU e exit
      reached.finished).of_posm same.1)
    -- the owner word, from the request's start to the callback frame's start, and across it
    have ownR := quietPrefix_carry (fun w => sload Posm.addr w (tokenSlot t Posm.ownerOfBase) =
        sload Posm.addr made.start (tokenSlot t Posm.ownerOfBase))
      (u.modifyFirstCall reached.scope recipient sel).1 (by rw [reached.start])
      (fun c inv => (c.posm_words_of_noStore (reached.scope.posmCoded (List.mem_of_getElem? c.onSpine))
        (Blanc.Lift.UniswapV4.PositionManager.ModifyStoreFree.modify_noSStore frameR.code
          frameR.entered.pc frameR.entered.stack word _ (List.mem_of_getElem? c.onSpine)) _).trans inv)
    have ownM := quietPrefix_carry (fun w => sload Posm.addr w (tokenSlot t Posm.ownerOfBase) =
        sload Posm.addr made.start (tokenSlot t Posm.ownerOfBase))
      (unlock_call_quietPrefix uScope mgrM entryM uDone cb)
      (((callRan_entry_words (n := u.node) rfl (reached.scope.posmCoded u.node_mem)).1 _).trans ownR)
      (fun c inv => (uScope.posm_next_other otherM c _).trans inv)
    have ownA : sload Posm.addr cb.childNode.start.state.world (tokenSlot t Posm.ownerOfBase) =
        sload Posm.addr made.start (tokenSlot t Posm.ownerOfBase) :=
      ((callRan_entry_words (n := cb.node) rfl (uScope.posmCoded cb.node_mem)).1 _).trans ownM
    have ownerStart : Lp.owner cb.childNode.start.state.world t = Lp.owner made.start t := by
      unfold tokenSlot at ownA
      unfold Lp.owner
      rw [ownA]
    have stores := request_mintStores cbFrame cbScope.facts.frameSized_core settles rfl (.inr dataA) shortA
    have ownedAll : Lp.owner made.start t ≠ 0 →
        ∀ g ∈ Frame.Run.spine cb.childNode.run, Lp.owner (nodeWorldN g) t = Lp.owner made.start t :=
      fun owned g gm => (owner_kept_of_mintStores runs callsBack apartC apartRec nonzeroG cbScope cbDone unlA
        cbFrame childQ stores (posmApart_of_block inHist _ cbScope.listed cbFrame _ apartT.2)
        (by rw [ownerStart]; exact owned) g gm).trans ownerStart
    have words2 : PosWordsAs (Lp.position after t) c.state.world after := by
      have inG := request_posWords_after runs callsBack ownerP apartM reached.scope recipient sel nonzeroG
        u uKept cb cbKept cbRecipient
        (by rw [cbData, callbackRequest, List.append_assoc,
          calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
            decide +kernel) c only e exit reached.finished
      exact fun m lt => (same.2 _).trans (inG m lt)
    refine ⟨cb.childNode, cbScope, cbFrame, cbDone, .inr dataA, shortA, k, c, toManager, selC, keptC,
      liqG.trans (liq.trans own), only, ⟨fun pre y split none => ⟨?_, ?_⟩, held, read, atAfter, words2⟩,
      ownerAfter, ownedAll⟩
    · rw [reached.start]
      have inA := prefix_nextId_of_quiet runs callsBack apartOwn nonzeroG cbScope recipientA
        (fun d keptD => childQ d keptD) pre split (not_storeTo_of_noSStore none _)
      exact toNumber (inA.trans (enterF.trans (inM.trans (enterM.trans inR))))
    · exact prefix_record_of_quiet runs callsBack apartRec nonzeroG cbScope recipientA
        (fun d keptD => childQ d keptD) recA pre split none

/-- **A mint request's own action frame** (`mintRequest_frame_owner` without its owner facts). -/
theorem mintRequest_frame_own {hist : History} {freshAt posmFreshAt readAt : Nat}
    (forks : UnderManagerForks hist) (placed : ContractsInPlaceBy hist freshAt posmFreshAt readAt)
    (rounds : LiquidityRoundCalls) (quietAfter : MintAfterCallQuiet) {pay : Payment}
    (settles : pay.Settles) {key : PoolKey} {lo hi : TickIndex} {owner : Address} {ask : AddAsk}
    (entry : Entry)
    (short : (actionsRequest entry (pay.before ++ ⟨0x02, mintParams key lo hi owner ask⟩ :: pay.after)).length <
      2 ^ 32)
    {blk : Block.Run hist.cfg} (member : blk ∈ hist.runs.drop (readAt + 1))
    {made : Call} {inside : List Item} {after : World}
    (hm : Item.call made inside after ∈ everywhere (blockDid blk))
    (posm : Lp.RunsPosm made.message.context)
    (request : made.message.context.calldata =
      actionsRequest entry (pay.before ++ ⟨0x02, mintParams key lo hi owner ask⟩ :: pay.after))
    (kept : succeeded made.result = true) (nonzero : sentBy made ≠ 0) {t : U256}
    (apartT : PositionSlotsApart hist after t (Lp.owner after t)) :
    ∃ A : Frame.Run.Node, ScopeFrame (blockDid blk) A ∧ PosmFrame A ∧
      Frame.rawFinished A.exit = true ∧
      (A.start.context.calldata =
          actionsRequest .withoutUnlock (pay.before ++ ⟨0x02, mintParams key lo hi owner ask⟩ :: pay.after) ∨
        A.start.context.calldata =
          callbackRequest (pay.before ++ ⟨0x02, mintParams key lo hi owner ask⟩ :: pay.after)) ∧
      A.start.context.calldata.length < 2 ^ 32 ∧
      ∃ (i : Nat) (c : RanAt A i), c.childNode.start.context.recipient = manager ∧
        calldataSelector c.made.message.context.calldata = selModifyLiquidity ∧
        succeeded c.made.result = true ∧
        liquidityCallsIn (.call made inside after) = [⟨c.made, did c.child, c.state.world⟩] ∧
        (∀ x ∈ Frame.Run.spine A.run, ∀ sx, nodeSpawn x = some sx →
          calldataSelector sx.child.message.context.calldata = selModifyLiquidity → x = c.node) ∧
        MintFrameFacts made after t A c := by
  obtain ⟨A, scope, frame, fin, data, shortA, i, c, toManager, sel, keptC, liq, only, facts, -, -⟩ :=
    mintRequest_frame_owner forks placed rounds quietAfter settles entry short member hm posm request kept
      nonzero apartT
  exact ⟨A, scope, frame, fin, data, shortA, i, c, toManager, sel, keptC, liq, only, facts⟩

end Blanc.V4.Proof

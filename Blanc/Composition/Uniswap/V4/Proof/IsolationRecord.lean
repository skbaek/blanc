import Blanc.Composition.Uniswap.V4.Proof.IsolationPositionWords
import Blanc.Composition.Uniswap.V4.Proof.IntegrityRequestSpares
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalLiquidityKept
import Blanc.Composition.Uniswap.V4.Proof.AsAskedSpine

/-!
# Across a request that neither mints nor burns, the record of every token is kept (WP5, `record`)

Goal `blanc-uniswap-line-v1`, WP5 (request isolation), `record`. Position `t`'s record above its
flag byte and the three words of the key filed under its id prefix (`RecordAsUnder`) are kept by
every frame a request runs, when its actions neither mint nor burn (`PosmAction.Spares`):

* the frames below the lock holder that the untouched carry walks (`QuietFrm`): a frame of the
  position manager there is an entry outside the request's row, which spares the record
  (`posm_sparesRecord_off_requests`), or `unlockCallback` not sent by the manager, which stores
  nothing (`callback_noSStore_of_notManager`);
* the request's own frames (`RecFrm.own`): the shells and the action frame store nothing
  (`ModifyStoreFree.modify_noSStore`, `request_spares_noSStore`, `withoutUnlock_spares_noSStore`),
  the manager's `unlock` frame does not run as the position manager, and the kept calls of each
  run frames of the carry.

The carry (`recordCarry`) holds the record as in one reference world at every node, at every call's
end, and at every finished exit of those frames. The filed words are read under a fixed key world
`key` (the request's end, in the package), whose hash premise the headline gives.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-- **Position `t`'s record in `w` is as in `ref`**: the record word above its flag byte, and the
three words of the key filed under the id prefix `key`'s record holds. -/
def RecordAsUnder (key : World) (t : U256) (ref w : World) : Prop :=
  Posm.info w t / 2 ^ 8 = Posm.info ref t / 2 ^ 8 ∧
    ∀ j < 3, sload Posm.addr w (filedSlot key t j) = sload Posm.addr ref (filedSlot key t j)

theorem RecordAsUnder.refl (key : World) (t : U256) (ref : World) : RecordAsUnder key t ref ref :=
  ⟨rfl, fun _ _ => rfl⟩

/-- `RecordAsUnder` reads only the position manager's words. -/
theorem RecordAsUnder.of_posm {key ref w w' : World} {t : U256}
    (same : ∀ k, sload Posm.addr w' k = sload Posm.addr w k) (inv : RecordAsUnder key t ref w) :
    RecordAsUnder key t ref w' := by
  refine ⟨?_, fun j lt => (same _).trans (inv.2 j lt)⟩
  show sload Posm.addr w' (tokenSlot t Posm.infoBase) / 2 ^ 8 = _
  rw [same]
  exact inv.1

/-- **Two worlds with the record as in `ref`, one of them the key world, name one position.** -/
theorem RecordAsUnder.position_eq {key ref w : World} {t : U256} (hw : RecordAsUnder key t ref w)
    (hkey : RecordAsUnder key t ref key) : Lp.position w t = Lp.position key t :=
  Lp.position_eq_of_recordKept ⟨hw.1.trans hkey.1.symm, fun j lt => (hw.2 j lt).trans (hkey.2 j lt).symm⟩

/-- **Two worlds with the record as in `ref`, one of them the key world**: the other keeps the key
world's record (`RecordKept`). -/
theorem RecordAsUnder.recordKept {key ref w : World} {t : U256} (hw : RecordAsUnder key t ref w)
    (hkey : RecordAsUnder key t ref key) : RecordKept key t w :=
  ⟨hw.1.trans hkey.1.symm, fun j lt => (hw.2 j lt).trans (hkey.2 j lt).symm⟩

/-- **The hash premise the record carry uses**: every frame of the position manager the items `L`
list keeps its own preimages apart from the words of `t` as `key` names them, for some account's
operator word. The headline's `PositionSlotsApart` gives it (`posmApart_of_block`). -/
def PosmRecordApartIn (L : List Item) (key : World) (t : U256) : Prop :=
  ∀ F, Listed L F → PosmFrame F → ∃ a, PosmPreApart (ownHashes F ++ watchedPre key t a)

/-- A frame with no `SSTORE` node on its spine spares every record. -/
theorem sparesRecord_of_noStoreNode {F : Frame.Run.Node}
    (none : ∀ w ∈ Frame.Run.spine F.run, ¬ Blanc.Lift.IsSStoreNode w) (ref : World) (t : U256) :
    SparesRecord F ref t :=
  ⟨fun w st => (none w st.1 st.2.1).elim, fun w _ _ st => none w st.1 st.2.1⟩

/-- Two calls of a frame at one node run one child frame. -/
theorem _root_.Blanc.Chain.CallView.RanAt.childNode_eq_of_node {F : Frame.Run.Node} {i k : Nat}
    (d : RanAt F k) (c : RanAt F i) (same : d.node = c.node) : d.childNode = c.childNode := by
  rcases d with ⟨r, f, pending, pc, cr, raw, state, out, stepped, entered, child, returned, rest, onSpine⟩
  rcases c with ⟨r', f', pending', pc', cr', raw', state', out', stepped', entered', child', returned',
    rest', onSpine'⟩
  simp only [RanAt.node, Frame.Run.Node.mk.injEq] at same
  obtain ⟨rfl, rfl, same⟩ := same
  cases same
  rfl

section
variable {L : List Item}

/-- **A frame of the position manager the untouched carry walks spares every record.** -/
theorem QuietFrm.sparesRecord {s : Address} {F : Frame.Run.Node} (frm : QuietFrm L s F)
    {key : World} {t : U256} (apart : PosmRecordApartIn L key t)
    (recipient : F.start.context.recipient = Posm.addr) : SparesRecord F key t := by
  have frame := frm.scope.posmFrame recipient
  by_cases callback : entrySelector F = selCallbackEntry
  · exact sparesRecord_of_noStoreNode (callback_noSStore_of_notManager callback frame
      frm.scope.facts.frameSized_core (frm.callback recipient callback)) key t
  · obtain ⟨a, ap⟩ := apart F frm.scope.listed frame
    refine posm_sparesRecord_off_requests F ?_ frame key t a ap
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

/-- **The frames of the record carry, below lock holder `s`**: the frames the untouched carry walks,
and frames of the scope that, if they run as the position manager, store nothing, and whose kept
calls run frames of the carry (a request's own frames). -/
inductive RecFrm (L : List Item) (s : Address) : Frame.Run.Node → Prop
  | quiet {F : Frame.Run.Node} : QuietFrm L s F → RecFrm L s F
  | own {F : Frame.Run.Node} : ScopeFrame L F →
      (F.start.context.recipient = Posm.addr →
        ∀ x ∈ Frame.Run.spine F.run, ¬ Blanc.Lift.IsSStoreNode x) →
      (∀ {k : Nat} (d : RanAt F k), succeeded d.made.result = true → RecFrm L s d.childNode) →
      RecFrm L s F

theorem RecFrm.scope {s : Address} {F : Frame.Run.Node} : RecFrm L s F → ScopeFrame L F
  | .quiet q => q.scope
  | .own scope _ _ => scope

theorem RecFrm.sparesRecord {s : Address} {F : Frame.Run.Node} (frm : RecFrm L s F) {key : World}
    {t : U256} (apart : PosmRecordApartIn L key t) (recipient : F.start.context.recipient = Posm.addr) :
    SparesRecord F key t :=
  match frm with
  | .quiet q => q.sparesRecord apart recipient
  | .own _ noStore _ => sparesRecord_of_noStoreNode (noStore recipient) key t

/-- **The record, and the position manager's words at the slots `extra`, in `w` are as in `ref`.** -/
def RecordKeptIn (key : World) (t : U256) (extra : List Nat) (ref w : World) : Prop :=
  RecordAsUnder key t ref w ∧ ∀ k ∈ extra, sload Posm.addr w k = sload Posm.addr ref k

theorem RecordKeptIn.of_posm {key ref w w' : World} {t : U256} {extra : List Nat}
    (same : ∀ k, sload Posm.addr w' k = sload Posm.addr w k) (inv : RecordKeptIn key t extra ref w) :
    RecordKeptIn key t extra ref w' :=
  ⟨inv.1.of_posm same, fun k hk => (same k).trans (inv.2 k hk)⟩

/-- **What a call observes for the record**: it holds where the caller resumes. -/
def RecordSeen (key : World) (t : U256) (extra : List Nat) (ref : World) (x : Item) : Prop :=
  ∀ made inside after, x = .call made inside after → RecordKeptIn key t extra ref after

/-- **The frames the untouched carry walks store nothing to the slots `extra`.** The record carry
takes it for the extra words it keeps (the owner word of a token: see `QuietSparesOwner`). -/
def QuietSpares (L : List Item) (s : Address) (extra : List Nat) : Prop :=
  ∀ F, QuietFrm L s F → PosmFrame F → ∀ w, ∀ k ∈ extra, ¬ StoreTo F w k

/-- A kept call of a frame of the record carry runs a frame of the record carry. -/
theorem RecFrm.descend (runs : PosmCodeRunsIn L) (callsBack : ManagerCallsBackToUnlocker L)
    {s : Address} (nonzero : s ≠ 0) {F : Frame.Run.Node} {i : Nat} (c : RanAt F i)
    (frm : RecFrm L s F) (kept : succeeded c.made.result = true) : RecFrm L s c.childNode := by
  cases frm with
  | quiet q =>
    have trueUpTo : SpineUpTo (fun _ => True) F i := fun _ _ _ _ => trivial
    exact .quiet ((untouchedCarry runs callsBack nonzero).descend c q trueUpTo trivial kept
      (fun h => h))
  | own _ _ children => exact children c kept

/-- **The record carry, over any frames of `RecFrm` closed under kept calls**: such frames keep
`t`'s record as in `ref`, and the words at the slots `extra` that the walked quiet frames among them
spare, at every node, at every call's end, and at their finished exits. `recordCarry` is its
instance for all of `RecFrm`; the owner-word carry restricts the frames to those the unlocked walk
enters, which spare the owner word. -/
theorem recordCarryOn {Frm : Frame.Run.Node → Prop} {s : Address}
    (toRec : ∀ {F : Frame.Run.Node}, Frm F → RecFrm L s F)
    (desc : ∀ {F : Frame.Run.Node} {i : Nat} (c : RanAt F i), Frm F → succeeded c.made.result = true →
      Frm c.childNode)
    {key : World} {t : U256} (apart : PosmRecordApartIn L key t)
    {extra : List Nat} (bounded : ∀ k ∈ extra, k < 2 ^ 256)
    (spared : ∀ F, Frm F → QuietFrm L s F → PosmFrame F → ∀ w, ∀ k ∈ extra, ¬ StoreTo F w k)
    (ref : World) :
    SpineCarry Frm (fun _ => False) (RecordKeptIn key t extra ref)
      (RecordSeen key t extra ref) where
  instruction _ _ _ := fun _ _ _ h => by cases h
  next := by
    intro F i c frm upTo
    let node : Frame.Run.Node := ⟨c.r, c.out, .next c.stepped c.rest⟩
    have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
    have inv : RecordKeptIn key t extra ref c.r.state.world := upTo i (Nat.le_refl i) node c.onSpine
    have ctx : c.r.context = F.start.context := spine_context F.run node member
    have scope := (toRec frm).scope
    by_cases recipient : F.start.context.recipient = Posm.addr
    · have frame := scope.posmFrame recipient
      have SR := (toRec frm).sparesRecord apart recipient
      refine ⟨⟨?_, fun j lt => ?_⟩, fun k hk => ?_⟩
      · show sload Posm.addr c.state.world (tokenSlot t Posm.infoBase) / 2 ^ 8 = _
        rcases PosmFrame.next_word frame scope.posmCodedStart c (k := tokenSlot t Posm.infoBase)
            (Nat.mod_lt _ (by decide)) with same | ⟨st, val⟩
        · rw [same]; exact inv.1.1
        · rw [val, SR.1 _ st]; exact inv.1.1
      · rcases PosmFrame.next_word frame scope.posmCodedStart c (k := filedSlot key t j)
            (Nat.mod_lt _ (by decide)) with same | ⟨st, -⟩
        · exact same.trans (inv.1.2 j lt)
        · exact absurd st (SR.2 _ j lt)
      · rcases PosmFrame.next_word frame scope.posmCodedStart c (k := k) (bounded k hk)
            with same | ⟨st, -⟩
        · exact same.trans (inv.2 k hk)
        · exfalso
          rcases toRec frm with q | ⟨_, noStore, _⟩
          · exact spared F frm q frame node k hk st
          · exact noStore recipient node st.1 st.2.1
    · exact inv.of_posm (c.sload_other (scope.posmCoded member) (by rw [ctx]; exact recipient))
  halt := by
    intro F i c frm upTo e out finished
    let node : Frame.Run.Node := ⟨c.r, c.out, .halt c.stepped⟩
    have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
    have inv : RecordKeptIn key t extra ref c.r.state.world := upTo i (Nat.le_refl i) node c.onSpine
    have ctx : c.r.context = F.start.context := spine_context F.run node member
    have scope := (toRec frm).scope
    have safe : c.r.context.recipient ≠ Posm.addr ∨ c.r.getOp ≠ some (.halt .selfdestruct) := by
      by_cases recipient : F.start.context.recipient = Posm.addr
      · exact .inr ((scope.posmFrame recipient).not_selfdestruct member)
      · exact .inl (by rw [ctx]; exact recipient)
    have storage := c.storage_kept (protected_of_code (scope.posmCoded member)) safe e out finished
    exact inv.of_posm fun k => by unfold sload; rw [storage]
  callDone := by
    intro F i c frm upTo
    let node : Frame.Run.Node := ⟨c.r, c.out, .callDone c.stepped c.entered c.returned c.rest⟩
    have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
    have inv : RecordKeptIn key t extra ref c.r.state.world := upTo i (Nat.le_refl i) node c.onSpine
    have keptP := c.kept.2 Posm.addr (.inr ((toRec frm).scope.posmCoded member))
    have after : RecordKeptIn key t extra ref c.state.world := inv.of_posm keptP.sload_eq
    exact ⟨after, fun _ _ _ h => by cases h; exact after⟩
  enter := by
    intro F i c frm upTo
    have inv : RecordKeptIn key t extra ref c.r.state.world := upTo i (Nat.le_refl i) c.node c.onSpine
    exact inv.of_posm (callRan_entry_words (n := c.node) rfl ((toRec frm).scope.posmCoded c.node_mem)).1
  rollback := by
    intro F i c frm upTo failed
    have inv : RecordKeptIn key t extra ref c.r.state.world := upTo i (Nat.le_refl i) c.node c.onSpine
    obtain ⟨-, accounts⟩ := c.rollback_words failed
    exact inv.of_posm fun k => by unfold sload; rw [(accounts Posm.addr).1]
  jumped _ _ jump := jump.elim
  descend := by
    intro F i c frm _ _ kept _
    exact desc c frm kept
  returned := by
    intro F i c frm upTo kept _ exits
    obtain ⟨e, rawEq, keptA⟩ := c.returned_kept ((toRec frm).scope.posmCoded c.node_mem) kept
    exact (exits e rawEq).of_posm keptA.sload_eq
  callSeen _ _ _ _ after := fun _ _ _ h => by cases h; exact after

/-- **The record carry**: the frames of `RecFrm` keep `t`'s record as in `ref`, and the words at
the slots `extra` that the walked frames spare, at every node, at every call's end, and at their
finished exits. -/
theorem recordCarry (runs : PosmCodeRunsIn L) (callsBack : ManagerCallsBackToUnlocker L)
    {key : World} {t : U256} (apart : PosmRecordApartIn L key t) {s : Address} (nonzero : s ≠ 0)
    {extra : List Nat} (bounded : ∀ k ∈ extra, k < 2 ^ 256) (spared : QuietSpares L s extra)
    (ref : World) :
    SpineCarry (RecFrm L s) (fun _ => False) (RecordKeptIn key t extra ref)
      (RecordSeen key t extra ref) :=
  recordCarryOn id (fun c frm kept => frm.descend runs callsBack nonzero c kept) apart bounded
    (fun F _ q frame => spared F q frame) ref

/-- **A kept call of a frame of the carry runs a frame of the carry, entered with the record kept.** -/
theorem recordChild (runs : PosmCodeRunsIn L) (callsBack : ManagerCallsBackToUnlocker L)
    {key : World} {t : U256} (apart : PosmRecordApartIn L key t) {s : Address} (nonzero : s ≠ 0)
    {extra : List Nat} (bounded : ∀ k ∈ extra, k < 2 ^ 256) (spared : QuietSpares L s extra)
    {ref : World} {F : Frame.Run.Node} (frm : RecFrm L s F)
    (start : RecordKeptIn key t extra ref F.start.state.world) {k : Nat} (d : RanAt F k)
    (kept : succeeded d.made.result = true) :
    RecFrm L s d.childNode ∧ RecordKeptIn key t extra ref d.childNode.start.state.world := by
  have carry := recordCarry runs callsBack apart nonzero bounded spared ref
  have nodes := (carry.frame F frm start).1
  have upTo : SpineUpTo (RecordKeptIn key t extra ref) F k :=
    fun _ _ n hn => nodes n (List.mem_of_getElem? hn)
  have entered := carry.enter d frm upTo
  exact ⟨carry.descend d frm upTo entered kept (fun h => h), entered⟩


/-! ## The request's own frames -/

/-- **A frame entered with `modifyLiquiditiesWithoutUnlock` on a request that spares stores
nothing**, by the shell's loop over the actions (`ShellLoop.withoutUnlockFrameAt`) with the walks of
the actions that spare (`sparesSpecs`). -/
theorem withoutUnlock_spares_noSStore {F : Frame.Run.Node} (frame : PosmFrame F) (sized : FrameSized F)
    {acts : List PosmAction} (e : F.start.context.calldata = actionsRequest .withoutUnlock acts)
    (short : F.start.context.calldata.length < 2 ^ 32) (spares : ∀ act ∈ acts, act.Spares) :
    ∀ x ∈ Frame.Run.spine F.run, ¬ Blanc.Lift.IsSStoreNode x := by
  have sel : entrySelector F = 0x4afe393c := by
    unfold entrySelector
    rw [e, actionsRequest,
      calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
    decide +kernel
  have word := Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector sel (by decide)
  rw [show (0x4afe393c : Nat).toU256 =
    Blanc.Lift.UniswapV4.PositionManager.ShellLock.Shell.selector .withoutUnlock by
      decide +kernel] at word
  have four := Blanc.Lift.UniswapV4.PositionManager.ShellLock.four_le_length
    (S := [0x4a, 0xfe, 0x39, 0x3c]) rfl (by decide) (sel.trans (by decide +kernel))
  have ok : ∀ j : U256, j.toNat < (Blanc.Lift.UniswapV4.PositionManager.ShellLoop.wuCount
        F.start.context.calldata).toNat →
      SparesCode (Blanc.Lift.UniswapV4.PositionManager.HandlerEntry.actionCode F.start.context.calldata
        (Blanc.Lift.UniswapV4.PositionManager.ShellLoop.wuActions F.start.context.calldata) j) := by
    intro j lt
    rw [e] at lt ⊢
    obtain ⟨hj, code, -⟩ := withoutUnlock_slices _ (by rw [← e]; exact short) j lt
    rw [code]
    exact sparesCode_of_spares (spares _ (List.getElem_mem hj))
  obtain ⟨tree, found, spine⟩ := Blanc.Lift.lift_prefix_node Blanc.Lift.UniswapV4.PositionManager.cert_check
    frame.code frame.entered.pc
  cases Option.some.inj (found.symm.trans
    (show Blanc.Lift.UniswapV4.PositionManager.cert.prog[0]? =
      some Blanc.Lift.UniswapV4.PositionManager.t_0000_c0 from rfl))
  have memory : F.start.state.memory.ByteEq Memory.empty :=
    frame.entered.memory ▸ Memory.ByteEq.refl _
  have ahead := Blanc.Lift.UniswapV4.PositionManager.ShellLoop.withoutUnlockFrameAt
    (ActOk := fun c _ => SparesCode c) (sparesSpecs frame.noStateGas).toAt (fun j lt => ok j lt) word four
    sized.1 spine rfl frame.entered.stack memory rfl
  exact fun x hx st => (ahead List.suffix_rfl x hx).1 st

/-- **The callback frame of a request that spares is a frame of the carry**: it stores nothing, and
its kept calls run frames the untouched carry walks (`callback_child_quiet`). -/
theorem callback_recFrm (runs : PosmCodeRunsIn L) {s : Address} (nonzero : s ≠ 0) {A : Frame.Run.Node}
    (scope : ScopeFrame L A) (recipient : A.start.context.recipient = Posm.addr)
    (held : locker (nodeWorldN A) = s) {acts : List PosmAction}
    (data : A.start.context.calldata = callbackRequest acts) (spares : ∀ act ∈ acts, act.Spares) :
    RecFrm L s A := by
  have entry : entrySelector A = selCallbackEntry := by
    unfold entrySelector
    rw [data, callbackRequest, List.append_assoc,
      calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
    decide +kernel
  exact .own scope (fun _ => request_spares_noSStore (scope.posmFrame recipient)
    scope.facts.frameSized_core (.inr data) spares)
    (fun d kept => .quiet (callback_child_quiet runs nonzero scope recipient entry held d kept))

/-- **A `modifyLiquiditiesWithoutUnlock` frame on a request that spares is a frame of the carry**,
for its nonzero sender. -/
theorem withoutUnlock_recFrm (runs : PosmCodeRunsIn L) {R : Frame.Run.Node} (scope : ScopeFrame L R)
    (recipient : R.start.context.recipient = Posm.addr) (nonzero : senderOf R ≠ 0)
    {acts : List PosmAction} (data : R.start.context.calldata = actionsRequest .withoutUnlock acts)
    (short : R.start.context.calldata.length < 2 ^ 32) (spares : ∀ act ∈ acts, act.Spares) :
    RecFrm L (senderOf R) R := by
  have entry : entrySelector R = selModifyLiquiditiesWithoutUnlock := by
    unfold entrySelector
    rw [data, actionsRequest,
      calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
    decide +kernel
  exact .own scope (fun _ => withoutUnlock_spares_noSStore (scope.posmFrame recipient)
    scope.facts.frameSized_core data short spares)
    (fun d kept => .quiet (withoutUnlock_child_quiet runs scope recipient entry nonzero d kept))

/-- **A `modifyLiquidities` request that spares, with its hops, is a frame of the carry**: the
request frame `R`, its `unlock` call `u`, and the manager's callback call `cb` with the callback
data. Every call of `R` is `u` (`modify_onlySpawn`) and every call of the manager's frame is `cb`
(`unlock_onlySpawn`). -/
theorem modify_recFrm (runs : PosmCodeRunsIn L) {R : Frame.Run.Node} (scopeR : ScopeFrame L R)
    (recipientR : R.start.context.recipient = Posm.addr) (entryR : entrySelector R = selModifyLiquidities)
    (nonzero : senderOf R ≠ 0) {i : Nat} (u : RanAt R i) (keptU : succeeded u.made.result = true)
    {acts : List PosmAction} (dataU : u.f.message.context.calldata = unlockRequest acts) {j : Nat}
    (cb : RanAt u.childNode j) (keptCb : succeeded cb.made.result = true)
    (toPosm : cb.f.message.context.recipient = Posm.addr)
    (dataF : cb.f.message.context.calldata = callbackRequest acts) (spares : ∀ act ∈ acts, act.Spares) :
    RecFrm L (senderOf R) R ∧ RecFrm L (senderOf R) u.childNode ∧ RecFrm L (senderOf R) cb.childNode := by
  have frameR := scopeR.posmFrame recipientR
  have first := u.modifyFirstCall scopeR recipientR entryR
  have scopeM := scopeR.child runs u keptU
  have ctxM : u.cr.context = u.f.message.context := Frame.enter_run_context u.entered
  have mgrM : u.childNode.start.context.recipient = manager := by
    change u.cr.context.recipient = _
    rw [ctxM]
    exact first.2.1
  have otherM : u.childNode.start.context.recipient ≠ Posm.addr := by
    rw [mgrM]
    exact CarryFrm.manager_ne_posm
  have finM : Frame.rawFinished u.childNode.exit = true :=
    Frame.finished_of_settlementCommits ((succeeded_bind_settle u.f u.raw).symm.trans keptU)
  have frameM : ManagerFrame u.childNode := scopeM.managerFrame mgrM
  have scopeF := scopeM.child runs cb keptCb
  have ctxF : cb.cr.context = cb.f.message.context := Frame.enter_run_context cb.entered
  have heldU : locker (nodeWorldN u.node) = senderOf R :=
    modify_unlockCalls entryR frameR scopeR.facts.frameSized_core u.node _ u.node_mem u.nodeSpawn
  have heldM : locker (nodeWorldN cb.node) = senderOf R := by
    have kept := (scope_lock posmFrameRules runs u.childNode scopeM).2.2 otherM cb.node cb.node_mem
    exact kept.trans ((u.locker_entered scopeR).trans heldU)
  have heldF : locker (nodeWorldN cb.childNode) = senderOf R := (cb.locker_entered scopeM).trans heldM
  have recA : RecFrm L (senderOf R) cb.childNode :=
    callback_recFrm runs nonzero scopeF (by change cb.cr.context.recipient = _; rw [ctxF]; exact toPosm)
      heldF (by change cb.cr.context.calldata = _; rw [ctxF]; exact dataF) spares
  have recM : RecFrm L (senderOf R) u.childNode := by
    refine .own scopeM (fun posm => absurd posm otherM) fun d kept => ?_
    have same := unlock_onlySpawn frameM finM scopeM.facts.frameSized_core
      (by change u.cr.context.calldata = _; rw [ctxM]; exact dataU) cb.node_mem cb.nodeSpawn
      d.node d.node_mem _ d.nodeSpawn
    rw [d.childNode_eq_of_node cb same]
    exact recA
  refine ⟨.own scopeR (fun _ x hx st => ?_) fun d kept => ?_, recM, recA⟩
  · have word := Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector entryR (by decide +kernel)
    rw [show selModifyLiquidities.toU256 =
      Blanc.Lift.UniswapV4.PositionManager.CallSites.modifyLiquiditiesSel by decide +kernel] at word
    exact Blanc.Lift.UniswapV4.PositionManager.ModifyStoreFree.modify_noSStore frameR.code
      frameR.entered.pc frameR.entered.stack word x hx st
  · have same := modify_onlySpawn entryR frameR scopeR.facts.frameSized_core u.node_mem u.nodeSpawn
      d.node d.node_mem _ d.nodeSpawn
    rw [d.childNode_eq_of_node u same]
    exact recM

end

end Blanc.V4.Proof

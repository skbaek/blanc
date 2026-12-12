import Blanc.Composition.Uniswap.V4.Proof.IntegritySpanBlocks
import Blanc.Composition.Uniswap.V4.Proof.IntegritySpanPrefix
import Blanc.Composition.Uniswap.V4.Proof.IntegrityRequestReach
import Blanc.Composition.Uniswap.V4.Proof.IntegrityManagerForwards

/-!
# The companion's span inside the owner's request (C2, unit U6, part 2)

Goal `blanc-uniswap-line-v1`, C2 unit U6, part 2. Inside the owner's own request the position
changes (the removal decreases its liquidity), so the integrity invariant `IntegrityInvIn` does not
hold there. What holds is the **weak invariant** `Wk`, which reads only the position manager's
storage: the owner is the reading's, the record's bits from 8 up are the reading's, the filed key's
words are the reading's, and nobody whose operator word is kept apart may act who could not at the
reading.

* **The rebase** (`Wk.rebase_*`): in a world `s` where `Wk` holds, the words the hash premises and
  the integrity carry watch for `t` are those they watch at the reading. So the integrity carry
  can be run from `s` as if `s` were the reading (part 3), and what it concludes there gives `Wk`
  and the observations at the reading back (`Wk.of_rebased`, `Wk.seen_of_rebased`).
* **The request's frames** (`ReqFrm`): the frames of the position manager and of the manager that
  the request runs, reached from the root through calls to the two contracts. A frame of the
  position manager there runs the removal, the callback request, the bundle, the unsubscribe
  call, or an entry no row licenses (`PosmTreeClass`); a frame of the manager sent `unlock` by the
  position manager runs `unlockRequest` of the removal's actions (`MgrTreeClass`).
* **The request carry** (`requestCarry`): from `Wk` where a request frame starts, `Wk` at its
  finished exit, and every outside call it (and the request frames it reaches) made is `Good`,
  given a crossing rule for outside calls (`OutsideCross`, proved in part 3 by the rebased
  integrity carry).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-! ## 1. The weak invariant -/

/-- **The weak invariant along the owner's request**: the owner, the record's bits from 8 up and
the filed key's words are the reading's, and nobody whose operator word is kept apart (over `run`)
may act who could not at the reading. It reads only the position manager's storage. -/
def Wk (hist : History) (run : List Item) (read : World) (t : U256) (w : World) : Prop :=
  Lp.owner w t = Lp.owner read t ∧ Posm.info w t / 2 ^ 8 = Posm.info read t / 2 ^ 8 ∧
    FiledKept read t w ∧
    ∀ a, PosmSlotsApart hist read t a run → Lp.ApprovedOrOwner w a t → Lp.ApprovedOrOwner read a t

section
variable {hist : History} {run : List Item} {read : World} {t : U256}

/-- The integrity invariant gives the weak one. -/
theorem Wk.of_inv {w : World} (inv : IntegrityInvIn hist run read t w) : Wk hist run read t w :=
  ⟨inv.1.1.1, inv.1.1.2.2.2.2.2.2, inv.2, inv.1.2.2⟩

/-- The weak invariant reads only the position manager's storage. -/
theorem Wk.of_posm {w w' : World} (wk : Wk hist run read t w)
    (posm : ∀ k, sload Posm.addr w' k = sload Posm.addr w k) : Wk hist run read t w' := by
  have owner : Lp.owner w' t = Lp.owner w t := by unfold Lp.owner; rw [posm]
  have approved : Lp.approved w' t = Lp.approved w t :=
    congrArg wordAddr (posm (tokenSlot t Posm.approvedBase))
  have info : Posm.info w' t = Posm.info w t := posm _
  have may : ∀ a, Lp.ApprovedOrOwner w' a t ↔ Lp.ApprovedOrOwner w a t := by
    intro a
    simp only [approvedOrOwner_iff_passes, Passes, isOperator_iff_slot]
    rw [owner, approved, posm]
  exact ⟨owner.trans wk.1, by rw [info]; exact wk.2.1, fun j lt => (posm _).trans (wk.2.2.1 j lt),
    fun a apart mayAct => wk.2.2.2 a apart ((may a).mp mayAct)⟩

/-- The weak invariant reads only words. -/
theorem wk_readsWords (hist : History) (run : List Item) (read : World) (t : U256) :
    ReadsWords (Wk hist run read t) :=
  fun _ _ _ accounts wk => wk.of_posm fun k => by unfold sload; rw [accounts]

/-- Where the weak invariant holds, a position that existed at the reading has an owner. -/
theorem Wk.not_unminted {w : World} (wk : Wk hist run read t w) (exists_ : Lp.owner read t ≠ 0) :
    ¬ Unminted t w := by
  unfold Unminted
  rw [wk.1]
  exact exists_

/-- Where the weak invariant holds and the key was filed at the reading, the check before a
filing fails. -/
theorem Wk.not_unfiled {w : World} (wk : Wk hist run read t w) (filed : KeyFiled read t) :
    ¬ Unfiled read t w :=
  FiledKept.not_unfiled wk.2.2.1 filed

/-! ## 2. The rebase: in a world where `Wk` holds, the watched words are the reading's -/

/-- The id bits are the reading's. -/
theorem Wk.idBits {s : World} (wk : Wk hist run read t s) :
    bits (Posm.info s t) 56 200 = bits (Posm.info read t) 56 200 :=
  bits_idBits_eq wk.2.1

/-- The filed key's preimage is the reading's. -/
theorem Wk.poolKeyPre_eq {s : World} (wk : Wk hist run read t s) :
    Posm.poolKeyPre s t = Posm.poolKeyPre read t := by
  unfold Posm.poolKeyPre
  rw [wk.idBits]

/-- The filed key's words are the reading's. -/
theorem Wk.filedSlot_eq {s : World} (wk : Wk hist run read t s) (j : Nat) :
    filedSlot s t j = filedSlot read t j := by
  unfold filedSlot
  rw [wk.poolKeyPre_eq]

/-- The words the position manager's hash premise lists are the reading's. -/
theorem Wk.listedPre_eq {s : World} (wk : Wk hist run read t s) (a : Address) :
    Posm.listedPre s t a = Posm.listedPre read t a := by
  unfold Posm.listedPre
  rw [wk.1, wk.poolKeyPre_eq]

/-- The position manager's hash premise is the reading's. -/
theorem Wk.slotsApart_iff {s : World} (wk : Wk hist run read t s) (a : Address) (run' : List Item) :
    PosmSlotsApart hist s t a run' ↔ PosmSlotsApart hist read t a run' := by
  change AccountSlotsApart Posm.addr Posm.plainSlots hist run'
      (Posm.listedPre s t a ++ [asciiBytes "LockedBy"]) ↔
    AccountSlotsApart Posm.addr Posm.plainSlots hist run'
      (Posm.listedPre read t a ++ [asciiBytes "LockedBy"])
  rw [wk.listedPre_eq]

/-- The words the frame rules watch are the reading's. -/
theorem Wk.watchedPre_eq {s : World} (wk : Wk hist run read t s) (a : Address) :
    watchedPre s t a = watchedPre read t a := by
  unfold watchedPre
  rw [wk.listedPre_eq]

/-- The filed key is filed. -/
theorem Wk.keyFiled {s : World} (wk : Wk hist run read t s) (filed : KeyFiled read t) :
    KeyFiled s t := by
  unfold KeyFiled spacingBits
  rw [wk.filedSlot_eq, wk.2.2.1 1 (by decide)]
  exact filed

/-- The pool key is the reading's. -/
theorem Wk.poolKey_eq {s : World} (wk : Wk hist run read t s) : Lp.poolKey s t = Lp.poolKey read t := by
  have word : ∀ j < 3, sload Posm.addr s ((hashSlot (Posm.poolKeyPre read t) 0 + j) % 2 ^ 256) =
      sload Posm.addr read ((hashSlot (Posm.poolKeyPre read t) 0 + j) % 2 ^ 256) := by
    intro j lt
    have same := wk.2.2.1 j lt
    unfold filedSlot at same
    unfold hashSlot at same ⊢
    rw [Nat.add_zero, Nat.mod_add_mod]
    exact same
  have w0 := wk.2.2.1 0 (by decide)
  unfold filedSlot at w0
  have w1 := word 1 (by decide)
  have w2 := word 2 (by decide)
  unfold Lp.poolKey filedUnder
  rw [wk.idBits]
  unfold Posm.poolKeyPre at w0 w1 w2
  simp only [w0, w1, w2]

/-- Bits from bit 8 up agree where the words agree from bit 8 up. -/
theorem bits_eq_of_div8 {x y : Nat} (h : x / 2 ^ 8 = y / 2 ^ 8) {lo : Nat} (le : 8 ≤ lo) (n : Nat) :
    bits x lo n = bits y lo n := by
  unfold bits
  obtain ⟨k, rfl⟩ : ∃ k, lo = 8 + k := ⟨lo - 8, by omega⟩
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h]

/-- The position the record names is the reading's. -/
theorem Wk.position_eq {s : World} (wk : Wk hist run read t s) :
    Lp.position s t = Lp.position read t := by
  unfold Lp.position Posm.decodePosition
  rw [wk.poolKey_eq, bits_eq_of_div8 wk.2.1 (by decide : 8 ≤ 8) 24,
    bits_eq_of_div8 wk.2.1 (by decide : 8 ≤ 32) 24]

/-- **Back from the rebase, at a world the integrity carry reaches**: where `Wk` holds at `s` and
the integrity invariant rebased at `s` holds at `e`, `Wk` holds at `e`. -/
theorem Wk.of_rebased {s e : World} (wk : Wk hist run read t s)
    (inv : IntegrityInvIn hist run s t e) : Wk hist run read t e := by
  obtain ⟨⟨⟨owner, -, -, -, -, -, info⟩, -, closed⟩, filed⟩ := inv
  refine ⟨owner.trans wk.1, info.trans wk.2.1, fun j lt => ?_, fun a apart may => ?_⟩
  · have here := filed j lt
    rw [wk.filedSlot_eq] at here
    exact here.trans (wk.2.2.1 j lt)
  · exact wk.2.2.2 a apart (closed a ((wk.slotsApart_iff a run).mpr apart) may)

/-- **Back from the rebase, at an observation**: nobody new may act, at the reading, where a call
observed by the carry rebased at `s` starts. -/
theorem Wk.seen_of_rebased {s : World} (wk : Wk hist run read t s) {made : Call} {inside : List Item}
    {after : World} (seen : IntegritySeenIn hist run s t (.call made inside after)) :
    ∀ a, PosmSlotsApart hist read t a run → Lp.ApprovedOrOwner made.start a t →
      Lp.ApprovedOrOwner read a t :=
  fun a apart may => wk.2.2.2 a apart (seen a ((wk.slotsApart_iff a run).mpr apart) may)

/-! ## 3. What a step may store, and the weak invariant after it -/

/-- **Two worlds agree on what the weak invariant reads**, with `w` the earlier: the owner and
approval words, the record's bits from 8 up, the filed key's words, and every apart account's
operator word for the reading's owner, unless that word in `w'` makes it no operator. -/
structure WkAgree (hist : History) (run : List Item) (read : World) (t : U256) (w w' : World) :
    Prop where
  owner : sload Posm.addr w' (tokenSlot t Posm.ownerOfBase) = sload Posm.addr w (tokenSlot t Posm.ownerOfBase)
  approved : sload Posm.addr w' (tokenSlot t Posm.approvedBase) =
    sload Posm.addr w (tokenSlot t Posm.approvedBase)
  info : Posm.info w' t / 2 ^ 8 = Posm.info w t / 2 ^ 8
  filed : ∀ j < 3, sload Posm.addr w' (filedSlot read t j) = sload Posm.addr w (filedSlot read t j)
  operator : ∀ a, PosmSlotsApart hist read t a run →
    sload Posm.addr w' (operatorSlot (Lp.owner read t) a) =
        sload Posm.addr w (operatorSlot (Lp.owner read t) a) ∨
      bits (sload Posm.addr w' (operatorSlot (Lp.owner read t) a)) 0 8 = 0

/-- **The weak invariant holds in a world that agrees with one where it holds.** -/
theorem Wk.of_agree {w w' : World} (wk : Wk hist run read t w) (agree : WkAgree hist run read t w w') :
    Wk hist run read t w' := by
  have owner : Lp.owner w' t = Lp.owner w t := by
    unfold Lp.owner
    exact congrArg wordAddr agree.owner
  have approved : Lp.approved w' t = Lp.approved w t := by
    exact congrArg wordAddr agree.approved
  refine ⟨owner.trans wk.1, agree.info.trans wk.2.1, fun j lt => (agree.filed j lt).trans (wk.2.2.1 j lt),
    fun account apart mayAct => wk.2.2.2 account apart ?_⟩
  rw [approvedOrOwner_iff_passes, Passes] at mayAct ⊢
  obtain ⟨exists_, nonzero, which⟩ := mayAct
  rw [owner] at exists_ which
  rw [approved] at which
  refine ⟨exists_, nonzero, ?_⟩
  rcases which with own | appr | op
  · exact .inl own
  · exact .inr (.inl appr)
  · refine .inr (.inr ?_)
    rw [wk.1] at op ⊢
    rw [isOperator_iff_slot] at op ⊢
    rcases agree.operator account apart with same | cleared
    · rw [← same]
      exact op
    · exact absurd cleared op

/-- The selector of call data that starts with a selector's four bytes. -/
theorem calldataSelector_wordOf_head {sel : Nat} (X : Bytes)
    (h : (Bytes.toU256 ((wordOf sel).drop 28)).toNat = sel) :
    calldataSelector ((wordOf sel).drop 28 ++ X) = sel :=
  (calldataSelector_append_four (by rw [List.length_drop, show (wordOf sel).length = 32 from U256.length_toBytes _])).trans h

theorem actionsRequest_selector (deadline : Nat) (acts : List PosmAction) :
    calldataSelector (actionsRequest (.unlocking deadline) acts) = selModifyLiquidities := by
  unfold actionsRequest
  simp only [List.append_assoc]
  exact calldataSelector_wordOf_head _ (by decide +kernel)

theorem callbackRequest_selector (acts : List PosmAction) :
    calldataSelector (callbackRequest acts) = selCallbackEntry := by
  unfold callbackRequest
  simp only [List.append_assoc]
  exact calldataSelector_wordOf_head _ (by decide +kernel)

theorem unlockRequest_selector (acts : List PosmAction) :
    calldataSelector (unlockRequest acts) = selUnlockSent := by
  unfold unlockRequest
  simp only [List.append_assoc]
  exact calldataSelector_wordOf_head _ (by decide +kernel)

theorem bundle_selector (first second : Bytes) : calldataSelector (bundle first second) = selMulticall := by
  unfold bundle
  simp only [List.append_assoc]
  exact calldataSelector_wordOf_head _ (by decide +kernel)

theorem unsubscribeCall_selector (t : U256) : calldataSelector (unsubscribeCall t) = selUnsubscribe := by
  unfold unsubscribeCall
  exact calldataSelector_wordOf_head _ (by decide +kernel)

/-- **An entry that writes no token word on its own checks**: not a transfer or `approve`, not
an entry whose locker check can pass (`LockerIs`), not a permit, not `setApprovalForAll`. -/
def NoTokenEntry (sel : Nat) : Prop :=
  sel ∉ approvalSelectors ∧ sel ≠ selModifyLiquiditiesWithoutUnlock ∧ sel ≠ selCallbackEntry ∧
    sel ≠ selPermit ∧ sel ≠ selSetApprovalForAll ∧ sel ≠ selPermitForAll

/-- The row selectors, as the walk facts list them. -/
abbrev allRows : List Nat := rowB2a ++ rowB2b ++ rowB2c ++ rowB2d ++ rowB2ef ++ rowB2h

theorem noTokenEntry_of_not_row {sel : Nat} (out : sel ∉ allRows) : NoTokenEntry sel := by
  have inRows : ∀ x ∈ approvalSelectors ++ [selModifyLiquiditiesWithoutUnlock, selCallbackEntry,
      selPermit, selSetApprovalForAll, selPermitForAll], x ∈ allRows := by decide +kernel
  refine ⟨fun m => out (inRows _ (List.mem_append_left _ m)), ?_, ?_, ?_, ?_, ?_⟩ <;>
    rintro rfl <;> exact out (inRows _ (by decide +kernel))

theorem noTokenEntry_multicall : NoTokenEntry selMulticall := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

theorem noTokenEntry_unsubscribe : NoTokenEntry selUnsubscribe := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-! ## 4. A frame of the position manager inside the request -/

/-- **How a frame of the position manager inside the request is entered**: with the removal (the
request of `acts`, with its deadline), with the callback request of `acts`, with the bundle of the
unsubscribe call and the removal, with the unsubscribe call, or with an entry no row licenses. -/
def PosmTreeClass (t : U256) (deadline : Nat) (acts : List PosmAction) (F : Frame.Run.Node) : Prop :=
  F.start.context.calldata = actionsRequest (.unlocking deadline) acts ∨
    F.start.context.calldata = callbackRequest acts ∨
    F.start.context.calldata = bundle (unsubscribeCall t) (actionsRequest (.unlocking deadline) acts) ∨
    F.start.context.calldata = unsubscribeCall t ∨ entrySelector F ∉ allRows

/-- A frame of the request runs the request of `acts`, or writes no token word on its own checks. -/
theorem PosmTreeClass.cases {t : U256} {deadline : Nat} {acts : List PosmAction} {F : Frame.Run.Node}
    (cls : PosmTreeClass t deadline acts F) : RunsRequest F acts ∨ NoTokenEntry (entrySelector F) := by
  unfold entrySelector
  rcases cls with h | h | h | h | h
  · exact .inl (.inl ⟨deadline, h⟩)
  · exact .inl (.inr h)
  · rw [h, bundle_selector]
    exact .inr noTokenEntry_multicall
  · rw [h, unsubscribeCall_selector]
    exact .inr noTokenEntry_unsubscribe
  · exact .inr (noTokenEntry_of_not_row h)

/-- **What the step rule assumes of a frame of the position manager inside the request.** -/
structure PosmReqHyps (hist : History) (run : List Item) (read : World) (t : U256) (deadline : Nat)
    (acts : List PosmAction) (F : Frame.Run.Node) : Prop where
  rules : PosmFrameRulesAt F
  spares : PosmRequestSpares
  frame : PosmFrame F
  static : AllStaticProtectedKept F
  sized : FrameSized F
  apart : ∀ a, PosmSlotsApart hist read t a run → PosmPreApart (ownHashes F ++ watchedPre read t a)
  exists_ : Lp.owner read t ≠ 0
  keyFiled : KeyFiled read t
  ownerApart : PosmSlotsApart hist read t (Lp.owner read t) run
  actsSpare : ∀ act ∈ acts, act.Spares
  cls : PosmTreeClass t deadline acts F
  lockKept : LockKept F
  posmCoded : (F.start.state.world.state.get Posm.addr).code.size ≠ 0

namespace PosmReqHyps

variable {deadline : Nat} {acts : List PosmAction} {F : Frame.Run.Node}

/-- The frame's stores to the watched words, for an account kept apart. -/
theorem stores (h : PosmReqHyps hist run read t deadline acts F) {a : Address}
    (apart : PosmSlotsApart hist read t a run) : PosmFrameStores F read t a :=
  (h.rules h.frame h.static h.sized).2 read t a (h.apart a apart)

/-- The locker's check never passes in a frame whose entry is no locker entry. -/
theorem not_lockerPasses (h : PosmReqHyps hist run read t deadline acts F)
    (sel : NoTokenEntry (entrySelector F)) (w : World) : ¬ LockerPasses F t w := by
  rintro ⟨-, isLocker⟩
  rcases isLocker h.lockKept with ⟨eq, -⟩ | ⟨eq, -⟩
  · exact sel.2.1 eq
  · exact sel.2.2.1 eq

/-- **`next`: a plain step of a frame of the position manager inside the request keeps the weak
invariant.** A request frame stores no owner or approval word and keeps the record's bits from 8
up (H-req); another frame's stores are refuted by its entry, by the lock, or by the checks the
weak invariant refutes. Neither stores an operator word (by its entry) or a filed word (its check
fails). -/
theorem next (h : PosmReqHyps hist run read t deadline acts F) {i : Nat} (c : NextAt F i)
    (upTo : SpineUpTo (Wk hist run read t) F i) : Wk hist run read t c.state.world := by
  let node : Frame.Run.Node := ⟨c.r, c.out, .next c.stepped c.rest⟩
  have at_ : (Frame.Run.spine F.run)[i]? = some node := c.onSpine
  have wk : Wk hist run read t c.r.state.world := upTo i (Nat.le_refl i) node at_
  have stores := h.stores h.ownerApart
  have kept : ∀ k, k < 2 ^ 256 → ¬ StoreTo F node k →
      sload Posm.addr c.state.world k = sload Posm.addr c.r.state.world k :=
    fun _ lt no => (PosmFrame.next_word h.frame h.posmCoded c lt).resolve_right fun ⟨st, _⟩ => no st
  have unminted : ¬ CheckedBefore F node (Unminted t) :=
    SpineUpTo.not_checkedBefore upTo at_ fun _ wk => wk.not_unminted h.exists_
  have unfiled : ¬ CheckedBefore F node (Unfiled read t) :=
    SpineUpTo.not_checkedBefore upTo at_ fun _ wk => wk.not_unfiled h.keyFiled
  have hashLt : ∀ pre j, hashSlot pre j < 2 ^ 256 := fun _ _ => Nat.mod_lt _ (by decide)
  have operatorSel : entrySelector F ≠ selSetApprovalForAll ∧ entrySelector F ≠ selPermitForAll := by
    rcases h.cls.cases with req | sel
    · unfold entrySelector
      rcases req with ⟨d, eq⟩ | eq
      · rw [eq, actionsRequest_selector]
        exact ⟨by decide +kernel, by decide +kernel⟩
      · rw [eq, callbackRequest_selector]
        exact ⟨by decide +kernel, by decide +kernel⟩
    · exact ⟨sel.2.2.2.2.1, sel.2.2.2.2.2⟩
  refine wk.of_agree ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine kept _ (hashLt _ _) fun st => ?_
    rcases h.cls.cases with req | sel
    · exact (h.spares F h.frame h.static h.sized acts req h.actsSpare read t _ (h.apart _ h.ownerApart)
        node).1 st
    · rcases stores.owner node st with ⟨inT, -⟩ | ⟨-, chk⟩ | chk
      · exact sel.1 (List.mem_cons_of_mem _ inT)
      · obtain ⟨g, -, -, passes⟩ := chk
        exact h.not_lockerPasses sel _ passes
      · exact unminted chk
  · refine kept _ (hashLt _ _) fun st => ?_
    rcases h.cls.cases with req | sel
    · exact (h.spares F h.frame h.static h.sized acts req h.actsSpare read t _ (h.apart _ h.ownerApart)
        node).2.1 st
    · rcases stores.approved node st with ⟨inA, -⟩ | ⟨-, chk⟩ | ⟨isPermit, -⟩
      · exact sel.1 inA
      · obtain ⟨g, -, -, passes⟩ := chk
        exact h.not_lockerPasses sel _ passes
      · exact sel.2.2.2.1 isPermit
  · rcases PosmFrame.next_word h.frame h.posmCoded c (k := tokenSlot t Posm.infoBase) (hashLt _ _) with
      same | ⟨st, val⟩
    · unfold Posm.info
      exact congrArg (· / 2 ^ 8) same
    · unfold Posm.info
      change sload Posm.addr c.state.world (tokenSlot t Posm.infoBase) / 2 ^ 8 =
        sload Posm.addr c.r.state.world (tokenSlot t Posm.infoBase) / 2 ^ 8
      rw [val]
      have before : sload Posm.addr (nodeWorldN node) (tokenSlot t Posm.infoBase) =
          sload Posm.addr c.r.state.world (tokenSlot t Posm.infoBase) := rfl
      rw [← before]
      rcases h.cls.cases with req | sel
      · exact (h.spares F h.frame h.static h.sized acts req h.actsSpare read t _
          (h.apart _ h.ownerApart) node).2.2.2 st
      · rcases stores.info node st with ⟨-, -, bitsKept⟩ | ⟨-, chk⟩ | ⟨chk, -⟩
        · exact bitsKept
        · obtain ⟨g, -, -, passes⟩ := chk
          exact (h.not_lockerPasses sel _ passes).elim
        · exact (unminted chk).elim
  · intro j lt
    exact kept _ (hashLt _ _) fun st => unfiled (stores.filed node j lt st)
  · intro a apart
    refine .inl (kept _ (hashLt _ _) fun st => ?_)
    rcases (h.stores apart).operator node st with ⟨sel, -⟩ | ⟨sel, -⟩
    · exact operatorSel.1 sel
    · exact operatorSel.2 sel

end PosmReqHyps

end



end Blanc.V4.Proof

/-! ## 5. What a frame tried, as the attempt lists it -/

namespace Blanc.Chain.CallView

open Jaune Blanc.Chain

/-- Every spine instruction of a frame is among what it tried, at the top level. -/
theorem spine_step_mem_tried {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (n : Frame.Run.Node) (member : n ∈ Frame.Run.spine t) :
    .step n.start ∈ tried t := by
  suffices aux : ∀ {r e} (t : Frame.Run r e) (out : Except Fault Frame.Exit)
      (exited : e = .exit out), ∀ n ∈ Frame.Run.spine (exited ▸ t), .step n.start ∈ tried t from
    aux t out rfl n member
  intro r e t
  induction t with
  | stop => intro out exited; cases exited
  | halt step | callDoneEnd step entered returned | callRanEnd step entered child returned _ =>
    intro out exited n member
    cases exited
    rw [Frame.Run.spine, List.mem_singleton] at member
    subst n
    rw [tried]
    exact List.mem_cons_self
  | next step rest ih =>
    intro out exited n member
    cases exited
    rw [Frame.Run.spine] at member
    rw [tried]
    rcases List.mem_cons.mp member with rfl | later
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih out rfl n later)
  | callDone step entered returned rest ih | callRan step entered child returned rest _ ih =>
    intro out exited n member
    cases exited
    rw [Frame.Run.spine] at member
    rw [tried]
    rcases List.mem_cons.mp member with rfl | later
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih out rfl n later))

/-- `keeping` keeps the steps at the top level. -/
theorem step_mem_keeping (followed : CallContext → Prop) :
    ∀ (items : List Item) {b : Frame.Running}, Item.step b ∈ items → Item.step b ∈ keeping followed items
  | [], _, member => (List.not_mem_nil member).elim
  | .step x :: rest, b, member => by
    rw [keeping]
    rcases List.mem_cons.mp member with h | h
    · rw [h]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (step_mem_keeping followed rest h)
  | .call made inside after :: rest, b, member => by
    rw [keeping]
    rcases List.mem_cons.mp member with h | h
    · cases h
    · exact List.mem_cons_of_mem _ (step_mem_keeping followed rest h)

/-- **A call a frame did is listed, with the same call and world after, in what it tried read
through `keeping`**, whichever callees are followed. -/
theorem did_call_mem_keeping {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e) :
    ∀ (followed : CallContext → Prop) {made : Call} {inside : List Item} {after : World},
      Item.call made inside after ∈ everywhere (did t) →
        ∃ inside', Item.call made inside' after ∈ everywhere (keeping followed (tried t)) := by
  induction t with
  | stop r => intro _ _ _ _ seen; simp only [did, everywhere, List.not_mem_nil] at seen
  | halt hs | callDoneEnd hs hen hres | callRanEnd hs hen child hres _ =>
    intro _ _ _ _ seen
    rw [did, everywhere, everywhere] at seen
    rcases List.mem_cons.mp seen with h | h
    · cases h
    · cases h
  | @next r pc state e hs rest ih =>
    intro followed made inside after seen
    rw [did, everywhere] at seen
    rw [tried, keeping, everywhere]
    rcases List.mem_cons.mp seen with h | h
    · cases h
    · obtain ⟨inside', h'⟩ := ih followed h
      exact ⟨inside', List.mem_cons_of_mem _ h'⟩
  | @callDone r f pending pc result state e hs hen hres rest ih =>
    intro followed made inside after seen
    rw [did, everywhere, everywhere] at seen
    rw [tried, keeping, keeping, everywhere, everywhere]
    rcases List.mem_cons.mp seen with h | seen
    · cases h
    rcases List.mem_cons.mp seen with h | seen
    · cases h
      exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self⟩
    rcases List.mem_append.mp seen with h | h
    · rw [everywhere] at h
      cases h
    · obtain ⟨inside', h'⟩ := ih followed h
      exact ⟨inside', List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ h'))⟩
  | @callRan r f pending pc cr raw state e hs hen child hres rest ihChild ihRest =>
    intro followed made inside after seen
    rw [did, everywhere, everywhere] at seen
    rw [tried, keeping, keeping, everywhere, everywhere]
    rcases List.mem_cons.mp seen with h | seen
    · cases h
    rcases List.mem_cons.mp seen with h | seen
    · cases h
      exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self⟩
    rcases List.mem_append.mp seen with h | h
    · by_cases kept : succeeded (raw >>= settle f) = true
      · rw [ite_eq_left kept] at h
        by_cases fol : followed f.message.context
        · obtain ⟨inside', h'⟩ := ihChild followed h
          refine ⟨inside', List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ ?_))⟩
          rw [ite_eq_left fol]
          exact h'
        · obtain ⟨inside', h'⟩ := ihChild (fun _ => False) h
          refine ⟨inside', List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ ?_))⟩
          rw [ite_eq_right fol, ite_eq_left kept]
          exact h'
      · rw [ite_eq_right kept, everywhere] at h
        cases h
    · obtain ⟨inside', h'⟩ := ihRest followed h
      exact ⟨inside', List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ h'))⟩

end Blanc.Chain.CallView

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline


/-! ## 6. The request's frames -/

/-- **H-fwd** (`ManagerForwardsTo`, proved over the span by `managerForwardsInSpan`), under the name
the request carry uses. -/
abbrev ForwardsHyp (items : List Item) : Prop := ManagerForwardsTo items

/-- **What an outside call of the request must give** (`Good`): nobody new may act where a call
inside it starts, whoever may act there leaves the position the same, and across it the position
is the same. -/
def Good (hist : History) (run : List Item) (read : World) (t : U256) (c : CallMade) : Prop :=
  NobodyNewIn hist read t run c.inside ∧ LeftTheSame t c.inside ∧ SamePosition t c.call.start c.after

/-- **The crossing rule for an outside call**, proved in part 3 by the integrity carry rebased at
the call's start: a kept call to outside code, whose child starts where `Wk` holds, under the
premises `Prem` of its inside: the integrity invariant rebased at the child's start holds where
the child exits, and nobody new may act inside it, nor leaves the position other than the same. -/
def OutsideCross (hist : History) (run : List Item) (read : World) (t : U256)
    (Prem : CallMade → Prop) : Prop :=
  ∀ (G : Frame.Run.Node) (made : Call) (after : World), FrameEntryFacts G →
    G.start.state.world.state.getCode Posm.addr = Posm.code →
    made.message.context = G.start.context → made.start = G.start.state.world →
    ¬ Lp.Ours G.start.context → succeeded made.result = true →
    Item.call made (did G.run) after ∈ everywhere run → Prem ⟨made, did G.run, after⟩ →
    Wk hist run read t G.start.state.world →
    (∀ e, G.exit = .ok e → IntegrityInvIn hist run G.start.state.world t e.state.world) ∧
      NobodyNewIn hist read t run (did G.run) ∧ LeftTheSame t (did G.run)

/-- **What the request carry assumes**: the walk facts, the manager's facts over the span's run,
the code fact, the reading's position, and the crossing rule. -/
structure ReqEnv (hist : History) (run : List Item) (read : World) (t : U256) (deadline : Nat)
    (acts : List PosmAction) (Prem : CallMade → Prop) : Prop where
  rules : PosmFrameRules
  spares : PosmRequestSpares
  unlockEntry : PosmUnlockEntry
  unlockForwards : PosmUnlockForwards
  multicall : PosmMulticallDelegates
  self : PosmCallsSelfOutsideRows
  forwards : ForwardsHyp run
  callsBack : ManagerCallsBackToUnlocker run
  codeRuns : PosmCodeRunsIn run
  exists_ : Lp.owner read t ≠ 0
  keyFiled : KeyFiled read t
  ownerApart : PosmSlotsApart hist read t (Lp.owner read t) run
  actsSpare : ∀ act ∈ acts, act.Spares
  cross : OutsideCross hist run read t Prem

/-- What the attempt lists of a frame's items is among the span's run. -/
def ViewIn (run items : List Item) : Prop := ∀ x ∈ everywhere (keeping Lp.Ours items), x ∈ everywhere run

/-- The outside calls of a frame's items meet `Prem`. -/
def PremIn (Prem : CallMade → Prop) (items : List Item) : Prop :=
  ∀ c ∈ callsAmong (ownCalls (keeping Lp.Ours items)), ¬ Lp.Ours c.call.message.context → Prem c

/-- The outside calls of a frame's items are `Good`. -/
def GoodIn (hist : History) (run : List Item) (read : World) (t : U256) (items : List Item) : Prop :=
  ∀ c ∈ callsAmong (ownCalls (keeping Lp.Ours items)), ¬ Lp.Ours c.call.message.context →
    Good hist run read t c

/-- **A frame of the owner's request**: it has the entry facts and the position manager's code
where it starts, it runs one of the two contracts, a frame of the position manager is entered as
`PosmTreeClass` says, a frame of the manager sent `unlock` by the position manager runs the
removal's `unlockRequest`, and what it tried is listed in the span's run, with its outside calls
meeting `Prem`. -/
structure ReqFrm (run : List Item) (t : U256) (deadline : Nat) (acts : List PosmAction)
    (Prem : CallMade → Prop) (F : Frame.Run.Node) : Prop where
  facts : FrameEntryFacts F
  posmStored : F.start.state.world.state.getCode Posm.addr = Posm.code
  ours : Lp.Ours F.start.context
  posm : F.start.context.recipient = Posm.addr → PosmTreeClass t deadline acts F
  mgr : F.start.context.recipient = manager → senderOf F = Posm.addr → entrySelector F = selUnlockSent →
    F.start.context.calldata = unlockRequest acts
  view : ViewIn run (tried F.run)
  prem : PremIn Prem (tried F.run)

namespace ReqFrm

variable {hist : History} {run : List Item} {read : World} {t : U256} {deadline : Nat}
  {acts : List PosmAction} {Prem : CallMade → Prop} {F : Frame.Run.Node}

theorem posmExec (frm : ReqFrm run t deadline acts Prem F) :
    F.start.context.recipient = Posm.addr → F.start.context.code = Posm.code := by
  intro recipient
  rcases frm.ours with ⟨mgr, -⟩ | ⟨-, code⟩
  · exact absurd (mgr.symm.trans recipient) CarryFrm.manager_ne_posm
  · exact code

/-- The frame is in the scope of what it did. -/
theorem scope (frm : ReqFrm run t deadline acts Prem F) : ScopeFrame (did F.run) F :=
  ⟨frm.facts, frm.posmStored, frm.posmExec, fun _ seen => seen⟩

/-- Every call the frame did to the position manager runs its code. -/
theorem codeRuns (frm : ReqFrm run t deadline acts Prem F) (runs : PosmCodeRunsIn run) :
    PosmCodeRunsIn (did F.run) := by
  intro made inside after member recipient
  obtain ⟨inside', listed⟩ := did_call_mem_keeping F.run Lp.Ours member
  exact runs made inside' after (frm.view _ listed) recipient

/-- The frame's calls return the lock as they found it. -/
theorem lockKept (frm : ReqFrm run t deadline acts Prem F) (rules : PosmFrameRules)
    (runs : PosmCodeRunsIn run) : LockKept F :=
  lockKept_of_callsRestoreBy frm.scope.posmCodedStart
    (scope_lock rules (frm.codeRuns runs) F frm.scope).2.1

/-- The frame's hashing steps are among the span's run. -/
theorem hashSeen (frm : ReqFrm run t deadline acts Prem F) : HashStepsSeen F run :=
  fun n inSpine _ => frm.view _ (mem_everywhere (step_mem_keeping _ _ (spine_step_mem_tried F.run n inSpine)))

/-- **A frame of the position manager inside the request meets the step rule's hypotheses.** -/
theorem posmHyps (frm : ReqFrm run t deadline acts Prem F)
    (env : ReqEnv hist run read t deadline acts Prem) (recipient : F.start.context.recipient = Posm.addr) :
    PosmReqHyps hist run read t deadline acts F :=
  have frame := frm.scope.posmFrame recipient
  ⟨env.rules F, env.spares, frame, allStaticProtectedKept F, frm.facts.frameSized_core,
    fun _ apartA => frame.preApart_of_seen apartA (.inr frm.hashSeen), env.exists_, env.keyFiled,
    env.ownerApart, env.actsSpare, frm.posm recipient, frm.lockKept env.rules env.codeRuns,
    frm.scope.posmCodedStart⟩

end ReqFrm


/-! ## 7. The attempt's view, item by item -/

section
variable {hist : History} {run : List Item} {read : World} {t : U256} {Prem : CallMade → Prop}

theorem callsAmong_append (a b : List Item) : callsAmong (a ++ b) = callsAmong a ++ callsAmong b := by
  unfold callsAmong
  exact List.filterMap_append

theorem ViewIn.of_step {r : Frame.Running} {xs : List Item} (view : ViewIn run (.step r :: xs)) :
    ViewIn run xs := by
  intro x member
  apply view
  rw [keeping, everywhere]
  exact List.mem_cons_of_mem _ member

theorem PremIn.of_step {r : Frame.Running} {xs : List Item} (prem : PremIn Prem (.step r :: xs)) :
    PremIn Prem xs := by
  intro c member
  apply prem
  rw [keeping, ownCalls]
  exact member

/-- `PremIn` over a step and what follows it is `PremIn` over what follows. -/
theorem PremIn.cons_step {r : Frame.Running} {xs : List Item} (good : PremIn Prem xs) :
    PremIn Prem (.step r :: xs) := by
  intro c member
  rw [keeping, ownCalls] at member
  exact good c member

theorem GoodIn.step {r : Frame.Running} {xs : List Item} (good : GoodIn hist run read t xs) :
    GoodIn hist run read t (.step r :: xs) :=
  PremIn.cons_step good

open Classical in
/-- What the attempt lists inside a call: its callee's tried items, followed for the two
contracts, and kept ones for any other callee. -/
noncomputable def innerView (made : Call) (inside : List Item) : List Item :=
  if Lp.Ours made.message.context then keeping Lp.Ours inside
  else if succeeded made.result then keeping (fun _ => False) inside else []

theorem keeping_call (made : Call) (inside : List Item) (after : World) (xs : List Item) :
    keeping Lp.Ours (.call made inside after :: xs) =
      .call made (innerView made inside) after :: keeping Lp.Ours xs := by
  rw [keeping, innerView]

theorem ViewIn.of_call {made : Call} {inside : List Item} {after : World} {xs : List Item}
    (view : ViewIn run (.call made inside after :: xs)) :
    Item.call made (innerView made inside) after ∈ everywhere run ∧
      (∀ x ∈ everywhere (innerView made inside), x ∈ everywhere run) ∧ ViewIn run xs := by
  unfold ViewIn at view
  rw [keeping_call, everywhere] at view
  exact ⟨view _ List.mem_cons_self, fun x member => view x (List.mem_cons_of_mem _
      (List.mem_append_left _ member)),
    fun x member => view x (List.mem_cons_of_mem _ (List.mem_append_right _ member))⟩

open Classical in
theorem ownCalls_call (made : Call) (inner : List Item) (after : World) (xs : List Item) :
    callsAmong (ownCalls (.call made inner after :: xs)) =
      ⟨made, inner, after⟩ :: (callsAmong (if Lp.Ours made.message.context then ownCalls inner else []) ++
        callsAmong (ownCalls xs)) := by
  rw [ownCalls, callsAmong, List.filterMap_cons, ← callsAmong, callsAmong_append]

theorem PremIn.of_call {made : Call} {inside : List Item} {after : World} {xs : List Item}
    (prem : PremIn Prem (.call made inside after :: xs)) :
    (¬ Lp.Ours made.message.context → Prem ⟨made, innerView made inside, after⟩) ∧
      (Lp.Ours made.message.context → PremIn Prem inside) ∧ PremIn Prem xs := by
  unfold PremIn at prem
  rw [keeping_call, ownCalls_call] at prem
  refine ⟨fun out => prem _ List.mem_cons_self out, fun ours c member => ?_,
    fun c member => prem c (List.mem_cons_of_mem _ (List.mem_append_right _ member))⟩
  refine prem c (List.mem_cons_of_mem _ (List.mem_append_left _ ?_))
  rw [ite_eq_left ours, innerView, ite_eq_left ours]
  exact member

/-- `PremIn` over a call and what follows it, from the call itself (if outside), what the
attempt lists inside it (if one of the two contracts), and what follows. -/
theorem PremIn.cons_call {made : Call} {inside : List Item} {after : World} {xs : List Item}
    (here : ¬ Lp.Ours made.message.context → Prem ⟨made, innerView made inside, after⟩)
    (inner : Lp.Ours made.message.context → PremIn Prem inside)
    (rest : PremIn Prem xs) : PremIn Prem (.call made inside after :: xs) := by
  intro c member out
  rw [keeping_call, ownCalls_call] at member
  rcases List.mem_cons.mp member with rfl | member
  · exact here out
  rcases List.mem_append.mp member with member | member
  · by_cases ours : Lp.Ours made.message.context
    · rw [ite_eq_left ours, innerView, ite_eq_left ours] at member
      exact inner ours c member out
    · rw [ite_eq_right ours] at member
      exact (List.not_mem_nil member).elim
  · exact rest c member out

theorem GoodIn.call {made : Call} {inside : List Item} {after : World} {xs : List Item}
    (here : ¬ Lp.Ours made.message.context → Good hist run read t ⟨made, innerView made inside, after⟩)
    (inner : Lp.Ours made.message.context → GoodIn hist run read t inside)
    (rest : GoodIn hist run read t xs) : GoodIn hist run read t (.call made inside after :: xs) :=
  PremIn.cons_call here inner rest

/-- `PremIn` over nothing. -/
theorem premIn_nil : PremIn Prem [] := by
  intro c member
  rw [keeping, ownCalls] at member
  exact (List.not_mem_nil member).elim

theorem goodIn_nil : GoodIn hist run read t [] := premIn_nil

/-- A call with nothing inside, across which the books are kept, is `Good`. -/
theorem good_of_sameBooks {made : Call} {after : World} (same : SameBooks made.start after) :
    Good hist run read t ⟨made, [], after⟩ :=
  ⟨fun _ _ _ member => by simp only [everywhere, List.not_mem_nil] at member,
    fun _ _ _ member => by simp only [everywhere, List.not_mem_nil] at member,
    same.samePosition (samePosition_refl t made.start)⟩

/-- An outside call's view inside is nothing when nothing ran in it. -/
theorem innerView_nil (made : Call) : innerView made [] = [] := by
  unfold innerView
  split
  · rw [keeping]
  · split
    · rw [keeping]
    · rfl

end

end Blanc.V4.Proof

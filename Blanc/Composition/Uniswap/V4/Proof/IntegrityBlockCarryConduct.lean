import Blanc.Composition.Uniswap.V4.Proof.IntegritySpanRequestCarry
import Blanc.Composition.Uniswap.V4.Proof.ConductInterface

/-!
# The integrity carry over any owner's-side call tree (the conduct connector, step 3)

Goal `blanc-uniswap-line-v1`, section 8 ("The chain connects"), the carry of the conduct
connector (`Headline/Conduct.lean`). The integrity carry (`integrityCarry`,
`Proof/IntegrityBlockCarryFrame.lean`) jumps every call to the position manager by an account
that may act on position `t` at the reading, and takes `KeptBy` for it. Here no call is jumped.
The carry descends into the owner's side's calls as well, under the one conduct premise
(`OwnersSideSendsNothing`) in place of `KeptBy`, with the two walk facts of
`Proof/ConductInterface.lean` taken as hypotheses:

* **W1** (`PosmTokenEntriesName`): an ERC-721 entry stores a token word of `t` only if its data
  names `t`, and `setApprovalForAll` stores the owner's operator word for an account only to clear
  it or when its data sets an operator.
* **W2** (`PosmRequestsName`): a request none of whose actions is about `t`, sent as
  `modifyLiquidities`, `modifyLiquiditiesWithoutUnlock` or called back as `unlockCallback`,
  stores a token word of `t`, or calls the manager's `modifyLiquidity` with salt `t`, only after a
  check that `t` has no owner.

Inside a call of the owner's side whose data does not name `t`, the position does not change at
all, so the integrity invariant `IntegrityInvIn` (not the weak invariant `Wk` of the owner's own
withdrawal) holds at every node.

* **The frames** (`CarryFrmW`): as `CarryFrm`, without the clause that a frame of the position
  manager is sent by a stranger, and with a callback (or the manager's `unlock`) under the owner's
  side's lock allowed when its data is the request of actions none of which is about `t`
  (`CallbackOf`, `UnlockOf`).
* **The step rule** (`PosmStepHypsW.next`): each check the frame rules name for a store to a
  watched word fails for a stranger, as before, or, for the owner's side, W1 or W2 puts a failing
  minting check before the store (`TokenChecked`).
* **The carry** (`integrityCarryW`): `SpineCarry` with nothing jumped, observing at each call that
  the invariant holds where it starts and where its caller resumes (`IntegritySeenW`).
* **What it gives** (`integrityCarryW_frame`, `keptByFrom_of_carryW`, `nobodyNewIn_of_carryW`,
  `leftTheSame_of_carryW`): over what a frame did, every call leaves the position the same and
  lets nobody in; in particular the relativised `KeptBy` the integrity carry's `jumped` rule
  consumes (`KeptByFrom`).
* **The crossing rule** (`outsideCrossW`): `OutsideCrossF` for the request carry, under the
  conduct premise in place of `KeptBy` (`OutPremW`).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-! ## 1. What W1 and W2 give, and the requests they speak of -/

/-- **Every store of the frame to a token word of `t` comes after a check that `t` has no owner**
(W2's first clause). -/
def TokenChecked (F : Frame.Run.Node) (t : U256) : Prop :=
  ∀ w, StoresTokenWord F w t → CheckedBefore F w (Unminted t)

/-- **Every call of the frame to the manager's `modifyLiquidity` with salt `t` comes after a check
that `t` has no owner** (W2's second clause). -/
def LiquidityChecked (F : Frame.Run.Node) (t : U256) : Prop :=
  ∀ (c : Frame.Run.Node) (s : Spawn), c ∈ Frame.Run.spine F.run → nodeSpawn c = some s →
    s.child.message.context.recipient = manager →
    calldataSelector s.child.message.context.calldata = selModifyLiquidity →
    calldataWord s.child.message.context.calldata 8 = t.toNat → CheckedBefore F c (Unminted t)

/-- **The data is the callback request of actions none of which is about `t`**, shorter than
`2^32` bytes. -/
def CallbackOf (t : U256) (cd : Bytes) : Prop :=
  ∃ acts : List PosmAction, cd = callbackRequest acts ∧ cd.length < 2 ^ 32 ∧ ∀ act ∈ acts, ¬ act.About t

/-- **The data is the `unlock` request of actions none of which is about `t`**, whose callback
request is shorter than `2^32` bytes. -/
def UnlockOf (t : U256) (cd : Bytes) : Prop :=
  ∃ acts : List PosmAction, cd = unlockRequest acts ∧ (callbackRequest acts).length < 2 ^ 32 ∧
    ∀ act ∈ acts, ¬ act.About t

theorem conduct_wordOf_length (n : Nat) : (wordOf n).length = 32 := U256.length_toBytes _

/-- The callback request is a word shorter than the `modifyLiquidities` request of the same
actions. -/
theorem callbackRequest_length_lt (deadline : Nat) (acts : List PosmAction) :
    (callbackRequest acts).length < (actionsRequest (.unlocking deadline) acts).length := by
  unfold callbackRequest actionsRequest
  simp only [List.length_append, List.length_drop, conduct_wordOf_length]
  omega

theorem actionsRequest_withoutUnlock_selector (acts : List PosmAction) :
    calldataSelector (actionsRequest .withoutUnlock acts) = selModifyLiquiditiesWithoutUnlock := by
  unfold actionsRequest
  exact calldataSelector_wordOf_head _ (by decide +kernel)

/-- **Data of `modifyLiquidities` or `modifyLiquiditiesWithoutUnlock` that does not name `t` is
the plain request of actions none of which is about `t`.** -/
theorem request_of_not_names {t : U256} {cd : Bytes} (notNames : ¬ NamesPosition t cd)
    (sel : calldataSelector cd = selModifyLiquidities ∨
      calldataSelector cd = selModifyLiquiditiesWithoutUnlock) :
    ∃ entry acts, cd = actionsRequest entry acts ∧ cd.length < 2 ^ 32 ∧ ∀ a ∈ acts, ¬ a.About t := by
  refine Classical.byContradiction fun none => notNames ?_
  exact .inr (.inr (.inr ⟨sel, none⟩))

/-- The ERC-721 entries' selectors are rows W1 speaks of. -/
theorem approval_subscription_mem_rows :
    ∀ x ∈ approvalSelectors ++ subscriptionSelectors, x ∈ rowB2a ++ rowB2c ++ rowB2d := by
  decide +kernel

/-! ## 2. The step rule in a frame of the position manager -/

/-- **What the step rule assumes of a frame of the position manager**, whoever sends it: the
frame rules and their antecedents, the reading's position, no accepted permit, and, for each check
the frame rules name, that it fails or that a failing minting check precedes the store:

1. `senderGuard`: in an ERC-721 entry, the sender is a stranger, or W1 leaves no store to a token
   word of `t` unchecked;
2. `lockerGuard`: in `modifyLiquiditiesWithoutUnlock` the sender is a stranger, and in a callback
   from the manager the lock's holder is, or W2 leaves no store and no liquidity call for `t`
   unchecked;
3. `operator`: `setApprovalForAll` sent by the owner stores the owner's operator word for an
   account kept apart only to clear it. -/
structure PosmStepHypsW (hist : History) (run : List Item) (read : World) (t : U256)
    (F : Frame.Run.Node) : Prop where
  rules : PosmFrameRulesAt F
  frame : PosmFrame F
  static : AllStaticProtectedKept F
  sized : FrameSized F
  apart : ∀ a, PosmSlotsApart hist read t a run → PosmPreApart (ownHashes F ++ watchedPre read t a)
  exists_ : Lp.owner read t ≠ 0
  keyFiled : KeyFiled read t
  ownerApart : PosmSlotsApart hist read t (Lp.owner read t) run
  notPermit : ¬ (entrySelector F = selPermit ∧ calldataWord F.start.context.calldata 1 = t.toNat)
  notPermitForAll : ¬ (entrySelector F = selPermitForAll ∧
    wordAddr (calldataWord F.start.context.calldata 0) = Lp.owner read t ∧
    calldataWord F.start.context.calldata 2 ≠ 0)
  senderGuard : entrySelector F ∈ approvalSelectors ∨ entrySelector F ∈ subscriptionSelectors →
    StrangerIn hist run read t (senderOf F) ∨ TokenChecked F t
  lockerGuard :
    (entrySelector F = selModifyLiquiditiesWithoutUnlock →
      StrangerIn hist run read t (senderOf F) ∨ (TokenChecked F t ∧ LiquidityChecked F t)) ∧
    (entrySelector F = selCallbackEntry → senderOf F = manager →
      StrangerIn hist run read t (locker (nodeWorldN F)) ∨ (TokenChecked F t ∧ LiquidityChecked F t))
  operator : senderOf F = Lp.owner read t → entrySelector F = selSetApprovalForAll →
    ∀ w a, PosmSlotsApart hist read t a run → StoreTo F w (operatorSlot (Lp.owner read t) a) →
      bits (storedWord w) 0 8 = 0
  lockKept : LockKept F
  posmCoded : (F.start.state.world.state.get Posm.addr).code.size ≠ 0
  managerCoded : (F.start.state.world.state.get manager).code.size ≠ 0

namespace PosmStepHypsW

variable {hist : History} {run : List Item} {read : World} {t : U256} {F : Frame.Run.Node}

/-- The frame's stores to the watched words, for an account kept apart. -/
theorem stores (h : PosmStepHypsW hist run read t F) {a : Address} (apart : PosmSlotsApart hist read t a run) :
    PosmFrameStores F read t a :=
  (h.rules h.frame h.static h.sized).2 read t a (h.apart a apart)

/-- **Where the locker's check passes and the invariant holds, W2 has checked the frame.** -/
theorem checked_of_lockerPasses (h : PosmStepHypsW hist run read t F) {w : World}
    (inv : IntegrityInvIn hist run read t w) (passes : LockerPasses F t w) :
    TokenChecked F t ∧ LiquidityChecked F t := by
  obtain ⟨p, isLocker⟩ := passes
  rcases isLocker h.lockKept with ⟨sel, eq⟩ | ⟨sel, mgr, eq⟩
  · rcases h.lockerGuard.1 sel with stranger | checked
    · rw [eq] at p
      exact absurd p (inv.not_passes h.exists_ stranger)
    · exact checked
  · rcases h.lockerGuard.2 sel mgr with stranger | checked
    · rw [eq] at p
      exact absurd p (inv.not_passes h.exists_ stranger)
    · exact checked

/-- **Where the sender's check of an ERC-721 entry passes and the invariant holds, W1 has checked
the frame.** -/
theorem checked_of_senderPasses (h : PosmStepHypsW hist run read t F)
    (sel : entrySelector F ∈ approvalSelectors ∨ entrySelector F ∈ subscriptionSelectors) {w : World}
    (inv : IntegrityInvIn hist run read t w) (passes : SenderPasses F t w) : TokenChecked F t :=
  (h.senderGuard sel).elim (fun stranger => absurd passes (inv.not_passes h.exists_ stranger)) id

/-- **`next`: a plain step of a frame of the position manager keeps the invariant.** A store to a
token word of `t` is refuted: each check the frame rules name either fails where the invariant
holds, or brings W1/W2's minting check before the store, which fails too. A store to a filed word
is refuted by its check, and a store to an operator word clears it. -/
theorem next (h : PosmStepHypsW hist run read t F) {i : Nat} (c : NextAt F i)
    (upTo : SpineUpTo (IntegrityInvIn hist run read t) F i) :
    IntegrityInvIn hist run read t c.state.world := by
  let node : Frame.Run.Node := ⟨c.r, c.out, .next c.stepped c.rest⟩
  have at_ : (Frame.Run.spine F.run)[i]? = some node := c.onSpine
  have inv : IntegrityInvIn hist run read t c.r.state.world := upTo i (Nat.le_refl i) node at_
  have stores := h.stores h.ownerApart
  have kept : ∀ k, k < 2 ^ 256 → ¬ StoreTo F node k →
      sload Posm.addr c.state.world k = sload Posm.addr c.r.state.world k :=
    fun _ lt no => (PosmFrame.next_word h.frame h.posmCoded c lt).resolve_right fun ⟨st, _⟩ => no st
  have unminted : ¬ CheckedBefore F node (Unminted t) :=
    SpineUpTo.not_checkedBefore upTo at_ fun _ inv => inv.not_unminted h.exists_
  have unfiled : ¬ CheckedBefore F node (Unfiled read t) :=
    SpineUpTo.not_checkedBefore upTo at_ fun _ inv => inv.not_unfiled h.keyFiled
  have senderTC : entrySelector F ∈ approvalSelectors ∨ entrySelector F ∈ subscriptionSelectors →
      CheckedBefore F node (SenderPasses F t) → TokenChecked F t :=
    fun sel ⟨_, upto, _, passes⟩ => h.checked_of_senderPasses sel (SpineUpTo.at_upto upTo at_ upto) passes
  have lockerTC : CheckedEarlier F node (LockerPasses F t) → TokenChecked F t :=
    fun ⟨_, upto, passes⟩ => (h.checked_of_lockerPasses (SpineUpTo.at_upto upTo at_ upto) passes).1
  have refute : StoresTokenWord F node t → TokenChecked F t → False :=
    fun st checked => unminted (checked node st)
  refine inv.of_agree ⟨fun k => PosmFrame.next_manager h.frame h.managerCoded c k, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine kept _ (hashSlot_lt _ _) fun st => ?_
    rcases stores.owner node st with ⟨inT, chk⟩ | ⟨-, chk⟩ | chk
    · exact refute (.inl st) (senderTC (.inl (List.mem_cons_of_mem _ inT)) chk)
    · exact refute (.inl st) (lockerTC chk.earlier)
    · exact unminted chk
  · refine kept _ (hashSlot_lt _ _) fun st => ?_
    rcases stores.approved node st with ⟨inA, chk⟩ | ⟨-, chk⟩ | ⟨sel, word, -, -⟩
    · exact refute (.inr (.inl st)) (senderTC (.inl inA) chk)
    · exact refute (.inr (.inl st)) (lockerTC chk.earlier)
    · exact h.notPermit ⟨sel, word⟩
  · refine kept _ (hashSlot_lt _ _) fun st => ?_
    rcases stores.subscriber node st with ⟨inS, chk⟩ | chk
    · exact refute (.inr (.inr (.inl st))) (senderTC (.inr inS) chk)
    · exact refute (.inr (.inr (.inl st))) (lockerTC chk)
  · refine kept _ (hashSlot_lt _ _) fun st => ?_
    rcases stores.info node st with ⟨inS, chk, -⟩ | ⟨-, chk⟩ | ⟨chk, -⟩
    · exact refute (.inr (.inr (.inr st))) (senderTC (.inr inS) chk)
    · exact refute (.inr (.inr (.inr st))) (lockerTC chk.earlier)
    · exact unminted chk
  · intro j lt
    exact kept _ (hashSlot_lt _ _) fun st => unfiled (stores.filed node j lt st)
  · intro a apart
    rcases PosmFrame.next_word h.frame h.posmCoded c (k := operatorSlot (Lp.owner read t) a)
        (hashSlot_lt _ _) with same | ⟨st, val⟩
    · exact .inl same
    · right
      rw [val]
      rcases (h.stores apart).operator node st with ⟨sel, sent, -⟩ | ⟨sel, w0, -, -, flag | cleared, -⟩
      · exact h.operator sent sel node a apart st
      · exact absurd ⟨sel, w0, flag⟩ h.notPermitForAll
      · exact cleared

end PosmStepHypsW

/-! ## 3. The rules in any frame of the scope -/

namespace ScopeFrame

variable {hist : History} {run : List Item} {read : World} {t : U256} {L : List Item}
  {F : Frame.Run.Node}

/-- **`halt`, in any frame of the scope**: the last instruction keeps the two contracts' storage
(a frame of either runs its code, which has no `SELFDESTRUCT`; any other frame runs as neither). -/
theorem haltInv (scope : ScopeFrame L F) {i : Nat} (c : HaltAt F i)
    (upTo : SpineUpTo (IntegrityInvIn hist run read t) F i) :
    ∀ e, c.out = .ok e → Frame.rawFinished c.out = true → IntegrityInvIn hist run read t e.state.world := by
  intro e out finished
  let node : Frame.Run.Node := ⟨c.r, c.out, .halt c.stepped⟩
  have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
  have inv : IntegrityInvIn hist run read t c.r.state.world := upTo i (Nat.le_refl i) node c.onSpine
  have ctx : c.r.context = F.start.context := spine_context F.run node member
  have posmSafe : c.r.context.recipient ≠ Posm.addr ∨ c.r.getOp ≠ some (.halt .selfdestruct) := by
    by_cases recipient : F.start.context.recipient = Posm.addr
    · exact .inr ((scope.posmFrame recipient).not_selfdestruct member)
    · exact .inl (by rw [ctx]; exact recipient)
  have mgrSafe : c.r.context.recipient ≠ manager ∨ c.r.getOp ≠ some (.halt .selfdestruct) := by
    by_cases mgr : F.start.context.recipient = manager
    · exact .inr (code_spine_safe (a := manager) (code := managerCode) scope.facts.entered.pc
        scope.facts.executes node member (by rw [ctx]; exact mgr)).1
    · exact .inl (by rw [ctx]; exact mgr)
  have posmS := c.storage_kept (protected_of_code (scope.posmCoded member)) posmSafe e out finished
  have mgrS := c.storage_kept (protected_of_code (scope.managerCoded member)) mgrSafe e out finished
  exact inv.of_sameBooks (.of_storage posmS mgrS)

end ScopeFrame

/-! ## 4. The hypotheses and the frames -/

/-- **What the carry assumes** of the items `L` lists: the filed-key carry's hypotheses; the
position exists at the reading; the two walk facts W1 and W2 and the request facts F1 and H-unlock;
the one conduct premise over `L` (`OwnersSideSendsNothing`, which includes integrity's signature
premise); no call from the zero address and the callers' hash premise; the manager's callback and
forwarding facts (C3a, H-fwd); and the hash premise for the manager's frames (C3b). It is
`CarryHyps` with `OwnersSideSendsNothing`, W1, W2, F1, H-unlock and H-fwd in place of `KeptBy` and
`NoPermitAccepted`, and without the filed words after each call, which no rule here reads. -/
structure CarryHypsW (hist : History) (run : List Item) (read : World) (t : U256) (L : List Item) : Prop
    extends FiledHyps hist run read t L where
  exists_ : Lp.owner read t ≠ 0
  w1 : PosmTokenEntriesName
  w2 : PosmRequestsName
  unlockEntry : PosmUnlockEntry
  unlockForwards : PosmUnlockForwards
  conduct : OwnersSideSendsNothing read t L
  noZero : NoCallFromZero L
  callers : CallersSlotsApartIn hist read t run L
  callsBack : ManagerCallsBackToUnlocker L
  forwards : ManagerForwardsTo L
  managerApart : ∀ F, Listed L F → ManagerFrame F → Frame.rawFinished F.exit = true → FrameSized F →
    PreApart (frameHashes F ++ namedPre F ++ (Lp.position read t).readPre)

/-- **The frames the carry examines**: frames of the scope that finish, entered by a call `L` lists
that succeeded; of the position manager, not entered with `multicall` when the manager sends them,
and, entered with `unlockCallback` by the manager, under a stranger's lock or with the callback
request of actions none of which is about `t`; of the manager, entered with `unlock` by the
position manager under a stranger's lock or with the `unlock` request of such actions, and no
`modifyLiquidity` of the position manager whose salt is `t`. Unlike `CarryFrm`, a frame of the
position manager may be sent by anyone. -/
structure CarryFrmW (hist : History) (run : List Item) (read : World) (t : U256) (L : List Item)
    (F : Frame.Run.Node) : Prop where
  scope : ScopeFrame L F
  finished : Frame.rawFinished F.exit = true
  own : ∃ made inside after, Item.call made inside after ∈ everywhere L ∧
    made.message.context = F.start.context ∧ succeeded made.result = true
  notMulticall : F.start.context.recipient = Posm.addr → senderOf F = manager →
    entrySelector F ≠ selector "multicall(bytes[])"
  callback : F.start.context.recipient = Posm.addr → entrySelector F = selCallbackEntry →
    senderOf F = manager →
      StrangerIn hist run read t (locker (nodeWorldN F)) ∨ CallbackOf t F.start.context.calldata
  unlockLock : F.start.context.recipient = manager → entrySelector F = selUnlockSent →
    senderOf F = Posm.addr →
      StrangerIn hist run read t (locker (nodeWorldN F)) ∨ UnlockOf t F.start.context.calldata
  notLiquidity : F.start.context.recipient = manager → senderOf F = Posm.addr →
    entrySelector F = selModifyLiquidity → calldataWord F.start.context.calldata 8 ≠ t.toNat

namespace CarryFrmW

variable {hist : History} {run : List Item} {read : World} {t : U256} {L : List Item}
  {F : Frame.Run.Node}

theorem managerCodedStart (frm : CarryFrmW hist run read t L F) :
    (F.start.state.world.state.get manager).code.size ≠ 0 := by
  change (F.start.state.world.state.getCode manager).size ≠ 0
  rw [frm.scope.facts.stored]
  exact managerCode_size_ne

/-- The call that entered a frame of the position manager, with its conduct facts. -/
theorem ownPosm (frm : CarryFrmW hist run read t L F) (recipient : F.start.context.recipient = Posm.addr) :
    ∃ made inside after, Item.call made inside after ∈ everywhere L ∧
      made.message.context = F.start.context ∧ succeeded made.result = true ∧
      Lp.RunsPosm made.message.context ∧ sentBy made = senderOf F := by
  obtain ⟨made, inside, after, mem, ctx, ok⟩ := frm.own
  refine ⟨made, inside, after, mem, ctx, ok, ?_, ?_⟩
  · rw [ctx]
    exact ⟨recipient, (frm.scope.posmFrame recipient).code⟩
  · unfold sentBy senderOf
    rw [ctx]

/-- A frame of the position manager sent by an account that may not act at the reading is sent by
a stranger. -/
theorem stranger (h : CarryHypsW hist run read t L) (frm : CarryFrmW hist run read t L F)
    (recipient : F.start.context.recipient = Posm.addr) (notMay : ¬ Lp.ApprovedOrOwner read (senderOf F) t) :
    StrangerIn hist run read t (senderOf F) := by
  obtain ⟨made, inside, after, mem, -, -, runs, sender⟩ := frm.ownPosm recipient
  refine ⟨?_, ?_, notMay⟩
  · rw [← sender]
    exact h.noZero made inside after mem runs
  · rw [← sender]
    exact h.callers made inside after mem runs

/-- **A frame of the position manager sent by the owner's side is entered with data that does not
name `t`** (the conduct premise, part 1). -/
theorem notNames (h : CarryHypsW hist run read t L) (frm : CarryFrmW hist run read t L F)
    (recipient : F.start.context.recipient = Posm.addr) (may : Lp.ApprovedOrOwner read (senderOf F) t) :
    ¬ NamesPosition t F.start.context.calldata := by
  obtain ⟨made, inside, after, mem, ctx, ok, runs, sender⟩ := frm.ownPosm recipient
  have quiet := (h.conduct made inside after mem runs).1 ok (by rw [sender]; exact may)
  rw [ctx] at quiet
  exact quiet

/-- **A frame of the position manager sent by the owner sets no operator** (the conduct premise,
part 2). -/
theorem notSetsOperator (h : CarryHypsW hist run read t L) (frm : CarryFrmW hist run read t L F)
    (recipient : F.start.context.recipient = Posm.addr) (sent : senderOf F = Lp.owner read t) :
    ¬ SetsOperator F.start.context.calldata := by
  obtain ⟨made, inside, after, mem, ctx, ok, runs, sender⟩ := frm.ownPosm recipient
  have quiet := (h.conduct made inside after mem runs).2.1 ok (by rw [sender]; exact sent)
  rw [ctx] at quiet
  exact quiet

/-- **A frame of the position manager the carry examines meets the step rule's hypotheses.** For
an account that may act at the reading, the guards come from W1 (ERC-721 entries, whose data does
not name `t`), W2 (a request, whose data is then the plain request of actions not about `t`), and
the conduct premise's operator part; for any other account they are integrity's own. -/
theorem posmHyps (h : CarryHypsW hist run read t L) (frm : CarryFrmW hist run read t L F)
    (recipient : F.start.context.recipient = Posm.addr) : PosmStepHypsW hist run read t F := by
  obtain ⟨made, inside, after, mem, ctx, ok, runs, sender⟩ := frm.ownPosm recipient
  have frame := frm.scope.posmFrame recipient
  have static := allStaticProtectedKept F
  have sized := frm.scope.facts.frameSized_core
  have notPermits := notPermits_of_not_accepted ctx runs ok (h.conduct made inside after mem runs).2.2
  have apartF := h.posmApart F frm.scope.listed frame
  have apartO := apartF _ h.ownerApart
  have w2 : ∀ entry acts, (F.start.context.calldata = actionsRequest entry acts ∨
      F.start.context.calldata = callbackRequest acts) → F.start.context.calldata.length < 2 ^ 32 →
      (∀ act ∈ acts, ¬ act.About t) → TokenChecked F t ∧ LiquidityChecked F t := by
    intro entry acts eq len none
    have req := h.w2 F frame static sized entry acts t eq len none read (Lp.owner read t) apartO
    exact ⟨req.1, req.2⟩
  have requestChecked : (entrySelector F = selModifyLiquidities ∨
      entrySelector F = selModifyLiquiditiesWithoutUnlock) → Lp.ApprovedOrOwner read (senderOf F) t →
      TokenChecked F t ∧ LiquidityChecked F t := by
    intro sel may
    obtain ⟨entry, acts, eq, len, none⟩ := request_of_not_names (frm.notNames h recipient may) sel
    exact w2 entry acts (.inl eq) len none
  refine ⟨h.rules F, frame, static, sized, apartF, h.exists_, h.keyFiled, h.ownerApart, notPermits.1,
    notPermits.2, ?_, ⟨?_, ?_⟩, ?_,
    lockKept_of_callsRestoreBy frm.scope.posmCodedStart (scope_lock h.rules h.runs F frm.scope).2.1,
    frm.scope.posmCodedStart, frm.managerCodedStart⟩
  · intro sel
    by_cases may : Lp.ApprovedOrOwner read (senderOf F) t
    · right
      intro w st
      have inRows : entrySelector F ∈ rowB2a ++ rowB2c ++ rowB2d :=
        approval_subscription_mem_rows _ (sel.elim (fun m => List.mem_append_left _ m) (fun m => List.mem_append_right _ m))
      exact absurd ((h.w1 F frame static sized read t (Lp.owner read t) apartO).1 inRows w st)
        (frm.notNames h recipient may)
    · exact .inl (frm.stranger h recipient may)
  · intro sel
    by_cases may : Lp.ApprovedOrOwner read (senderOf F) t
    · exact .inr (requestChecked (.inr sel) may)
    · exact .inl (frm.stranger h recipient may)
  · intro sel mgr
    rcases frm.callback recipient sel mgr with stranger | ⟨acts, eq, len, none⟩
    · exact .inl stranger
    · exact .inr (w2 .withoutUnlock acts (.inr eq) len none)
  · intro sent sel w a apart st
    rcases (h.w1 F frame static sized read t a (apartF a apart)).2 sel w st with cleared | sets
    · exact cleared
    · exact absurd sets (frm.notSetsOperator h recipient sent)

/-- **`next`, in a frame not of the position manager** (as `CarryFrm.next_other`): the position
manager's words are kept; of the manager's words, a store to the reading's position record would
be a `modifyLiquidity` of the position manager for `t` (C3b), which the frame is not. -/
theorem next_other (h : CarryHypsW hist run read t L) (frm : CarryFrmW hist run read t L F)
    (recipient : F.start.context.recipient ≠ Posm.addr) {i : Nat} (c : NextAt F i)
    (upTo : SpineUpTo (IntegrityInvIn hist run read t) F i) :
    IntegrityInvIn hist run read t c.state.world := by
  let node : Frame.Run.Node := ⟨c.r, c.out, .next c.stepped c.rest⟩
  have at_ : (Frame.Run.spine F.run)[i]? = some node := c.onSpine
  have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? at_
  have inv : IntegrityInvIn hist run read t c.r.state.world := upTo i (Nat.le_refl i) node at_
  have ctx : c.r.context = F.start.context := spine_context F.run node member
  refine inv.of_positionWords
    (c.sload_other (frm.scope.posmCoded member) (by rw [ctx]; exact recipient)) fun j lt => ?_
  by_cases mgr : F.start.context.recipient = manager
  · by_cases hs : c.r.context.code.getOp c.r.pc = some (.next (.plain .sstore)) ∧
        c.r.state.stack.headD 0 = (hashSlot (positionPre (Lp.position read t)) j).toU256
    · exfalso
      have isStore : Blanc.Lift.IsSStoreNode node := ⟨hs.1, _, _, rfl⟩
      have key : (Blanc.Lift.SStoreKey node).toNat = hashSlot (positionPre (Lp.position read t)) j := by
        have key' : Blanc.Lift.SStoreKey node = (hashSlot (positionPre (Lp.position read t)) j).toU256 :=
          hs.2
        rw [key']
        exact U256.toNat_toU256_of_lt (Nat.mod_lt _ (by decide))
      have frame : ManagerFrame F := ⟨beq_iff_eq.mpr mgr, frm.scope.facts.executes mgr,
        frm.scope.facts.entered, frm.scope.facts.noStateGas⟩
      have sized := frm.scope.facts.frameSized_core
      obtain ⟨caller, sel, salt⟩ := positionStore_byPosm frame frm.finished sized member isStore lt key
        (h.managerApart F frm.scope.listed frame frm.finished sized)
      apply frm.notLiquidity mgr caller sel
      rw [← Blanc.Lift.UniswapV4.PoolManager.calldataWord_eq]
      exact congrArg U256.toNat salt
    · unfold sload
      exact congrArg U256.toNat (Blanc.Lift.next_sload_eq (.inl (frm.scope.managerCoded member))
        c.stepped fun op _ eq => hs ⟨op, eq⟩)
  · exact c.sload_other (frm.scope.managerCoded member) (by rw [ctx]; exact mgr) _

/-- **`descend`**: the child of a kept call is a frame the carry examines. As
`CarryFrm.descend`, but a child of the position manager may be sent by anyone, and a lock held by
the owner's side is followed by the request it serves: a frame of the position manager sent by
the owner's side that calls the manager's `unlock` runs `modifyLiquidities` (F1) of actions not
about `t` (the conduct premise), so it sends their `unlock` request (H-unlock), which the manager
forwards to the callback (H-fwd); and its `modifyLiquidity` call with salt `t` is after a failing
check (W2, or the stranger's failing check). -/
theorem descend (h : CarryHypsW hist run read t L) (frm : CarryFrmW hist run read t L F) {i : Nat}
    (c : RanAt F i) (upTo : SpineUpTo (IntegrityInvIn hist run read t) F i)
    (kept : succeeded c.made.result = true) : CarryFrmW hist run read t L c.childNode := by
  have member := c.node_mem
  have ctxChild : c.cr.context = c.f.message.context := Frame.enter_run_context c.entered
  have ctxP : c.r.context = F.start.context := spine_context F.run c.node member
  have scopeC := frm.scope.child h.runs c kept
  have noGas : c.r.context.block.rules.stateGas = none := by
    rw [ctxP]
    exact frm.scope.facts.noStateGas
  obtain ⟨op, hop, route⟩ := step_spawn_callerRoute c.stepped noGas
  rw [ctxP] at route
  have senderC : senderOf c.childNode = c.f.message.context.caller := by
    change c.cr.context.caller = _
    rw [ctxChild]
  have recipientC : c.childNode.start.context.recipient = c.f.message.context.recipient := by
    change c.cr.context.recipient = _
    rw [ctxChild]
  have selC : entrySelector c.childNode = calldataSelector c.f.message.context.calldata := by
    change calldataSelector c.cr.context.calldata = _
    rw [ctxChild]
  have cdC : c.childNode.start.context.calldata = c.f.message.context.calldata := by
    change c.cr.context.calldata = _
    rw [ctxChild]
  have lockEntry : locker (nodeWorldN c.childNode) = locker (nodeWorldN c.node) := by
    unfold locker nodeWorldN
    exact congrArg wordAddr ((callRan_entry_words (n := c.node) rfl (frm.scope.posmCoded member)).2.1 _)
  have delegateMulticall : op = .delegatecall → F.start.context.recipient = Posm.addr →
      entrySelector F = selector "multicall(bytes[])" := by
    intro hd recipient
    subst hd
    exact (Blanc.Lift.UniswapV4.PositionManager.DelegateSite.delegatecall_entrySelector
      (frm.scope.posmFrame recipient).code frm.scope.facts.entered.pc frm.scope.facts.entered.stack
      member hop).2
  have delegateManager : op = .delegatecall → F.start.context.recipient ≠ manager := by
    intro hd mgr
    subst hd
    exact (code_spine_safe (a := manager) (code := managerCode) frm.scope.facts.entered.pc
      frm.scope.facts.executes c.node member (by change c.r.context.recipient = manager; rw [ctxP]; exact mgr)).2.1 hop
  have managerParent : c.f.message.context.recipient = Posm.addr →
      c.f.message.context.caller = manager → F.start.context.recipient = manager := by
    intro recipient sender
    rcases route with callerEq | ⟨hd, callerEq, recipEq⟩
    · rw [← callerEq]
      exact sender
    · have posm : F.start.context.recipient = Posm.addr := recipEq.symm.trans recipient
      exact absurd (delegateMulticall hd posm) (frm.notMulticall posm (callerEq.symm.trans sender))
  have posmParent : c.f.message.context.recipient = manager →
      c.f.message.context.caller = Posm.addr → F.start.context.recipient = Posm.addr := by
    intro recipient sender
    rcases route with callerEq | ⟨hd, -, recipEq⟩
    · rw [← callerEq]
      exact sender
    · exact absurd (recipEq.symm.trans recipient) (delegateManager hd)
  refine ⟨scopeC, Frame.finished_of_settlementCommits ((succeeded_bind_settle c.f c.raw).symm.trans kept),
    ⟨c.made, _, _, frm.scope.item_mem c, ctxChild.symm, kept⟩, ?_, ?_, ?_, ?_⟩
  · intro recipient sender
    rw [recipientC] at recipient
    rw [senderC] at sender
    have mgr := managerParent recipient sender
    rw [selC]
    have ne := Blanc.Lift.UniswapV4.PoolManager.managerFrame_spawn_ne_multicall
      (frm.scope.facts.executes mgr) frm.scope.facts.entered.pc frm.scope.facts.noStateGas
      (entryFacts_spine_memPotential frm.scope.facts) member c.nodeSpawn
    exact ne
  · intro recipient sel sender
    rw [recipientC] at recipient
    rw [senderC] at sender
    rw [selC] at sel
    have mgr := managerParent recipient sender
    have mgrCode := frm.scope.facts.executes mgr
    obtain ⟨unlockSel, recipEq⟩ := h.callsBack c.made _ _ (frm.scope.item_mem c) c.r.context rfl
      (by rw [ctxP]; exact mgr) (by rw [ctxP]; exact mgrCode) sel
    rw [ctxP] at unlockSel recipEq
    rcases frm.unlockLock mgr unlockSel (recipEq.symm.trans recipient) with stranger | ⟨acts, eq, len, none⟩
    · left
      have keptLock := (scope_lock h.rules h.runs F frm.scope).2.2 (by rw [mgr]; exact CarryFrm.manager_ne_posm)
        c.node member
      rw [lockEntry]
      unfold locker nodeWorldN at stranger ⊢
      rw [keptLock]
      exact stranger
    · right
      have fwd := (h.forwards c.made _ _ (frm.scope.item_mem c) c.r.context rfl (by rw [ctxP]; exact mgr)
        (by rw [ctxP]; exact mgrCode)).1 acts (by rw [ctxP]; exact eq) sel
      change c.f.message.context.calldata = callbackRequest acts at fwd
      rw [cdC, fwd]
      exact ⟨acts, rfl, len, none⟩
  · intro recipient sel sender
    rw [recipientC] at recipient
    rw [senderC] at sender
    rw [selC] at sel
    have posm := posmParent recipient sender
    have hyps := frm.posmHyps h posm
    have shape := (h.rules F hyps.frame hyps.static hyps.sized).1
    have lockEq : locker (nodeWorldN c.childNode) = senderOf F := by
      rw [lockEntry, shape.unlockCalls c.node _ member c.nodeSpawn recipient sel]
    by_cases may : Lp.ApprovedOrOwner read (senderOf F) t
    · right
      have entryML : entrySelector F = selModifyLiquidities :=
        h.unlockEntry F hyps.frame hyps.static hyps.sized c.node _ member c.nodeSpawn recipient sel
      obtain ⟨entry, acts, eq, len, none⟩ := request_of_not_names (frm.notNames h posm may) (.inl entryML)
      cases entry with
      | withoutUnlock =>
        exfalso
        unfold entrySelector at entryML
        rw [eq, actionsRequest_withoutUnlock_selector] at entryML
        exact absurd entryML (by decide +kernel)
      | unlocking deadline =>
        have fw := h.unlockForwards F hyps.frame hyps.static hyps.sized deadline acts eq c.node _ member
          c.nodeSpawn recipient sel
        rw [eq] at len
        rw [cdC]
        exact ⟨acts, fw, Nat.lt_trans (callbackRequest_length_lt deadline acts) len, none⟩
    · left
      rw [lockEq]
      exact frm.stranger h posm may
  · intro recipient sender sel word
    rw [recipientC] at recipient
    rw [senderC] at sender
    rw [selC] at sel
    have posm := posmParent recipient sender
    have hyps := frm.posmHyps h posm
    have shape := (h.rules F hyps.frame hyps.static hyps.sized).1
    have word' : calldataWord c.f.message.context.calldata 8 = t.toNat := by
      rw [cdC] at word
      exact word
    have unminted : ¬ CheckedBefore F c.node (Unminted t) :=
      SpineUpTo.not_checkedBefore upTo c.onSpine fun _ inv => inv.not_unminted h.exists_
    rcases shape.liquidityCalls t c.node _ member c.nodeSpawn recipient sel word' with
      ⟨_, upto, _, passes⟩ | chk
    · exact unminted ((hyps.checked_of_lockerPasses (SpineUpTo.at_upto upTo c.onSpine upto) passes).2 c.node _ member
        c.nodeSpawn recipient sel word')
    · exact unminted chk

end CarryFrmW

/-! ## 5. The carry -/

/-- **What the carry observes of a call**: the invariant holds where it starts and where its
caller resumes. -/
def IntegritySeenW (hist : History) (run : List Item) (read : World) (t : U256) : Item → Prop
  | .call made _ after => IntegrityInvIn hist run read t made.start ∧ IntegrityInvIn hist run read t after
  | .step _ => True

/-- **The integrity carry over the owner's side's calls**: the `SpineCarry` rules for
`IntegrityInvIn` over the frames `CarryFrmW` admits, jumping no call. With `SpineCarry.frame`: in
such a frame entered where the invariant holds, it holds at every node and at the finished exit,
and at the start and the end of every call of what the frame did. -/
theorem integrityCarryW {hist : History} {run : List Item} {read : World} {t : U256} {L : List Item}
    (h : CarryHypsW hist run read t L) :
    SpineCarry (CarryFrmW hist run read t L) (fun _ => False) (IntegrityInvIn hist run read t)
      (IntegritySeenW hist run read t) where
  instruction := fun _ _ _ => trivial
  next := by
    intro F i c frm upTo
    by_cases recipient : F.start.context.recipient = Posm.addr
    · exact (frm.posmHyps h recipient).next c upTo
    · exact frm.next_other h recipient c upTo
  halt := fun c frm upTo => frm.scope.haltInv c upTo
  callDone := by
    intro F i c frm upTo
    have r := frm.scope.callDone c upTo
    refine ⟨r.1, ?_⟩
    let node : Frame.Run.Node := ⟨c.r, c.out, .callDone c.stepped c.entered c.returned c.rest⟩
    have inv : IntegrityInvIn hist run read t c.r.state.world := upTo i (Nat.le_refl i) node c.onSpine
    have same : SameBooks c.r.state.world c.f.enteredWorld :=
      ⟨callDone_entry_words (a := Posm.addr) (n := node) rfl,
        callDone_entry_words (a := manager) (n := node) rfl⟩
    unfold DoneAt.item
    exact ⟨inv.of_sameBooks same, r.1⟩
  enter := fun c frm upTo => frm.scope.enter c upTo
  rollback := fun c _ upTo failed => integrityInvIn_rollback c upTo failed
  jumped := fun _ _ jump => jump.elim
  descend := fun c frm upTo _ kept _ => frm.descend h c upTo kept
  returned := fun c frm _ kept _ exits => frm.scope.returned c kept exits
  callSeen := by
    intro F i c _ _ entry after
    unfold RanAt.item
    exact ⟨entry, after⟩

/-! ## 6. What the carry gives -/

/-- Position `t` the same in two worlds, each the same as in a third. -/
theorem SamePosition.of_common {t : U256} {base a b : World} (sa : SamePosition t base a)
    (sb : SamePosition t base b) : SamePosition t a b := by
  obtain ⟨o1, p1, l1, f1, h1, s1, i1⟩ := sa
  obtain ⟨o2, p2, l2, f2, h2, s2, i2⟩ := sb
  exact ⟨o2.trans o1.symm, p2.trans p1.symm, l2.trans l1.symm, fun side => (f2 side).trans (f1 side).symm,
    h2.trans h1.symm, s2.trans s1.symm, i2.trans i1.symm⟩

/-- **The carry, on one frame**: in a frame the carry examines, entered where the invariant holds,
the invariant holds at its finished exit and where each call of what it did starts and ends. -/
theorem integrityCarryW_frame {hist : History} {run : List Item} {read : World} {t : U256} {L : List Item}
    (h : CarryHypsW hist run read t L) (G : Frame.Run.Node) (frm : CarryFrmW hist run read t L G)
    (start : IntegrityInvIn hist run read t G.start.state.world) :
    (∀ e, G.exit = .ok e → IntegrityInvIn hist run read t e.state.world) ∧
      ∀ made inside after, Item.call made inside after ∈ everywhere (did G.run) →
        IntegrityInvIn hist run read t made.start ∧ IntegrityInvIn hist run read t after := by
  obtain ⟨-, exits, seen⟩ := (integrityCarryW h).frame G frm start
  exact ⟨fun e exitEq => exits e exitEq frm.finished, fun made inside after member => seen _ member⟩

/-- **The relativised `KeptBy`**: what the integrity carry's `jumped` rule concludes of a call of
an account that may act at the reading, taken only where the call starts with the invariant. -/
def KeptByFrom (hist : History) (run : List Item) (read : World) (t : U256) (L : List Item) : Prop :=
  ∀ made inside after, Item.call made inside after ∈ everywhere L → IntegrityJumped read t made →
    IntegrityInvIn hist run read t made.start →
    IntegrityInvIn hist run read t after ∧ ∀ x ∈ everywhere inside, IntegritySeenIn hist run read t x

/-- **The carry gives the relativised `KeptBy` over what a frame did**, for every call, whoever
sends it. -/
theorem keptByFrom_of_carryW {hist : History} {run : List Item} {read : World} {t : U256} {L : List Item}
    (h : CarryHypsW hist run read t L) (G : Frame.Run.Node) (frm : CarryFrmW hist run read t L G)
    (start : IntegrityInvIn hist run read t G.start.state.world) :
    KeptByFrom hist run read t (did G.run) := by
  have seen := (integrityCarryW_frame h G frm start).2
  intro made inside after member _ _
  refine ⟨(seen made inside after member).2, fun x inner => ?_⟩
  rcases x with b | ⟨m, i, a⟩
  · trivial
  · exact IntegrityInvIn.seen (seen m i a (everywhere_inside _ member _ inner)).1 i a

/-- **Nobody new may act where a call of what the frame did starts.** -/
theorem nobodyNewIn_of_carryW {hist : History} {run : List Item} {read : World} {t : U256} {L : List Item}
    (h : CarryHypsW hist run read t L) (G : Frame.Run.Node) (frm : CarryFrmW hist run read t L G)
    (start : IntegrityInvIn hist run read t G.start.state.world) :
    NobodyNewIn hist read t run (did G.run) :=
  fun made inside after member account apart may =>
    ((integrityCarryW_frame h G frm start).2 made inside after member).1.1.2.2 account apart may

/-- **Every call of what the frame did leaves the position the same**, whoever sends it. -/
theorem leftTheSame_of_carryW {hist : History} {run : List Item} {read : World} {t : U256} {L : List Item}
    (h : CarryHypsW hist run read t L) (G : Frame.Run.Node) (frm : CarryFrmW hist run read t L G)
    (start : IntegrityInvIn hist run read t G.start.state.world) :
    LeftTheSame t (did G.run) := by
  intro made inside after member _ _
  obtain ⟨atStart, atEnd⟩ := (integrityCarryW_frame h G frm start).2 made inside after member
  exact SamePosition.of_common atStart.1.1 atEnd.1.1

/-! ## 7. The crossing rule for the request carry, under the conduct premise -/

/-- **What the span gives of an outside call's inside, under the conduct premise**: the owner's
side sends nothing about the position (`OwnersSideSendsNothing`, which includes integrity's
signature premise), the callers' slots are apart, and no call to the position manager comes from
the zero address. It is `OutPrem` with the conduct premise in place of `KeptBy` and
`NoPermitAccepted`. -/
def OutPremW (hist : History) (read : World) (t : U256) (run : List Item) (c : CallMade) : Prop :=
  OwnersSideSendsNothing read t c.inside ∧ CallersSlotsApartIn hist read t run c.inside ∧
    NoCallFromZero c.inside

/-- **The carry's hypotheses and frame at an outside call's child, under the conduct premise**:
the filed-key carry's hypotheses and those of this file's carry hold with the child's start `s` for
the reading, over the call's own item; `Wk` at `s` makes the words they watch the reading's and
turns the conduct premise about the accounts that may act at the reading into the same about those
that may act at `s` (kept apart). -/
theorem outsideCarryW {hist : History} {run : List Item} {read : World} {t : U256}
    (rules : PosmFrameRules) (w1 : PosmTokenEntriesName) (w2 : PosmRequestsName)
    (unlockEntry : PosmUnlockEntry) (unlockForwards : PosmUnlockForwards)
    (codeRuns : PosmCodeRunsIn run) (callsBack : ManagerCallsBackToUnlocker run)
    (forwards : ManagerForwardsTo run) (exists_ : Lp.owner read t ≠ 0) (keyFiled : KeyFiled read t)
    (ownerApart : PosmSlotsApart hist read t (Lp.owner read t) run)
    (mgrApart : ManagerSlotsApart hist read t run)
    (G : Frame.Run.Node) (made : Call) (after : World) (facts : FrameEntryFacts G)
    (stored : G.start.state.world.state.getCode Posm.addr = Posm.code)
    (ctx : made.message.context = G.start.context) (out : ¬ Lp.Ours G.start.context)
    (finished : Frame.rawFinished G.exit = true) (ok : succeeded made.result = true)
    (listed : Item.call made (did G.run) after ∈ everywhere run)
    (prem : OutPremW hist read t run ⟨made, did G.run, after⟩) (wk : Wk hist run read t G.start.state.world) :
    ∃ L, CarryHypsW hist run G.start.state.world t L ∧ CarryFrmW hist run G.start.state.world t L G := by
  obtain ⟨quiet, callers, noZero⟩ := prem
  have within : ∀ x ∈ everywhere (did G.run), x ∈ everywhere run := everywhere_inside run listed
  have notPosm : ¬ Lp.RunsPosm made.message.context := fun h => out (by rw [← ctx]; exact .inr h)
  have posmExec : G.start.context.recipient = Posm.addr → G.start.context.code = Posm.code := by
    intro recipient
    rw [← ctx] at recipient ⊢
    exact codeRuns made _ after listed recipient
  have notPosmG : G.start.context.recipient ≠ Posm.addr := fun recipient =>
    out (.inr ⟨recipient, posmExec recipient⟩)
  have notMgrG : G.start.context.recipient ≠ manager := fun recipient =>
    out (.inl ⟨recipient, facts.executes recipient⟩)
  obtain ⟨e, exitEq⟩ : ∃ e, G.exit = .ok e := by
    rcases G with ⟨r, exit, nrun⟩
    rcases exit with _ | e
    · cases finished
    · exact ⟨e, rfl⟩
  let L : List Item := [Item.call made (did G.run) e.state.world]
  have inL : ∀ x ∈ everywhere L, x = Item.call made (did G.run) e.state.world ∨ x ∈ everywhere (did G.run) :=
    fun _ member => mem_everywhere_single_call.mp member
  have listedL : Listed L G := fun x seen => mem_everywhere_single_call.mpr (.inr seen)
  have scope : ScopeFrame L G := ⟨facts, stored, posmExec, listedL⟩
  have runsL : PosmCodeRunsIn L := by
    intro m i a member recipient
    rcases inL _ member with h | h
    · cases h
      exact codeRuns made _ after listed recipient
    · exact codeRuns m i a (within _ h) recipient
  have hashSeen : ∀ F, Listed L F → HashStepsSeen F run := by
    intro F listedF n inSpine hashing
    rcases inL _ (listedF _ (mem_everywhere (spine_step_mem_did F.run n inSpine))) with h | h
    · cases h
    · exact within _ h
  have filedHyps : FiledHyps hist run G.start.state.world t L :=
    ⟨rules, runsL, wk.keyFiled keyFiled, by rw [wk.1]; exact (wk.slotsApart_iff _ run).mpr ownerApart,
      fun F listedF frame _ apartA => frame.preApart_of_seen apartA (.inr (hashSeen F listedF))⟩
  have carryHyps : CarryHypsW hist run G.start.state.world t L :=
    { filedHyps with
      exists_ := by rw [wk.1]; exact exists_
      w1 := w1
      w2 := w2
      unlockEntry := unlockEntry
      unlockForwards := unlockForwards
      conduct := by
        intro m i a member runs
        rcases inL _ member with h | h
        · cases h
          exact absurd runs notPosm
        · have q := quiet m i a h runs
          refine ⟨fun ok may => q.1 ok (wk.2.2.2 _ (callers m i a h runs) may), fun ok sent => ?_, ?_⟩
          · exact q.2.1 ok (sent.trans wk.1)
          · have owner : Lp.ownerAt G.start.state.world.state t = Lp.ownerAt read.state t := wk.1
            rw [owner]
            exact q.2.2
      noZero := by
        intro m i a member runs
        rcases inL _ member with h | h
        · cases h
          exact absurd runs notPosm
        · exact noZero m i a h runs
      callers := by
        intro m i a member runs
        rcases inL _ member with h | h
        · cases h
          exact absurd runs notPosm
        · exact (wk.slotsApart_iff _ run).mpr (callers m i a h runs)
      callsBack := by
        intro m i a member
        rcases inL _ member with h | h
        · cases h
          exact callsBack made _ after listed
        · exact callsBack m i a (within _ h)
      forwards := by
        intro m i a member
        rcases inL _ member with h | h
        · cases h
          exact forwards made _ after listed
        · exact forwards m i a (within _ h)
      managerApart := fun F listedF frame finishedF sized => by
        rw [wk.position_eq]
        exact managerApart_of_hashed mgrApart frame finishedF sized fun b own => List.mem_append_right _
          (ownHashes_mem_hashedBy frame.runsAs (hashSeen F listedF) b own) }
  have frm : CarryFrmW hist run G.start.state.world t L G :=
    ⟨scope, finished, ⟨made, _, _, mem_everywhere_single_call.mpr (.inl rfl), ctx, ok⟩,
      fun recipient => absurd recipient notPosmG, fun recipient => absurd recipient notPosmG,
      fun recipient => absurd recipient notMgrG, fun recipient => absurd recipient notMgrG⟩
  exact ⟨L, carryHyps, frm⟩

/-- **The crossing rule under the conduct premise** (`OutsideCrossF`, for `OutPremW`): as
`outsideCross`, the filed-key carry and then the carry of this file run with the call's start `s`
for the reading; `Wk` at `s` makes the words they watch the reading's, turns the conduct premise
about the accounts that may act at the reading into the same about those that may act at `s`
(kept apart), and brings the conclusions back. -/
theorem outsideCrossW {hist : History} {run : List Item} {read : World} {t : U256}
    (rules : PosmFrameRules) (w1 : PosmTokenEntriesName) (w2 : PosmRequestsName)
    (unlockEntry : PosmUnlockEntry) (unlockForwards : PosmUnlockForwards)
    (codeRuns : PosmCodeRunsIn run) (callsBack : ManagerCallsBackToUnlocker run)
    (forwards : ManagerForwardsTo run) (exists_ : Lp.owner read t ≠ 0) (keyFiled : KeyFiled read t)
    (ownerApart : PosmSlotsApart hist read t (Lp.owner read t) run)
    (mgrApart : ManagerSlotsApart hist read t run) :
    OutsideCrossF hist run read t (OutPremW hist read t run) := by
  intro G made after facts stored ctx start out finished ok listed prem wk
  obtain ⟨L, carryHyps, frm⟩ := outsideCarryW rules w1 w2 unlockEntry unlockForwards codeRuns callsBack
    forwards exists_ keyFiled ownerApart mgrApart G made after facts stored ctx out finished ok listed prem wk
  have inv0 : IntegrityInvIn hist run G.start.state.world t G.start.state.world :=
    ⟨keptAtIn_read hist run _ t, fun _ _ => rfl⟩
  obtain ⟨exits, seen⟩ := integrityCarryW_frame carryHyps G frm inv0
  refine ⟨exits, fun m i a member account apart may => ?_, fun m i a member _ _ => ?_⟩
  · exact wk.seen_of_rebased (IntegrityInvIn.seen (seen m i a member).1 i a) account apart may
  · obtain ⟨atStart, atEnd⟩ := seen m i a member
    exact SamePosition.of_common atStart.1.1 atEnd.1.1

end Blanc.V4.Proof

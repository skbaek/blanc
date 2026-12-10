import Blanc.Chain.TransientRestored
import Blanc.Chain.CodePersists
import Blanc.Chain.CodeKeeps
import Blanc.Chain.WordsHistoryMessage
import Blanc.Lift.SpineStorage
import Blanc.Lift.CodeStarts
import Blanc.Lift.UniswapV4.PositionManager.CallSites
import Blanc.Lift.UniswapV4.PoolManager.SwapStoreOrigin
import Blanc.Uniswap.V4.Proof.IntegrityInv

/-!
# The Posm per-step rule of the integrity carry (C2, unit U3)

Goal `blanc-uniswap-line-v1`, C2 unit U3. The `SpineCarry` rules (`Chain/SpineCarry.lean`) for
`Inv := IntegrityInvIn hist run read t` and `Seen := IntegritySeenIn hist run read t` (over the hash
premise's `run`; `IntegrityInv` and `IntegritySeen` are the `[]` instances), for a frame `F` running
the position manager's code under `PosmStepHyps hist run read t F`: `instruction`, `next`, `halt`,
`callDone` and `enter` (`PosmStepHyps.*`); `rollback` and `callSeen` hold of any frame
(`integrityInv_rollback`, `integritySeen_ran`). The `jumped` rule is not here: it waits on the
user's decision on design finding F1 (U0's STOP). `descend` and `returned` are the block carry's
(U4).

**`next`** refutes every disjunct of `PosmFrameStores` at a store to a watched word: the sender's
check (`SenderPasses`) and the locker's (`LockerPasses`, by `LockerIs` case 1 or 2) fail for a
stranger where the invariant holds (`IntegrityInv.not_passes`), at the check's node `g`, an
earlier node of the spine (`Upto.index`); the minting check fails because the position exists
(`not_unminted`), the filing check because its key is filed (`not_unfiled`); the permits are
excluded by the frame being no accepted permit (`notPermits_of_not_accepted`);
`setApprovalForAll` is by the owner, no stranger (`owner_not_stranger`); a `permitForAll` with a
clear flag stores a word that makes nobody an operator, which the invariant allows
(`WatchedAgree.operator`). Every other word is kept (`next_sload_eq`, `sstoreNode_post_world`), so
the invariant moves by `IntegrityInv.of_agree`.

**`halt`**: the position manager's code has no `SELFDESTRUCT` at an instruction start
(`posm_code_noSelfdestruct`, a kernel check), so a finished exit keeps the world's state.
**The lock**: `LockKept` is a hypothesis (`PosmStepHyps.lockKept`), address-level; the carry
gives it by `transient_restored_scoped`, or from a full-word `CallsRestore` by
`lockKept_of_callsRestore`.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

private theorem hashSlot_lt (pre : Bytes) (j : Nat) : hashSlot pre j < 2 ^ 256 := Nat.mod_lt _ (by decide)

private theorem hashSlot_add (pre : Bytes) (j : Nat) : (hashSlot pre 0 + j) % 2 ^ 256 = hashSlot pre j := by
  unfold hashSlot
  rw [Nat.add_zero, Nat.mod_add_mod]

/-- **A spine index helper**: a node `g` at or before `w` on `F`'s spine is at an index at most
`w`'s. -/
theorem Upto.index {F g w : Frame.Run.Node} {i : Nat} (upto : Upto F g w)
    (at_ : (Frame.Run.spine F.run)[i]? = some w) :
    ∃ j ≤ i, (Frame.Run.spine F.run)[j]? = some g := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp upto.1
  obtain ⟨j', le, hj'⟩ := mem_spine_drop F.run hj upto.2
  exact ⟨j, (spine_index_unique F.run hj' at_) ▸ le, hj⟩

/-! ## The words the invariant reads -/

/-- **Two worlds agree on what the invariant reads**, with `w` the earlier: the manager's storage,
the owner, approval, subscriber and record words of `t`, the three words of the key filed under
the reading's id bits, and, for every account whose operator word is kept apart, its operator word
for the reading's owner, unless that word in `w'` makes it no operator. -/
structure WatchedAgree (hist : History) (run : List Item) (read : World) (t : U256) (w w' : World) :
    Prop where
  manager : ∀ k, sload manager w' k = sload manager w k
  owner : sload Posm.addr w' (tokenSlot t Posm.ownerOfBase) = sload Posm.addr w (tokenSlot t Posm.ownerOfBase)
  approved : sload Posm.addr w' (tokenSlot t Posm.approvedBase) =
    sload Posm.addr w (tokenSlot t Posm.approvedBase)
  subscriber : sload Posm.addr w' (tokenSlot t Posm.subscriberBase) =
    sload Posm.addr w (tokenSlot t Posm.subscriberBase)
  info : sload Posm.addr w' (tokenSlot t Posm.infoBase) = sload Posm.addr w (tokenSlot t Posm.infoBase)
  filed : ∀ j < 3, sload Posm.addr w' (filedSlot read t j) = sload Posm.addr w (filedSlot read t j)
  operator : ∀ a, PosmSlotsApart hist read t a run →
    sload Posm.addr w' (operatorSlot (Lp.owner read t) a) =
        sload Posm.addr w (operatorSlot (Lp.owner read t) a) ∨
      bits (sload Posm.addr w' (operatorSlot (Lp.owner read t) a)) 0 8 = 0

theorem bits_idBits_eq {x y : Nat} (h : x / 2 ^ 8 = y / 2 ^ 8) : bits x 56 200 = bits y 56 200 := by
  unfold bits
  have hx : x / 2 ^ 56 = x / 2 ^ 8 / 2 ^ 48 := by rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
  have hy : y / 2 ^ 56 = y / 2 ^ 8 / 2 ^ 48 := by rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
  rw [hx, hy, h]

/-- **The invariant holds in a world that agrees with one where it holds** on what it reads. -/
theorem IntegrityInvIn.of_agree {hist : History} {run : List Item} {read : World} {t : U256}
    {w w' : World} (inv : IntegrityInvIn hist run read t w) (agree : WatchedAgree hist run read t w w') :
    IntegrityInvIn hist run read t w' := by
  have info : Posm.info w' t = Posm.info w t := agree.info
  have owner : Lp.owner w' t = Lp.owner w t := by
    unfold Lp.owner
    exact congrArg wordAddr agree.owner
  have approved : Lp.approved w' t = Lp.approved w t := by
    unfold Lp.approved
    exact congrArg wordAddr agree.approved
  have subscriber : Lp.subscriber w' t = Lp.subscriber w t := by
    unfold Lp.subscriber
    exact congrArg wordAddr agree.subscriber
  have idBits : bits (Posm.info w t) 56 200 = bits (Posm.info read t) 56 200 :=
    bits_idBits_eq inv.1.2.1.1
  have poolKey : Lp.poolKey w' t = Lp.poolKey w t := by
    unfold Lp.poolKey
    rw [info, idBits]
    have s0 := agree.filed 0 (by decide)
    have s1 := agree.filed 1 (by decide)
    have s2 := agree.filed 2 (by decide)
    unfold filedSlot Posm.poolKeyPre at s0 s1 s2
    rw [← hashSlot_add] at s1 s2
    unfold filedUnder
    simp only [s0, s1, s2]
  have position : Lp.position w' t = Lp.position w t := by
    unfold Lp.position
    rw [info, poolKey]
  have liquidity : Lp.liquidity w' t = Lp.liquidity w t := by
    unfold Lp.liquidity positionLiquidity
    rw [position, agree.manager]
  have last : ∀ p i, positionLast w' p i = positionLast w p i := by
    intro p i
    unfold positionLast
    exact agree.manager _
  have has : Lp.hasSubscriber w' t = Lp.hasSubscriber w t := by
    unfold Lp.hasSubscriber
    rw [info]
  obtain ⟨⟨sOwner, sPosition, sLiquidity, sLast, sHas, sSub, sInfo⟩, ⟨record, filed⟩, closed⟩ := inv.1
  have filed' : FiledKept read t w' := fun j lt => (agree.filed j lt).trans (filed j lt)
  refine ⟨⟨⟨owner.trans sOwner, position.trans sPosition, liquidity.trans sLiquidity,
    fun side => ?_, has.trans sHas, subscriber.trans sSub,
      (congrArg (· / 2 ^ 8) info).trans sInfo⟩, ⟨by rw [info]; exact record, filed'⟩, ?_⟩, filed'⟩
  · rw [position, last]
    exact sLast side
  · intro account apart mayAct
    apply closed account apart
    obtain ⟨exists_, nonzero, which⟩ := mayAct
    rw [owner] at exists_ which
    rw [approved] at which
    refine ⟨exists_, nonzero, ?_⟩
    rcases which with own | appr | op
    · exact .inl own
    · exact .inr (.inl appr)
    · refine .inr (.inr ?_)
      have ownerRead : Lp.owner w t = Lp.owner read t := sOwner
      rw [ownerRead] at op ⊢
      unfold Lp.IsOperator at op ⊢
      rcases agree.operator account apart with same | cleared
      · unfold operatorSlot at same
        rw [← same]
        exact op
      · unfold operatorSlot at cleared
        exact absurd cleared op

/-- **The invariant holds in a world that agrees with one where it holds** on what it reads. -/
theorem IntegrityInv.of_agree {hist : History} {read : World} {t : U256} {w w' : World}
    (inv : IntegrityInv hist read t w) (agree : WatchedAgree hist [] read t w w') :
    IntegrityInv hist read t w' :=
  IntegrityInvIn.of_agree inv agree

/-! ## The position manager's code: no `SELFDESTRUCT` -/

/-- At an instruction start of the deployed position manager's code there is no `SELFDESTRUCT`
byte (`0xFF`), by a linear kernel check over the instruction starts. -/
theorem posm_code_noSelfdestruct :
    Blanc.Lift.startsAll (fun b _ => b != 0xFF) (Blanc.Lift.starts Blanc.Lift.UniswapV4.PositionManager.code.data.toList 0)
      Blanc.Lift.UniswapV4.PositionManager.code.data.toList = true := by
  decide +kernel

/-- **A frame of the position manager executes no `SELFDESTRUCT`.** -/
theorem PosmFrame.not_selfdestruct {F x : Frame.Run.Node} (frame : PosmFrame F)
    (hx : x ∈ Frame.Run.spine F.run) :
    x.start.context.code.getOp x.start.pc ≠ some (.halt .selfdestruct) := by
  intro hop
  obtain ⟨hxc, hxs⟩ := Blanc.Lift.frame_spine_startAt
    Blanc.Lift.UniswapV4.PositionManager.CallSites.code_startClosed frame.code frame.entered.pc x hx
  rw [hxc] at hop
  have hlt : x.start.pc < Blanc.Lift.UniswapV4.PositionManager.code.size := by
    by_contra hge
    rw [Blanc.Lift.getOp_of_size_le (by omega)] at hop
    cases hop
  have hbyte := Blanc.Lift.selfdestruct_byte _ ((Blanc.Lift.getOp_spec _ _ hlt).2.1 _ hop)
  rcases hxs with hge | hs
  · omega
  · have hp : x.start.pc < Blanc.Lift.UniswapV4.PositionManager.code.data.toList.length := by
      rw [← Blanc.Lift.ByteArray.size_eq_length]
      exact hlt
    have hP := Blanc.Lift.startsAll_spec _ _ posm_code_noSelfdestruct _ hp hs
    rw [← Blanc.Lift.ByteArray.getElem_eq_toList _ _ hlt, hbyte] at hP
    exact absurd hP (by decide)

/-! ## Code along the spine, and the lock -/

/-- An account with code where a frame starts has code at every node of its spine. -/
theorem spine_coded {F : Frame.Run.Node} {a : Address}
    (coded : (F.start.state.world.state.get a).code.size ≠ 0) :
    ∀ n ∈ Frame.Run.spine F.run, (n.start.state.world.state.get a).code.size ≠ 0 := by
  intro n hn
  have kept := (spine_keep_code (a := a) F.run coded rfl).1 n hn
  change (n.start.state.world.state.getCode a).size ≠ 0
  rw [kept]
  exact coded

/-- **The frame's calls return the lock as they found it**, from `CallsRestore` (the carry's
`transient_restored`): the position manager holds code, so no call of the frame is a creation at
its address (`create_recipient_ne`). -/
theorem lockKept_of_callsRestore {F : Frame.Run.Node}
    (coded : (F.start.state.world.state.get Posm.addr).code.size ≠ 0)
    (restores : CallsRestore Posm.addr Posm.lockSlot F) : LockKept F := by
  intro c member call n next
  have codedC := spine_coded coded c member
  unfold locker nodeWorldN
  rcases c with ⟨r, out, run⟩
  cases run with
  | halt | callDoneEnd | callRanEnd => cases next
  | next => cases call
  | callDone stepped entered returned rest =>
    exact congrArg wordAddr (restores _ member _ rfl (create_recipient_ne stepped codedC) n next)
  | callRan stepped entered child returned rest =>
    exact congrArg wordAddr (restores _ member _ rfl (create_recipient_ne stepped codedC) n next)

/-! ## What the carry observes -/

/-- **The carry's observation, over `run`**: wherever a call starts, nobody whose operator word is
kept apart (from what the position manager hashed in the history and in `run`) may act on `t` who
could not at the reading (`NobodyNewIn`'s body). A step observes nothing. -/
def IntegritySeenIn (hist : History) (run : List Item) (read : World) (t : U256) : Item → Prop
  | .call made _ _ => ∀ account, PosmSlotsApart hist read t account run →
      Lp.ApprovedOrOwner made.start account t → Lp.ApprovedOrOwner read account t
  | .step _ => True

/-- **The carry's observation** with nothing hashed beyond the history (`IntegritySeenIn` over
`[]`). -/
abbrev IntegritySeen (hist : History) (read : World) (t : U256) : Item → Prop :=
  IntegritySeenIn hist [] read t

/-- A call that starts where the invariant holds is observed, over any `run`. -/
theorem IntegrityInvIn.seen {hist : History} {run : List Item} {read : World} {t : U256} {made : Call}
    (inv : IntegrityInvIn hist run read t made.start) (inside : List Item) (after : World) :
    IntegritySeenIn hist run read t (.call made inside after) :=
  fun account apart mayAct => inv.1.2.2 account apart mayAct

/-- A call that starts where the invariant holds is observed. -/
theorem IntegrityInv.seen {hist : History} {read : World} {t : U256} {made : Call}
    (inv : IntegrityInv hist read t made.start) (inside : List Item) (after : World) :
    IntegritySeen hist read t (.call made inside after) :=
  IntegrityInvIn.seen inv inside after

/-- **A finished frame that accepted no permit is none**: if the call that ran frame `F` succeeded
and is not `PermitAccepted`, the frame is no `permit` for `t` and no `permitForAll` for the owner
with the flag set. -/
theorem notPermits_of_not_accepted {F : Frame.Run.Node} {owner : Address} {t : U256} {made : Call}
    (ctx : made.message.context = F.start.context) (runs : Lp.RunsPosm made.message.context)
    (ok : succeeded made.result = true) (no : ¬ PermitAccepted owner t made) :
    ¬ (entrySelector F = selPermit ∧ calldataWord F.start.context.calldata 1 = t.toNat) ∧
      ¬ (entrySelector F = selPermitForAll ∧ wordAddr (calldataWord F.start.context.calldata 0) = owner ∧
        calldataWord F.start.context.calldata 2 ≠ 0) := by
  unfold PermitAccepted at no
  unfold entrySelector
  rw [ctx] at no
  rw [ctx] at runs
  exact ⟨fun permit => no ⟨runs, ok, .inl permit⟩, fun permitForAll => no ⟨runs, ok, .inr permitForAll⟩⟩

/-! ## What a frame of the position manager does, from the frame's own facts -/

/-- Every node of a frame of the position manager runs as the position manager. -/
theorem PosmFrame.recipient {F : Frame.Run.Node} (frame : PosmFrame F) {n : Frame.Run.Node}
    (member : n ∈ Frame.Run.spine F.run) : n.start.context.recipient = Posm.addr := by
  rw [spine_context F.run n member]
  exact LawfulBEq.eq_of_beq frame.runsAs

/-- **A plain step of a frame of the position manager keeps a word of the position manager, or
is a store to it** of the word it stores. -/
theorem PosmFrame.next_word {F : Frame.Run.Node} (frame : PosmFrame F)
    (posmCoded : (F.start.state.world.state.get Posm.addr).code.size ≠ 0) {i : Nat}
    (c : NextAt F i) {k : Nat} (lt : k < 2 ^ 256) :
    sload Posm.addr c.state.world k = sload Posm.addr c.r.state.world k ∨
      (StoreTo F ⟨c.r, c.out, .next c.stepped c.rest⟩ k ∧
        sload Posm.addr c.state.world k = storedWord ⟨c.r, c.out, .next c.stepped c.rest⟩) := by
  have member : (⟨c.r, c.out, .next c.stepped c.rest⟩ : Frame.Run.Node) ∈ Frame.Run.spine F.run :=
    List.mem_of_getElem? c.onSpine
  have coded := spine_coded posmCoded _ member
  by_cases hs : c.r.context.code.getOp c.r.pc = some (.next (.plain .sstore)) ∧
      c.r.state.stack.headD 0 = k.toU256
  · have isStore : Blanc.Lift.IsSStoreNode ⟨c.r, c.out, .next c.stepped c.rest⟩ := ⟨hs.1, _, _, rfl⟩
    obtain ⟨val, -, -⟩ := Blanc.Lift.UniswapV4.PoolManager.sstoreNode_post_world isStore rfl
      (frame.recipient member) coded
    have key : Blanc.Lift.SStoreKey ⟨c.r, c.out, .next c.stepped c.rest⟩ = k.toU256 := hs.2
    have val' : (c.state.world.state.get Posm.addr).storage.get k.toU256 =
        Blanc.Lift.SStoreVal ⟨c.r, c.out, .next c.stepped c.rest⟩ := by
      rw [← key]
      exact val
    refine .inr ⟨⟨member, isStore, ?_⟩, ?_⟩
    · rw [key]
      exact U256.toNat_toU256_of_lt lt
    · unfold sload storedWord
      rw [val']
  · left
    unfold sload
    exact congrArg U256.toNat
      (Blanc.Lift.next_sload_eq (.inl coded) c.stepped fun op _ eq => hs ⟨op, eq⟩)

/-- A plain step of a frame of the position manager keeps the manager's storage. -/
theorem PosmFrame.next_manager {F : Frame.Run.Node} (frame : PosmFrame F)
    (managerCoded : (F.start.state.world.state.get manager).code.size ≠ 0) {i : Nat}
    (c : NextAt F i) (k : Nat) :
    sload manager c.state.world k = sload manager c.r.state.world k := by
  have member : (⟨c.r, c.out, .next c.stepped c.rest⟩ : Frame.Run.Node) ∈ Frame.Run.spine F.run :=
    List.mem_of_getElem? c.onSpine
  have posm : c.r.context.recipient = Posm.addr := frame.recipient member
  unfold sload
  exact congrArg U256.toNat
    (Blanc.Lift.next_sload_eq (.inl (spine_coded managerCoded _ member)) c.stepped
      fun _ recip => absurd (posm.symm.trans recip) (by decide +kernel : Posm.addr ≠ manager))

/-- **The locker's check fails where the invariant holds**: by `LockerIs`, the holder is the
frame's sender (case 1), or the holder where a callback from the manager was entered (case 2);
both are strangers. -/
theorem IntegrityInvIn.not_lockerPasses {hist : History} {run : List Item} {read : World}
    {t : U256} {F : Frame.Run.Node} {w : World} (inv : IntegrityInvIn hist run read t w)
    (exists_ : Lp.owner read t ≠ 0) (sender : StrangerIn hist run read t (senderOf F))
    (callback : entrySelector F = selCallbackEntry → senderOf F = manager →
      StrangerIn hist run read t (locker (nodeWorldN F)))
    (lockKept : LockKept F) : ¬ LockerPasses F t w := by
  rintro ⟨passes, isLocker⟩
  rcases isLocker lockKept with ⟨-, eq⟩ | ⟨sel, mgr, eq⟩
  · rw [eq] at passes
    exact inv.not_passes exists_ sender passes
  · rw [eq] at passes
    exact inv.not_passes exists_ (callback sel mgr) passes

/-- The locker's check fails where the invariant holds (`IntegrityInvIn.not_lockerPasses` over
`[]`). -/
theorem IntegrityInv.not_lockerPasses {hist : History} {read : World} {t : U256}
    {F : Frame.Run.Node} {w : World} (inv : IntegrityInv hist read t w)
    (exists_ : Lp.owner read t ≠ 0) (sender : Stranger hist read t (senderOf F))
    (callback : entrySelector F = selCallbackEntry → senderOf F = manager →
      Stranger hist read t (locker (nodeWorldN F)))
    (lockKept : LockKept F) : ¬ LockerPasses F t w :=
  IntegrityInvIn.not_lockerPasses inv exists_ sender callback lockKept

/-! ## The hypotheses of the per-step rule -/

/-- **What the Posm per-step rule assumes of frame `F`**: the frame rules and their antecedents;
the hash premise for every account kept apart; the position exists and its key is filed at the
reading; the frame's sender is a stranger; the frame is no `permit` for `t` and no `permitForAll`
for the owner with the flag set (for a frame that finishes, from `NoPermitAccepted`:
`notPermits_of_not_accepted`); a callback from the manager runs under a stranger's lock; the
frame's calls return the lock's holder as they found it (`LockKept`; from the full word by
`lockKept_of_callsRestore`); and the position manager and the manager hold code where the frame
starts. -/
structure PosmStepHyps (hist : History) (run : List Item) (read : World) (t : U256)
    (F : Frame.Run.Node) : Prop where
  rules : PosmFrameRulesAt F
  frame : PosmFrame F
  static : AllStaticProtectedKept F
  sized : FrameSized F
  apart : ∀ a, PosmSlotsApart hist read t a run → PosmPreApart (ownHashes F ++ watchedPre read t a)
  exists_ : Lp.owner read t ≠ 0
  keyFiled : KeyFiled read t
  sender : StrangerIn hist run read t (senderOf F)
  notPermit : ¬ (entrySelector F = selPermit ∧ calldataWord F.start.context.calldata 1 = t.toNat)
  notPermitForAll : ¬ (entrySelector F = selPermitForAll ∧
    wordAddr (calldataWord F.start.context.calldata 0) = Lp.owner read t ∧
    calldataWord F.start.context.calldata 2 ≠ 0)
  callback : entrySelector F = selCallbackEntry → senderOf F = manager →
    StrangerIn hist run read t (locker (nodeWorldN F))
  lockKept : LockKept F
  posmCoded : (F.start.state.world.state.get Posm.addr).code.size ≠ 0
  managerCoded : (F.start.state.world.state.get manager).code.size ≠ 0

namespace PosmStepHyps

variable {hist : History} {run : List Item} {read : World} {t : U256} {F : Frame.Run.Node}

/-- The frame's stores to the watched words, for an account kept apart. -/
theorem stores (h : PosmStepHyps hist run read t F) {a : Address} (apart : PosmSlotsApart hist read t a run) :
    PosmFrameStores F read t a :=
  (h.rules h.frame h.static h.sized).2 read t a (h.apart a apart)

/-- The sender's check fails where the invariant holds. -/
theorem not_senderPasses (h : PosmStepHyps hist run read t F) {w : World}
    (inv : IntegrityInvIn hist run read t w) : ¬ SenderPasses F t w :=
  inv.not_passes h.exists_ h.sender

/-- **The locker's check fails where the invariant holds**: by `LockerIs`, the holder is the
frame's sender (case 1), or the holder where a callback from the manager was entered (case 2);
both are strangers. -/
theorem not_lockerPasses (h : PosmStepHyps hist run read t F) {w : World}
    (inv : IntegrityInvIn hist run read t w) : ¬ LockerPasses F t w :=
  inv.not_lockerPasses h.exists_ h.sender h.callback h.lockKept

end PosmStepHyps

/-- The invariant at a node at or before the `i`-th node of the spine, once it holds up to `i`. -/
theorem SpineUpTo.at_upto {Inv : World → Prop} {F g w : Frame.Run.Node} {i : Nat}
    (upTo : SpineUpTo Inv F i) (at_ : (Frame.Run.spine F.run)[i]? = some w) (upto : Upto F g w) :
    Inv (nodeWorldN g) := by
  obtain ⟨j, le, hj⟩ := upto.index at_
  exact upTo j le g hj

/-- A check refuted wherever `Inv` holds is not checked before a node up to which `Inv` holds. -/
theorem SpineUpTo.not_checkedBefore {Inv : World → Prop} {F w : Frame.Run.Node} {i : Nat}
    {G : World → Prop} (upTo : SpineUpTo Inv F i) (at_ : (Frame.Run.spine F.run)[i]? = some w)
    (refute : ∀ x, Inv x → ¬ G x) : ¬ CheckedBefore F w G :=
  fun ⟨_, upto, _, holds⟩ => refute _ (SpineUpTo.at_upto upTo at_ upto) holds

/-- A check refuted wherever `Inv` holds is not checked earlier than a node up to which `Inv`
holds. -/
theorem SpineUpTo.not_checkedEarlier {Inv : World → Prop} {F w : Frame.Run.Node} {i : Nat}
    {G : World → Prop} (upTo : SpineUpTo Inv F i) (at_ : (Frame.Run.spine F.run)[i]? = some w)
    (refute : ∀ x, Inv x → ¬ G x) : ¬ CheckedEarlier F w G :=
  fun ⟨_, upto, holds⟩ => refute _ (SpineUpTo.at_upto upTo at_ upto) holds

namespace PosmStepHyps

variable {hist : History} {run : List Item} {read : World} {t : U256} {F : Frame.Run.Node}

/-- Every node of the frame runs as the position manager. -/
theorem recipient (h : PosmStepHyps hist run read t F) {n : Frame.Run.Node}
    (member : n ∈ Frame.Run.spine F.run) : n.start.context.recipient = Posm.addr :=
  PosmFrame.recipient h.frame member

/-- **A plain step of the frame keeps a word of the position manager, or is a store to it** of
the word it stores. -/
theorem next_word (h : PosmStepHyps hist run read t F) {i : Nat} (c : NextAt F i) {k : Nat}
    (lt : k < 2 ^ 256) :
    sload Posm.addr c.state.world k = sload Posm.addr c.r.state.world k ∨
      (StoreTo F ⟨c.r, c.out, .next c.stepped c.rest⟩ k ∧
        sload Posm.addr c.state.world k = storedWord ⟨c.r, c.out, .next c.stepped c.rest⟩) :=
  PosmFrame.next_word h.frame h.posmCoded c lt

/-- A plain step of the frame keeps the manager's storage. -/
theorem next_manager (h : PosmStepHyps hist run read t F) {i : Nat} (c : NextAt F i) (k : Nat) :
    sload manager c.state.world k = sload manager c.r.state.world k :=
  PosmFrame.next_manager h.frame h.managerCoded c k

/-! ## The rules -/

/-- **`instruction`**: a step observes nothing. -/
theorem instruction (n : Frame.Run.Node) : IntegritySeenIn hist run read t (.step n.start) := trivial

/-- **`next`: a plain step of a Posm frame keeps the invariant.** A store to a watched word is
refuted clause by clause: the sender's and the locker's checks fail for strangers, the minting
check because the position exists, the filing check because its key is filed, the permits because
the frame finishes and is no accepted permit; a store to an operator word is `setApprovalForAll`
by the owner (no stranger) or a `permitForAll` that clears the flag, which makes nobody an
operator. -/
theorem next (h : PosmStepHyps hist run read t F) {i : Nat} (c : NextAt F i)
    (upTo : SpineUpTo (IntegrityInvIn hist run read t) F i) :
    IntegrityInvIn hist run read t c.state.world := by
  let node : Frame.Run.Node := ⟨c.r, c.out, .next c.stepped c.rest⟩
  have at_ : (Frame.Run.spine F.run)[i]? = some node := c.onSpine
  have inv : IntegrityInvIn hist run read t c.r.state.world := upTo i (Nat.le_refl i) node at_
  have stores := h.stores h.sender.2.1
  have kept : ∀ k, k < 2 ^ 256 → ¬ StoreTo F node k →
      sload Posm.addr c.state.world k = sload Posm.addr c.r.state.world k :=
    fun _ lt no => (h.next_word c lt).resolve_right fun ⟨st, _⟩ => no st
  have sender : ¬ CheckedBefore F node (SenderPasses F t) :=
    SpineUpTo.not_checkedBefore upTo at_ fun _ inv => h.not_senderPasses inv
  have locker : ¬ CheckedBefore F node (LockerPasses F t) :=
    SpineUpTo.not_checkedBefore upTo at_ fun _ inv => h.not_lockerPasses inv
  have lockerEarlier : ¬ CheckedEarlier F node (LockerPasses F t) :=
    SpineUpTo.not_checkedEarlier upTo at_ fun _ inv => h.not_lockerPasses inv
  have unminted : ¬ CheckedBefore F node (Unminted t) :=
    SpineUpTo.not_checkedBefore upTo at_ fun _ inv => inv.not_unminted h.exists_
  have unfiled : ¬ CheckedBefore F node (Unfiled read t) :=
    SpineUpTo.not_checkedBefore upTo at_ fun _ inv => inv.not_unfiled h.keyFiled
  refine inv.of_agree ⟨fun k => h.next_manager c k, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine kept _ (hashSlot_lt _ _) fun st => ?_
    rcases stores.owner node st with ⟨-, chk⟩ | ⟨-, chk⟩ | chk
    · exact sender chk
    · exact locker chk
    · exact unminted chk
  · refine kept _ (hashSlot_lt _ _) fun st => ?_
    rcases stores.approved node st with ⟨-, chk⟩ | ⟨-, chk⟩ | ⟨sel, word, -, -⟩
    · exact sender chk
    · exact locker chk
    · exact h.notPermit ⟨sel, word⟩
  · refine kept _ (hashSlot_lt _ _) fun st => ?_
    rcases stores.subscriber node st with ⟨-, chk⟩ | chk
    · exact sender chk
    · exact lockerEarlier chk
  · refine kept _ (hashSlot_lt _ _) fun st => ?_
    rcases stores.info node st with ⟨-, chk, -⟩ | ⟨-, chk⟩ | ⟨chk, -⟩
    · exact sender chk
    · exact locker chk
    · exact unminted chk
  · intro j lt
    exact kept _ (hashSlot_lt _ _) fun st => unfiled (stores.filed node j lt st)
  · intro a apart
    rcases h.next_word c (k := operatorSlot (Lp.owner read t) a) (hashSlot_lt _ _) with same | ⟨st, val⟩
    · exact .inl same
    · right
      rw [val]
      rcases (h.stores apart).operator node st with ⟨-, sent⟩ | ⟨sel, w0, -, flag | cleared, -⟩
      · refine absurd ?_ (owner_not_strangerIn (hist := hist) (run := run) h.exists_)
        rw [← sent]
        exact h.sender
      · exact absurd ⟨sel, w0, flag⟩ h.notPermitForAll
      · exact cleared

/-- **`halt`: the frame's last instruction keeps the invariant**: it is no `SELFDESTRUCT`, so a
finished exit keeps the world's state (`finished_step_state`). -/
theorem halt (h : PosmStepHyps hist run read t F) {i : Nat} (c : HaltAt F i)
    (upTo : SpineUpTo (IntegrityInvIn hist run read t) F i) :
    ∀ e, c.out = .ok e → Frame.rawFinished c.out = true → IntegrityInvIn hist run read t e.state.world := by
  intro e out finished
  let node : Frame.Run.Node := ⟨c.r, c.out, .halt c.stepped⟩
  have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
  have inv : IntegrityInvIn hist run read t c.r.state.world := upTo i (Nat.le_refl i) node c.onSpine
  rcases e with ⟨o, s⟩ | ⟨o, s⟩ | ⟨o, s⟩
  · have stepped : step c.r = .ok (.exit (.finished o s)) := by
      have h0 := c.stepped
      rw [out] at h0
      exact h0
    have state : s.world.state = c.r.state.world.state :=
      (finished_step_state (h.frame.not_selfdestruct member) stepped).1
    refine inv.of_sameBooks (SameBooks.of_storage ?_ ?_) <;>
      exact congrArg (fun st : State => (st.get _).storage) state
  · rw [out] at finished
    cases finished
  · rw [out] at finished
    cases finished

/-- **`callDone`: a call that finished at entry keeps the invariant**, and starts where it holds. -/
theorem callDone (h : PosmStepHyps hist run read t F) {i : Nat} (c : DoneAt F i)
    (upTo : SpineUpTo (IntegrityInvIn hist run read t) F i) :
    IntegrityInvIn hist run read t c.state.world ∧ IntegritySeenIn hist run read t c.item := by
  let node : Frame.Run.Node := ⟨c.r, c.out, .callDone c.stepped c.entered c.returned c.rest⟩
  have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
  have inv : IntegrityInvIn hist run read t c.r.state.world := upTo i (Nat.le_refl i) node c.onSpine
  obtain ⟨-, kept⟩ := c.kept
  have kp := kept Posm.addr (.inr (spine_coded h.posmCoded node member))
  have km := kept manager (.inr (spine_coded h.managerCoded node member))
  refine ⟨inv.of_sameBooks (.of_storage kp.storage km.storage), ?_⟩
  have same : SameBooks c.r.state.world c.f.enteredWorld :=
    ⟨callDone_entry_words (a := Posm.addr) (n := node) rfl,
      callDone_entry_words (a := manager) (n := node) rfl⟩
  unfold DoneAt.item
  exact IntegrityInvIn.seen (made := ⟨some c.r.context, c.f.message, false, c.f.enteredWorld, c.result⟩)
    (inv.of_sameBooks same) _ _

/-- **`enter`: a call's child starts where the invariant holds**: entering keeps the storage of
an account with code. -/
theorem enter (h : PosmStepHyps hist run read t F) {i : Nat} (c : RanAt F i)
    (upTo : SpineUpTo (IntegrityInvIn hist run read t) F i) :
    IntegrityInvIn hist run read t c.cr.state.world := by
  have member := c.node_mem
  have inv : IntegrityInvIn hist run read t c.r.state.world := upTo i (Nat.le_refl i) c.node c.onSpine
  exact inv.of_sameBooks
    ⟨(callRan_entry_words (n := c.node) rfl (spine_coded h.posmCoded _ member)).1,
      (callRan_entry_words (n := c.node) rfl (spine_coded h.managerCoded _ member)).1⟩

end PosmStepHyps

/-- **`rollback`**: a call that does not commit resumes where the invariant held (any frame). -/
theorem integrityInvIn_rollback {hist : History} {run : List Item} {read : World} {t : U256}
    {F : Frame.Run.Node} {i : Nat} (c : RanAt F i) (upTo : SpineUpTo (IntegrityInvIn hist run read t) F i)
    (failed : succeeded c.made.result = false) : IntegrityInvIn hist run read t c.state.world :=
  c.rollback_of_words (integrityInvIn_readsWords hist run read t) failed
    (upTo i (Nat.le_refl i) c.node c.onSpine)

/-- **`rollback`** over `[]`. -/
theorem integrityInv_rollback {hist : History} {read : World} {t : U256} {F : Frame.Run.Node}
    {i : Nat} (c : RanAt F i) (upTo : SpineUpTo (IntegrityInv hist read t) F i)
    (failed : succeeded c.made.result = false) : IntegrityInv hist read t c.state.world :=
  integrityInvIn_rollback c upTo failed

/-- **`callSeen`**: a call whose child starts where the invariant holds is observed (any
frame). -/
theorem integritySeenIn_ran {hist : History} {run : List Item} {read : World} {t : U256}
    {F : Frame.Run.Node} {i : Nat} (c : RanAt F i) (entry : IntegrityInvIn hist run read t c.cr.state.world) :
    IntegritySeenIn hist run read t c.item :=
  IntegrityInvIn.seen (made := c.made) entry _ _

/-- **`callSeen`** over `[]`. -/
theorem integritySeen_ran {hist : History} {read : World} {t : U256} {F : Frame.Run.Node} {i : Nat}
    (c : RanAt F i) (entry : IntegrityInv hist read t c.cr.state.world) :
    IntegritySeen hist read t c.item :=
  integritySeenIn_ran c entry

end Blanc.V4.Proof

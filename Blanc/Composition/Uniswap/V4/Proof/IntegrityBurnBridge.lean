import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerBurnNotify
import Blanc.Composition.Uniswap.V4.Proof.IntegrityApprovalEntries
import Blanc.Composition.Uniswap.V4.Proof.IntegrityShellStatement
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalCallbackGas

/-!
# Row B2f: from the burn's walk to the interface's clauses

Goal `blanc-uniswap-line-v1`, D14, row B2f. The burn's walk (`HandlerBurn.burnFront`,
`HandlerBurnCall.burnLiquidity`) proves, of its call to the manager, an obligation `C` at the call's
node `x` given the check's node `g` (`GuardAt`: the `onlyIfApproved` check passed there for the lock's
holder and the token `x0`, and a handler's read of the lock, `LockReadAt`, lies before it in its
world), and only static calls from `g` to `x` (`StaticPrefix`). This module turns those into the interface's
terms:

* `quietUpto_of_staticPrefix`: a static prefix is `QuietUpto`.
* `guardPasses`: the deployed check's pass (`GuardPass`) is `Passes`, with the lock word's address
  as `locker` (`locker_eq_lockWord`).
* `burn_checked`: with B2e's `LockerIsAtHandlerReads` (taken as a hypothesis here), the call is
  `CheckedBefore F x (LockerPasses F x0)`.
* `HandlerCallRule`: the `C` the handler walks carry, which gives `PosmHandlerRulesOn`'s
  `liquidityCalls` clause and `HandlersSendNoUnlock`'s conclusion for every call, static or not;
  `burn_hCall` is burn's `hCall` for it (`burn_hLiq` the composed walk's `hLiq`),
  `handlerCallRule_sendsSafe` its `SendsSafe` (a call whose data begins with neither `0x5a` nor
  `0x48`: `HandlerCallRule.of_head_ne`), `HandlerCallRule.of_head_b1` its `hNotify`.
* `BurnStoreClauses`, `burnStore_clauses`, `burnSubStore_clauses`: each store of the burn
  (`BurnStore`, `BurnSubStore`) meets `PosmFrameStores`' clause for the word it hits, in the
  locker's disjunct, and hits neither the operator word nor the filed key.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager (code)
open Blanc.Lift.UniswapV4.PositionManager.CallSites (code_startClosed)
open Blanc.Lift.UniswapV4.PositionManager.HandlerKit (StaticPrefix GuardPass SendsSafe)
open Blanc.Lift.UniswapV4.PositionManager.HandlerBurn (GuardAt BurnStore)
open Blanc.Lift.UniswapV4.PositionManager.HandlerBurnNotify (BurnSubStore)
open Blanc.Lift.UniswapV4.PositionManager.SubscribeWalk (hashed)
open Blanc.Lift.UniswapV4.PositionManager.ApprovalWalk (loadedOwner)
open Blanc.Lift.UniswapV4.PositionManager.SubscribeWalk (word)
open Blanc.Lift.UniswapV4.PositionManager.GasToCall (lockKey lockWord)

/-- **A static prefix is quiet**: from `g` to `w` the frame's own calls are static. -/
theorem quietUpto_of_staticPrefix {g w : Frame.Run.Node} (h : StaticPrefix g w) : QuietUpto g w := by
  obtain ⟨pre, eq, hp⟩ := h
  intro x hx hw ne s sp
  rw [← eq] at hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hp x hx s sp
  · exact (ne (spine_mem_antisymm hx hw)).elim

private theorem recipient_eq {F : Frame.Run.Node} (frame : PosmFrame F) :
    F.start.context.recipient = Posm.addr :=
  beq_iff_eq.mp frame.runsAs

private theorem posmWord {F : Frame.Run.Node} (frame : PosmFrame F) (W : World) (k : U256) :
    Posm.word W k = word F.start.context W k := by
  unfold Posm.word word
  rw [recipient_eq frame]

private theorem lockSlot_key : Posm.lockSlot.toU256 = lockKey := by
  decide +kernel

/-- **The holder of the lock is the address of the lock word the code reads.** -/
theorem locker_eq_lockWord {F : Frame.Run.Node} (frame : PosmFrame F) (W : World) :
    locker W = (lockWord W F.start.context).toAddress := by
  unfold locker tload lockWord
  rw [lockSlot_key, recipient_eq frame, Blanc.Lift.UniswapV4.PoolManager.wordAddr_eq_toAddress]

/-- **The deployed check's pass is the interface's**: `GuardPass` read in `W` for `sp` and `t` is
`Passes W sp t`. -/
theorem guardPasses {F : Frame.Run.Node} {W : World} {sp : Address} {t : U256} (frame : PosmFrame F)
    (pass : GuardPass F W sp t) : Passes W sp t := by
  have owner : Lp.owner W t = loadedOwner F.start.context W t := by
    rw [Lp.owner_eq, posmWord frame]
    rfl
  obtain ⟨-, h | ⟨-, h⟩ | ⟨-, -, h⟩⟩ := pass
  · exact Or.inl (h.trans owner.symm)
  · refine Or.inr (Or.inl ?_)
    rw [Lp.approved_eq, posmWord frame]
    exact h
  · refine Or.inr (Or.inr ((Lp.isOperator_iff W _ _).mpr ?_))
    rw [owner, posmWord frame]
    exact h

/-- **The handler's check, at the check's node**: the lock's holder passes for `x0` there, and, if
the frame's calls keep the lock, the holder is who `LockerIs` says. -/
theorem guard_lockerPasses {F g : Frame.Run.Node} {x0 : U256} (frame : PosmFrame F)
    (reads : LockerIsAtHandlerReads) (entry : entrySelector F ∈ rowB2ef)
    (static : AllStaticProtectedKept F) (sized : FrameSized F) (guard : GuardAt F g x0) :
    LockerPasses F x0 (nodeWorldN g) := by
  refine ⟨?_, ?_⟩
  · show Passes (nodeWorldN g) (locker (nodeWorldN g)) x0
    rw [locker_eq_lockWord frame]
    exact guardPasses frame guard.2.2.1
  · intro kept
    obtain ⟨r, hr, pc, hw⟩ := guard.2.2.2
    obtain ⟨hcode, hstart⟩ :=
      frame_spine_startAt code_startClosed (by exact frame.code) frame.entered.pc r hr
    have holds := reads F entry frame static sized kept r hr (pc hcode hstart)
    unfold nodeWorldN at holds ⊢
    rw [← hw]
    exact holds

/-- **The burn's call is checked before**: at the check's node `g` the lock's holder passes for the
token `x0`, and, if the frame's calls keep the lock, the holder is who `LockerIs` says (B2e's
`LockerIsAtHandlerReads` at the lock's read, whose world is `g`'s); from `g` to `x` only static calls
lie. -/
theorem burn_checked {F g x : Frame.Run.Node} {x0 : U256} (frame : PosmFrame F)
    (reads : LockerIsAtHandlerReads) (entry : entrySelector F ∈ rowB2ef)
    (static : AllStaticProtectedKept F) (sized : FrameSized F) (guard : GuardAt F g x0)
    (loc : Frame.Run.spine g.run <:+ Frame.Run.spine F.run) (pre : StaticPrefix g x) :
    CheckedBefore F x (LockerPasses F x0) :=
  ⟨g, ⟨loc.subset (spine_self_mem g), pre.mem⟩, quietUpto_of_staticPrefix pre,
    guard_lockerPasses frame reads entry static sized guard⟩

/-- **What a handler walk proves of each spawn**: it does not send `unlock`, and a `modifyLiquidity`
with salt `t` follows the locker's check for `t` or a minting's check that `t` has no owner. The
walks prove it of every spawn, static or not: a static read's data begins with its selector's first
byte (`HandlerKit.SendsSafe`, `handlerCallRule_sendsSafe`). -/
def HandlerCallRule (F x : Frame.Run.Node) (s : Spawn) : Prop :=
  calldataSelector s.child.message.context.calldata ≠ selUnlockSent ∧
    ∀ t : U256, calldataSelector s.child.message.context.calldata = selModifyLiquidity →
      calldataWord s.child.message.context.calldata 8 = t.toNat →
        CheckedBefore F x (LockerPasses F t) ∨ CheckedBefore F x (Unminted t)

theorem selModifyLiquidity_ne_unlock : selModifyLiquidity ≠ selUnlockSent := by
  decide +kernel

/-- **Burn's `hCall` for the rule** (`HandlerBurnCall.burnLiquidity`'s obligation at the call to the
manager): a spawn after the check's node with only static calls between, with the selector of
`modifyLiquidity` and the token as word 8, meets `HandlerCallRule`. -/
theorem burn_hCall {F g : Frame.Run.Node} {x0 : U256} (frame : PosmFrame F)
    (reads : LockerIsAtHandlerReads) (entry : entrySelector F ∈ rowB2ef)
    (static : AllStaticProtectedKept F) (sized : FrameSized F)
    (guard : GuardAt F g x0) :
    ∀ x s, Frame.Run.spine g.run <:+ Frame.Run.spine F.run → StaticPrefix g x →
      nodeSpawn x = some s → calldataSelector s.child.message.context.calldata = selModifyLiquidity →
      calldataWord s.child.message.context.calldata 8 = x0.toNat → HandlerCallRule F x s := by
  intro x s loc pre _ sel salt
  refine ⟨by rw [sel]; exact selModifyLiquidity_ne_unlock, fun t _ salt' => Or.inl ?_⟩
  have same : t = x0 := U256.toNat_inj _ _ (salt'.symm.trans salt)
  subst same
  exact burn_checked frame reads entry static sized guard loc pre

/-! ### The burn's stores -/

/-- A store keyed by a pair the frame hashed, to a token word of `t` the hash premise watches, is
keyed by `t` and that word's base. -/
theorem tokenStore_align {F w : Frame.Run.Node} {ref : World} {t : U256} {a : Address}
    (apart : PosmPreApart (ownHashes F ++ watchedPre ref t a)) {tok b : U256} {base : Nat}
    (seen : tok.toBytes ++ b.toBytes ∈ hashed F) (key : SStoreKey w = keccakTwoWords tok b)
    (mem : Posm.tokenPre t base ∈ watchedPre ref t a) (store : StoreTo F w (tokenSlot t base)) :
    tok = t ∧ b = base.toU256 := by
  rw [Posm.tokenPre_eq] at mem
  unfold tokenSlot at store
  rw [Posm.tokenPre_eq] at store
  exact alignWrite apart zeroOffset seen key mem store

/-- **The stores' clauses for one store of the burn**: what `PosmFrameStores` asks of a store `w`
of the frame to each watched word of `t`, in the disjunct a burn proves (the locker's check, and the
word cleared), or refuted (the operator word and the filed key are not the burn's). -/
structure BurnStoreClauses (F : Frame.Run.Node) (ref : World) (t : U256) (a : Address)
    (w : Frame.Run.Node) : Prop where
  owner : StoreTo F w (tokenSlot t Posm.ownerOfBase) →
    wordAddr (storedWord w) = 0 ∧ CheckedBefore F w (LockerPasses F t)
  approved : StoreTo F w (tokenSlot t Posm.approvedBase) →
    wordAddr (storedWord w) = 0 ∧ CheckedBefore F w (LockerPasses F t)
  operator : ¬ StoreTo F w (operatorSlot (Lp.owner ref t) a)
  subscriber : StoreTo F w (tokenSlot t Posm.subscriberBase) → CheckedEarlier F w (LockerPasses F t)
  info : StoreTo F w (tokenSlot t Posm.infoBase) →
    storedWord w = 0 ∧ CheckedBefore F w (LockerPasses F t)
  filed : ∀ j < 3, ¬ StoreTo F w (filedSlot ref t j)

/-- A key the frame hashed with a small base is not the operator word of the owner for `a`. -/
private theorem not_operator {F w : Frame.Run.Node} {ref : World} {t : U256} {a : Address}
    (apart : PosmPreApart (ownHashes F ++ watchedPre ref t a)) {tok b : U256}
    (seen : tok.toBytes ++ b.toBytes ∈ hashed F) (key : SStoreKey w = keccakTwoWords tok b)
    (small : b.toNat < Posm.plainSlots) : ¬ StoreTo F w (operatorSlot (Lp.owner ref t) a) := by
  intro store
  let h := Lp.owner ref t
  have watchedInner : pairPre h.toU256 5 ∈ watchedPre ref t a := by
    change Posm.operatorInnerPre h ∈ watchedPre ref t a
    simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons, h, true_or, or_true]
  have preEq : Posm.operatorPre h a = pairPre a.toU256 (keccakTwoWords h.toU256 5) := by
    unfold Posm.operatorPre Posm.operatorInnerPre mapPre addrWord pairPre keccakN keccakTwoWords keccakBytes
    rw [Blanc.Lift.UniswapV4.PoolManager.wordOf_toNat]
    rfl
  have watchedOuter : pairPre a.toU256 (keccakTwoWords h.toU256 5) ∈ watchedPre ref t a := by
    rw [← preEq]
    simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons, h, true_or, or_true]
  change StoreTo F w (hashSlot (Posm.operatorPre h a) 0) at store
  rw [preEq] at store
  have same := (alignWrite apart zeroOffset seen key watchedOuter store).2
  have inner : hashSlot (pairPre h.toU256 5) 0 = b.toNat := by
    rw [pairPre_zero, same]
  exact apart.2 _ (List.mem_append_right _ watchedInner) 0 zeroOffset _ small inner

/-- A key the frame hashed with a base other than `10` is not a word of the filed key. -/
private theorem not_filed {F w : Frame.Run.Node} {ref : World} {t : U256} {a : Address}
    (apart : PosmPreApart (ownHashes F ++ watchedPre ref t a)) {tok b : U256}
    (seen : tok.toBytes ++ b.toBytes ∈ hashed F) (key : SStoreKey w = keccakTwoWords tok b)
    (ne : b ≠ 10) : ∀ j < 3, ¬ StoreTo F w (filedSlot ref t j) := by
  intro j bound store
  let ix := (bits (Posm.info ref t) 56 200 * 2 ^ 56).toU256
  have preEq : Posm.poolKeyPre ref t = pairPre ix 10 := rfl
  have mem : Posm.poolKeyPre ref t ∈ watchedPre ref t a := by
    simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons, true_or, or_true]
  unfold filedSlot at store
  rw [preEq] at mem store
  have offset : j ∈ slotOffsets := List.mem_append_left _ (List.mem_range.mpr (by omega))
  exact ne (alignWrite apart offset seen key mem store).2

/-- A store keyed by a pair hashed with base `b`, to a token word of base `base ≠ b`: none. -/
private theorem not_token {F w : Frame.Run.Node} {ref : World} {t : U256} {a : Address}
    (apart : PosmPreApart (ownHashes F ++ watchedPre ref t a)) {tok b : U256} {base : Nat}
    (seen : tok.toBytes ++ b.toBytes ∈ hashed F) (key : SStoreKey w = keccakTwoWords tok b)
    (mem : Posm.tokenPre t base ∈ watchedPre ref t a) (ne : b ≠ base.toU256) :
    ¬ StoreTo F w (tokenSlot t base) :=
  fun store => ne (tokenStore_align apart seen key mem store).2

private theorem wordAddr_stored {w : Frame.Run.Node} (h : (SStoreVal w).toAddress = 0) :
    wordAddr (storedWord w) = 0 := by
  unfold storedWord
  rw [Blanc.Lift.UniswapV4.PoolManager.wordAddr_eq_toAddress, h]

section

variable {F : Frame.Run.Node} {ref : World} {t : U256} {a : Address}

private theorem mem_owner : Posm.tokenPre t Posm.ownerOfBase ∈ watchedPre ref t a := by
  simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons, true_or]

private theorem mem_approved : Posm.tokenPre t Posm.approvedBase ∈ watchedPre ref t a := by
  simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons, true_or, or_true]

private theorem mem_subscriber : Posm.tokenPre t Posm.subscriberBase ∈ watchedPre ref t a := by
  simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons, true_or, or_true]

private theorem mem_info : Posm.tokenPre t Posm.infoBase ∈ watchedPre ref t a := by
  simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons, true_or, or_true]

/-- The clauses for a store keyed by a pair hashed with a base the burn does not clear in the
word asked (`b` small, not `10`, and none of the four token bases the clause names but `keep`). -/
private theorem foreign {w : Frame.Run.Node} (apart : PosmPreApart (ownHashes F ++ watchedPre ref t a))
    {tok b : U256} (seen : tok.toBytes ++ b.toBytes ∈ hashed F) (key : SStoreKey w = keccakTwoWords tok b)
    (small : b.toNat < Posm.plainSlots) (ne10 : b ≠ 10) :
    ¬ StoreTo F w (operatorSlot (Lp.owner ref t) a) ∧ ∀ j < 3, ¬ StoreTo F w (filedSlot ref t j) :=
  ⟨not_operator apart seen key small, not_filed apart seen key ne10⟩

end

/-- **The burn's stores meet the stores' clauses** (`BurnStore`: a balance word, or after the
locker's check for the token, the record cleared, the owner or approval word's address cleared). -/
theorem burnStore_clauses {F w : Frame.Run.Node} {ref : World} {t : U256} {a : Address}
    (frame : PosmFrame F) (reads : LockerIsAtHandlerReads) (entry : entrySelector F ∈ rowB2ef)
    (static : AllStaticProtectedKept F) (sized : FrameSized F)
    (apart : PosmPreApart (ownHashes F ++ watchedPre ref t a)) (store : BurnStore F w) :
    BurnStoreClauses F ref t a w := by
  rcases store with ⟨k, seen, key⟩ | ⟨g, tok, guard, loc, pre, ⟨seen, key, val⟩ | ⟨b, hb, seen, key, val⟩⟩
  · obtain ⟨op, fl⟩ := foreign apart seen key (by decide) (by decide)
    exact ⟨fun s => (not_token apart seen key mem_owner (by decide) s).elim,
      fun s => (not_token apart seen key mem_approved (by decide) s).elim, op,
      fun s => (not_token apart seen key mem_subscriber (by decide) s).elim,
      fun s => (not_token apart seen key mem_info (by decide) s).elim, fl⟩
  · obtain ⟨op, fl⟩ := foreign apart seen key (by decide) (by decide)
    refine ⟨fun s => (not_token apart seen key mem_owner (by decide) s).elim,
      fun s => (not_token apart seen key mem_approved (by decide) s).elim, op,
      fun s => (not_token apart seen key mem_subscriber (by decide) s).elim, fun s => ?_, fl⟩
    obtain ⟨rfl, -⟩ := tokenStore_align apart seen key mem_info s
    refine ⟨by unfold storedWord; rw [val]; rfl, ?_⟩
    exact ⟨g, ⟨loc.subset (spine_self_mem g), pre.mem⟩, quietUpto_of_staticPrefix pre,
      guard_lockerPasses frame reads entry static sized guard⟩
  · have checked : CheckedBefore F w (LockerPasses F tok) :=
      ⟨g, ⟨loc.subset (spine_self_mem g), pre.mem⟩, quietUpto_of_staticPrefix pre,
        guard_lockerPasses frame reads entry static sized guard⟩
    rcases hb with rfl | rfl
    · obtain ⟨op, fl⟩ := foreign apart seen key (by decide) (by decide)
      refine ⟨fun s => ?_, fun s => (not_token apart seen key mem_approved (by decide) s).elim, op,
        fun s => (not_token apart seen key mem_subscriber (by decide) s).elim,
        fun s => (not_token apart seen key mem_info (by decide) s).elim, fl⟩
      obtain ⟨rfl, -⟩ := tokenStore_align apart seen key mem_owner s
      exact ⟨wordAddr_stored val, checked⟩
    · obtain ⟨op, fl⟩ := foreign apart seen key (by decide) (by decide)
      refine ⟨fun s => (not_token apart seen key mem_owner (by decide) s).elim, fun s => ?_, op,
        fun s => (not_token apart seen key mem_subscriber (by decide) s).elim,
        fun s => (not_token apart seen key mem_info (by decide) s).elim, fl⟩
      obtain ⟨rfl, -⟩ := tokenStore_align apart seen key mem_approved s
      exact ⟨wordAddr_stored val, checked⟩

/-- **The burn's subscriber store meets the stores' clauses** (`BurnSubStore`: the token's
subscriber word cleared after the locker's check, calls allowed between). -/
theorem burnSubStore_clauses {F w : Frame.Run.Node} {ref : World} {t : U256} {a : Address}
    (frame : PosmFrame F) (reads : LockerIsAtHandlerReads) (entry : entrySelector F ∈ rowB2ef)
    (static : AllStaticProtectedKept F) (sized : FrameSized F)
    (apart : PosmPreApart (ownHashes F ++ watchedPre ref t a)) (store : BurnSubStore F w) :
    BurnStoreClauses F ref t a w := by
  obtain ⟨g, tok, guard, loc, inG, seen, key, -⟩ := store
  obtain ⟨op, fl⟩ := foreign apart seen key (by decide) (by decide)
  refine ⟨fun s => (not_token apart seen key mem_owner (by decide) s).elim,
    fun s => (not_token apart seen key mem_approved (by decide) s).elim, op, fun s => ?_,
    fun s => (not_token apart seen key mem_info (by decide) s).elim, fl⟩
  obtain ⟨rfl, -⟩ := tokenStore_align apart seen key mem_subscriber s
  exact ⟨g, ⟨loc.subset (spine_self_mem g), inG⟩, guard_lockerPasses frame reads entry static sized guard⟩

/-- **Data beginning with neither `0x5a` nor `0x48`** carries neither `modifyLiquidity`
(`0x5a6bcfda`) nor `unlock` (`0x48c89491`). Empty data qualifies (its first byte reads as `0`). -/
theorem selectors_ne_of_head {s : Spawn}
    (h5a : s.child.message.context.calldata.headD 0 ≠ 0x5a)
    (h48 : s.child.message.context.calldata.headD 0 ≠ 0x48) :
    calldataSelector s.child.message.context.calldata ≠ selModifyLiquidity ∧
      calldataSelector s.child.message.context.calldata ≠ selUnlockSent := by
  have modify : selModifyLiquidity = (Bytes.toU256 [0x5a, 0x6b, 0xcf, 0xda]).toNat := by decide +kernel
  have unlock : selUnlockSent = (Bytes.toU256 [0x48, 0xc8, 0x94, 0x91]).toNat := by decide +kernel
  exact ⟨by rw [modify]; exact calldataSelector_ne_of_head rfl h5a,
    by rw [unlock]; exact calldataSelector_ne_of_head rfl h48⟩

/-- **A call whose data begins with neither `0x5a` nor `0x48`** meets the rule. -/
theorem HandlerCallRule.of_head_ne {F x : Frame.Run.Node} {s : Spawn}
    (h5a : s.child.message.context.calldata.headD 0 ≠ 0x5a)
    (h48 : s.child.message.context.calldata.headD 0 ≠ 0x48) : HandlerCallRule F x s :=
  have apart := selectors_ne_of_head h5a h48
  ⟨apart.2, fun _ sel => (apart.1 sel).elim⟩

/-- **The rule is safe for the walks' calls** (`HandlerKit.SendsSafe`). -/
theorem handlerCallRule_sendsSafe {F : Frame.Run.Node} : SendsSafe (HandlerCallRule F) :=
  fun _ _ _ h5a h48 _ => HandlerCallRule.of_head_ne h5a h48

/-- **A call whose data begins with `0xb1`** (the subscriber's `notifyBurn`) meets the rule: it
sends neither `modifyLiquidity` nor `unlock`. -/
theorem HandlerCallRule.of_head_b1 {F x : Frame.Run.Node} {s : Spawn}
    (head : s.child.message.context.calldata.headD 0 = 0xb1) : HandlerCallRule F x s :=
  HandlerCallRule.of_head_ne (by rw [head]; decide) (by rw [head]; decide)

/-- **Burn's `hLiq` for the rule** (`HandlerBurnNotify.burnWalk`'s obligation at the manager's
`modifyLiquidity`). -/
theorem burn_hLiq {F : Frame.Run.Node} {x0 : U256} (frame : PosmFrame F)
    (reads : LockerIsAtHandlerReads) (entry : entrySelector F ∈ rowB2ef)
    (static : AllStaticProtectedKept F) (sized : FrameSized F) :
    ∀ g x s, GuardAt F g x0 → Frame.Run.spine g.run <:+ Frame.Run.spine F.run → StaticPrefix g x →
      nodeSpawn x = some s → calldataSelector s.child.message.context.calldata = selModifyLiquidity →
      calldataWord s.child.message.context.calldata 8 = x0.toNat → HandlerCallRule F x s :=
  fun _ x s guard loc pre sp sel salt =>
    burn_hCall frame reads entry static sized guard x s loc pre sp sel salt

end Blanc.V4.Proof

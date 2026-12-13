import Blanc.Composition.Uniswap.V4.Proof.SubscriberFrameRules
import Blanc.Composition.Uniswap.V4.Proof.IsolationUnlockedWalk
import Blanc.Composition.Uniswap.V4.Proof.IntegritySpanBlocks
import Blanc.Composition.Uniswap.V4.Proof.IntegrityCodeHeld
import Blanc.Composition.Uniswap.V4.Proof.IntegrityCodeStays
import Blanc.Composition.Uniswap.V4.Proof.IntegrityDelegates
import Blanc.Composition.Uniswap.V4.Proof.RequestOwnerKept
import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityEntry

/-!
# Subscriber-address invariant across history and block-in-progress

Proves that from `PosmFreshAtBlockEnd` (with `freshAt ≤ posmFreshAt` so `PoolManager.code` is
already installed) onward, every position token `t` flagged as subscribed (`Lp.hasSubscriber w t =
true`) has a nonzero subscriber address (`Lp.subscriber w t ≠ 0`), under hash separation and
address-zero codelessness (`ZeroCodelessIn`).

## Structure of the proof

1. **`unlockedUnsubCarry`**: for any finishing frame of the scope entered with the manager
   unlocked (`Unlocked`) and position `t` unsubscribed (`Lp.hasSubscriber w t = false`), both
   properties hold at every spine node and at the finished exit. Uses `unlockCarry`
   (`IsolationUnlockedWalk`) and `posm_unlocked_store_info` (`SubscriberFrameRules`).
2. **`subOk_frame`**: by strong induction on `Frame.Run.Node`, every finishing frame of the scope
   preserves `SubOk t`.
   - For `subscribe`: `posm_subscribe_pair` (`SubPairOk`) rules out `sub.toAddress = 0` via
     `ZeroCodelessIn`, and for `sub.toAddress ≠ 0` lands at `nx2` with `subscriber[tok] ≠ 0` and
     no further `SSTORE`s (or leaves `t` untouched if `tok ≠ t`).
   - For all other entries: `posm_nonSub_store_rule` (`SubStoreRule`) keeps `hasSubscriber = false`
     on every `info[t]` write, and on a `subscriber[t]` write either already has `hasSubscriber =
     false` or comes via `BurnLiquidityWorld`, where `manager_modifyLiquidity_parameters` +
     `unlockedUnsubCarry` prove `hasSubscriber = false` across the burn's `modifyLiquidity` call.
3. **`subOk_history` / `subscriber_set_at_block_end` / `subOk_landing`**: lifts `subOk_frame`
   through `block_books` over `hist.runs.drop (posmFreshAt + 1)` and `recorded_books` over
   `didSoFar landing`.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.V4 Blanc.V4.Headline
open Blanc.Lift.UniswapV4.PositionManager.SubscribePairWalk (SubPairOk)
open Blanc.Lift.UniswapV4.PositionManager.HandlerBurnCall (BurnLiquidityWorld)
open Blanc.Lift.UniswapV4.PoolManager (manager_modifyLiquidity_parameters)

/-! ## Core definitions and basic preservation helpers -/

/-- Position `t` obeys the subscriber invariant in world `w`: whenever its record flag is set,
its subscriber slot holds a nonzero address. -/
def SubOk (t : U256) (w : World) : Prop :=
  Lp.hasSubscriber w t = true → Lp.subscriber w t ≠ 0

/-- Address zero holds no code at every step of the position manager listed in `items`. -/
abbrev ZeroCodelessIn (items : List Item) : Prop := ZeroCodeless items

/-- Combined invariant for the unlocked walk: the manager is unlocked and `t` has no subscriber
flag. -/
def UnlockedUnsub (t : U256) (w : World) : Prop :=
  Unlocked w ∧ Lp.hasSubscriber w t = false

theorem hasSubscriber_iff_mod (w : World) (t : U256) :
    Lp.hasSubscriber w t = false ↔ sload Posm.addr w (tokenSlot t Posm.infoBase) % 2 ^ 8 = 0 := by
  unfold Lp.hasSubscriber Posm.info bits tokenSlot
  simp only [Nat.pow_zero, Nat.div_one, decide_eq_false_iff_not, not_not]

private theorem tokenSlot_toU256 (t : U256) (b : Nat) :
    (tokenSlot t b).toU256 = keccakTwoWords t b.toU256 := by
  unfold tokenSlot
  rw [Posm.tokenPre_eq]
  change (hashSlot (pairPre t b.toU256) 0).toU256 = keccakTwoWords t b.toU256
  rw [pairPre_zero]
  exact U256.toNat_inj _ _ (U256.toNat_toU256_of_lt (U256.toNat_lt _))

theorem wordAddr_of_toNat (w : U256) : wordAddr w.toNat = w.toAddress := by
  unfold wordAddr bits
  rw [Nat.pow_zero, Nat.div_one]
  apply Address.toU256_inj
  rw [← Blanc.Lift.mask160_eq_toAddress_toU256, ← Blanc.Lift.mask160_eq_toAddress_toU256]
  apply U256.toNat_inj
  have hmask : (Nat.toU256 (2 ^ 160 - 1)).toNat = 2 ^ 160 - 1 := by decide
  have hlt : w.toNat % 2 ^ 160 < 2 ^ 256 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  change (U256.and _ _).toNat = (U256.and _ _).toNat
  rw [U256.toNat_and, U256.toNat_and, hmask, U256.toNat_toU256_of_lt hlt,
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]

private theorem spine_succ_next {F n m : Frame.Run.Node} {i : Nat}
    (at_ : (Frame.Run.spine F.run)[i]? = some n) (next : n.parentNext = some m) :
    (Frame.Run.spine F.run)[i + 1]? = some m := by
  have drop := Blanc.Chain.spine_drop F.run i n at_
  have cons := spine_of_parentNext_some next
  have eq : (Frame.Run.spine F.run).drop i = n :: Frame.Run.spine m.run := drop.symm.trans cons
  have h1 := congrArg (·[1]?) eq
  rw [List.getElem?_drop] at h1
  simpa only [List.getElem?_cons_succ, spine_zero_self] using h1

theorem hasSubscriber_of_posm {t : U256} {w w' : World}
    (posm : ∀ k, sload Posm.addr w' k = sload Posm.addr w k) :
    Lp.hasSubscriber w' t = Lp.hasSubscriber w t := by
  unfold Lp.hasSubscriber Posm.info
  rw [posm]

theorem subscriber_of_posm {t : U256} {w w' : World}
    (posm : ∀ k, sload Posm.addr w' k = sload Posm.addr w k) :
    Lp.subscriber w' t = Lp.subscriber w t := by
  unfold Lp.subscriber
  rw [posm]

theorem SubOk.of_posm {t : U256} {w w' : World} (h : SubOk t w)
    (posm : ∀ k, sload Posm.addr w' k = sload Posm.addr w k) : SubOk t w' := by
  intro has
  rw [subscriber_of_posm posm]
  rw [hasSubscriber_of_posm posm] at has
  exact h has

theorem subOk_respect (t : U256) : BooksRespect (SubOk t) :=
  fun _ _ same h => h.of_posm same.1

theorem SubOk.of_unsubscribed {t : U256} {w : World} (h : Lp.hasSubscriber w t = false) :
    SubOk t w := fun has => by rw [h] at has; cases has

theorem SubOk.of_freshPosm {s : State} {t : U256} (fresh : FreshPosm s)
    (notPlain : ∀ n < Posm.plainSlots, hashSlot (Posm.tokenPre t Posm.infoBase) 0 ≠ n) :
    SubOk t (stateWorld s) := by
  apply SubOk.of_unsubscribed
  rw [hasSubscriber_iff_mod]
  have slot : sload Posm.addr (stateWorld s) (tokenSlot t Posm.infoBase) = 0 := by
    unfold sload stateWorld tokenSlot
    rcases fresh.2 (hashSlot (Posm.tokenPre t Posm.infoBase) 0).toU256 with h | h | h | h
    · exact absurd ((U256.toNat_toU256_of_lt (hashSlot_lt _ _)).symm.trans h) (notPlain Posm.nameSlot (by decide))
    · exact absurd ((U256.toNat_toU256_of_lt (hashSlot_lt _ _)).symm.trans h) (notPlain Posm.symbolSlot (by decide))
    · exact absurd ((U256.toNat_toU256_of_lt (hashSlot_lt _ _)).symm.trans h) (notPlain Posm.nextTokenIdSlot (by decide))
    · change ((s.getStorage Posm.addr).get (hashSlot (Posm.tokenPre t Posm.infoBase) 0).toU256).toNat = 0
      rw [h]; rfl
  rw [slot]; rfl

theorem manager_not_precompile_addr (b : BlockContext) : ¬ b.rules.isPrecompile manager := by
  have h := manager_not_precompile b
  rw [show Blanc.Lift.UniswapV4.PositionManager.GasToCall.managerWord.toAddress = manager from by
    decide +kernel] at h
  exact h

/-- What the subscriber-invariant frame carry assumes of a listed execution region `L`. -/
structure SubHyps (L : List Item) (t : U256) : Prop where
  runs : PosmCodeRunsIn L
  apartC : ManagerConstApartIn L
  posmApart : ∀ F, Listed L F → PosmFrame F → PosmPreApart (ownHashes F ++ subWatched t)
  zeroCodeless : ZeroCodelessIn L

/-! ## Part 1: Unlocked finishing frames preserve `hasSubscriber = false` -/

theorem unlockedUnsubCarry {L : List Item} {t : U256} (h : SubHyps L t) :
    SpineCarry (UnlockFrm L) (fun _ => False) (UnlockedUnsub t) (fun _ => True) where
  instruction _ _ _ := trivial
  next := by
    intro F i c frm upTo
    let node : Frame.Run.Node := ⟨c.r, c.out, .next c.stepped c.rest⟩
    have at_ : (Frame.Run.spine F.run)[i]? = some node := c.onSpine
    have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? at_
    have cur : UnlockedUnsub t c.r.state.world := upTo i (Nat.le_refl i) node at_
    have start : Unlocked F.start.state.world := (upTo 0 (Nat.zero_le _) F (spine_zero_self F)).1
    have unlNext : Unlocked c.state.world :=
      unlockCarry_next h.apartC c frm (fun j hj n hn => (upTo j hj n hn).1)
    refine ⟨unlNext, ?_⟩
    have ctx : c.r.context = F.start.context := spine_context F.run node member
    by_cases recipient : F.start.context.recipient = Posm.addr
    · have frame := frm.scope.posmFrame recipient
      have apart := h.posmApart F frm.scope.listed frame
      rcases PosmFrame.next_word frame frm.scope.posmCodedStart c (k := tokenSlot t Posm.infoBase)
          (hashSlot_lt _ _) with same | ⟨store, written⟩
      · rw [hasSubscriber_iff_mod, same, ← hasSubscriber_iff_mod]
        exact cur.2
      · have low0 := posm_unlocked_store_info frame frm.scope.facts.frameSized_core apart
          frm.scope.facts.stored (manager_not_precompile_addr F.start.context.block)
          (fun g gF _ => frm.nodes h.runs h.apartC start g gF) store
        rw [hasSubscriber_iff_mod, written]
        exact low0
    · rw [hasSubscriber_of_posm (c.sload_other (frm.scope.posmCoded member) (by rw [ctx]; exact recipient))]
      exact cur.2
  halt := by
    intro F i c frm upTo e out finished
    let node : Frame.Run.Node := ⟨c.r, c.out, .halt c.stepped⟩
    have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
    have cur : UnlockedUnsub t c.r.state.world := upTo i (Nat.le_refl i) node c.onSpine
    have ctx : c.r.context = F.start.context := spine_context F.run node member
    have safe : c.r.context.recipient ≠ Posm.addr ∨ c.r.getOp ≠ some (.halt .selfdestruct) := by
      by_cases recipient : F.start.context.recipient = Posm.addr
      · exact .inr ((frm.scope.posmFrame recipient).not_selfdestruct member)
      · exact .inl (by rw [ctx]; exact recipient)
    have storage := c.storage_kept (protected_of_code (frm.scope.posmCoded member)) safe e out finished
    have hPosm : ∀ k, sload Posm.addr e.state.world k = sload Posm.addr c.r.state.world k :=
      fun k => by unfold sload; rw [storage]
    exact ⟨unlockCarry_halt c frm (fun j hj n hn => (upTo j hj n hn).1) e out finished,
      (hasSubscriber_of_posm hPosm).trans cur.2⟩
  callDone := by
    intro F i c frm upTo
    let node : Frame.Run.Node := ⟨c.r, c.out, .callDone c.stepped c.entered c.returned c.rest⟩
    have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
    have cur : UnlockedUnsub t c.r.state.world := upTo i (Nat.le_refl i) node c.onSpine
    have keptP := c.kept.2 Posm.addr (.inr (frm.scope.posmCoded member))
    exact ⟨⟨unlocked_of_transient_eq (DoneAt.kept c).1 cur.1,
      (hasSubscriber_of_posm keptP.sload_eq).trans cur.2⟩, trivial⟩
  enter := by
    intro F i c frm upTo
    have cur : UnlockedUnsub t c.r.state.world := upTo i (Nat.le_refl i) c.node c.onSpine
    have wordsM := (callRan_entry_words (n := c.node) rfl (frm.scope.managerCoded c.node_mem)).2.1 unlockedSlot
    have wordsP := (callRan_entry_words (n := c.node) rfl (frm.scope.posmCoded c.node_mem)).1
    refine ⟨?_, (hasSubscriber_of_posm wordsP).trans cur.2⟩
    unfold Unlocked at cur ⊢; rw [wordsM]; exact cur.1
  rollback := by
    intro F i c frm upTo failed
    have cur : UnlockedUnsub t c.r.state.world := upTo i (Nat.le_refl i) c.node c.onSpine
    have keptP := c.rollback_words failed
    have hPosm : ∀ k, sload Posm.addr c.state.world k = sload Posm.addr c.r.state.world k :=
      fun k => by unfold sload; rw [(keptP.2 Posm.addr).1]
    exact ⟨unlocked_of_transient_eq keptP.1 cur.1, (hasSubscriber_of_posm hPosm).trans cur.2⟩
  jumped _ _ jump := jump.elim
  descend := by
    intro F i c frm _ _ kept _
    exact ⟨frm.scope.child h.runs c kept,
      Frame.finished_of_settlementCommits ((succeeded_bind_settle c.f c.raw).symm.trans kept)⟩
  returned := by
    intro F i c frm _ kept _ exits
    obtain ⟨e, rawEq, keptM⟩ := c.returned_kept (frm.scope.managerCoded c.node_mem) kept
    obtain ⟨e', rawEq', keptP⟩ := c.returned_kept (frm.scope.posmCoded c.node_mem) kept
    cases Except.ok.inj (rawEq.symm.trans rawEq')
    have hExit := exits e rawEq
    exact ⟨unlocked_of_accountKept keptM hExit.1,
      (hasSubscriber_of_posm keptP.sload_eq).trans hExit.2⟩
  callSeen _ _ _ _ _ := trivial

/-! ## Part 2: Every finishing frame in scope preserves `SubOk t` -/

private theorem spine_exit_eq (F : Frame.Run.Node) :
    ∀ {x : Frame.Run.Node}, x ∈ Frame.Run.spine F.run → x.exit = F.exit := by
  induction F using Frame.Run.Node.strongRec with
  | step F ih =>
  rcases F with ⟨r, out, run⟩
  cases run with
  | halt _ | callDoneEnd _ _ _ | callRanEnd _ _ _ _ =>
    intro x hx; rw [Frame.Run.spine, List.mem_singleton] at hx; subst hx; rfl
  | next _ rest =>
    intro x hx; rw [Frame.Run.spine, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rfl
    · exact ih ⟨_, out, rest⟩ (.single List.mem_cons_self) hx
  | callDone _ _ _ rest =>
    intro x hx; rw [Frame.Run.spine, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rfl
    · exact ih ⟨_, out, rest⟩ (.single List.mem_cons_self) hx
  | callRan _ _ _ _ rest =>
    intro x hx; rw [Frame.Run.spine, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rfl
    · exact ih ⟨_, out, rest⟩ (.single (List.mem_cons_of_mem _ List.mem_cons_self)) hx

/-- Child node of a `callRan` on `F`'s spine is strictly smaller than `F` in `Frame.Run.Node.lt`. -/
private theorem child_lt_of_spine {F : Frame.Run.Node} {i : Nat} (c : RanAt F i) :
    Frame.Run.Node.lt c.childNode F := by
  have h1 : Frame.Run.Node.lt c.childNode c.node := .single List.mem_cons_self
  have le_spine : ∀ (G : Frame.Run.Node) {x : Frame.Run.Node},
      x ∈ Frame.Run.spine G.run → c.childNode.lt x → c.childNode.lt G := by
    intro G
    induction G using Frame.Run.Node.strongRec with
    | step G ih =>
    rcases G with ⟨r, out, run⟩
    cases run with
    | halt _ | callDoneEnd _ _ _ | callRanEnd _ _ _ _ =>
      intro x hx hlt; rw [Frame.Run.spine, List.mem_singleton] at hx; subst hx; exact hlt
    | next _ rest =>
      intro x hx hlt; rw [Frame.Run.spine, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hlt
      · exact .trans (ih ⟨_, out, rest⟩ (.single List.mem_cons_self) hx hlt) (.single List.mem_cons_self)
    | callDone _ _ _ rest =>
      intro x hx hlt; rw [Frame.Run.spine, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hlt
      · exact .trans (ih ⟨_, out, rest⟩ (.single List.mem_cons_self) hx hlt) (.single List.mem_cons_self)
    | callRan _ _ _ _ rest =>
      intro x hx hlt; rw [Frame.Run.spine, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hlt
      · exact .trans (ih ⟨_, out, rest⟩ (.single (List.mem_cons_of_mem _ List.mem_cons_self)) hx hlt)
          (.single (List.mem_cons_of_mem _ List.mem_cons_self))
  exact le_spine F c.node_mem h1

/-- From `BurnLiquidityWorld F W0 W` with `info[t] = 0` at `W0`, `t` stays unsubscribed at `W`. -/
private theorem burnLiquidityWorld_unsubscribed {L : List Item} {t : U256} (h : SubHyps L t)
    {F : Frame.Run.Node} (frm : UnlockFrm L F) {W0 W : World}
    (h0 : (W0.state.get Posm.addr).storage.get (keccakTwoWords t 9) = 0)
    (hbr : BurnLiquidityWorld F W0 W) : Lp.hasSubscriber W t = false := by
  have unsub0 : Lp.hasSubscriber W0 t = false := by
    rw [hasSubscriber_iff_mod]
    have keyEq : (tokenSlot t Posm.infoBase).toU256 = keccakTwoWords t 9 :=
      tokenSlot_toU256 t Posm.infoBase
    unfold sload
    rw [keyEq, h0]
    rfl
  rcases hbr with rfl | ⟨c, c', s, cIn, cNext, cW0, cSpawn, cMgr, cSel, ⟨out, gl, mt, sub, tr, cSucc⟩, rfl⟩
  · exact unsub0
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp cIn
    rcases c with ⟨cr, cout, crun⟩
    cases crun with
    | halt _ | callDoneEnd _ _ _ | callRanEnd _ _ _ _ => cases cNext
    | next _ _ => cases cSpawn
    | callDone stepped entered returned rest =>
      cases cNext
      cases cSpawn
      let d : DoneAt F j := ⟨cr, _, _, _, _, _, cout, stepped, entered, returned, rest, hj⟩
      have keptP := (DoneAt.kept d).2 Posm.addr (.inr (frm.scope.posmCoded cIn))
      rw [hasSubscriber_of_posm keptP.sload_eq, cW0]
      exact unsub0
    | @callRan _ f pending pc chStart chRaw resState _ stepped entered childRun returned rest =>
      cases cNext
      cases cSpawn
      let rAt : RanAt F j :=
        ⟨cr, f, pending, pc, chStart, chRaw, resState, cout, stepped, entered, childRun, returned, rest, hj⟩
      have kept : succeeded rAt.made.result = true := by
        dsimp only at cSucc
        change succeeded (chRaw >>= settle f) = true
        rw [cSucc]; rfl
      have frmC : UnlockFrm L rAt.childNode :=
        ⟨frm.scope.child h.runs rAt kept,
          Frame.finished_of_settlementCommits ((succeeded_bind_settle f chRaw).symm.trans kept)⟩
      have ctxC : rAt.childNode.start.context = f.message.context := Frame.enter_run_context entered
      have recC : rAt.childNode.start.context.recipient = manager := by
        rw [ctxC]; exact cMgr
      have mgrC : ManagerFrame rAt.childNode := frmC.scope.managerFrame recC
      have selC : calldataSelector rAt.childNode.start.context.calldata = selModifyLiquidity := by
        rw [ctxC]; exact cSel
      have selWord := managerSelectorWord_of_selector (by decide) (selC.trans selModifyLiquidity_eq)
      have unlC : Unlocked rAt.childNode.start.state.world :=
        (manager_modifyLiquidity_parameters mgrC frmC.finished frmC.scope.facts.frameSized_core selWord).1
      have wordsP := (callRan_entry_words (n := rAt.node) rfl (frm.scope.posmCoded rAt.node_mem)).1
      have unsubC : Lp.hasSubscriber rAt.childNode.start.state.world t = false := by
        change Lp.hasSubscriber rAt.cr.state.world t = false
        rw [hasSubscriber_of_posm wordsP]
        change Lp.hasSubscriber cr.state.world t = false
        rw [cW0]
        exact unsub0
      have carried := ((unlockedUnsubCarry h).frame rAt.childNode frmC ⟨unlC, unsubC⟩).2.1
      obtain ⟨e, rawEq, keptP⟩ := rAt.returned_kept (frm.scope.posmCoded rAt.node_mem) kept
      rw [hasSubscriber_of_posm keptP.sload_eq]
      exact (carried e rawEq frmC.finished).2

/-- A node on `F`'s spine whose `SSTORE` writes a slot `k` distinct from `info[t]` and
`subscriber[t]` preserves `SubOk t`. -/
private theorem subOk_step_other_posm {F : Frame.Run.Node} {t : U256} {i : Nat} (c : NextAt F i)
    (frame : PosmFrame F) (posmCoded : (F.start.state.world.state.get Posm.addr).code.size ≠ 0)
    (noInfo : ¬ StoreTo F ⟨c.r, c.out, .next c.stepped c.rest⟩ (tokenSlot t Posm.infoBase))
    (noSub : ¬ StoreTo F ⟨c.r, c.out, .next c.stepped c.rest⟩ (tokenSlot t Posm.subscriberBase))
    (cur : SubOk t c.r.state.world) : SubOk t c.state.world := by
  have sameInfo : sload Posm.addr c.state.world (tokenSlot t Posm.infoBase) =
      sload Posm.addr c.r.state.world (tokenSlot t Posm.infoBase) := by
    rcases PosmFrame.next_word frame posmCoded c (k := tokenSlot t Posm.infoBase) (hashSlot_lt _ _)
      with same | ⟨st, _⟩
    · exact same
    · exact absurd st noInfo
  have sameSub : sload Posm.addr c.state.world (tokenSlot t Posm.subscriberBase) =
      sload Posm.addr c.r.state.world (tokenSlot t Posm.subscriberBase) := by
    rcases PosmFrame.next_word frame posmCoded c (k := tokenSlot t Posm.subscriberBase) (hashSlot_lt _ _)
      with same | ⟨st, _⟩
    · exact same
    · exact absurd st noSub
  intro has
  unfold Lp.subscriber
  change wordAddr (sload Posm.addr c.state.world (tokenSlot t Posm.subscriberBase)) ≠ 0
  rw [sameSub]
  apply cur
  unfold Lp.hasSubscriber Posm.info at has ⊢
  change decide (bits (sload Posm.addr c.state.world (tokenSlot t Posm.infoBase)) 0 8 ≠ 0) = true at has
  rw [sameInfo] at has
  exact has

/-- Walking a suffix of `F`'s spine from node `n` to `F`'s finished exit preserves `SubOk t`
whenever every `SSTORE` on `n`'s spine preserves `SubOk t` and every kept child call preserves
`SubOk t`. -/
private theorem subOk_spine_walk {L : List Item} {t : U256}
    {F : Frame.Run.Node} (frm : UnlockFrm L F)
    (ihChild : ∀ {j : Nat} (c : RanAt F j), succeeded c.made.result = true →
      SubOk t c.childNode.start.state.world →
      ∀ e, c.childNode.exit = .ok e → SubOk t e.state.world)
    {n : Frame.Run.Node} (inF : n ∈ Frame.Run.spine F.run)
    (stepOk : ∀ (j : Nat) (c : NextAt F j),
      (⟨c.r, c.out, .next c.stepped c.rest⟩ : Frame.Run.Node) ∈ Frame.Run.spine n.run →
      SubOk t c.r.state.world → SubOk t c.state.world)
    (cur : SubOk t n.start.state.world) :
    ∀ e, F.exit = .ok e → SubOk t e.state.world := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp inF
  -- Induct on the remaining run of `n`.
  suffices aux : ∀ (m : Frame.Run.Node) (j : Nat),
      (Frame.Run.spine F.run)[j]? = some m →
      (∀ (idx : Nat) (c : NextAt F idx),
        (⟨c.r, c.out, .next c.stepped c.rest⟩ : Frame.Run.Node) ∈ Frame.Run.spine m.run →
        SubOk t c.r.state.world → SubOk t c.state.world) →
      SubOk t m.start.state.world →
      ∀ e, m.exit = .ok e → SubOk t e.state.world by
    have exitEq : n.exit = F.exit := spine_exit_eq F inF
    intro e he
    exact aux n k hk stepOk cur e (exitEq.trans he)
  intro m
  induction m using Frame.Run.Node.strongRec with
  | step m ih =>
  rcases m with ⟨r, out, run⟩
  cases run with
  | halt stepped =>
    intro j hj _ cur e he
    have member : (⟨r, out, .halt stepped⟩ : Frame.Run.Node) ∈ Frame.Run.spine F.run :=
      List.mem_of_getElem? hj
    have ctx : r.context = F.start.context := spine_context F.run _ member
    have exitEq : out = F.exit := spine_exit_eq F member
    have fin : Frame.rawFinished out = true := by rw [exitEq]; exact frm.finished
    have safe : r.context.recipient ≠ Posm.addr ∨ r.getOp ≠ some (.halt .selfdestruct) := by
      by_cases recipient : F.start.context.recipient = Posm.addr
      · exact .inr ((frm.scope.posmFrame recipient).not_selfdestruct member)
      · exact .inl (by rw [ctx]; exact recipient)
    let hAt : HaltAt F j := ⟨r, out, stepped, hj⟩
    have storage := hAt.storage_kept (protected_of_code (frm.scope.posmCoded member)) safe e he fin
    exact cur.of_posm fun slot => by unfold sload; rw [storage]
  | next stepped rest =>
    intro j hj stepOk cur e he
    let nAt : NextAt F j := ⟨r, _, _, out, stepped, rest, hj⟩
    have nextCur : SubOk t nAt.state.world := stepOk j nAt (spine_self_mem _) cur
    exact ih ⟨_, out, rest⟩ (.single List.mem_cons_self) (j + 1) (spine_succ_next hj rfl)
      (fun idx c hc => stepOk idx c (by rw [Frame.Run.spine]; exact List.mem_cons_of_mem _ hc)) nextCur e he
  | callDone stepped entered returned rest =>
    intro j hj stepOk cur e he
    have member : (⟨r, out, .callDone stepped entered returned rest⟩ : Frame.Run.Node) ∈
        Frame.Run.spine F.run := List.mem_of_getElem? hj
    let dAt : DoneAt F j := ⟨r, _, _, _, _, _, out, stepped, entered, returned, rest, hj⟩
    have keptP := (DoneAt.kept dAt).2 Posm.addr (.inr (frm.scope.posmCoded member))
    exact ih ⟨_, out, rest⟩ (.single List.mem_cons_self) (j + 1) (spine_succ_next hj rfl)
      (fun idx c hc => stepOk idx c (by rw [Frame.Run.spine]; exact List.mem_cons_of_mem _ hc))
      (cur.of_posm keptP.sload_eq) e he
  | callDoneEnd stepped entered returned =>
    intro j hj _ _ e _
    have exitEq : out = F.exit := spine_exit_eq F (List.mem_of_getElem? hj)
    have fin : Frame.rawFinished out = true := by rw [exitEq]; exact frm.finished
    rw [resumeCaller_error_rawFinished returned] at fin
    cases fin
  | callRan stepped entered childRun returned rest =>
    intro j hj stepOk cur e he
    let rAt : RanAt F j :=
      ⟨r, _, _, _, _, _, _, out, stepped, entered, childRun, returned, rest, hj⟩
    have nextCur : SubOk t rAt.state.world := by
      by_cases kept : succeeded rAt.made.result = true
      · have wordsP := (callRan_entry_words (n := rAt.node) rfl (frm.scope.posmCoded rAt.node_mem)).1
        have childStart : SubOk t rAt.childNode.start.state.world := cur.of_posm wordsP
        obtain ⟨ec, rawEq, keptP⟩ := rAt.returned_kept (frm.scope.posmCoded rAt.node_mem) kept
        exact (ihChild rAt kept childStart ec rawEq).of_posm keptP.sload_eq
      · have failed : succeeded rAt.made.result = false := Bool.eq_false_iff.mpr kept
        exact cur.of_posm fun slot => by unfold sload; rw [((rAt.rollback_words failed).2 Posm.addr).1]
    exact ih ⟨_, out, rest⟩ (.single (List.mem_cons_of_mem _ List.mem_cons_self))
      (j + 1) (spine_succ_next hj rfl)
      (fun idx c hc => stepOk idx c (by rw [Frame.Run.spine]; exact List.mem_cons_of_mem _ hc)) nextCur e he
  | callRanEnd stepped entered childRun returned =>
    intro j hj _ _ e _
    have exitEq : out = F.exit := spine_exit_eq F (List.mem_of_getElem? hj)
    have fin : Frame.rawFinished out = true := by rw [exitEq]; exact frm.finished
    rw [resumeCaller_error_rawFinished returned] at fin
    cases fin

/-- Walking a spine segment from `m` up to a later node `target ∈ spine m.run` preserves `SubOk t`
whenever every `SSTORE` strictly before `target` preserves `SubOk t` and every kept child call
strictly before `target` preserves `SubOk t`. -/
private theorem subOk_spine_upto {L : List Item} {t : U256}
    {F : Frame.Run.Node} (frm : UnlockFrm L F)
    (ihChild : ∀ {j : Nat} (c : RanAt F j), succeeded c.made.result = true →
      SubOk t c.childNode.start.state.world →
      ∀ e, c.childNode.exit = .ok e → SubOk t e.state.world)
    {m target : Frame.Run.Node} (mInF : m ∈ Frame.Run.spine F.run)
    (tInM : target ∈ Frame.Run.spine m.run)
    (stepOk : ∀ (j : Nat) (c : NextAt F j),
      (⟨c.r, c.out, .next c.stepped c.rest⟩ : Frame.Run.Node) ∈ Frame.Run.spine m.run →
      (⟨c.r, c.out, .next c.stepped c.rest⟩ : Frame.Run.Node) ∉ Frame.Run.spine target.run →
      SubOk t c.r.state.world → SubOk t c.state.world)
    (cur : SubOk t m.start.state.world) : SubOk t target.start.state.world := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp mInF
  suffices aux : ∀ (m : Frame.Run.Node) (k : Nat),
      (Frame.Run.spine F.run)[k]? = some m →
      target ∈ Frame.Run.spine m.run →
      (∀ (j : Nat) (c : NextAt F j),
        (⟨c.r, c.out, .next c.stepped c.rest⟩ : Frame.Run.Node) ∈ Frame.Run.spine m.run →
        (⟨c.r, c.out, .next c.stepped c.rest⟩ : Frame.Run.Node) ∉ Frame.Run.spine target.run →
        SubOk t c.r.state.world → SubOk t c.state.world) →
      SubOk t m.start.state.world → SubOk t target.start.state.world from
    aux m k hk tInM stepOk cur
  intro m
  induction m using Frame.Run.Node.strongRec with
  | step m ih =>
  rcases m with ⟨r, out, run⟩
  cases run with
  | halt stepped =>
    intro k _ tInM _ cur
    rw [Frame.Run.spine, List.mem_singleton] at tInM
    subst tInM; exact cur
  | next stepped rest =>
    intro k hk tInM stepOk cur
    rw [Frame.Run.spine, List.mem_cons] at tInM
    rcases tInM with rfl | tInRest
    · exact cur
    · have notIn : (⟨r, out, .next stepped rest⟩ : Frame.Run.Node) ∉ Frame.Run.spine target.run := by
        intro mem
        have len1 : (Frame.Run.spine target.run).length ≤ (Frame.Run.spine rest).length :=
          (spine_suffix_of_mem (nd := ⟨_, out, rest⟩) tInRest).length_le
        have len2 : (Frame.Run.spine (Frame.Run.next stepped rest)).length ≤ (Frame.Run.spine target.run).length :=
          (spine_suffix_of_mem (nd := target) mem).length_le
        simp only [Frame.Run.spine, List.length_cons] at len2
        omega
      let nAt : NextAt F k := ⟨r, _, _, out, stepped, rest, hk⟩
      have nextCur := stepOk k nAt (spine_self_mem _) notIn cur
      exact ih ⟨_, out, rest⟩ (.single List.mem_cons_self)
        (k + 1) (spine_succ_next hk rfl) tInRest
        (fun idx c hc hnot => stepOk idx c (by rw [Frame.Run.spine]; exact List.mem_cons_of_mem _ hc) hnot) nextCur
  | callDone stepped entered returned rest =>
    intro k hk tInM stepOk cur
    rw [Frame.Run.spine, List.mem_cons] at tInM
    rcases tInM with rfl | tInRest
    · exact cur
    · let dAt : DoneAt F k := ⟨r, _, _, _, _, _, out, stepped, entered, returned, rest, hk⟩
      have keptP := (DoneAt.kept dAt).2 Posm.addr (.inr (frm.scope.posmCoded (List.mem_of_getElem? hk)))
      exact ih ⟨_, out, rest⟩ (.single List.mem_cons_self)
        (k + 1) (spine_succ_next hk rfl) tInRest
        (fun idx c hc hnot => stepOk idx c (by rw [Frame.Run.spine]; exact List.mem_cons_of_mem _ hc) hnot)
        (cur.of_posm keptP.sload_eq)
  | callDoneEnd stepped entered returned =>
    intro k _ tInM _ cur
    rw [Frame.Run.spine, List.mem_singleton] at tInM
    subst tInM; exact cur
  | callRan stepped entered childRun returned rest =>
    intro k hk tInM stepOk cur
    rw [Frame.Run.spine, List.mem_cons] at tInM
    rcases tInM with rfl | tInRest
    · exact cur
    · let rAt : RanAt F k :=
        ⟨r, _, _, _, _, _, _, out, stepped, entered, childRun, returned, rest, hk⟩
      have nextCur : SubOk t rAt.state.world := by
        by_cases kept : succeeded rAt.made.result = true
        · have wordsP := (callRan_entry_words (n := rAt.node) rfl (frm.scope.posmCoded rAt.node_mem)).1
          have childStart : SubOk t rAt.childNode.start.state.world := cur.of_posm wordsP
          obtain ⟨ec, rawEq, keptP⟩ := rAt.returned_kept (frm.scope.posmCoded rAt.node_mem) kept
          exact (ihChild rAt kept childStart ec rawEq).of_posm keptP.sload_eq
        · have failed : succeeded rAt.made.result = false := Bool.eq_false_iff.mpr kept
          exact cur.of_posm fun slot => by unfold sload; rw [((rAt.rollback_words failed).2 Posm.addr).1]
      exact ih ⟨_, out, rest⟩ (.single (List.mem_cons_of_mem _ List.mem_cons_self))
        (k + 1) (spine_succ_next hk rfl) tInRest
        (fun idx c hc hnot => stepOk idx c (by rw [Frame.Run.spine]; exact List.mem_cons_of_mem _ hc) hnot) nextCur
  | callRanEnd stepped entered childRun returned =>
    intro k _ tInM _ cur
    rw [Frame.Run.spine, List.mem_singleton] at tInM
    subst tInM; exact cur

/-- **Every finishing frame in scope preserves `SubOk t`.** -/
theorem subOk_frame {L : List Item} {t : U256} (h : SubHyps L t) :
    ∀ F : Frame.Run.Node, UnlockFrm L F → SubOk t F.start.state.world →
      ∀ e, F.exit = .ok e → SubOk t e.state.world := by
  intro F
  induction F using Frame.Run.Node.strongRec with
  | step F ih =>
  intro frm start e he
  have ihChild : ∀ {j : Nat} (c : RanAt F j), succeeded c.made.result = true →
      SubOk t c.childNode.start.state.world →
      ∀ ec, c.childNode.exit = .ok ec → SubOk t ec.state.world := by
    intro j c kept childStart ec hec
    have frmC : UnlockFrm L c.childNode :=
      ⟨frm.scope.child h.runs c kept,
        Frame.finished_of_settlementCommits ((succeeded_bind_settle c.f c.raw).symm.trans kept)⟩
    exact ih c.childNode (child_lt_of_spine c) frmC childStart ec hec
  by_cases recipient : F.start.context.recipient = Posm.addr
  · have frame := frm.scope.posmFrame recipient
    have apart := h.posmApart F frm.scope.listed frame
    have slotNe : tokenSlot t Posm.infoBase ≠ tokenSlot t Posm.subscriberBase := by
      intro eq
      unfold tokenSlot at eq
      rw [Posm.tokenPre_eq, Posm.tokenPre_eq] at eq
      have eqB := (pairPre_eq (apart.1 _ (List.mem_append_right _ List.mem_cons_self) _
        (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
        0 zeroOffset 0 zeroOffset eq).1).2
      exact absurd eqB (by decide)
    by_cases hsub : entrySelector F = selSubscribe
    · -- `subscribe` case: `SubPairOk F`.
      rcases posm_subscribe_pair hsub frame with noSt |
        ⟨tok, sub, w1, -, -, w1In, seen9, seen7, preW1, storesW1, zeroReverts, nzCase⟩
      · -- No `SSTORE` anywhere in `F`.
        refine subOk_spine_walk frm ihChild (spine_self_mem F) (fun j c hc cur => ?_) start e he
        exact subOk_step_other_posm c frame frm.scope.posmCodedStart
          (fun st => noSt _ hc st.2.1) (fun st => noSt _ hc st.2.1) cur
      · -- Reach `w1` with no `SSTORE` strictly before `w1`.
        have atW1 : SubOk t w1.start.state.world :=
          subOk_spine_upto frm ihChild (spine_self_mem F) w1In (fun j c hc notW1 cur =>
            subOk_step_other_posm c frame frm.scope.posmCodedStart
              (fun st => (preW1 _ hc notW1).1 st.2.1)
              (fun st => (preW1 _ hc notW1).1 st.2.1) cur) start
        -- A finishing node exists on `w1`'s spine.
        have ⟨finNode, finMem, finFlag⟩ := finish_mem_of_suffix (spine_suffix_of_mem w1In) frm.finished
        by_cases hsz : sub.toAddress = 0
        · -- Address zero is codeless at `w1`, so `subscribe` cannot finish.
          have stepMem : Item.step w1.start ∈ everywhere L :=
            frm.scope.listed _ (mem_everywhere (spine_step_mem_did F.run w1 w1In))
          have runsW1 : Lp.RunsPosm w1.start.context := by
            have ctxW1 := spine_context F.run w1 w1In
            exact ⟨by rw [ctxW1]; exact recipient, by rw [ctxW1]; exact frame.code⟩
          have noCode0 : (w1.start.state.world.state.get 0).code.size = 0 :=
            h.zeroCodeless w1.start stepMem runsW1
          have absurdFin := (zeroReverts hsz noCode0 finNode finMem).2
          rw [absurdFin] at finFlag
          cases finFlag
        · -- `sub.toAddress ≠ 0`: cannot revert before `nx2`, so `nx2` is reached.
          rcases nzCase hsz with noFin | ⟨nx2, nx2In, preNx2, subAtNx2, noStNx2⟩
          · have absurdFin := (noFin finNode finMem).2
            rw [absurdFin] at finFlag
            cases finFlag
          · have nx2InF : nx2 ∈ Frame.Run.spine F.run := spine_mem_spine_trans w1In nx2In
            have atNx2 : SubOk t nx2.start.state.world := by
              by_cases htok : tok = t
              · subst htok
                intro _
                unfold Lp.subscriber sload
                have keyEq : (hashSlot (Posm.tokenPre tok Posm.subscriberBase) 0).toU256 =
                    keccakTwoWords tok 7 := tokenSlot_toU256 tok Posm.subscriberBase
                rw [keyEq]
                have hrec := beq_iff_eq.mp frame.runsAs
                rw [hrec] at subAtNx2
                rw [wordAddr_of_toNat, subAtNx2]
                exact hsz
              · -- `tok ≠ t`: every `SSTORE` on `w1`'s spine writes `tok`'s slots, disjoint from `t`'s!
                refine subOk_spine_upto frm ihChild w1In nx2In (fun j c hc _ cur => ?_) atW1
                refine subOk_step_other_posm c frame frm.scope.posmCodedStart (fun st => ?_) (fun st => ?_) cur
                · rcases storesW1 _ hc st.2.1 with k9 | k7
                  · have eq := st.2.2
                    unfold tokenSlot at eq
                    rw [Posm.tokenPre_eq, k9, ← pairPre_zero] at eq
                    exact htok (pairPre_eq (apart.1 _ (List.mem_append_left _ seen9) _
                      (List.mem_append_right _ List.mem_cons_self) 0 zeroOffset 0 zeroOffset eq).1).1
                  · have eq := st.2.2
                    unfold tokenSlot at eq
                    rw [Posm.tokenPre_eq, k7, ← pairPre_zero] at eq
                    exact absurd (pairPre_eq (apart.1 _ (List.mem_append_left _ seen7) _
                      (List.mem_append_right _ List.mem_cons_self) 0 zeroOffset 0 zeroOffset eq).1).2
                      (by decide)
                · rcases storesW1 _ hc st.2.1 with k9 | k7
                  · have eq := st.2.2
                    unfold tokenSlot at eq
                    rw [Posm.tokenPre_eq, k9, ← pairPre_zero] at eq
                    exact absurd (pairPre_eq (apart.1 _ (List.mem_append_left _ seen9) _
                      (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
                      0 zeroOffset 0 zeroOffset eq).1).2 (by decide)
                  · have eq := st.2.2
                    unfold tokenSlot at eq
                    rw [Posm.tokenPre_eq, k7, ← pairPre_zero] at eq
                    exact htok (pairPre_eq (apart.1 _ (List.mem_append_left _ seen7) _
                      (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
                      0 zeroOffset 0 zeroOffset eq).1).1
            -- From `nx2` to exit: no more `SSTORE`s!
            exact subOk_spine_walk frm ihChild nx2InF (fun j c hc cur =>
              subOk_step_other_posm c frame frm.scope.posmCodedStart
                (fun st => noStNx2 _ hc st.2.1) (fun st => noStNx2 _ hc st.2.1) cur) atNx2 e he
    · -- Non-`subscribe` `PositionManager` frame: `posm_nonSub_store_rule`.
      have rules := posm_nonSub_store_rule hsub frame frm.scope.facts.frameSized_core apart
      refine subOk_spine_walk frm ihChild (spine_self_mem F) (fun j c hc cur => ?_) start e he
      let node : Frame.Run.Node := ⟨c.r, c.out, .next c.stepped c.rest⟩
      rcases PosmFrame.next_word frame frm.scope.posmCodedStart c (k := tokenSlot t Posm.infoBase)
          (hashSlot_lt _ _) with sameInfo | ⟨stInfo, wrInfo⟩
      · rcases PosmFrame.next_word frame frm.scope.posmCodedStart c (k := tokenSlot t Posm.subscriberBase)
            (hashSlot_lt _ _) with sameSub | ⟨stSub, _⟩
        · intro has
          unfold Lp.subscriber
          change wordAddr (sload Posm.addr c.state.world (tokenSlot t Posm.subscriberBase)) ≠ 0
          rw [sameSub]
          apply cur
          unfold Lp.hasSubscriber Posm.info at has ⊢
          change decide (bits (sload Posm.addr c.state.world (tokenSlot t Posm.infoBase)) 0 8 ≠ 0) = true at has
          rw [sameInfo] at has
          exact has
        · -- `subscriber[t]` written, `info[t]` unchanged!
          have unsubCur : Lp.hasSubscriber c.r.state.world t = false := by
            rcases (rules node hc stSub.2.1).subscriber stSub with low0 | ⟨W0, hW0, hbr⟩
            · rw [hasSubscriber_iff_mod]
              have keyEq : (tokenSlot t Posm.infoBase).toU256 = keccakTwoWords t 9 :=
                tokenSlot_toU256 t Posm.infoBase
              unfold sload; rw [keyEq]; exact low0
            · exact burnLiquidityWorld_unsubscribed h frm hW0 hbr
          apply SubOk.of_unsubscribed
          rw [hasSubscriber_iff_mod, sameInfo, ← hasSubscriber_iff_mod]
          exact unsubCur
      · -- `info[t]` written: low byte is `0`!
        apply SubOk.of_unsubscribed
        rw [hasSubscriber_iff_mod, wrInfo]
        exact (rules node hc stInfo.2.1).info stInfo
  · -- Non-`PositionManager` frame: every plain step preserves `Posm.addr` storage.
    refine subOk_spine_walk frm ihChild (spine_self_mem F) (fun j c hc cur => ?_) start e he
    have ctx : c.r.context = F.start.context := spine_context F.run _ hc
    exact cur.of_posm (c.sload_other (frm.scope.posmCoded hc) (by rw [ctx]; exact recipient))

/-! ## Part 3: History carry and block-in-progress carry -/

/-- `RootRule` for `SubOk t` over a block of the history. -/
theorem subOk_rootRule {hist : History} {t : U256} {block : Block.Run hist.cfg}
    (inHistory : block ∈ hist.runs) (h : SubHyps (blockDid block) t) :
    RootRule block (SubOk t) (fun _ => True) := by
  intro root inBlock codeP codeM entry _ _ atCheckpoint
  obtain ⟨atEntry, settles⟩ := root_books codeP codeM entry
  refine ⟨?_, trivial⟩
  by_cases kept : succeeded root.settled = true
  · obtain ⟨e, out, same⟩ := settles kept
    have frm : UnlockFrm (blockDid block) (rootNode root) :=
      ⟨ScopeFrame.ofRoot inHistory inBlock codeP codeM kept, root_finished kept⟩
    exact (subOk_frame h (rootNode root) frm (subOk_respect t _ _ atEntry atCheckpoint) e out).of_posm
      same.1
  · have failed : Frame.settlementCommits root.frame root.outcome = false := by
      rw [← succeeded_bind_settle]
      exact Bool.eq_false_iff.mpr kept
    rw [settledWorld_of_not_commits failed]
    exact atCheckpoint

/-- **The subscriber invariant holds at every block end from `posmFreshAt` through `target`**
(with `freshAt ≤ posmFreshAt` so `PoolManager.code` is already installed at `posmFreshAt`). -/
theorem subOk_history {hist : History} {freshAt posmFreshAt target : Nat} {read : World}
    {t : U256} {a : Address} {run : List Item}
    (forks : UnderManagerForks hist) (placed : ContractsInPlace hist freshAt posmFreshAt)
    (order : freshAt ≤ posmFreshAt) (leTarget : posmFreshAt ≤ target)
    (inHist : target < hist.runs.length)
    (mgrApart : ManagerSlotsApart hist read t run)
    (posmApart : PosmSlotsApart hist read t a run)
    (zeroCodeless : ∀ blk ∈ (hist.runs.take (target + 1)).drop (posmFreshAt + 1),
      ZeroCodelessIn (blockDid blk)) :
    CodesAt hist.runs[target].post.state ∧ SubOk t (stateWorld hist.runs[target].post.state) := by
  have persists : ∀ r ∈ hist.runs, CodePersistsFork r.fork :=
    fun r member => codePersistsFork_of_mem (forks r member)
  obtain ⟨⟨freshIn, freshM⟩, ⟨posmIn, freshP⟩⟩ := placed
  have mgrNil : ManagerSlotsApart hist read t [] :=
    WithdrawalSlotsApart.nil ⟨mgrApart, posmApart⟩ |>.1
  have posmRuns : ∀ blk ∈ hist.runs.drop (posmFreshAt + 1), PosmCodeRunsIn (blockDid blk) :=
    codeStaysStatement posmDelegatesToSelf hist freshAt posmFreshAt target forks
      ⟨⟨⟨freshIn, freshM⟩, ⟨posmIn, freshP⟩⟩, Nat.le_trans order leTarget, leTarget⟩
      (posmCodeHeldStatement hist freshAt posmFreshAt target forks
        ⟨⟨⟨freshIn, freshM⟩, ⟨posmIn, freshP⟩⟩, Nat.le_trans order leTarget, leTarget⟩)
  -- Helper: `PosmSlotsApart` says `tokenPre t infoBase` is clear of `Posm.plainSlots`.
  have infoNotPlain : ∀ n < Posm.plainSlots, hashSlot (Posm.tokenPre t Posm.infoBase) 0 ≠ n := by
    intro n hn eq
    unfold PosmSlotsApart PosmSlotsApartState AccountSlotsApart at posmApart
    have inWatch : Posm.tokenPre t Posm.infoBase ∈
        (hist.runs.flatMap fun r => hashedBy Posm.addr (blockDid r)) ++
          hashedBy Posm.addr run ++ (Posm.listedPre read t a ++ [asciiBytes "LockedBy"]) := by
      apply List.mem_append_right
      apply List.mem_append_left
      simp only [Posm.listedPre, Posm.tokenPreimages, List.mem_cons, true_or, or_true]
    have hbound := posmApart.2 _ inWatch
    unfold hashSlot at eq
    omega
  induction target, leTarget using Nat.le_induction with
  | base =>
    refine ⟨⟨freshP.1, ?_⟩, SubOk.of_freshPosm freshP infoNotPlain⟩
    exact (isHistory_code_cancun hist.isHistory persists managerCode_size_ne
      Owed.managerCode_not_designator freshAt freshIn freshM.1).1 posmFreshAt posmIn order
  | succ k hk ih =>
    have prevIn : k < hist.runs.length := Nat.lt_of_succ_lt inHist
    have prevZC : ∀ blk ∈ (hist.runs.take (k + 1)).drop (posmFreshAt + 1),
        ZeroCodelessIn (blockDid blk) := by
      intro blk hblk
      apply zeroCodeless blk
      obtain ⟨j, hj, hbj⟩ := List.mem_iff_getElem.mp hblk
      rw [List.getElem_drop, List.getElem_take] at hbj
      rw [List.length_drop, List.length_take] at hj
      have hj' : posmFreshAt + 1 + j < min (k + 2) hist.runs.length := by omega
      exact List.mem_iff_getElem.mpr ⟨j, by rw [List.length_drop, List.length_take]; omega,
        by rw [List.getElem_drop, List.getElem_take]; exact hbj⟩
    obtain ⟨codesPrev, subPrev⟩ := ih prevIn prevZC
    have parent := consecutive_block_boundary hist.isHistory k inHist
    rw [parent] at codesPrev subPrev
    have inRuns : hist.runs[k + 1] ∈ hist.runs := List.getElem_mem inHist
    have inDrop : hist.runs[k + 1] ∈ hist.runs.drop (posmFreshAt + 1) :=
      getElem_mem_drop inHist (by omega)
    have inSlice : hist.runs[k + 1] ∈ (hist.runs.take (k + 2)).drop (posmFreshAt + 1) := by
      refine List.mem_iff_getElem.mpr ⟨k - posmFreshAt, ?_, ?_⟩
      · rw [List.length_drop, List.length_take]; omega
      · rw [List.getElem_drop, List.getElem_take]
        congr 1
        omega
    have hyps : SubHyps (blockDid hist.runs[k + 1]) t :=
      ⟨posmRuns _ inDrop,
        managerConstApart_of_block inRuns mgrNil,
        fun F listed frame => posmPreApart_subWatched_of_watched
          (posmApart_of_block inRuns F listed frame a posmApart),
        zeroCodeless _ inSlice⟩
    exact (block_books (persists _ inRuns) (subOk_respect t) (subOk_rootRule inRuns hyps)
      ⟨codesPrev, subPrev⟩).1

/-- **Upgrade A (transaction headline): `SubscriberSetAtBlockEnd` proved from chain history.** -/
theorem subscriber_set_at_block_end {hist : History} {freshAt posmFreshAt readAt : Nat}
    {held : Holding} {run : List Item}
    (forks : UnderManagerForks hist)
    (readEnds : ReadAtBlockEnds hist freshAt posmFreshAt readAt held)
    (order : freshAt ≤ posmFreshAt)
    (apart : ∀ inHist : readAt < hist.runs.length,
      WithdrawalSlotsApartState hist hist.runs[readAt].post.state held.t held.owner run)
    (zeroCodeless : ∀ blk ∈ (hist.runs.take (readAt + 1)).drop (posmFreshAt + 1),
      ZeroCodelessIn (blockDid blk)) :
    SubscriberSetAtBlockEnd hist readAt held := by
  intro sub inHist
  let readW : World := stateWorld hist.runs[readAt].post.state
  have hMgr : ManagerSlotsApart hist readW held.t run := (apart inHist).1
  have hPosm : PosmSlotsApart hist readW held.t held.owner run := (apart inHist).2
  have hSub := (subOk_history (read := readW) forks readEnds.1.1 order readEnds.1.2.2 inHist
    hMgr hPosm zeroCodeless).2
  have has : Lp.hasSubscriber readW held.t = true := by
    obtain ⟨inHist', heldAs⟩ := readEnds.2.1
    exact heldAs.2.2.2.2.trans sub
  exact hSub has

/-- **Extending `SubOk t` through a block in progress `landing` to `execution.running.state.world`.** -/
theorem subOk_landing {hist : History} {freshAt posmFreshAt : Nat} {read : World}
    {t : U256} {a : Address} {run : List Item} {landing : BlockInProgress hist}
    {tx : Jaune.Transaction} {admitted : Transaction.Admitted} {execution : TopLevel.Execution}
    (forks : UnderManagerForks hist) (placed : ContractsInPlace hist freshAt posmFreshAt)
    (order : freshAt ≤ posmFreshAt) (isRun : IsRunAs landing tx admitted execution)
    (runsSpan : PosmCodeRunsIn (didSoFar landing))
    (mgrApart : ManagerSlotsApart hist read t run)
    (posmApart : PosmSlotsApart hist read t a run)
    (inRun : ∀ x ∈ everywhere (didSoFar landing), x ∈ everywhere run)
    (zeroCodelessHist : ∀ blk ∈ hist.runs.drop (posmFreshAt + 1), ZeroCodelessIn (blockDid blk))
    (zeroCodelessLanding : ZeroCodelessIn (didSoFar landing)) :
    CodesAt landing.state ∧ SubOk t landing.world ∧ SubOk t execution.running.state.world := by
  have hlen : 0 < hist.runs.length := Nat.lt_of_le_of_lt (Nat.zero_le _) placed.2.1
  have lastIn : hist.runs.length - 1 < hist.runs.length := Nat.sub_lt hlen Nat.zero_lt_one
  have leLast : posmFreshAt ≤ hist.runs.length - 1 := Nat.le_sub_one_of_lt placed.2.1
  have zcLast : ∀ blk ∈ (hist.runs.take (hist.runs.length - 1 + 1)).drop (posmFreshAt + 1),
      ZeroCodelessIn (blockDid blk) := by
    have eqTake : hist.runs.take (hist.runs.length - 1 + 1) = hist.runs :=
      List.take_of_length_le (by omega)
    rw [eqTake]
    exact zeroCodelessHist
  obtain ⟨codesEnd, subEnd⟩ :=
    subOk_history forks placed order leLast lastIn mgrApart posmApart zcLast
  rw [isHistory_last_post hist.isHistory hlen] at codesEnd subEnd
  -- Now carry across `landing.pre` and `landing.txs` using `recorded_books`.
  have forkP := codePersistsFork_of_mem landing.fork_mem
  have noGas : landing.block.rules.stateGas = none := forkP.1
  have onlySD : landing.block.rules.settlement.selfdestructOnlyCreated = true := forkP.2
  have rootsOK := landing_rootsOK landing
  have hypsLanding : SubHyps (didSoFar landing) t := by
    refine ⟨runsSpan, ?_, ?_, zeroCodelessLanding⟩
    · intro F listed frame fin sized
      have hashed : ∀ b ∈ frameHashes F,
          b ∈ (hist.runs.flatMap fun r => hashedBy manager (blockDid r)) ++ hashedBy manager run := by
        intro b member
        obtain ⟨node, inSpine, hashedAt⟩ := List.mem_filterMap.mp member
        apply List.mem_append_right
        refine List.mem_filterMap.mpr ⟨Item.step node.start,
          inRun _ (listed _ (mem_everywhere (spine_step_mem_did F.run node inSpine))), ?_⟩
        have ctx := spine_context F.run node inSpine
        have runsM : RunsAs manager node.start.context = true := by
          unfold RunsAs; rw [ctx]; exact frame.runsAs
        change (if RunsAs manager node.start.context = true then hashInput? node.start else none) = some b
        simp only [runsM, ite_true]
        exact hashedAt
      unfold ManagerSlotsApart ManagerSlotsApartState managerPositionWords AccountSlotsApart at mgrApart
      apply hashSlotsApart_of_spacing mgrApart.1 mgrApart.2
      intro b member
      rcases List.mem_append.mp member with own | const
      · exact List.mem_append_left _ (hashed b own)
      · exact List.mem_append_right _ (List.mem_append_right _ const)
    · intro F listed frame
      exact posmPreApart_subWatched_of_watched
        (frame.preApart_of_seen posmApart (.inr (hashStepsSeen_of_listed listed inRun)))
  have mkRule : ∀ (Relevant : TopLevel.Execution → Prop),
      (∀ root, Relevant root → root ∈ landing.pre.executions ++ landing.txs.executions) →
      RootRuleOn Relevant (SubOk t) (fun _ => True) := by
    intro Relevant hRel root hR codeP codeM entry _ _ atCheckpoint
    obtain ⟨atEntry, settles⟩ := root_books codeP codeM entry
    refine ⟨?_, trivial⟩
    by_cases kept : succeeded root.settled = true
    · obtain ⟨e, out, same⟩ := settles kept
      have inAll := hRel root hR
      have rootMem : ∀ x ∈ everywhere [executionDid root], x ∈ everywhere (didSoFar landing) := by
        intro x hx
        unfold didSoFar
        have hmem : executionDid root ∈ (landing.pre.executions ++ landing.txs.executions).map executionDid :=
          List.mem_map_of_mem inAll
        obtain ⟨pre, suf, heq⟩ := List.append_of_mem hmem
        rw [heq]
        exact mem_everywhere_append.mpr (.inr (mem_everywhere_append.mpr (.inl hx)))
      have listedRoot : Listed (didSoFar landing) (rootNode root) := fun x hx =>
        rootMem x ((mem_everywhere_executionDid_kept kept).mpr (.inr hx))
      have frm : UnlockFrm (didSoFar landing) (rootNode root) :=
        ⟨⟨(rootsOK root inAll).facts codeM, codeP.entry, codeP.executes, listedRoot⟩,
          root_finished kept⟩
      exact (subOk_frame hypsLanding (rootNode root) frm
        (subOk_respect t _ _ atEntry atCheckpoint) e out).of_posm same.1
    · have failed : Frame.settlementCommits root.frame root.outcome = false := by
        rw [← succeeded_bind_settle]
        exact Bool.eq_false_iff.mpr kept
      rw [settledWorld_of_not_commits failed]
      exact atCheckpoint
  have preRes := (recorded_books noGas onlySD (subOk_respect t) landing.preRan
    (mkRule _ fun _ h => List.mem_append_left _ h) ⟨codesEnd, subEnd⟩).1
  have txsRes := (recorded_books noGas onlySD (subOk_respect t) landing.txsRan
    (mkRule _ fun _ h => List.mem_append_right _ h) preRes).1
  obtain ⟨codesLanding, subLanding⟩ := txsRes
  obtain ⟨prep, f, ⟨hp, _, framed⟩, entered⟩ := isRun
  have sameStart := transactionStart_books noGas codesLanding hp framed entered
  exact ⟨codesLanding, subLanding, subOk_respect t _ _ sameStart subLanding⟩

end Blanc.V4.Proof

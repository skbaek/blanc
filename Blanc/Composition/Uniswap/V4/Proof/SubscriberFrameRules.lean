import Blanc.Composition.Lift.UniswapV4.PositionManager.SubscribePairWalk
import Blanc.Composition.Lift.UniswapV4.PositionManager.TransferEntries
import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerEntryBurn
import Blanc.Composition.Lift.UniswapV4.PositionManager.ShellLoop
import Blanc.Lift.UniswapV4.PositionManager.ModifyStoreFree
import Blanc.Composition.Lift.UniswapV4.PositionManager.ApprovalNonce
import Blanc.Composition.Lift.UniswapV4.PositionManager.ApprovalOperator
import Blanc.Composition.Lift.UniswapV4.PositionManager.ApproveStore
import Blanc.Composition.Lift.UniswapV4.PositionManager.PermitFrame
import Blanc.Lift.UniswapV4.PositionManager.MulticallSites
import Blanc.Lift.UniswapV4.PositionManager.ExternalViewSites
import Blanc.Lift.UniswapV4.PositionManager.ResidualEntrySites
import Blanc.Composition.Uniswap.V4.Proof.IntegrityHandlerRules
import Blanc.Composition.Uniswap.V4.Proof.IntegrityOtherEntry
import Blanc.Composition.Uniswap.V4.Proof.IntegrityPermit2

/-!
# Per-frame subscriber-invariant store rules for PositionManager

Classifies every persistent storage write (`SSTORE`) of every deployed `PositionManager` entry
with respect to position `t`'s record word (`tokenSlot t Posm.infoBase`, base `9`) and subscriber
word (`tokenSlot t Posm.subscriberBase`, base `7`):

1. **`posm_nonSub_store_rule`**: for any entry other than `subscribe`, every store to `info[t]`
   writes low byte `0`, and every store to `subscriber[t]` runs either when `info[t]`'s low byte is
   already `0` or after a `BurnRecordCleared` world bridged by a single succeeded
   `PoolManager.modifyLiquidity` call (`BurnLiquidityWorld`).
2. **`posm_unlocked_store_info`**: for ANY entry (including `subscribe`) on a spine where every
   node is `Unlocked`, every store to `info[t]` writes low byte `0`.
3. **`posm_subscribe_pair`**: for `subscribe`, the frame's spine satisfies `SubPairOk F`
   (`SubscribePairWalk.subscribe_pair`).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.V4 Blanc.V4.Headline
open Blanc.Lift.UniswapV4.PositionManager (code cert cert_check t_0000_c0)
open Blanc.Lift.UniswapV4.PositionManager.SubscribePairWalk
open Blanc.Lift.UniswapV4.PositionManager.TransferWalk
  (TransferEntry TransferStore transfer_frame and_highBytes_mod)
open Blanc.Lift.UniswapV4.PositionManager.HandlerBurn (BurnStore)
open Blanc.Lift.UniswapV4.PositionManager.HandlerBurnCall (BurnLiquidityWorld)
open Blanc.Lift.UniswapV4.PositionManager.HandlerBurnNotify (BurnSubStore)
open Blanc.Lift.UniswapV4.PositionManager.HandlerMint (MintStore)
open Blanc.Lift.UniswapV4.PositionManager.ActionBodies
  (body0b body0d body0e body11 body12 body13 body14 body15 body16)
open Blanc.Lift.UniswapV4.PositionManager.ApprovalSites (ApprovalEntry)
open Blanc.Lift.UniswapV4.PositionManager.ApprovalWalk
  (ApprovalWrite OperatorWrite NonceWrite approve_body setApprovalForAll_body revokeNonce_body dispatch)
open Blanc.Lift.UniswapV4.PositionManager.PermitSites (PermitEntry)
open Blanc.Lift.UniswapV4.PositionManager.PermitWalk (EntryWrite dispatchWalk)
open Blanc.Lift.UniswapV4.PositionManager.SubscribeSites (SubscribeEntry)
open Blanc.Lift.UniswapV4.PoolManager (calldataWord_shr_of_selector)

/-- The two mapping preimages of token `t` that determine the subscriber invariant. -/
def subWatched (t : U256) : List Bytes :=
  [pairPre t 9, pairPre t 7]

/-- `PosmPreApart` over `subWatched t` follows from `PosmPreApart` over any `watchedPre ref t a`. -/
theorem posmPreApart_subWatched_of_watched {F : Frame.Run.Node} {ref : World} {t : U256}
    {a : Address} (apart : PosmPreApart (ownHashes F ++ watchedPre ref t a)) :
    PosmPreApart (ownHashes F ++ subWatched t) := by
  have sub : ∀ p ∈ ownHashes F ++ subWatched t, p ∈ ownHashes F ++ watchedPre ref t a := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact List.mem_append_left _ hp
    · apply List.mem_append_right
      simp only [subWatched, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · change Posm.tokenPre t Posm.infoBase ∈ watchedPre ref t a
        simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons,
          true_or, or_true]
      · change Posm.tokenPre t Posm.subscriberBase ∈ watchedPre ref t a
        simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons,
          true_or, or_true]
  exact ⟨fun p hp q hq i hi j hj eq => apart.1 p (sub p hp) q (sub q hq) i hi j hj eq,
    fun p hp i hi s hs eq => apart.2 p (sub p hp) i hi s hs eq⟩

private theorem alignSub {F w : Frame.Run.Node} {t : U256}
    (apart : PosmPreApart (ownHashes F ++ subWatched t))
    {src srcBase dstBase : U256}
    (observed : pairPre src srcBase ∈ ownHashes F) (key : SStoreKey w = keccakTwoWords src srcBase)
    (watch : pairPre t dstBase ∈ subWatched t)
    (store : StoreTo F w (hashSlot (pairPre t dstBase) 0)) :
    src = t ∧ srcBase = dstBase := by
  have equal := store.2.2
  rw [key, ← pairPre_zero] at equal
  exact pairPre_eq (apart.1 _ (List.mem_append_left _ observed) _ (List.mem_append_right _ watch)
    0 zeroOffset 0 zeroOffset equal).1

private theorem nestedSub_false {F w : Frame.Run.Node} {t : U256}
    (apart : PosmPreApart (ownHashes F ++ subWatched t))
    {k1 b1 k2 dstBase : U256}
    (inner : pairPre k1 b1 ∈ ownHashes F)
    (outer : pairPre k2 (keccakTwoWords k1 b1) ∈ ownHashes F)
    (key : SStoreKey w = keccakTwoWords k2 (keccakTwoWords k1 b1))
    (small : dstBase.toNat < Posm.plainSlots)
    (watch : pairPre t dstBase ∈ subWatched t)
    (store : StoreTo F w (hashSlot (pairPre t dstBase) 0)) : False := by
  have eqBase := (alignSub apart outer key watch store).2
  exact apart.2 _ (List.mem_append_left _ inner) 0 zeroOffset _ small
    ((pairPre_zero k1 b1).trans (congrArg U256.toNat eqBase))

private theorem mem_subWatched_info (t : U256) : pairPre t 9 ∈ subWatched t :=
  List.mem_cons_self

private theorem mem_subWatched_sub (t : U256) : pairPre t 7 ∈ subWatched t :=
  List.mem_cons_of_mem _ List.mem_cons_self

private theorem infoSlot_eq (t : U256) : tokenSlot t Posm.infoBase = hashSlot (pairPre t 9) 0 := by
  unfold tokenSlot
  rw [Posm.tokenPre_eq]
  rfl

private theorem subSlot_eq (t : U256) : tokenSlot t Posm.subscriberBase = hashSlot (pairPre t 7) 0 := by
  unfold tokenSlot
  rw [Posm.tokenPre_eq]
  rfl

/-- What a non-`subscribe` `PositionManager` store `w` may do to token `t`'s record and subscriber
words. -/
structure SubStoreRule (F : Frame.Run.Node) (t : U256) (w : Frame.Run.Node) : Prop where
  info : StoreTo F w (tokenSlot t Posm.infoBase) → (SStoreVal w).toNat % 2 ^ 8 = 0
  subscriber : StoreTo F w (tokenSlot t Posm.subscriberBase) →
    ((w.start.state.world.state.get Posm.addr).storage.get (keccakTwoWords t 9)).toNat % 2 ^ 8 = 0 ∨
      ∃ W0, (W0.state.get Posm.addr).storage.get (keccakTwoWords t 9) = 0 ∧
        BurnLiquidityWorld F W0 w.start.state.world

private theorem subStoreRule_of_noSStore {F : Frame.Run.Node} {t : U256}
    (noSt : ∀ w ∈ Frame.Run.spine F.run,
      w.start.context.code.getOp w.start.pc ≠ some (.next (.plain .sstore)))
    {w : Frame.Run.Node} : SubStoreRule F t w :=
  ⟨fun s => (noSt w s.1 s.2.1.1).elim, fun s => (noSt w s.1 s.2.1.1).elim⟩

private theorem subStoreRule_of_ne_bases {F w : Frame.Run.Node} {t src sb : U256}
    (apart : PosmPreApart (ownHashes F ++ subWatched t))
    (seen : pairPre src sb ∈ ownHashes F) (key : SStoreKey w = keccakTwoWords src sb)
    (ne9 : sb ≠ 9) (ne7 : sb ≠ 7) : SubStoreRule F t w :=
  ⟨fun s => by
      rw [infoSlot_eq] at s
      exact (ne9 (alignSub apart seen key (mem_subWatched_info t) s).2).elim,
    fun s => by
      rw [subSlot_eq] at s
      exact (ne7 (alignSub apart seen key (mem_subWatched_sub t) s).2).elim⟩

private theorem subStoreRule_of_nested {F w : Frame.Run.Node} {t k1 b1 k2 : U256}
    (apart : PosmPreApart (ownHashes F ++ subWatched t))
    (inner : pairPre k1 b1 ∈ ownHashes F)
    (outer : pairPre k2 (keccakTwoWords k1 b1) ∈ ownHashes F)
    (key : SStoreKey w = keccakTwoWords k2 (keccakTwoWords k1 b1)) : SubStoreRule F t w :=
  ⟨fun s => by
      rw [infoSlot_eq] at s
      exact (nestedSub_false apart inner outer key (by decide) (mem_subWatched_info t) s).elim,
    fun s => by
      rw [subSlot_eq] at s
      exact (nestedSub_false apart inner outer key (by decide) (mem_subWatched_sub t) s).elim⟩

/-! ## Row-by-row store classification -/

private def appSel : ApprovalEntry → Nat
  | .approve => selApprove
  | .setApprovalForAll => selSetApprovalForAll
  | .revokeNonce => selRevokeNonce

private theorem appSelWord (e : ApprovalEntry) {F : Frame.Run.Node} (h : entrySelector F = appSel e) :
    Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat = e.selector := by
  have small : appSel e < 2 ^ 32 := by cases e <;> decide +kernel
  have word := calldataWord_shr_of_selector h small
  have enc : (appSel e).toU256 = e.selector := by cases e <;> decide +kernel
  exact word.trans enc

private theorem rowB2a_subStoreRule {F : Frame.Run.Node} {t : U256}
    (member : entrySelector F ∈ rowB2a) (frame : PosmFrame F)
    (apart : PosmPreApart (ownHashes F ++ subWatched t)) :
    ∀ w ∈ Frame.Run.spine F.run, IsSStoreNode w → SubStoreRule F t w := by
  intro w hw st
  obtain ⟨tree, found, spine⟩ := lift_prefix_node cert_check frame.code frame.entered.pc
  cases Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  have memory : F.start.state.memory.ByteEq Memory.empty := frame.entered.memory ▸ Memory.ByteEq.refl _
  simp only [rowB2a, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h
  · have wr := (dispatch .approve (appSelWord .approve h) spine rfl frame.entered.stack memory rfl
      (fun _ hs hc hst hm hw => approve_body hs hc hst hm hw)) List.suffix_rfl hw st
    obtain ⟨tok, -, seen, key, -⟩ := wr
    exact subStoreRule_of_ne_bases apart seen key (by decide) (by decide)
  · have wr := (dispatch .setApprovalForAll (appSelWord .setApprovalForAll h) spine rfl
      frame.entered.stack memory rfl (fun _ hs hc hst hm hw => setApprovalForAll_body hs hc hst hm hw))
      List.suffix_rfl hw st
    obtain ⟨op, inner, outer, key, -⟩ := wr
    exact subStoreRule_of_nested apart inner outer key
  · have wr := (dispatch .revokeNonce (appSelWord .revokeNonce h) spine rfl
      frame.entered.stack memory rfl (fun _ hs hc hst hm hw => revokeNonce_body hs hc hst hm hw))
      List.suffix_rfl hw st
    obtain ⟨holder, index, inner, outer, key⟩ := wr
    exact subStoreRule_of_nested apart inner outer key

private def permSel : PermitEntry → Nat
  | .permit => selPermit
  | .permitForAll => selPermitForAll

private theorem permSelWord (e : PermitEntry) {F : Frame.Run.Node} (h : entrySelector F = permSel e) :
    Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat = e.selector := by
  have small : permSel e < 2 ^ 32 := by cases e <;> decide +kernel
  have word := calldataWord_shr_of_selector h small
  have enc : (permSel e).toU256 = e.selector := by cases e <;> decide +kernel
  exact word.trans enc

private theorem rowB2b_subStoreRule {F : Frame.Run.Node} {t : U256}
    (member : entrySelector F ∈ rowB2b) (frame : PosmFrame F)
    (apart : PosmPreApart (ownHashes F ++ subWatched t)) :
    ∀ w ∈ Frame.Run.spine F.run, IsSStoreNode w → SubStoreRule F t w := by
  intro w hw st
  obtain ⟨tree, found, spine⟩ := lift_prefix_node cert_check frame.code frame.entered.pc
  cases Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  have memory : F.start.state.memory.ByteEq Memory.empty := frame.entered.memory ▸ Memory.ByteEq.refl _
  simp only [rowB2b, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h
  · have wr := (dispatchWalk .permit frame.noStateGas rfl (permSelWord .permit h) spine rfl
      frame.entered.stack memory rfl List.suffix_rfl w hw).1 st
    rcases wr with ⟨_, _, inner, outer, key⟩ | ⟨seen, key, -⟩
    · exact subStoreRule_of_nested apart inner outer key
    · exact subStoreRule_of_ne_bases apart seen key (by decide) (by decide)
  · have wr := (dispatchWalk .permitForAll frame.noStateGas rfl (permSelWord .permitForAll h)
      spine rfl frame.entered.stack memory rfl List.suffix_rfl w hw).1 st
    rcases wr with ⟨_, _, inner, outer, key⟩ | ⟨_, _, _, inner, outer, key, -⟩
    · exact subStoreRule_of_nested apart inner outer key
    · exact subStoreRule_of_nested apart inner outer key

private def xferSel : TransferEntry → Nat
  | .transferFrom => selTransferFrom
  | .safeTransferFrom => selSafeTransferFrom
  | .safeTransferFromData => selSafeTransferFromData

private theorem xferSelWord (e : TransferEntry) {F : Frame.Run.Node} (h : entrySelector F = xferSel e) :
    Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat = e.selector := by
  have small : xferSel e < 2 ^ 32 := by cases e <;> decide +kernel
  have word := calldataWord_shr_of_selector h small
  have enc : (xferSel e).toU256 = e.selector := by cases e <;> decide +kernel
  exact word.trans enc

private theorem rowB2c_subStoreRule {F : Frame.Run.Node} {t : U256}
    (member : entrySelector F ∈ rowB2c) (frame : PosmFrame F)
    (apart : PosmPreApart (ownHashes F ++ subWatched t)) :
    ∀ w ∈ Frame.Run.spine F.run, IsSStoreNode w → SubStoreRule F t w := by
  have hrec : F.start.context.recipient = Posm.addr := beq_iff_eq.mp frame.runsAs
  obtain ⟨entry, eq⟩ : ∃ e : TransferEntry, entrySelector F = xferSel e := by
    simp only [rowB2c, transferSelectors, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h | h | h
    · exact ⟨.transferFrom, h⟩
    · exact ⟨.safeTransferFrom, h⟩
    · exact ⟨.safeTransferFromData, h⟩
  obtain ⟨tree, found, spine⟩ := lift_prefix_node cert_check frame.code frame.entered.pc
  cases Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  have memory : F.start.state.memory.ByteEq Memory.empty := frame.entered.memory ▸ Memory.ByteEq.refl _
  have steps := transfer_frame entry frame.noStateGas (xferSelWord entry eq) spine frame.entered.stack memory
  intro w hw st
  rcases (steps w hw).1 st with ⟨k, seen, key⟩ | ⟨g, tok, base, _, _, _, _, seen, key, which⟩
  · exact subStoreRule_of_ne_bases apart seen key (by decide) (by decide)
  · rcases which with rfl | rfl | ⟨rfl, low0⟩ | ⟨rfl, val⟩
    · exact subStoreRule_of_ne_bases apart seen key (by decide) (by decide)
    · exact subStoreRule_of_ne_bases apart seen key (by decide) (by decide)
    · refine ⟨fun s => by
          rw [infoSlot_eq] at s
          exact absurd (alignSub apart seen key (mem_subWatched_info t) s).2 (by decide),
        fun s => Or.inl ?_⟩
      rw [subSlot_eq] at s
      obtain ⟨rfl, -⟩ := alignSub apart seen key (mem_subWatched_sub t) s
      rw [hrec] at low0
      exact low0
    · refine ⟨fun s => by
          rw [val]
          exact and_highBytes_mod _,
        fun s => by
          rw [subSlot_eq] at s
          exact absurd (alignSub apart seen key (mem_subWatched_sub t) s).2 (by decide)⟩

private theorem subSelWord (e : SubscribeEntry) {F : Frame.Run.Node}
    (h : entrySelector F = match e with | .subscribe => selSubscribe | .unsubscribe => selUnsubscribe) :
    Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat = e.selector := by
  have small : (match e with | .subscribe => selSubscribe | .unsubscribe => selUnsubscribe) < 2 ^ 32 := by
    cases e <;> decide +kernel
  have word := calldataWord_shr_of_selector h small
  have enc : (match e with | .subscribe => selSubscribe | .unsubscribe => selUnsubscribe).toU256 = e.selector := by
    cases e <;> decide +kernel
  exact word.trans enc

private theorem unsubscribe_subStoreRule {F : Frame.Run.Node} {t : U256}
    (eq : entrySelector F = selUnsubscribe) (frame : PosmFrame F)
    (apart : PosmPreApart (ownHashes F ++ subWatched t)) :
    ∀ w ∈ Frame.Run.spine F.run, IsSStoreNode w → SubStoreRule F t w := by
  have hrec : F.start.context.recipient = Posm.addr := beq_iff_eq.mp frame.runsAs
  obtain ⟨tree, found, spine⟩ := lift_prefix_node cert_check frame.code frame.entered.pc
  cases Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  have memory : F.start.state.memory.ByteEq Memory.empty := frame.entered.memory ▸ Memory.ByteEq.refl _
  have steps := unsubscribe_subOk (subSelWord .unsubscribe eq) spine frame.entered.stack memory
  intro w hw st
  obtain ⟨tok, -, seen9, seen7, ⟨key, low0⟩ | ⟨key, low0⟩⟩ := steps w hw st
  · refine ⟨fun _ => low0, fun s => by
      rw [subSlot_eq] at s
      exact absurd (alignSub apart seen9 key (mem_subWatched_sub t) s).2 (by decide)⟩
  · refine ⟨fun s => by
      rw [infoSlot_eq] at s
      exact absurd (alignSub apart seen7 key (mem_subWatched_info t) s).2 (by decide),
      fun s => Or.inl ?_⟩
    rw [subSlot_eq] at s
    obtain ⟨rfl, -⟩ := alignSub apart seen7 key (mem_subWatched_sub t) s
    rw [hrec] at low0
    exact low0

private theorem rowB2ef_subStoreRule {F : Frame.Run.Node} {t : U256}
    (member : entrySelector F ∈ rowB2ef) (frame : PosmFrame F) (sized : FrameSized F)
    (apart : PosmPreApart (ownHashes F ++ subWatched t)) :
    ∀ w ∈ Frame.Run.spine F.run, IsSStoreNode w → SubStoreRule F t w := by
  have hrec : F.start.context.recipient = Posm.addr := beq_iff_eq.mp frame.runsAs
  simp only [rowB2ef, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with e | e'
  · rw [show selModifyLiquidities = 0xdd46508f by decide +kernel] at e
    have word := calldataWord_shr_of_selector e (by decide)
    rw [show (0xdd46508f : Nat).toU256 =
      Blanc.Lift.UniswapV4.PositionManager.CallSites.modifyLiquiditiesSel by decide +kernel] at word
    have noSt := Blanc.Lift.UniswapV4.PositionManager.ModifyStoreFree.modify_noSStore frame.code
      frame.entered.pc frame.entered.stack word
    intro w hw st
    exact (noSt w hw st).elim
  · have rules := frame.noStateGas
    let S : Frame.Run.Node → Prop := fun x => BurnStore F x ∨ BurnSubStore F x ∨ MintStore F x
    let C : Frame.Run.Node → Spawn → Prop := fun _ _ => True
    have hSpecs : Blanc.Lift.UniswapV4.PositionManager.HandlerEntry.ActionSpecs F S C fun _ => True :=
      Blanc.Lift.UniswapV4.PositionManager.ShellLoop.allSpecs
        (Blanc.Lift.UniswapV4.PositionManager.HandlerIncDecSpec.increaseSpec rules
          (fun _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial))
        (Blanc.Lift.UniswapV4.PositionManager.HandlerIncDecSpec.decreaseSpec rules
          (fun _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial))
        (Blanc.Lift.UniswapV4.PositionManager.HandlerMintCall.mintSpec rules
          (fun _ st => Or.inr (Or.inr st)) (fun _ _ _ _ _ _ _ _ _ _ _ => trivial))
        (Blanc.Lift.UniswapV4.PositionManager.HandlerEntryBurn.burnSpec rules
          (fun _ st => Or.inl st) (fun _ st => Or.inr (Or.inl st))
          (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial))
        (Blanc.Lift.UniswapV4.PositionManager.HandlerIncDecSpec.deltasSpec rules
          (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial))
        (Blanc.Lift.UniswapV4.PositionManager.HandlerMintDeltas.mintDeltasSpec rules
          (fun _ st => Or.inr (Or.inr st)) (fun _ _ _ _ _ _ => trivial)
          (fun _ _ _ _ _ _ _ _ _ _ _ => trivial))
        ⟨body0b rules (fun _ _ _ _ _ _ => trivial), body0d rules (fun _ _ _ _ _ _ => trivial),
          body0e rules (fun _ _ _ _ _ _ => trivial), body11 rules (fun _ _ _ _ _ _ => trivial),
          body12 rules (fun _ _ _ _ _ _ => trivial), body13 rules (fun _ _ _ _ _ _ => trivial),
          body14 rules (fun _ _ _ _ _ _ => trivial), body15 rules (fun _ _ _ _ _ _ => trivial),
          body16 rules (fun _ _ _ _ _ _ => trivial)⟩
    have walk := requestWalk hSpecs e' frame sized
    intro w hw st
    rcases (walk w hw).1 st with burn | burnSub | mint
    · rcases burn with ⟨k, seen, key⟩ | ⟨g, tok, _, _, _, ⟨seen, key, val⟩ | ⟨b, hb, seen, key, val⟩⟩
      · exact subStoreRule_of_ne_bases apart seen key (by decide) (by decide)
      · refine ⟨fun _ => by rw [val]; rfl, fun s => by
          rw [subSlot_eq] at s
          exact absurd (alignSub apart seen key (mem_subWatched_sub t) s).2 (by decide)⟩
      · rcases hb with rfl | rfl <;> exact subStoreRule_of_ne_bases apart seen key (by decide) (by decide)
    · obtain ⟨g, tok, _, _, _, seen, key, -, cleared⟩ := burnSub
      refine ⟨fun s => by
          rw [infoSlot_eq] at s
          exact absurd (alignSub apart seen key (mem_subWatched_info t) s).2 (by decide),
        fun s => ?_⟩
      rw [subSlot_eq] at s
      obtain ⟨eqTok, -⟩ := alignSub apart seen key (mem_subWatched_sub t) s
      subst eqTok
      obtain ⟨W0, hcl, hbr⟩ := cleared
      have hW0 : (W0.state.get Posm.addr).storage.get (keccakTwoWords tok 9) = 0 := by
        rw [← hrec]
        exact hcl fun k b hb seenK eqK => by
          have slots : hashSlot (pairPre k b) 0 = hashSlot (pairPre tok 9) 0 := by
            rw [pairPre_zero, pairPre_zero]
            exact congrArg U256.toNat eqK.symm
          have eqB := (pairPre_eq (apart.1 _ (List.mem_append_left _ seenK) _
            (List.mem_append_right _ (mem_subWatched_info tok)) 0 zeroOffset 0 zeroOffset slots).1).2
          rcases hb with rfl | rfl | rfl <;> exact absurd eqB (by decide)
      exact Or.inr ⟨W0, hW0, hbr⟩
    · rcases mint with key | ⟨k, seen, key⟩ |
          ⟨g, tok, _, _, _, ⟨seen, key⟩ | ⟨seen, key, _, _, _, _, _, _, _, low0⟩⟩ |
          ⟨g, pid, j, file, _, _, hj, key⟩
      · refine ⟨fun s => by
            rw [infoSlot_eq] at s
            exact absurd (s.2.2.symm.trans (by rw [key]; rfl))
              (apart.2 _ (List.mem_append_right _ (mem_subWatched_info t)) 0 zeroOffset 8 (by decide)),
          fun s => by
            rw [subSlot_eq] at s
            exact absurd (s.2.2.symm.trans (by rw [key]; rfl))
              (apart.2 _ (List.mem_append_right _ (mem_subWatched_sub t)) 0 zeroOffset 8 (by decide))⟩
      · exact subStoreRule_of_ne_bases apart seen key (by decide) (by decide)
      · exact subStoreRule_of_ne_bases apart seen key (by decide) (by decide)
      · refine ⟨fun _ => low0, fun s => by
          rw [subSlot_eq] at s
          exact absurd (alignSub apart seen key (mem_subWatched_sub t) s).2 (by decide)⟩
      · refine ⟨fun s => by
            rw [infoSlot_eq] at s
            have eq := s.2.2
            rw [key, keccakTwoWords_add_toNat _ _ (by omega)] at eq
            have eqB := (pairPre_eq (apart.1 _ (List.mem_append_left _ file.2.1) _
              (List.mem_append_right _ (mem_subWatched_info t)) j
              (List.mem_append_left _ (List.mem_range.mpr (by omega))) 0 zeroOffset eq).1).2
            exact absurd eqB (by decide),
          fun s => by
            rw [subSlot_eq] at s
            have eq := s.2.2
            rw [key, keccakTwoWords_add_toNat _ _ (by omega)] at eq
            have eqB := (pairPre_eq (apart.1 _ (List.mem_append_left _ file.2.1) _
              (List.mem_append_right _ (mem_subWatched_sub t)) j
              (List.mem_append_left _ (List.mem_range.mpr (by omega))) 0 zeroOffset eq).1).2
            exact absurd eqB (by decide)⟩

private theorem rowB2h_noSStore {F : Frame.Run.Node} (member : entrySelector F ∈ rowB2h)
    (frame : PosmFrame F) :
    ∀ w ∈ Frame.Run.spine F.run, w.start.context.code.getOp w.start.pc ≠ some (.next (.plain .sstore)) := by
  have selector : entrySelector F = selMulticall := List.mem_singleton.mp member
  have numeric : selMulticall = 0xac9650d8 := by decide +kernel
  have word := calldataWord_shr_of_selector (n := 0xac9650d8) (selector.trans numeric) (by decide)
  have selected : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>>
      (Bytes.toU256 [0xe0]).toNat = Blanc.Lift.UniswapV4.PositionManager.MulticallSites.sel := word
  intro w hw op
  have h := Blanc.Lift.UniswapV4.PositionManager.MulticallSites.multicall_spine frame.code
    frame.entered.pc frame.entered.stack selected hw
  rw [op] at h
  cases h

private theorem otherEntry_noSStore {F : Frame.Run.Node} (other : OtherEntry (entrySelector F))
    (frame : PosmFrame F) :
    ∀ w ∈ Frame.Run.spine F.run, w.start.context.code.getOp w.start.pc ≠ some (.next (.plain .sstore)) := by
  refine otherEntry_of_parts (P := fun G => PosmFrame G →
      ∀ w ∈ Frame.Run.spine G.run, w.start.context.code.getOp w.start.pc ≠ some (.next (.plain .sstore)))
    ?_ ?_ ?_ ?_ F other frame
  · intro G mem fr w hw op
    have h := view_quiet mem fr w hw
    rw [op] at h
    cases h
  · intro G mem fr w hw op
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with h | h
    · have selected := calldataWord_shr_of_selector h (by decide +kernel)
      have perm := Blanc.Lift.UniswapV4.PositionManager.ExternalViewSites.external_view_spine
        .tokenURI fr.code fr.entered.pc fr.entered.stack selected hw
      rw [op] at perm; cases perm
    · have selected := calldataWord_shr_of_selector h (by decide +kernel)
      have perm := Blanc.Lift.UniswapV4.PositionManager.ExternalViewSites.external_view_spine
        .positionLiquidity fr.code fr.entered.pc fr.entered.stack selected hw
      rw [op] at perm; cases perm
  · refine residual_of_parts (P := fun G => PosmFrame G →
        ∀ w ∈ Frame.Run.spine G.run, w.start.context.code.getOp w.start.pc ≠ some (.next (.plain .sstore))) ?_ ?_
    · intro G mem fr w hw op
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with h | h
      · have selected := calldataWord_shr_of_selector h (by decide +kernel)
        have perm := Blanc.Lift.UniswapV4.PositionManager.ResidualEntrySites.residual_entry_spine
          .permit fr.code fr.entered.pc fr.entered.stack selected hw
        rw [op] at perm; cases perm
      · have selected := calldataWord_shr_of_selector h (by decide +kernel)
        have perm := Blanc.Lift.UniswapV4.PositionManager.ResidualEntrySites.residual_entry_spine
          .permitBatch fr.code fr.entered.pc fr.entered.stack selected hw
        rw [op] at perm; cases perm
    · intro G h fr w hw op
      have selected := calldataWord_shr_of_selector h (by decide +kernel)
      have perm := Blanc.Lift.UniswapV4.PositionManager.ResidualEntrySites.residual_entry_spine
        .initializePool fr.code fr.entered.pc fr.entered.stack selected hw
      rw [op] at perm; cases perm
  · intro G absent fr w hw op
    have h := fallback_quiet absent fr w hw
    rw [op] at h
    cases h

/-! ## Exported frame theorems -/

/-- **1. Every non-`subscribe` `PositionManager` frame obeys `SubStoreRule`** on every `SSTORE`
of its spine. -/
theorem posm_nonSub_store_rule {F : Frame.Run.Node} {t : U256}
    (neSub : entrySelector F ≠ selSubscribe) (frame : PosmFrame F) (sized : FrameSized F)
    (apart : PosmPreApart (ownHashes F ++ subWatched t)) :
    ∀ w ∈ Frame.Run.spine F.run, IsSStoreNode w → SubStoreRule F t w := by
  by_cases ha : entrySelector F ∈ rowB2a
  · exact rowB2a_subStoreRule ha frame apart
  by_cases hb : entrySelector F ∈ rowB2b
  · exact rowB2b_subStoreRule hb frame apart
  by_cases hc : entrySelector F ∈ rowB2c
  · exact rowB2c_subStoreRule hc frame apart
  by_cases hd : entrySelector F ∈ rowB2d
  · simp only [rowB2d, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with hsub | hunsub
    · exact absurd hsub neSub
    · exact unsubscribe_subStoreRule hunsub frame apart
  by_cases hef : entrySelector F ∈ rowB2ef
  · exact rowB2ef_subStoreRule hef frame sized apart
  by_cases hh : entrySelector F ∈ rowB2h
  · exact fun _ _ _ => subStoreRule_of_noSStore (rowB2h_noSStore hh frame)
  exact fun _ _ _ => subStoreRule_of_noSStore (otherEntry_noSStore ⟨ha, hb, hc, hd, hef, hh⟩ frame)

/-- **2. When every node up to `w` on a `PositionManager` spine is `Unlocked`**, no store at `w`
to `info[t]` can set its low byte nonzero (including `subscribe`, which requires `Locked` at an
earlier spine node). -/
theorem posm_unlocked_store_info {F w : Frame.Run.Node} {t : U256}
    (frame : PosmFrame F) (sized : FrameSized F)
    (apart : PosmPreApart (ownHashes F ++ subWatched t))
    (installed : (F.start.state.world.state.get manager).code = managerCode)
    (ordinary : ¬ F.start.context.block.rules.isPrecompile manager)
    (unlocked : ∀ g ∈ Frame.Run.spine F.run, w ∈ Frame.Run.spine g.run → Unlocked g.start.state.world)
    (store : StoreTo F w (tokenSlot t Posm.infoBase)) :
    (SStoreVal w).toNat % 2 ^ 8 = 0 := by
  by_cases hsub : entrySelector F = selSubscribe
  · obtain ⟨tree, found, spine⟩ := lift_prefix_node cert_check frame.code frame.entered.pc
    cases Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
    have memory : F.start.state.memory.ByteEq Memory.empty := frame.entered.memory ▸ Memory.ByteEq.refl _
    have mgrAddr : Blanc.Lift.UniswapV4.PositionManager.GasToCall.managerWord.toAddress = manager := by
      decide +kernel
    have inst' : (F.start.state.world.state.get
        Blanc.Lift.UniswapV4.PositionManager.GasToCall.managerWord.toAddress).code =
        Blanc.Lift.UniswapV4.PoolManager.code := by
      rw [mgrAddr, installed]
      exact Blanc.Lift.UniswapV4.PoolManager.code_eq_managerCode.symm
    have ord' : ¬ F.start.context.block.rules.isPrecompile
        Blanc.Lift.UniswapV4.PositionManager.GasToCall.managerWord.toAddress := by
      rw [mgrAddr]
      exact ordinary
    obtain ⟨g, gF, inG, lockedG⟩ := subscribe_store_locked frame.noStateGas
      (subSelWord .subscribe hsub) inst' ord' spine frame.entered.stack memory w store.1 store.2.1
    exact absurd lockedG (unlocked g gF inG)
  · exact (posm_nonSub_store_rule hsub frame sized apart w store.1 store.2.1).info store

/-- **3. Every `subscribe` frame of `PositionManager` satisfies `SubPairOk F`.** -/
theorem posm_subscribe_pair {F : Frame.Run.Node}
    (eq : entrySelector F = selSubscribe) (frame : PosmFrame F) : SubPairOk F := by
  obtain ⟨tree, found, spine⟩ := lift_prefix_node cert_check frame.code frame.entered.pc
  cases Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  have memory : F.start.state.memory.ByteEq Memory.empty := frame.entered.memory ▸ Memory.ByteEq.refl _
  have recipNZ : F.start.context.recipient ≠ 0 := by
    rw [beq_iff_eq.mp frame.runsAs]
    decide
  exact subscribe_pair frame.noStateGas recipNZ (subSelWord .subscribe eq) spine frame.entered.stack memory

end Blanc.V4.Proof

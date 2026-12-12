import Blanc.Chain.CodeHistoryRoute
import Blanc.Lift.UniswapV4.PoolManager.SwapKeyHashed
import Blanc.Lift.UniswapV4.PositionManager.ApprovalSites
import Blanc.Lift.UniswapV4.PositionManager.DelegateSite
import Blanc.Lift.UniswapV4.PositionManager.FallbackDispatch
import Blanc.Lift.UniswapV4.PositionManager.InitializeSelector
import Blanc.Lift.UniswapV4.PositionManager.MulticallSites
import Blanc.Lift.UniswapV4.PositionManager.Permit2Target
import Blanc.Composition.Lift.UniswapV4.PositionManager.PermitFrame
import Blanc.Composition.Lift.UniswapV4.PositionManager.PositionLiquiditySite
import Blanc.Lift.UniswapV4.PositionManager.ResidualEntrySites
import Blanc.Lift.UniswapV4.PositionManager.TokenURISite
import Blanc.Composition.Lift.UniswapV4.PositionManager.TransferEntries
import Blanc.Lift.UniswapV4.PositionManager.ViewSites
import Blanc.Composition.Uniswap.V4.Proof.IntegrityRequestReach
import Blanc.Composition.Uniswap.V4.Proof.IntegrityShellStatement

/-!
# F1 by rows: a frame not entered with `modifyLiquidities` sends the manager no `unlock`

Goal `blanc-uniswap-line-v1`, F1's entry part (`PosmUnlockEntry`, `IntegrityRequestReach.lean`).
`CallSites.modifyLiquidities_spawn_at_unlock` is the converse direction (a `modifyLiquidities`
frame calls only at `0x21ba`). Here every other entry selector is shown to send the manager no
message carrying `unlock(bytes)`'s selector, by the deployed dispatch's partition into the rows of
the frame rules, each discharged from its row's own walk of the deployed code:

* rows B2a and B2h's views and the fallback make no call at all, or (B2h) only the `DELEGATECALL`
  to the frame's own address;
* the permit and transfer walks bound what each call sends (`PermitCall`, `TransferCall`), none
  of it `unlock`'s selector; so does the subscription walk (`SubCall`), taken here as a premise
  (`RowB2dSendsNoUnlock`) and discharged in `IntegrityUnlockEntry.lean`;
* the Permit2 forwarders and `tokenURI` call other addresses; `getPositionLiquidity` sends
  `extsload` and `initializePool` sends `initialize`;
* `modifyLiquiditiesWithoutUnlock` and `unlockCallback` are row B2f's `HandlersSendNoUnlock`,
  taken here as a premise (`posmUnlockEntry_of_rows`) and discharged where it is proved
  (`IntegrityUnlockEntry.lean`).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.V4 Blanc.V4.Headline
open Blanc.Lift.UniswapV4.PositionManager (code cert cert_check t_0000_c0)

/-- **No `unlock` to the manager**: no node of the frame's own spine sends the manager a message
with `unlock(bytes)`'s selector. -/
def SendsNoUnlock (F : Frame.Run.Node) : Prop :=
  ∀ (c : Frame.Run.Node) (s : Spawn), c ∈ Frame.Run.spine F.run → nodeSpawn c = some s →
    s.child.message.context.recipient = manager →
    calldataSelector s.child.message.context.calldata ≠ selUnlockSent

/-- Row B2d's part: a `subscribe` or `unsubscribe` frame sends the manager no `unlock`. -/
def RowB2dSendsNoUnlock : Prop :=
  ∀ F : Frame.Run.Node, PosmFrame F → entrySelector F ∈ rowB2d → SendsNoUnlock F

namespace UnlockEntry

/-- `unlock(bytes)`'s selector as its four bytes. -/
theorem unlock_bytes : selUnlockSent = (Bytes.toU256 [0x48, 0xc8, 0x94, 0x91]).toNat := by
  decide +kernel

/-- The dispatcher's selector word of a frame entered with the four-byte selector `n`, in the
encoding `w` a site lemma names. -/
theorem entry_word {F : Frame.Run.Node} {n : Nat} {w : U256} (entry : entrySelector F = n)
    (small : n < 2 ^ 32) (encoded : n.toU256 = w) :
    Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat = w :=
  (UniswapV4.PoolManager.calldataWord_shr_of_selector entry small).trans encoded

/-- A frame whose spine reaches no message instruction sends nothing. -/
theorem of_no_message {F : Frame.Run.Node}
    (silent : ∀ x ∈ Frame.Run.spine F.run, ∀ m : MessageOp,
      x.start.context.code.getOp x.start.pc ≠ some (.next (.message m))) : SendsNoUnlock F := by
  intro c s member spawn _ _
  obtain ⟨m, op⟩ := nodeSpawn_getOp spawn
  exact silent c member m op

/-- A frame whose every spawn either goes elsewhere or carries a known other selector. -/
theorem of_each {F : Frame.Run.Node}
    (each : ∀ c s, c ∈ Frame.Run.spine F.run → nodeSpawn c = some s →
      s.child.message.context.recipient ≠ manager ∨
        calldataSelector s.child.message.context.calldata ≠ selUnlockSent) : SendsNoUnlock F := by
  intro c s member spawn toManager
  rcases each c s member spawn with away | other
  · exact absurd toManager away
  · exact other

/-- The certificate's lift of a frame of the position manager from its entry. -/
theorem entry_prefix {F : Frame.Run.Node} (frame : PosmFrame F) :
    SFunc.RunPrefix cert F t_0000_c0 none := by
  obtain ⟨tree, found, run⟩ := lift_prefix_node cert_check frame.code frame.entered.pc
  have root : cert.prog[0]? = some t_0000_c0 := rfl
  rw [root] at found
  cases Option.some.inj found
  exact run

theorem entry_memory {F : Frame.Run.Node} (frame : PosmFrame F) :
    F.start.state.memory.ByteEq Memory.empty :=
  frame.entered.memory ▸ Memory.ByteEq.refl _

/-! ### Row B2a: no call -/

open Blanc.Lift.UniswapV4.PositionManager.ApprovalSites in
theorem approval_sends {F : Frame.Run.Node} (frame : PosmFrame F) (e : ApprovalEntry)
    (word : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      e.selector) : SendsNoUnlock F := by
  apply of_no_message
  intro x hx m op
  have free := entry_spine e frame.code frame.entered.pc frame.entered.stack word hx
  rw [op] at free
  exact Bool.false_ne_true free

theorem rowB2a_sends {F : Frame.Run.Node} (frame : PosmFrame F) (member : entrySelector F ∈ rowB2a) :
    SendsNoUnlock F := by
  simp only [rowB2a, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h
  · exact approval_sends frame .approve (entry_word h (by decide +kernel) (by decide +kernel))
  · exact approval_sends frame .setApprovalForAll (entry_word h (by decide +kernel) (by decide +kernel))
  · exact approval_sends frame .revokeNonce (entry_word h (by decide +kernel) (by decide +kernel))

/-! ### Row B2b: static calls to `ecrecover` or with `isValidSignature`'s first byte -/

open Blanc.Lift.UniswapV4.PositionManager.PermitSites Blanc.Lift.UniswapV4.PositionManager.PermitWalk in
theorem permit_sends {F : Frame.Run.Node} (frame : PosmFrame F) (e : PermitEntry)
    (word : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      e.selector) : SendsNoUnlock F := by
  have walk : ∀ x ∈ Frame.Run.spine F.run,
      (IsSStoreNode x → EntryWrite e F x) ∧ ∀ s, nodeSpawn x = some s → PermitCall x s :=
    dispatchWalk e frame.noStateGas rfl word (entry_prefix frame) rfl frame.entered.stack
      (entry_memory frame) rfl List.suffix_rfl
  apply of_each
  intro c s member spawn
  obtain ⟨-, ecrecover | head⟩ := (walk c member).2 s spawn
  · left
    rw [ecrecover]
    decide
  · right
    rw [unlock_bytes]
    refine calldataSelector_ne_of_head rfl fun first => ?_
    rw [first] at head
    exact absurd head (by decide)

theorem rowB2b_sends {F : Frame.Run.Node} (frame : PosmFrame F) (member : entrySelector F ∈ rowB2b) :
    SendsNoUnlock F := by
  simp only [rowB2b, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h
  · exact permit_sends frame .permit (entry_word h (by decide +kernel) (by decide +kernel))
  · exact permit_sends frame .permitForAll (entry_word h (by decide +kernel) (by decide +kernel))

/-! ### Row B2c: the three selectors a transfer sends -/

open Blanc.Lift.UniswapV4.PositionManager.TransferWalk in
theorem transfer_sends {F : Frame.Run.Node} (frame : PosmFrame F) (e : TransferEntry)
    (word : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      e.selector) : SendsNoUnlock F := by
  have steps := transfer_frame e frame.noStateGas word (entry_prefix frame) frame.entered.stack
    (entry_memory frame)
  apply of_each
  intro c s member spawn
  right
  intro sent
  have listed := ((steps c member).2 s spawn).1
  rw [sent] at listed
  exact (by decide +kernel : selUnlockSent ∉ sentSelectors) listed

theorem rowB2c_sends {F : Frame.Run.Node} (frame : PosmFrame F) (member : entrySelector F ∈ rowB2c) :
    SendsNoUnlock F := by
  simp only [rowB2c, transferSelectors, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h
  · exact transfer_sends frame .transferFrom (entry_word h (by decide +kernel) (by decide +kernel))
  · exact transfer_sends frame .safeTransferFrom (entry_word h (by decide +kernel) (by decide +kernel))
  · exact transfer_sends frame .safeTransferFromData
      (entry_word h (by decide +kernel) (by decide +kernel))

/-! ### Row B2h: the delegation to the frame's own address -/

theorem multicall_sends {F : Frame.Run.Node} (frame : PosmFrame F) (entry : entrySelector F = selMulticall) :
    SendsNoUnlock F := by
  have word := entry_word entry (by decide +kernel)
    (show selMulticall.toU256 = UniswapV4.PositionManager.MulticallSites.sel by decide +kernel)
  apply of_each
  intro c s member spawn
  left
  obtain ⟨op, -, -⟩ := UniswapV4.PositionManager.MulticallSites.multicall_spawn frame.code
    frame.entered.pc frame.entered.stack word member spawn
  obtain ⟨_, step⟩ := message_spawn_of_nodeSpawn op spawn
  have here := spine_context_of_mem member
  have kept := delegatecall_spawn_recipient (by rw [here]; exact frame.noStateGas) step
  rw [kept, here, (beq_iff_eq.mp frame.runsAs : F.start.context.recipient = Posm.addr)]
  decide

/-! ### Row B2g: the views, the Permit2 forwarders, the initializer, the fallback -/

theorem view_sends {F : Frame.Run.Node} (frame : PosmFrame F)
    (member : entrySelector F ∈ UniswapV4.PositionManager.ViewSites.selectors) : SendsNoUnlock F := by
  have small : entrySelector F < 2 ^ 32 :=
    of_decide_eq_true (List.all_eq_true.mp
      (show UniswapV4.PositionManager.ViewSites.selectors.all (fun n => decide (n < 2 ^ 32)) = true
        by decide +kernel) _ member)
  apply of_no_message
  intro x hx m op
  have quiet := UniswapV4.PositionManager.ViewSites.view_spine member frame.code frame.entered.pc
    frame.entered.stack (entry_word rfl small rfl) hx
  rw [op] at quiet
  exact Bool.false_ne_true quiet

open Blanc.Lift.UniswapV4.PositionManager.ExternalViewSites in
theorem external_view_sends {F : Frame.Run.Node} (frame : PosmFrame F) (v : View)
    (entry : entrySelector F = v.selector) : SendsNoUnlock F := by
  have word := entry_word entry (by cases v <;> decide +kernel) rfl
  apply of_each
  intro c s member spawn
  obtain ⟨site, opcode⟩ :=
    external_view_spawn v frame.code frame.entered.pc frame.entered.stack word member spawn
  cases v with
  | tokenURI =>
    left
    rw [(tokenURI_spawn_recipient frame.code frame.entered.pc frame.noStateGas member site opcode
      spawn).1]
    decide
  | positionLiquidity =>
    right
    rw [(positionLiquidity_spawn_query frame.code frame.entered.pc frame.noStateGas member site
      opcode spawn).2.2]
    decide +kernel

open Blanc.Lift.UniswapV4.PositionManager.ResidualEntrySites in
/-- The one `CALL` a residual entry's spine reaches is at its site. -/
theorem residual_site {F c : Frame.Run.Node} {s : Spawn} (frame : PosmFrame F)
    (e : UniswapV4.PositionManager.ResidualEntrySites.Entry)
    (entry : entrySelector F = e.selector) (member : c ∈ Frame.Run.spine F.run)
    (spawn : nodeSpawn c = some s) : c.start.pc = e.site := by
  have word := entry_word entry (by cases e <;> decide +kernel) rfl
  obtain ⟨m, op⟩ := nodeSpawn_getOp spawn
  have ok := residual_entry_spine e frame.code frame.entered.pc frame.entered.stack word member
  rw [op] at ok
  cases m <;> simp only [allowed, beq_iff_eq, Bool.false_eq_true] at ok
  exact ok

open Blanc.Lift.UniswapV4.PositionManager.ResidualEntrySites in
theorem residual_sends {F : Frame.Run.Node} (frame : PosmFrame F)
    (e : UniswapV4.PositionManager.ResidualEntrySites.Entry)
    (entry : entrySelector F = e.selector) : SendsNoUnlock F := by
  apply of_each
  intro c s member spawn
  have site := residual_site frame e entry member spawn
  cases e with
  | permit | permitBatch =>
    left
    rw [UniswapV4.PositionManager.Permit2.permit2_spawn_recipient frame.code frame.entered.pc
      frame.noStateGas member site spawn]
    decide
  | initializePool =>
    right
    rw [UniswapV4.PositionManager.InitializePool.initialize_spawn_selector frame.code
      frame.entered.pc frame.noStateGas member site spawn]
    decide +kernel

theorem fallback_sends {F : Frame.Run.Node} (frame : PosmFrame F)
    (absent : entrySelector F ∉ UniswapV4.PositionManager.FallbackDispatch.dispatchedSelectors) :
    SendsNoUnlock F := by
  have small := UniswapV4.PositionManager.DelegateSite.calldataSelector_lt F.start.context.calldata
  apply of_no_message
  intro x hx m op
  have quiet := UniswapV4.PositionManager.FallbackDispatch.fallback_spine absent small frame.code
    frame.entered.pc frame.entered.stack (entry_word rfl small rfl) hx
  rw [op] at quiet
  exact Bool.false_ne_true quiet

open Blanc.Lift.UniswapV4.PositionManager in
/-- Every dispatched selector is in a row, a view, an external view or a residual entry. -/
theorem dispatched_classified :
    FallbackDispatch.dispatchedSelectors.all (fun n =>
      (rowB2a ++ rowB2b ++ rowB2c ++ rowB2d ++ rowB2ef ++ rowB2h).contains n ||
        ViewSites.selectors.contains n ||
        ([ExternalViewSites.View.tokenURI.selector, ExternalViewSites.View.positionLiquidity.selector] ++
          [ResidualEntrySites.Entry.permit.selector, ResidualEntrySites.Entry.permitBatch.selector,
            ResidualEntrySites.Entry.initializePool.selector]).contains n) = true := by
  decide +kernel

end UnlockEntry

open UnlockEntry Blanc.Lift.UniswapV4.PositionManager in
/-- **Every entry but `modifyLiquidities` sends the manager no `unlock`**, given row B2d's and row
B2f's facts. -/
theorem sendsNoUnlock_of_entry (b2d : RowB2dSendsNoUnlock) (b2f : HandlersSendNoUnlock) {F : Frame.Run.Node} (frame : PosmFrame F)
    (static : AllStaticProtectedKept F) (sized : FrameSized F)
    (other : entrySelector F ≠ selModifyLiquidities) : SendsNoUnlock F := by
  by_cases named : entrySelector F ∈ FallbackDispatch.dispatchedSelectors
  · have classified := List.all_eq_true.mp dispatched_classified _ named
    simp only [Bool.or_eq_true, List.contains_iff_mem, List.mem_append] at classified
    rcases classified with ((((((a | b) | c) | d) | ef) | h) | view) | far
    · exact rowB2a_sends frame a
    · exact rowB2b_sends frame b
    · exact rowB2c_sends frame c
    · exact b2d F frame d
    · simp only [rowB2ef, List.mem_cons, List.not_mem_nil, or_false] at ef
      rcases ef with m | w | k
      · exact absurd m other
      · exact b2f F (.inl w) frame static sized
      · exact b2f F (.inr k) frame static sized
    · exact multicall_sends frame (List.mem_singleton.mp h)
    · exact view_sends frame view
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at far
      rcases far with (t | p) | (q | r | i)
      · exact external_view_sends frame .tokenURI t
      · exact external_view_sends frame .positionLiquidity p
      · exact residual_sends frame .permit q
      · exact residual_sends frame .permitBatch r
      · exact residual_sends frame .initializePool i
  · exact fallback_sends frame named

/-- **F1 from rows B2d and B2f**: a frame of the position manager that sends the manager `unlock`
was entered with `modifyLiquidities`. -/
theorem posmUnlockEntry_of_rows (b2d : RowB2dSendsNoUnlock) (b2f : HandlersSendNoUnlock) :
    PosmUnlockEntry := by
  intro F frame static sized c s member spawn toManager sent
  by_contra other
  exact sendsNoUnlock_of_entry b2d b2f frame static sized other c s member spawn toManager sent

end Blanc.V4.Proof

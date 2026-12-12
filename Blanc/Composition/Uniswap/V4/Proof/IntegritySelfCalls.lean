import Blanc.Composition.Uniswap.V4.Proof.IntegrityRequestReach
import Blanc.Composition.Uniswap.V4.Proof.IntegrityModifyCalls
import Blanc.Composition.Uniswap.V4.Proof.IntegrityInitializePool
import Blanc.Composition.Uniswap.V4.Proof.IntegrityPermitEntries
import Blanc.Composition.Uniswap.V4.Proof.IntegrityTransfers
import Blanc.Composition.Uniswap.V4.Proof.IntegritySubscribe

/-!
# F2 (H-self): the position manager calls itself only outside the rows

Goal `blanc-uniswap-line-v1`, F2 / H-self. `posmCallsSelfOutsideRows` proves
`PosmCallsSelfOutsideRows` (`IntegrityRequestReach`): a call that a frame of the position manager
not entered with `multicall` sends to the position manager's own address carries a selector no row
of the frame rules licenses.

The argument is by the frame's entry selector, reusing each row's walk:

* every row selector begins with a byte of `HandlerKit.rowHeads`, and data whose first byte is not
  one of them carries no row selector (`selector_not_row_of_head`);
* rows B2a (no spawn), B2b (`ecrecover`, or data beginning `0x16` or empty), B2c (`exttload`,
  `notifyUnsubscribe`, `onERC721Received`), B2d (data beginning `0xf1`, `0x8d`, `0xaf`): their
  walks' spawn facts;
* `modifyLiquidities`: its one call's data begins with `unlock`'s `0x48`;
* `modifyLiquiditiesWithoutUnlock` and `unlockCallback`: the shell and every action walked at the
  obligation itself (`request_spawns_outside`); the walks' generic calls pass
  `HandlerKit.SendsSafe`, whose data's first byte is outside `rowHeads`, and the handlers' named
  calls carry `modifyLiquidity` or begin with `0xd8` or `0xb1`;
* `multicall`: excluded by the statement;
* every other selector (`other_spawns_outside`): the call-free views and the fallback spawn nothing;
  `tokenURI` calls the descriptor and the Permit2 forwarders Permit2, not the position manager;
  `positionLiquidity` sends `extsload` and `initializePool` `initialize`.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Headline Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager.HandlerKit (rowHeads SendsSafe)
open Blanc.Lift.UniswapV4.PositionManager.HandlerEntry (ActionSpecs)
open Blanc.Lift.UniswapV4.PositionManager.ShellLoop (allSpecs)
open Blanc.Lift.UniswapV4.PositionManager.HandlerIncDecSpec (increaseSpec decreaseSpec deltasSpec)
open Blanc.Lift.UniswapV4.PositionManager.HandlerMintCall (mintSpec)
open Blanc.Lift.UniswapV4.PositionManager.HandlerEntryBurn (burnSpec)
open Blanc.Lift.UniswapV4.PositionManager.HandlerMintDeltas (mintDeltasSpec)
open Blanc.Lift.UniswapV4.PositionManager.ActionBodies
  (body0b body0d body0e body11 body12 body13 body14 body15 body16)
open Blanc.Lift.UniswapV4.PositionManager.ExternalViewSites
  (external_view_spawn tokenURI_spawn_recipient tokenDescriptor positionLiquidity_spawn_query)
open Blanc.Lift.UniswapV4.PositionManager.ResidualEntrySites (residual_entry_spine)

/-! ### Row selectors by their first byte -/

/-- The four bytes of each row selector, in the order of `rowSelectors`. -/
def rowSelectorBytes : List Bytes :=
  [[0x09, 0x5e, 0xa7, 0xb3], [0xa2, 0x2c, 0xb4, 0x65], [0x05, 0xc1, 0xee, 0x20],
   [0x0f, 0x57, 0x30, 0xf1], [0x3a, 0xea, 0x60, 0xf0],
   [0x23, 0xb8, 0x72, 0xdd], [0x42, 0x84, 0x2e, 0x0e], [0xb8, 0x8d, 0x4f, 0xde],
   [0x2b, 0x92, 0x61, 0xde], [0xad, 0x0b, 0x27, 0xfb],
   [0xdd, 0x46, 0x50, 0x8f], [0x4a, 0xfe, 0x39, 0x3c], [0x91, 0xdd, 0x73, 0x46],
   [0xac, 0x96, 0x50, 0xd8]]

theorem rowSelectors_eq : rowSelectors = rowSelectorBytes.map fun S => (Bytes.toU256 S).toNat := by
  decide +kernel

/-- **Data whose first byte is not a row head carries no row selector.** Empty data qualifies
(its first byte reads as `0`). -/
theorem selector_not_row_of_head {cd : Bytes} (head : cd.headD 0 ∉ rowHeads) :
    calldataSelector cd ∉ rowSelectors := by
  rw [rowSelectors_eq]
  intro mem
  obtain ⟨S, hS, eq⟩ := List.mem_map.mp mem
  have shape : ∀ S ∈ rowSelectorBytes, S.length = 4 ∧ S.headD 0 ∈ rowHeads := by decide
  obtain ⟨len, inHeads⟩ := shape S hS
  exact calldataSelector_ne_of_head len (fun same => head (same ▸ inHeads)) eq.symm

/-- Data whose first byte lies in a list apart from the row heads carries no row selector. -/
theorem selector_not_row_of_heads {cd : Bytes} {L : List UInt8}
    (apart : ∀ b ∈ L, b ∉ rowHeads)
    (head : cd.headD 0 ∈ L) : calldataSelector cd ∉ rowSelectors :=
  selector_not_row_of_head (apart _ head)

/-- `modifyLiquidity`'s selector is no row's. -/
theorem selModifyLiquidity_not_row : selModifyLiquidity ∉ rowSelectors := by decide +kernel

/-! ### The request entries that run the actions in their own frame -/

/-- The obligation on one spawn: its selector is no row's. -/
def OutsideRows (_ : Frame.Run.Node) (s : Spawn) : Prop :=
  calldataSelector s.child.message.context.calldata ∉ rowSelectors

theorem outsideRows_sendsSafe : SendsSafe OutsideRows :=
  fun _ _ _ _ _ head => selector_not_row_of_head head

theorem outsideRows_of_head {x : Frame.Run.Node} {s : Spawn} {b : UInt8}
    (head : s.child.message.context.calldata.headD 0 = b) (apart : b ∉ rowHeads := by decide) :
    OutsideRows x s :=
  selector_not_row_of_head (head ▸ apart)

theorem outsideRows_of_modify {x : Frame.Run.Node} {s : Spawn}
    (sel : calldataSelector s.child.message.context.calldata = selModifyLiquidity) :
    OutsideRows x s := by
  unfold OutsideRows
  rw [sel]
  exact selModifyLiquidity_not_row

/-- **Every action's walk at `OutsideRows`**, with no store obligation. -/
theorem outsideSpecs {F : Frame.Run.Node} (rules : F.start.context.block.rules.stateGas = none) :
    ActionSpecs F (fun _ => True) OutsideRows fun _ => True :=
  have safe := outsideRows_sendsSafe
  allSpecs (increaseSpec rules (fun _ _ _ _ _ _ _ _ sel _ => outsideRows_of_modify sel)
      fun _ _ _ head => outsideRows_of_head head)
    (decreaseSpec rules (fun _ _ _ _ _ _ _ _ sel _ => outsideRows_of_modify sel)
      fun _ _ _ head => outsideRows_of_head head)
    (mintSpec rules (fun _ _ => trivial)
      fun _ _ _ _ _ _ _ _ _ sel _ => outsideRows_of_modify sel)
    (burnSpec rules (fun _ _ => trivial) (fun _ _ => trivial) safe
      (fun _ _ _ _ _ _ _ _ sel _ => outsideRows_of_modify sel)
      fun _ _ _ head => outsideRows_of_head head)
    (deltasSpec rules safe (fun _ _ _ _ _ _ _ _ sel _ => outsideRows_of_modify sel)
      fun _ _ _ head => outsideRows_of_head head)
    (mintDeltasSpec rules (fun _ _ => trivial) safe
      fun _ _ _ _ _ _ _ _ _ sel _ => outsideRows_of_modify sel)
    ⟨body0b rules safe, body0d rules safe, body0e rules safe, body11 rules safe,
      body12 rules safe, body13 rules safe, body14 rules safe, body15 rules safe,
      body16 rules safe⟩

/-- **A frame of `modifyLiquiditiesWithoutUnlock` or `unlockCallback` sends no row selector**, to
any recipient, static or not. -/
theorem request_spawns_outside {F : Frame.Run.Node}
    (e : entrySelector F = selModifyLiquiditiesWithoutUnlock ∨ entrySelector F = selCallbackEntry)
    (frame : PosmFrame F) (sized : FrameSized F) :
    ∀ x ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn x = some s → OutsideRows x s :=
  fun x hx => (requestWalk (outsideSpecs frame.noStateGas) e frame sized x hx).2

/-! ### Every other entry -/

/-- **A frame entered outside the rows sends the position manager no row selector.** -/
theorem other_spawns_outside {F : Frame.Run.Node} (other : OtherEntry (entrySelector F))
    (frame : PosmFrame F) :
    ∀ c ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn c = some s →
      s.child.message.context.recipient = Posm.addr →
      calldataSelector s.child.message.context.calldata ∉ rowSelectors := by
  intro c hc s spawn toSelf
  obtain ⟨m, op⟩ := nodeSpawn_getOp spawn
  by_cases named : entrySelector F ∈
    UniswapV4.PositionManager.FallbackDispatch.dispatchedSelectors
  · have classified := List.all_eq_true.mp dispatchPartition _ named
    simp only [Bool.or_eq_true, List.contains_iff_mem] at classified
    rcases classified with ⟨⟨row | view⟩ | external⟩ | residual
    · exact absurd row (by
        simpa only [OtherEntry, rowSelectors, List.mem_append, not_or, and_assoc] using other)
    · have h := view_quiet view frame c hc
      rw [op] at h
      cases h
    · have bound : entrySelector F < 2 ^ 32 := by
        rcases List.mem_cons.mp external with e | e
        · rw [e]; decide +kernel
        · rw [List.mem_singleton.mp e]; decide +kernel
      have selected := UniswapV4.PoolManager.calldataWord_shr_of_selector
        (n := entrySelector F) rfl bound
      rcases List.mem_cons.mp external with e | e
      · rw [e] at selected
        obtain ⟨site, opcode⟩ := external_view_spawn
          .tokenURI frame.code frame.entered.pc frame.entered.stack selected hc spawn
        have recipient := (tokenURI_spawn_recipient frame.code
          frame.entered.pc frame.noStateGas hc site opcode spawn).1
        exact ((by decide : tokenDescriptor ≠ Posm.addr)
          (recipient.symm.trans toSelf)).elim
      · rw [List.mem_singleton.mp e] at selected
        obtain ⟨site, opcode⟩ := external_view_spawn
          .positionLiquidity frame.code frame.entered.pc frame.entered.stack selected hc spawn
        rw [(positionLiquidity_spawn_query frame.code
          frame.entered.pc frame.noStateGas hc site opcode spawn).2.2]
        decide +kernel
    · obtain ⟨entry, e⟩ : ∃ entry : UniswapV4.PositionManager.ResidualEntrySites.Entry,
          entrySelector F = entry.selector := by
        simp only [residualB2gSelectors, List.mem_cons, List.not_mem_nil, or_false] at residual
        rcases residual with e | e | e
        · exact ⟨.permit, e⟩
        · exact ⟨.permitBatch, e⟩
        · exact ⟨.initializePool, e⟩
      have bound : entry.selector < 2 ^ 32 := by cases entry <;> decide +kernel
      have selected := UniswapV4.PoolManager.calldataWord_shr_of_selector e bound
      have h := residual_entry_spine entry
        frame.code frame.entered.pc frame.entered.stack selected hc
      rw [op] at h
      have site : c.start.pc = entry.site := by
        cases m <;> simp only [UniswapV4.PositionManager.ResidualEntrySites.allowed,
          beq_iff_eq, Bool.false_eq_true] at h
        exact h
      cases entry with
      | initializePool =>
        rw [UniswapV4.PositionManager.InitializePool.initialize_spawn_selector frame.code
          frame.entered.pc frame.noStateGas hc site spawn]
        decide +kernel
      | permit | permitBatch =>
        have recipient := UniswapV4.PositionManager.Permit2.permit2_spawn_recipient
          frame.code frame.entered.pc frame.noStateGas hc site spawn
        exact ((by decide : UniswapV4.PositionManager.Permit2.permit2Address ≠ Posm.addr)
          (recipient.symm.trans toSelf)).elim
  · have h := fallback_quiet named frame c hc
    rw [op] at h
    cases h

/-! ### The statement -/

/-- **F2 (H-self)**: the position manager calls itself, other than in a `multicall` frame, only
with selectors no row of the frame rules licenses. -/
theorem posmCallsSelfOutsideRows : PosmCallsSelfOutsideRows := by
  intro F frame _static sized notMulticall c s hc spawn toSelf
  change calldataSelector s.child.message.context.calldata ∉ rowSelectors
  by_cases a : entrySelector F ∈ rowB2a
  · exact (approval_entries_no_spawn a frame c hc s spawn).elim
  by_cases b : entrySelector F ∈ rowB2b
  · obtain ⟨-, target | head⟩ := permit_entries_spawns b frame c hc s spawn
    · rw [toSelf] at target
      exact ((by decide : Posm.addr ≠ (1 : U256).toAddress) target).elim
    · exact selector_not_row_of_heads (by decide) head
  by_cases c' : entrySelector F ∈ rowB2c
  · have sent := (transfer_entries_spawns c' frame c hc s spawn).1
    intro row
    have apart : ∀ n ∈ UniswapV4.PositionManager.TransferWalk.sentSelectors,
        n ∉ rowSelectors := by decide +kernel
    exact apart _ sent row
  by_cases d : entrySelector F ∈ rowB2d
  · exact selector_not_row_of_heads (by decide) (subscribe_entries_spawns d frame c hc s spawn)
  by_cases ef : entrySelector F ∈ rowB2ef
  · simp only [rowB2ef, List.mem_cons, List.not_mem_nil, or_false] at ef
    rcases ef with e | e | e
    · exact outsideRows_of_head (x := c) (modify_spawn_head e frame sized c hc s spawn)
    · exact request_spawns_outside (Or.inl e) frame sized c hc s spawn
    · exact request_spawns_outside (Or.inr e) frame sized c hc s spawn
  by_cases h : entrySelector F ∈ rowB2h
  · exact (notMulticall (List.mem_singleton.mp h)).elim
  exact other_spawns_outside ⟨a, b, c', d, ef, h⟩ frame c hc s spawn toSelf

end Blanc.V4.Proof

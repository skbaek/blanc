import Blanc.Composition.Lift.UniswapV4.PositionManager.TransferLockCheck
import Blanc.Composition.Uniswap.V4.Proof.IsolationUnlockedWalk
import Blanc.Composition.Uniswap.V4.Proof.IntegrityTransfers
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalEntryGas
import Blanc.Composition.Uniswap.V4.Proof.IntegrityPermitEntries
import Blanc.Composition.Uniswap.V4.Proof.IntegritySubscribe
import Blanc.Composition.Uniswap.V4.Proof.IntegrityMulticall
import Blanc.Composition.Uniswap.V4.Proof.IntegrityInitializePool

/-!
# The owner word of a request's tokens is kept (WP5, item (c), the transfer guard's steps 2–3)

Goal `blanc-uniswap-line-v1`, WP5 (request isolation), item (c). Downstream of the consumers of
`RequestKeepsOwnerBefore`/`RequestKeepsOwnerAfter` (`IsolationRequest`) and `MintKeepsOwnerAfter`/
`MintOwnerBefore` (`AddsAsAsked`), so their imports do not change.

Proved here so far:

* `transfer_noSStore_of_unlocked` (row B2c under the guard): a transfer frame of the position
  manager entered with the manager unlocked, finished and of the scope, executes no `SSTORE` at all:
  every store lies after a node where the manager is locked (`transfer_frameLocked`), and every node
  of the frame is unlocked (`UnlockFrm.nodes`).
* the owner rows outside the requests: B2a (`approval_entries_sparesOwner`), B2b
  (`permit_entries_sparesOwner`), B2d (`subscribe_entries_sparesOwner`), B2h
  (`multicall_sparesOwner`) and B2g (`other_entry_sparesOwner`) spare every owner word under the hash
  premise; with B2c under the guard, `posm_sparesOwner_of_unlocked` classifies every frame of the
  position manager not entered by a request shell or the callback.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline
open Blanc.Lift.UniswapV4.PositionManager (cert cert_check t_0000_c0)
open Blanc.Lift.UniswapV4.PositionManager.TransferWalk
  (TransferEntry transfer_frameLocked lockedAt_iff)
open Blanc.Lift.UniswapV4.PositionManager.GasToCall (managerWord)

section
variable {L : List Item}

/-- **A transfer of the position manager entered unlocked stores nothing** (row B2c under the
transfer guard): for a finished frame of the scope entered with the manager unlocked, running the
position manager with a transfer entry, no node of its spine is an `SSTORE`. The deployed
`onlyIfPoolManagerLocked` check passes only where the manager is locked (`transfer_frameLocked`);
the unlocked walk keeps it unlocked at every node (`UnlockFrm.nodes`). -/
theorem transfer_noSStore_of_unlocked (runs : PosmCodeRunsIn L) (apartC : ManagerConstApartIn L)
    {F : Frame.Run.Node} (frm : UnlockFrm L F) (start : Unlocked F.start.state.world)
    (frame : PosmFrame F)
    (notPrecompile : ¬ F.start.context.block.rules.isPrecompile managerWord.toAddress)
    (e : TransferEntry)
    (selector : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>>
      (Bytes.toU256 [0xe0]).toNat = e.selector) :
    ∀ x ∈ Frame.Run.spine F.run, ¬ Blanc.Lift.IsSStoreNode x := by
  intro x hx st
  obtain ⟨tree, found, spine⟩ := Blanc.Lift.lift_prefix_node cert_check frame.code frame.entered.pc
  cases Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  have memory : F.start.state.memory.ByteEq Memory.empty :=
    frame.entered.memory ▸ Memory.ByteEq.refl _
  have installed : (F.start.state.world.state.get managerWord.toAddress).code =
      Blanc.Lift.UniswapV4.PoolManager.code := by
    rw [managerWord_toAddress, Blanc.Lift.UniswapV4.PoolManager.code_eq_managerCode]
    exact frm.scope.facts.stored
  obtain ⟨-, g, gMem, -, locked⟩ := (transfer_frameLocked e frame.noStateGas installed notPrecompile
    selector spine frame.entered.stack memory x hx).1 st
  exact frm.nodes runs apartC start g gMem (lockedAt_iff.mp locked)

end

/-- **The manager's address is a precompile under no fork** (R5): every fork's precompiles lie at
low addresses. So the transfer guard's `notPrecompile` premise holds in every block, whatever its
fork. -/
theorem manager_not_precompile (b : BlockContext) : ¬ b.rules.isPrecompile managerWord.toAddress := by
  rw [managerWord_toAddress]
  unfold BlockContext.rules
  cases b.fork <;> decide +kernel

/-- **Row B2h spares every owner word**: the wrapper stores nothing. -/
theorem multicall_sparesOwner : PosmSparesOwnerOn (· ∈ rowB2h) := by
  intro F member frame _ t _ _
  have selector : entrySelector F = selMulticall := List.mem_singleton.mp member
  have word := Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector
    (n := 0xac9650d8) (selector.trans (by decide +kernel)) (by decide)
  have selected : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>>
      (Bytes.toU256 [0xe0]).toNat = Blanc.Lift.UniswapV4.PositionManager.MulticallSites.sel := word
  refine sparesOwner_of_noSStore (fun w hw op => ?_) t
  have h := Blanc.Lift.UniswapV4.PositionManager.MulticallSites.multicall_spine frame.code
    frame.entered.pc frame.entered.stack selected hw
  rw [op] at h
  cases h

/-- A residual B2g entry (a Permit2 forwarder or the pool initializer) executes no `SSTORE`. -/
theorem residual_entry_noSStore (entry : Blanc.Lift.UniswapV4.PositionManager.ResidualEntrySites.Entry)
    {F : Frame.Run.Node} (selector : entrySelector F = entry.selector) (frame : PosmFrame F) :
    ∀ w ∈ Frame.Run.spine F.run, w.start.context.code.getOp w.start.pc ≠ some (.next (.plain .sstore)) := by
  have selected := Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector selector
    (by cases entry <;> decide +kernel)
  intro w hw op
  have h := Blanc.Lift.UniswapV4.PositionManager.ResidualEntrySites.residual_entry_spine entry frame.code
    frame.entered.pc frame.entered.stack selected hw
  rw [op] at h
  cases entry <;> cases h

/-- A view that makes an external call executes no `SSTORE`. -/
theorem external_view_noSStore (view : Blanc.Lift.UniswapV4.PositionManager.ExternalViewSites.View)
    {F : Frame.Run.Node} (selector : entrySelector F = view.selector) (frame : PosmFrame F) :
    ∀ w ∈ Frame.Run.spine F.run, w.start.context.code.getOp w.start.pc ≠ some (.next (.plain .sstore)) := by
  have selected := Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector selector
    (by cases view <;> decide +kernel)
  intro w hw op
  have h := Blanc.Lift.UniswapV4.PositionManager.ExternalViewSites.external_view_spine view frame.code
    frame.entered.pc frame.entered.stack selected hw
  rw [op] at h
  cases view <;> cases h

/-- **Row B2g executes no `SSTORE`**: the call-free views, the two external-call views, the Permit2
forwarders, the pool initializer and the fallback store nothing. -/
theorem other_entry_noSStore : ∀ F : Frame.Run.Node, OtherEntry (entrySelector F) → PosmFrame F →
    ∀ w ∈ Frame.Run.spine F.run, w.start.context.code.getOp w.start.pc ≠ some (.next (.plain .sstore)) := by
  refine otherEntry_of_parts (fun F member frame w hw op => ?_) (fun F member frame => ?_)
    (residual_of_parts (fun F member frame => ?_) (fun F selector frame =>
      residual_entry_noSStore .initializePool selector frame)) (fun F absent frame w hw op => ?_)
  · have h := view_quiet member frame w hw
    rw [op] at h
    cases h
  · rcases List.mem_cons.mp member with tokenURI | liquidity
    · exact external_view_noSStore .tokenURI tokenURI frame
    · exact external_view_noSStore .positionLiquidity (List.mem_singleton.mp liquidity) frame
  · rcases List.mem_cons.mp member with single | batch
    · exact residual_entry_noSStore .permit single frame
    · exact residual_entry_noSStore .permitBatch (List.mem_singleton.mp batch) frame
  · have h := fallback_quiet absent frame w hw
    rw [op] at h
    cases h

/-- **Row B2g spares every owner word**: it stores nothing. -/
theorem other_entry_sparesOwner : PosmSparesOwnerOn OtherEntry :=
  fun F other frame _ t _ _ => sparesOwner_of_noSStore (other_entry_noSStore F other frame) t

section
variable {L : List Item}

/-- **A transfer entry's selector word.** -/
theorem transferEntry_of_rowB2c {F : Frame.Run.Node} (member : entrySelector F ∈ rowB2c) :
    ∃ e : TransferEntry, Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>>
      (Bytes.toU256 [0xe0]).toNat = e.selector := by
  simp only [rowB2c, transferSelectors, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h
  · exact ⟨.transferFrom, (Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector h
      (by decide +kernel)).trans (by decide +kernel)⟩
  · exact ⟨.safeTransferFrom, (Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector h
      (by decide +kernel)).trans (by decide +kernel)⟩
  · exact ⟨.safeTransferFromData, (Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector h
      (by decide +kernel)).trans (by decide +kernel)⟩

/-- **A frame of the position manager the unlocked walk enters, not a request's, spares every
owner word** under the hash premise: rows B2a, B2b, B2d, B2g and B2h by their store
classifications, and row B2c (the transfers) because the manager is unlocked at every node
(`transfer_noSStore_of_unlocked`). -/
theorem posm_sparesOwner_of_unlocked (runs : PosmCodeRunsIn L) (apartC : ManagerConstApartIn L)
    {F : Frame.Run.Node} (frm : UnlockFrm L F) (start : Unlocked F.start.state.world)
    (frame : PosmFrame F) (notRequest : entrySelector F ∉ rowB2ef) {ref : World} {t : U256} {a : Address}
    (apart : PosmPreApart (ownHashes F ++ watchedPre ref t a)) : SparesOwner F t := by
  by_cases ha : entrySelector F ∈ rowB2a
  · exact approval_entries_sparesOwner F ha frame ref t a apart
  by_cases hb : entrySelector F ∈ rowB2b
  · exact permit_entries_sparesOwner F hb frame ref t a apart
  by_cases hc : entrySelector F ∈ rowB2c
  · obtain ⟨e, selector⟩ := transferEntry_of_rowB2c hc
    have none := transfer_noSStore_of_unlocked runs apartC frm start frame
      (manager_not_precompile _) e selector
    exact fun w st => none w st.1 st.2.1
  by_cases hd : entrySelector F ∈ rowB2d
  · exact subscribe_entries_sparesOwner F hd frame ref t a apart
  by_cases hh : entrySelector F ∈ rowB2h
  · exact multicall_sparesOwner F hh frame ref t a apart
  exact other_entry_sparesOwner F ⟨ha, hb, hc, hd, notRequest, hh⟩ frame ref t a apart

end

end Blanc.V4.Proof

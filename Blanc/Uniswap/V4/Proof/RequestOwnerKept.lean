import Blanc.Lift.UniswapV4.PositionManager.TransferLockCheck
import Blanc.Uniswap.V4.Proof.IsolationUnlockedWalk
import Blanc.Uniswap.V4.Proof.IntegrityTransfers
import Blanc.Uniswap.V4.Proof.WithdrawalEntryGas
import Blanc.Uniswap.V4.Proof.IntegrityPermitEntries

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

end Blanc.V4.Proof

import Blanc.Composition.Uniswap.V4.Exec.AcceptanceWithdrawal
import Blanc.Uniswap.V4.Exec.WitnessHistory

/-! # Controls for the replay of position 484266’s withdrawal -/

namespace Blanc.V4.Witness.Acceptance

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Exec

/-! ### Controls: each mutation bites (one run each) -/

-- (a) The block's timestamp one second past the deadline (`0x6b096389`): the transaction is
-- included but reverts (the position manager's `DeadlinePassed`), the position keeps its
-- liquidity, and the chain checks fail.
def deadline : Nat := 0x6b096389
#guard blockTimestamp ≤ deadline
def lateRun := replay { blockCtx with timestamp := (deadline + 1).toU256 } preState tx
#guard match lateRun with
  | .ok (r, b) => !r.receipt.2.status &&
      Lp.liquidity (stateWorld r.state) position == 322159311521136 &&
      (failing (chainChecks (.ok (r, b)))).contains "status 1"
  | .error _ => false

-- (b) The same request signed by another key: the throwaway test key's account (funded, not the
-- owner and not approved for the position) sends it; the position manager refuses and the
-- transaction reverts, the position untouched.
def strangerTx : Transaction :=
  Blanc.V4.Witness.signedTx 0 tx.gasLimit posmAddr 0 tx.data 600000000 687200000
def strangerState : State :=
  preState.insert Blanc.V4.Witness.testEOA ⟨0, (10 ^ 18 : Nat).toU256, storageOf [], ByteArray.empty⟩
#guard Blanc.V4.Witness.testEOA != ownerAddr
#guard !Blanc.V4.Witness.Withdrawal.approvedOrOwnerB (stateWorld strangerState)
  Blanc.V4.Witness.testEOA position
def strangerRun := replay blockCtx strangerState strangerTx
#guard match strangerRun with
  | .ok (r, _) => r.sender == Blanc.V4.Witness.testEOA && !r.receipt.2.status &&
      Lp.liquidity (stateWorld r.state) position == 322159311521136
  | .error _ => false

-- (c) A perturbed storage word: the position's last ether fee growth (manager slot
-- `0x593d…a210`) lower by `2^128`, so exactly `L = 322159311521136` more wei of fees are owed.
-- The run succeeds, the owner receives `L` wei more than on chain, and the post-state checks fail.
def feeSlot : Nat := 0x593d8d5003274ea1fca6378d74a5fd57c376139c915c7d6e28624d85fb71a210
def perturbedState : State :=
  let acc := preState.get managerAddr
  let v := (acc.storage.get feeSlot.toU256).toNat
  preState.insert managerAddr
    { acc with storage := acc.storage.insert feeSlot.toU256 (v - 2 ^ 128).toU256 }
def perturbedRun := replay blockCtx perturbedState tx
#guard match perturbedRun with
  | .ok (r, b) =>
    let f := failing (chainChecks (.ok (r, b)))
    r.receipt.2.status &&
      (r.state.get ownerAddr).balance.toNat == (expectedPost.get ownerAddr).balance.toNat + 322159311521136 &&
      f.contains "diff post values" && f.contains "post state = traced state + diff"
  | .error _ => false

end Blanc.V4.Witness.Acceptance

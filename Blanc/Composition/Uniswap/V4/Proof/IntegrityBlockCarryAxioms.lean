import Blanc.Composition.Uniswap.V4.Proof.IntegrityBlockCarry
import AxiomAudit

/-!
# The axioms the block carry reaches

Each row fails this file's elaboration unless the named proof reaches exactly the axioms listed,
by the pinned Jaune's from-scratch walk (`#expect_axioms`, module `AxiomAudit`). A `sorry`
anywhere under a proof shows here as `sorryAx`. One row per theorem of unit U4 (C2): the
frame-level carry (`IntegrityBlockCarryFrame`) and the block carry (`IntegrityBlockCarry`).
-/

/-! ## The frame-level carry -/

#expect_axioms Blanc.Chain.step_spawn_callerRoute
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.Posm.code_not_designator
  [propext]

#expect_axioms Blanc.V4.Proof.ScopeFrame.posmAt
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.ScopeFrame.posmCoded
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.ScopeFrame.managerCoded
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.ScopeFrame.item_mem
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.ScopeFrame.child
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.ScopeFrame.posmFrame
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.lockKept_of_callsRestoreBy
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.ScopeFrame.posmCodedStart
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.scope_lock
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.IntegrityInv.of_positionWords
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.IntegrityInvIn.of_positionWords
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.FiledKept.of_posm
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.CallView.NextAt.sload_other
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.CallView.HaltAt.storage_kept
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.CallView.RanAt.returned_kept
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.FiledKept.not_unfiled
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.filedCarry
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.CarryFrm.managerCodedStart
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.CarryFrm.posmHyps
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.ScopeFrame.callDone
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.ScopeFrame.enter
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.ScopeFrame.returned
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.CarryFrm.next_other
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.CarryFrm.halt_other
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.CarryFrm.manager_ne_posm
  []

#expect_axioms Blanc.Chain.CallView.RanAt.nodeSpawn
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.CarryFrm.descend
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.SamePosition.trans
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.integrityInv_jumped
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.integrityCarry
  [propext, Classical.choice, Quot.sound]

/-! ## The block carry -/

#expect_axioms Blanc.Chain.transaction_prepare_fresh
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.systemCall_root_caller
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.CallView.mem_everywhere_executionDid_kept
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.CallView.SpineCarry.rootKept
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.Posm.code_size_gt_designator
  []

#expect_axioms Blanc.V4.Proof.systemAddress_ne_posm
  []

#expect_axioms Blanc.V4.Proof.systemAddress_ne_managerAddr
  []

#expect_axioms Blanc.V4.Proof.SameBooks.of_unchanged
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.holdsContractCode_of
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.message_books
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.transaction_root_caller_ne_coded
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.block_books
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.root_books
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.ScopeFrame.ofRoot
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.root_finished
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.filedKept_respect
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.integrityInv_respect
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.filedRootRule
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.root_mem_blockDid
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.integrityRootRule
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.posmApart_of_block
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.managerApart_of_block
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.blockCarryStatement
  [propext, Classical.choice, Quot.sound]

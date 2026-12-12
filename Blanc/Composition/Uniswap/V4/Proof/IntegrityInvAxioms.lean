import Blanc.Composition.Uniswap.V4.Proof.IntegrityInv
import AxiomAudit

/-! # Exact axiom audit for the integrity carry's invariant (C2, U0) -/

#expect_axioms Blanc.V4.Proof.integrityInv_read
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.KeptAt.filedKept
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.integrityInv_iff_keptAt
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.SameBooks.of_storage
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.SameBooks.info
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.SameBooks.owner
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.SameBooks.approved
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.SameBooks.subscriber
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.SameBooks.isOperator
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.SameBooks.filedUnder
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.SameBooks.position
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.SameBooks.liquidity
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.SameBooks.positionLast
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.SameBooks.hasSubscriber
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.SameBooks.approvedOrOwner
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.SameBooks.samePosition
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.keptAt_of_storage_eq
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.IntegrityInv.of_sameBooks
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.integrityInv_readsWords
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.IntegrityInv.owner_eq
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.IntegrityInv.not_unminted
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.IntegrityInv.stranger_cannot
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.IntegrityInv.not_passes
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.IntegrityInv.not_unfiled
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.owner_not_stranger
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.keptAt_iff_keptAtIn_nil
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.PosmSlotsApart.nil
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.KeptAt.toKeptAtIn
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.keptAtIn_read
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.integrityInvIn_read
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.KeptAtIn.filedKept
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.integrityInvIn_iff_keptAtIn
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.IntegrityInv.toIn
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.keptAtIn_of_storage_eq
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.IntegrityInvIn.of_sameBooks
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.integrityInvIn_readsWords
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.IntegrityInvIn.owner_eq
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.IntegrityInvIn.not_unminted
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.IntegrityInvIn.stranger_cannot
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.IntegrityInvIn.not_passes
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.IntegrityInvIn.not_unfiled
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.owner_not_strangerIn
  [propext, Classical.choice, Quot.sound]

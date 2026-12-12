import Blanc.Composition.Uniswap.V4.Proof.HistoricalMintWalk
import AxiomAudit

/-! # Exact axiom audit for the historical mint walk -/

#expect_axioms Blanc.V4.Proof.HistoricalMint.atCall_of_writes [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.HistoricalMint.request_historicalMint [propext, Classical.choice, Quot.sound]

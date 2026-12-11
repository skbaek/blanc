import Blanc.Uniswap.V4.Proof.WithdrawalEtherPays
import AxiomAudit

/-! # Axiom checks for a plain recipient taking every payment of ether -/

#expect_axioms Blanc.V4.Headline.mem_everywhere_of_ownCalls
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.etherPaysOut_of_plain_entry
  [propext, Classical.choice, Quot.sound]

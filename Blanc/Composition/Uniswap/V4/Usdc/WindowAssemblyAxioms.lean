import Blanc.Composition.Uniswap.V4.Usdc.WindowAssembly
import AxiomAudit

/-! # Axiom checks for USDC's window-indexed assembly -/

#expect_axioms Blanc.V4.Usdc.WindowAssembly.setup_facts
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.WindowAssembly.window_seed_with_home
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.WindowAssembly.usdcImplTrack_of_seeded_windows
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.WindowAssembly.usdcImplTrack_of_local_carries
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.WindowAssembly.usdcImplTrack_of_inputs
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.WindowAssembly.noUpgraderRoots_of_coded
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.root_caller_ne_of_code
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.WindowAssembly.stretch [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.WindowAssembly.stretch_of [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.WindowAssembly.track_and_blocks [propext, Classical.choice, Quot.sound]

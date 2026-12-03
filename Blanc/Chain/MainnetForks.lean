import Blanc.Chain.History

/-!
# Mainnet's fork boundaries

The fork of an accepted block is the one computed from its number and timestamp
by the chain configuration. This module records mainnet's Cancun floor and its
scheduled crossings through BPO2.
-/

namespace Blanc.Chain

open Jaune

/-- At Cancun's activation timestamp mainnet runs Cancun (at any block number from 0; the floor
used by the monotonicity argument). -/
theorem mainnet_forkAt_cancun_floor :
    mainnetChainConfig.forkAt 0 mainnetCancunTimestamp = .ok .cancun := rfl

/-- In a run history every block runs under the fork its configuration computes. -/
theorem Block.Run.forkAt_of_mem {cfg : ChainConfig} {runs : List (Block.Run cfg)} :
    ∀ r ∈ runs, cfg.forkAt r.block.header.number r.block.header.timestamp = .ok r.fork :=
  fun r _ => r.forkAt_eq

/-- Assemble a history from accepted blocks under the mainnet configuration. -/
def History.ofMainnet {start now : BlockChain} {runs : List (Block.Run mainnetChainConfig)}
    (h : IsHistory mainnetChainConfig start runs now) : History :=
  ⟨mainnetChainConfig, start, runs, now, h⟩

/-- Before and at each scheduled mainnet activation after Cancun, the configuration selects
the earlier and the later fork, respectively. -/
theorem mainnet_crossings :
    mainnetChainConfig.forkAt 0 (mainnetPragueTimestamp - 1) = .ok .cancun ∧
    mainnetChainConfig.forkAt 0 mainnetPragueTimestamp = .ok .prague ∧
    mainnetChainConfig.forkAt 0 (mainnetOsakaTimestamp - 1) = .ok .prague ∧
    mainnetChainConfig.forkAt 0 mainnetOsakaTimestamp = .ok .osaka ∧
    mainnetChainConfig.forkAt 0 (mainnetBpo1Timestamp - 1) = .ok .osaka ∧
    mainnetChainConfig.forkAt 0 mainnetBpo1Timestamp = .ok .bpo1 ∧
    mainnetChainConfig.forkAt 0 (mainnetBpo2Timestamp - 1) = .ok .bpo1 ∧
    mainnetChainConfig.forkAt 0 mainnetBpo2Timestamp = .ok .bpo2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Blanc.Chain

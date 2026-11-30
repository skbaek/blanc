import Blanc.Chain.History

/-!
# Mainnet's forks against the statements' fork set

A history (`Blanc.Chain.History`) asks every kept block to run under one of `forks` (Cancun,
Prague, Osaka, BPO1, BPO2). In Jaune a block's fork is not read from the chain: a kept step computes
it from the block's number and timestamp by the chain's configuration (`KeptStep.forkAt`), and forks
only move forward (`ChainConfig.forkAt_index_mono`). This module shows, for Jaune's
`mainnetChainConfig`:

* every block whose timestamp is at least Cancun's activation runs under a fork of `forks`
  (`mainnet_forkAt_mem_forks`), so a kept history of mainnet's blocks from the Cancun era on is a
  history in this sense (`mainnet_covered`, `History.ofMainnet`), across every fork boundary the
  configuration schedules;
* the five boundaries in and after the Cancun era, each block on either side named
  (`mainnet_crossings`);
* the block that created the Uniswap v4 PoolManager (number 21,688,329, timestamp 1,737,649,007) is a
  Cancun block (`mainnet_creationBlock_fork`);
* the coverage ends at the next fork Jaune knows, Amsterdam, which is not in `forks`
  (`amsterdam_not_mem_forks`), and a block before Cancun's activation is not covered
  (`mainnet_shanghai_not_covered`, the control).

Contract-neutral.
-/

namespace Blanc.Chain

open Jaune

/-- At Cancun's activation timestamp mainnet runs Cancun (at any block number from 0; the floor
used by the monotonicity argument). -/
theorem mainnet_forkAt_cancun_floor :
    mainnetChainConfig.forkAt 0 mainnetCancunTimestamp = .ok .cancun := rfl

/-- **Every mainnet block from Cancun's activation on runs under one of the statements' forks.**
Mainnet's configuration schedules nothing after BPO2. -/
theorem mainnet_forkAt_mem_forks {n t : Nat} {f : Fork} (ht : mainnetCancunTimestamp ≤ t)
    (h : mainnetChainConfig.forkAt n t = .ok f) : f ∈ forks := by
  have hidx := ChainConfig.forkAt_index_mono (Nat.zero_le n) ht mainnet_forkAt_cancun_floor h
  by_cases hc : Fork.cancun = f
  · rw [← hc]
    exact List.mem_cons_self
  · obtain ⟨a, ha, haf, -, -⟩ :=
      ChainConfig.forkAt_change (Nat.zero_le n) ht mainnet_forkAt_cancun_floor h hc
    subst haf
    revert hidx
    simp only [mainnetChainConfig, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> decide

/-- In a run history every block runs under the fork its configuration computes. -/
theorem Block.Run.forkAt_of_mem {cfg : ChainConfig} {runs : List (Block.Run cfg)} :
    ∀ r ∈ runs, cfg.forkAt r.block.header.number r.block.header.timestamp = .ok r.fork :=
  fun r _ => r.forkAt_eq

/-- **A history of mainnet's blocks from the Cancun era on is covered**, whatever fork
boundaries it crosses. -/
theorem mainnet_covered (hist : History) (hcfg : hist.cfg = mainnetChainConfig)
    (hts : ∀ r ∈ hist.runs, mainnetCancunTimestamp ≤ r.block.header.timestamp) :
    hist.Covered := by
  intro r hr
  obtain ⟨cfg, start, runs, now, isH⟩ := hist
  dsimp only at hcfg hr
  cases hcfg
  exact mainnet_forkAt_mem_forks (hts r hr) r.forkAt_eq

/-- The history of a run of mainnet's blocks from the Cancun era on, with its coverage proof. -/
def History.ofMainnet {start now : BlockChain} {runs : List (Block.Run mainnetChainConfig)}
    (h : IsHistory mainnetChainConfig start runs now)
    (hts : ∀ r ∈ runs, mainnetCancunTimestamp ≤ r.block.header.timestamp) :
    { hist : History // hist.Covered } :=
  let hist : History := ⟨mainnetChainConfig, start, runs, now, h⟩
  ⟨hist, mainnet_covered hist rfl hts⟩

/-- **The crossings**: under mainnet's configuration the last second of each era of `forks` runs
that era's fork and the next second the next one's. Together with `mainnet_covered`, a history may
cross each of them. -/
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

/-- **The PoolManager's creation block is a Cancun block**: block 21,688,329, timestamp
1,737,649,007 (its header, authenticated by its hash; Plans `evidence/blanc-uniswap-line-v1/w1b/`). -/
theorem mainnet_creationBlock_fork : mainnetChainConfig.forkAt 21688329 1737649007 = .ok .cancun :=
  rfl

/-- **Where the coverage ends**: Amsterdam, the next fork Jaune knows, is not one of the statements'
forks; a block under it is in no history until the coverage is extended. -/
theorem amsterdam_not_mem_forks : Fork.amsterdam ∉ forks := by decide

/-- **Control**: the last second before Cancun's activation runs Shanghai, which is not covered. -/
theorem mainnet_shanghai_not_covered :
    mainnetChainConfig.forkAt 0 (mainnetCancunTimestamp - 1) = .ok .shanghai ∧ Fork.shanghai ∉ forks :=
  ⟨rfl, by decide⟩

end Blanc.Chain

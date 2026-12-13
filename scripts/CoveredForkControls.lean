import Blanc.Uniswap.V4.Instance
import Blanc.Chain.ForkHistory

/-!
# Fork scope of the live manager statements

The manager runs from Cancun. The earlier USDC evidence uses the mainnet
history schedule back to Byzantium. Check both lists and the actual schedule
and frame premises. Amsterdam belongs to neither list.
-/

namespace Blanc.CoveredForkControls

open Jaune Blanc.Chain Blanc.V4

theorem cancun_covered : Fork.cancun ∈ managerForks := by decide
theorem prague_covered : Fork.prague ∈ managerForks := by decide
theorem osaka_covered : Fork.osaka ∈ managerForks := by decide
theorem bpo1_covered : Fork.bpo1 ∈ managerForks := by decide
theorem bpo2_covered : Fork.bpo2 ∈ managerForks := by decide

theorem frame_covered {s : Frame}
    (h : s.message.context.block.fork = .cancun ∨ s.message.context.block.fork = .prague ∨
      s.message.context.block.fork = .osaka ∨ s.message.context.block.fork = .bpo1 ∨
      s.message.context.block.fork = .bpo2) :
    s.message.context.block.fork ∈ managerForks := by
  rcases h with h | h | h | h | h <;> rw [h] <;> decide

theorem mainnet_schedule_covered {number timestamp : Nat} {f : Fork}
    (ht : mainnetCancunTimestamp ≤ timestamp)
    (hf : mainnetChainConfig.forkAt number timestamp = .ok f) :
    f ∈ managerForks := mainnet_forkAt_mem_managerForks ht hf

theorem manager_history_covered (hist : History) (cfg : hist.cfg = mainnetChainConfig)
    (since : ∀ r ∈ hist.runs, mainnetCancunTimestamp ≤ r.block.header.timestamp) :
    UnderManagerForks hist :=
  mainnet_underManagerForks hist cfg since

theorem history_schedule_covered (hist : History) (cfg : hist.cfg = mainnetChainConfig) :
    hist.ForksSatisfy HistoryFork :=
  History.mainnet_forksSatisfy hist cfg

theorem amsterdam_not_covered : Fork.amsterdam ∉ managerForks :=
  amsterdam_not_mem_managerForks

theorem amsterdam_frame_not_covered {s : Frame}
    (h : s.message.context.block.fork = .amsterdam) :
    s.message.context.block.fork ∉ managerForks := by
  rw [h]
  exact amsterdam_not_covered

theorem amsterdam_not_in_history : Fork.amsterdam ∉ mainnetHistoryForks := by decide

theorem pre_cancun_excluded :
    mainnetChainConfig.forkAt 0 (mainnetCancunTimestamp - 1) = .ok .shanghai ∧
      Fork.shanghai ∉ managerForks :=
  mainnet_shanghai_not_covered

theorem manager_forks_pinned :
    managerForks = [.cancun, .prague, .osaka, .bpo1, .bpo2] := rfl

theorem history_forks_pinned :
    mainnetHistoryForks =
      [.byzantium, .petersburg, .istanbul, .muirGlacier, .berlin, .london, .arrowGlacier,
        .grayGlacier, .paris, .shanghai, .cancun, .prague, .osaka, .bpo1, .bpo2] := rfl

theorem history_forks_scheduled :
    mainnetChainConfig.activations.map ForkActivation.fork = mainnetHistoryForks :=
  mainnet_activation_forks

end Blanc.CoveredForkControls

import Blanc.Uniswap.V4.Layout
import Blanc.Chain.Root

/-!
# The manager's root: what pins `Blanc.Chain.Rooted` to the PoolManager

The starting condition is contract-neutral (`Blanc.Chain.Rooted`, `Fresh`, `Quiet` in
`Blanc/Chain/TopLevel.Execution.lean`, over the history view of `Blanc/Chain/History.lean`). The statements root
the manager with `Rooted manager managerCode OwnerOnly hist p`: the manager's address, its deployed
runtime (`Blanc.V4.managerCode`), and the storage shape its creation leaves, defined here: the owner
alone, at slot 0. The user's decision of 2026-11-28 (item F: rooted at the manager's creation, with
a separate creation lemma) with the master's repair after the review (finding A). The creation lemma
(not this unit) shows that the return boundary of the manager's creation frame on mainnet is such a
place.
-/

namespace Blanc.V4

open Jaune Blanc.Chain

/-- **The manager's storage as its creation leaves it**: "a storage holding the owner alone".
Every slot other than the owner's (`ownerSlot`, slot 0) holds zero; the owner's slot holds any
word. `Blanc.Chain.Fresh` asks it of every slot below `2^256`. -/
def OwnerOnly (k x : Nat) : Prop := k = ownerSlot ∨ x = 0

/-- **The manager is rooted at `p`**: "the manager has just been deployed and nothing has used it
yet" (`Blanc.Chain.Rooted`, for the manager's address, its deployed runtime and the storage its
creation leaves). -/
def ManagerRooted (hist : History) (p : hist.Place) : Prop := Rooted manager managerCode OwnerOnly hist p

/-- **The forks the manager has lived under**: mainnet's forks from the one the manager was
deployed in, Cancun, through BPO2. This list belongs to the manager; another contract has its
own. -/
def managerForks : List Fork := [.cancun, .prague, .osaka, .bpo1, .bpo2]

/-- **Every block of the history ran under one of the manager's forks.** -/
def UnderManagerForks (hist : History) : Prop :=
  ∀ r ∈ hist.runs, r.fork ∈ managerForks

/-- The manager's forks (Cancun through BPO2) have no state gas and no proof-of-work rewards. -/
theorem managerForks_rules {f : Fork} (hf : f ∈ managerForks) :
    f.ruleSet.stateGas = none ∧ f.ruleSet.proofOfWork = none := by
  unfold managerForks at hf
  rcases List.mem_cons.mp hf with rfl | hf
  · exact ⟨rfl, rfl⟩
  rcases List.mem_cons.mp hf with rfl | hf
  · exact ⟨rfl, rfl⟩
  rcases List.mem_cons.mp hf with rfl | hf
  · exact ⟨rfl, rfl⟩
  rcases List.mem_cons.mp hf with rfl | hf
  · exact ⟨rfl, rfl⟩
  rcases List.mem_singleton.mp hf with rfl
  exact ⟨rfl, rfl⟩

/-- The manager's covered blocks have neither state gas nor proof-of-work rewards. -/
theorem UnderManagerForks.rules {hist : History} (h : UnderManagerForks hist) :
    hist.ForksSatisfy (fun f => f.ruleSet.stateGas = none ∧ f.ruleSet.proofOfWork = none) :=
  fun r hr => managerForks_rules (h r hr)

/-- The manager's covered blocks have no state gas. -/
theorem UnderManagerForks.noStateGas {hist : History} (h : UnderManagerForks hist) :
    hist.ForksSatisfy (fun f => f.ruleSet.stateGas = none) :=
  fun r hr => (h.rules r hr).1

end Blanc.V4

import Blanc.Chain.CodeHistoryVisits
import Blanc.Lift.UniswapV4.PoolManager.WalkCore
import Blanc.Uniswap.V4.Proof.Solvency

/-!
# The manager's runtime is steady code

The deployed manager runtime is nonempty, is not an EIP-7702 delegation designator, and its lift
certificate excludes `SELFDESTRUCT`, `DELEGATECALL` and `CALLCODE` on every spine. That is
`SteadyCode managerCode`, the one contract-specific input of the code-identity argument in
`Blanc/Chain/CodeHistoryVisits.lean` … `CodeHistoryPlaces.lean`.
-/

namespace Blanc.V4.Proof.Owed

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager

private theorem managerCode_longer_than_designator : eoaDelegatedCodeLength < managerCode.size := by
  rw [managerCode_eq_returned]
  show eoaDelegatedCodeLength < returnedRuntime.length
  unfold returnedRuntime eoaDelegatedCodeLength
  rw [List.length_append, List.length_append, show (addrWord manager).length = 32 from U256.length_toBytes _]
  omega

theorem managerCode_not_designator : ¬ isValidDelegation managerCode :=
  fun h => (Nat.ne_of_gt managerCode_longer_than_designator) h.1

/-- The manager's runtime keeps its account's code and is what every manager frame runs. -/
instance managerCode_steady : SteadyCode managerCode :=
  ⟨managerCode_size_ne, managerCode_not_designator,
    fun _ hcode hpc => managerFrame_noDelegate_all hcode hpc⟩

end Blanc.V4.Proof.Owed

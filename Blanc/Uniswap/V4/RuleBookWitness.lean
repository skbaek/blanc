import Blanc.Uniswap.V4.RuleBook
import Blanc.Uniswap.V4.Witness

/-!
# The F6 premises are satisfiable by one witness (S1)

Goal `blanc-uniswap-line-v1`, unit F6, the S1 witness. `witnessBook` is a small token rule book:
a token at `witnessTokenAddr` that keeps the balance of `a` at its storage slot `a` and the
allowance of `owner` to `spender` at slot `owner * 2 ^ 160 + spender`. On `createdHistory`
(`Witness.lean`: the manager as mainnet's creation leaves it, at a quiet tip), the place
`createdPlace` is covered, rooted, observed and locked, and the token obeys the seven rules on the
manager's account there (`witnessBook_poolRules`). `f6_premises_satisfiable` collects every
premise of `v4_solvent_by_rules` at this one witness, so the headline is not vacuous.

The span is a single place: the arrival rules (2 to 7) hold because no arrival lies in it, and
rule 1 holds because the token's account is absent from the witness state.
-/

namespace Blanc.V4.Witness

open Jaune Blanc.Chain

/-- The witness token's address. -/
def witnessTokenAddr : Address := 0x7070

/-- The witness token: the balance of `a` is the token's storage slot `a`. -/
def witnessToken : Token where
  addr := witnessTokenAddr
  addr_ne_zero := by decide +kernel
  reads := [witnessTokenAddr]
  balance w a := sload witnessTokenAddr w a.toNat
  balance_lt _ _ := U256.toNat_lt _
  balance_local w w' h := by
    funext a
    unfold sload
    rw [h witnessTokenAddr (List.mem_singleton_self _)]

/-- The witness rule book: the allowance of `owner` to `spender` is the token's storage slot
`owner * 2 ^ 160 + spender`. -/
def witnessBook : RuleBook where
  token := witnessToken
  allowanceReads := [witnessTokenAddr]
  allowance w owner spender := sload witnessTokenAddr w (owner.toNat * 2 ^ 160 + spender.toNat)
  allowance_local w w' h := by
    funext owner spender
    unfold sload
    rw [h witnessTokenAddr (List.mem_singleton_self _)]

/-- The witness token's account is absent from the created state: every slot reads zero. -/
theorem createdState_token_slot (k : Nat) : sload witnessTokenAddr (stateWorld createdState) k = 0 := by
  unfold sload
  show ((createdState.getD witnessTokenAddr .nil).storage.get k.toU256).toNat = 0
  unfold createdState
  rw [Std.TreeMap.getD_insert]
  have hne : compare manager witnessTokenAddr ≠ .eq := by decide +kernel
  rw [ite_cond_eq_false _ _ (eq_false hne), Std.TreeMap.getD_of_isEmpty (by rfl)]
  show ((Std.TreeMap.empty : Std.TreeMap U256 U256 compare).getD k.toU256 0).toNat = 0
  rw [Std.TreeMap.getD_of_isEmpty (by rfl)]
  rfl

/-- **The witness obeys the seven rules** on the manager's account over the witness span. -/
theorem witnessBook_poolRules :
    witnessBook.PoolRules createdHistory.points createdPlace.val createdPlace.val where
  initial spender := by
    change sload witnessTokenAddr (stateWorld createdState) _ = 0
    exact createdState_token_slot _
  debitBy t := absurd t.throughEnd (Nat.not_le_of_lt t.afterStart)
  approveBy t := absurd t.throughEnd (Nat.not_le_of_lt t.afterStart)
  transferMost t := absurd t.throughEnd (Nat.not_le_of_lt t.afterStart)
  othersSafe t := absurd t.throughEnd (Nat.not_le_of_lt t.afterStart)
  noAllowRaise t := absurd t.throughEnd (Nat.not_le_of_lt t.afterStart)
  balanceTrue _ _ _ hp hq := absurd hq (Nat.not_le_of_lt hp)

/-- **S1: the premises of `v4_solvent_by_rules` hold together at one witness.** -/
theorem f6_premises_satisfiable :
    ∃ (hist : History) (B : RuleBook) (p q : hist.Place), UnderManagerForks hist ∧ ManagerRooted hist p ∧
      p ≤ q ∧ hist.Observed q ∧ Locked (hist.world q) ∧ B.PoolRules hist.points p.val q.val :=
  ⟨createdHistory, witnessBook, createdPlace, createdPlace, createdHistory_covered,
    createdHistory_rooted, le_refl _, createdPlace_observed, createdPlace_locked, witnessBook_poolRules⟩

end Blanc.V4.Witness

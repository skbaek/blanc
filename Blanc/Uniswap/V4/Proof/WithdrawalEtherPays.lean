import Blanc.Uniswap.V4.Headline.Withdrawal
import Blanc.Chain.PlainPersists

/-!
# A plain recipient takes every payment of ether

Goal `blanc-uniswap-line-v1`. If the recipient of ether is a plain account (no code, a nonzero
nonce, not a precompile) where the transaction's own call starts, under a fork without state gas,
then every payment of ether the manager's code sends it in what that call tried returns at once,
with all its gas and the manager's books untouched (`etherPaysOut_of_plain_entry`): its value moves
without fault and its empty code stops at once (`tried_codeless_returns`).
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView

/-- A call among the calls the two contracts made is listed, with its world after, in everything
that happened. -/
theorem mem_everywhere_of_ownCalls :
    ∀ (items : List Item) {made : Call} {inside : List Item} {after : World},
      Item.call made inside after ∈ ownCalls items → Item.call made inside after ∈ everywhere items
  | [], _, _, _, hm => by
    rw [ownCalls] at hm
    cases hm
  | .step _ :: rest, _, _, _, hm => by
    rw [ownCalls] at hm
    rw [everywhere]
    exact List.mem_cons_of_mem _ (mem_everywhere_of_ownCalls rest hm)
  | .call m i a :: rest, _, _, _, hm => by
    rw [ownCalls] at hm
    rw [everywhere]
    rcases List.mem_cons.mp hm with h | hm
    · rw [h]
      exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ ?_
      rcases List.mem_append.mp hm with hm | hm
      · split at hm
        · exact List.mem_append_left _ (mem_everywhere_of_ownCalls i hm)
        · cases hm
      · exact List.mem_append_right _ (mem_everywhere_of_ownCalls rest hm)

/-- **A plain recipient takes every payment of ether**, given where the transaction's own call
starts: there the recipient `r` has no code and a nonzero nonce, the fork has no state gas, `r` is
not one of its precompiles, and `r` is not the manager. Each payment of ether to `r` the manager's
code sends in what the call tried returns at once with all its gas, the books untouched. -/
theorem etherPaysOut_of_plain_entry {execution : TopLevel.Execution} {r : Address} {gas depth : Nat}
    (legacy : execution.running.context.block.rules.stateGas = none)
    (hpre : ¬ execution.running.context.block.rules.isPrecompile r)
    (hn : (execution.running.state.world.state.get r).nonce ≠ 0)
    (hc : (execution.running.state.world.state.get r).code.size = 0) (hmgr : r ≠ manager) :
    EtherPaysOut r gas depth (attempt execution) := by
  intro c hc' amount hcall _ _ _
  obtain ⟨⟨ctx, hcaller, hrec, -, hk⟩, ⟨htarget, -⟩, -, -⟩ := hcall
  -- The call is listed among what the transaction's own call tried.
  have listed : ∃ inside', Item.call c.call inside' c.after ∈ everywhere (tried execution.run) := by
    unfold callsAmong at hc'
    obtain ⟨item, hitem, hsome⟩ := List.mem_filterMap.mp hc'
    cases item with
    | step => cases hsome
    | call m i a =>
      cases hsome
      have h := mem_everywhere_of_ownCalls _ hitem
      rw [attempt, CallMade.attempt, everywhere] at h
      rcases List.mem_cons.mp h with h | h
      · cases h
        cases hcaller
      · rw [everywhere, List.append_nil] at h
        exact mem_everywhere_keeping _ _ h
  obtain ⟨inside', hm⟩ := listed
  obtain ⟨meters, sub, tr, hres⟩ := tried_codeless_returns execution.run legacy hpre hn rfl hc
    c.call inside' c.after hm ⟨ctx, hcaller, hrec ▸ hmgr.symm⟩ hk htarget
  exact ⟨[], c.call.start, ⟨⟨_, _, _, _, hres, Nat.le_add_right _ _⟩, fun _ _ => rfl⟩⟩

end Blanc.V4.Headline

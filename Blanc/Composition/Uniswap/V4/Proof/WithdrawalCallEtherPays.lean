import Blanc.Composition.Uniswap.V4.Proof.WithdrawalEtherPays
import Blanc.Composition.Uniswap.V4.Headline.WithdrawalCall

/-!
# A plain recipient takes every payment of ether a call's code sends it

`etherPaysOut_of_plain_entry` reads the recipient where the transaction's own call starts.
`etherPaysOut_of_plain_node` reads it where any call's frame starts: if the recipient of ether is a
plain account (no code, a nonzero nonce, not a precompile) where the frame a call ran starts, under
a fork without state gas, then every payment of ether the manager's code sends it in what that call
tried returns at once, with all its gas and the books untouched (`tried_codeless_returns` over the
frame's run). The call itself is not one of them: it does not go to the recipient.

`etherPays_of_behave_call` gives the call's join its ether premise from `CurrenciesBehave` at the
call, where the recipient is plain as `PlainAt` reads it where the call starts.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView

/-- **A plain recipient takes every payment of ether a call's code sends it**, given where the
frame `G` the call ran starts (what the call tried is what `G`'s run tried): there the recipient
`r` has no code and a nonzero nonce, the fork has no state gas, `r` is not one of its precompiles,
and `r` is not the manager; and the call does not go to `r`. -/
theorem etherPaysOut_of_plain_node {made : CallMade} {G : Frame.Run.Node} {r : Address}
    {gas depth : Nat} (inside : made.inside = tried G.run)
    (legacy : G.start.context.block.rules.stateGas = none)
    (hpre : ¬ G.start.context.block.rules.isPrecompile r)
    (hn : (G.start.state.world.state.get r).nonce ≠ 0)
    (hc : (G.start.state.world.state.get r).code.size = 0) (hmgr : r ≠ manager)
    (notHead : made.call.message.target ≠ some r) :
    EtherPaysOut r gas depth made.attempt := by
  intro c hc' amount hcall _ _ _
  obtain ⟨⟨ctx, hcaller, hrec, -, hk⟩, ⟨htarget, -⟩, -, -⟩ := hcall
  -- The payment is listed among what the call's frame tried.
  have listed : ∃ inside', Item.call c.call inside' c.after ∈ everywhere (tried G.run) := by
    rw [contractCalls_eq, callsAmong] at hc'
    obtain ⟨item, hitem, hsome⟩ := List.mem_filterMap.mp hc'
    cases item with
    | step => cases hsome
    | call m i a =>
      cases hsome
      have h := mem_everywhere_of_ownCalls _ hitem
      rw [CallMade.attempt, everywhere] at h
      rcases List.mem_cons.mp h with h | h
      · cases h
        exact absurd htarget notHead
      · rw [everywhere, List.append_nil, inside] at h
        exact mem_everywhere_keeping _ _ h
  obtain ⟨inside', hm⟩ := listed
  obtain ⟨meters, sub, tr, hres⟩ := tried_codeless_returns G.run legacy hpre hn rfl hc
    c.call inside' c.after hm ⟨ctx, hcaller, hrec ▸ hmgr.symm⟩ hk htarget
  exact ⟨[], c.call.start, ⟨⟨_, _, _, _, hres, Nat.le_add_right _ _⟩, fun _ _ => rfl⟩⟩

/-- **The ether premise of the call's join, from `CurrenciesBehave` at the call**: when currency 0
is ether, its `EtherBehaves` gives a recipient plain where the call starts (`PlainAt`) or
`EtherPaysOut`; a plain recipient, in the frame the call ran (starting where the call starts,
under one of the manager's forks), gives `EtherPaysOut` (`etherPaysOut_of_plain_node`). -/
theorem etherPays_of_behave_call {books : RuleBooks} {hist : History} {freshAt : Nat}
    {landing : BlockInProgress hist} {c : CallTried} {held : Holding} {ask : Ask} {depth : Nat}
    {G : Frame.Run.Node}
    (behave : CurrenciesBehave books hist freshAt landing c held ask depth
      (PlainAt c.made.call.start.state ask.recipient))
    (inside : c.made.inside = tried G.run) (start : c.made.call.start = G.start.state.world)
    (hfork : G.start.context.block.fork ∈ managerForks) (hmgr : ask.recipient ≠ manager)
    (notHead : c.made.call.message.target ≠ some ask.recipient) :
    held.pool.currency0 = 0 →
      EtherPaysOut ask.recipient (ask.gas.forSide .token0) depth c.made.attempt := by
  intro h0
  have hb := behave .token0
  split at hb
  · rcases hb.2 with ⟨code, nonce, notPre⟩ | pays
    · rw [start] at code nonce
      exact etherPaysOut_of_plain_node inside (managerForks_rules hfork).1
        (notPre _ hfork) nonce code hmgr notHead
    · exact pays
  · exact absurd h0 ‹_›

end Blanc.V4.Headline

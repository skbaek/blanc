import Blanc.Composition.Uniswap.V4.Proof.CallTriedCodeFacts
import Blanc.Composition.Uniswap.V4.Usdc.TraceAtProxy
import Blanc.Composition.Uniswap.V4.Usdc.TracePayments

/-! # USDC behavior at any call outside a USDC frame

The balance rules follow the effects the caller sees at return. For an
outside call that fails, the return restores the original storage. Payment
and balance limits still refer to the attempted calls.
-/

namespace Blanc.V4.Headline

open Blanc.Chain.CallView

/-- The restrictions on what USDC's roles send suffice to keep the proxy
usable across the intervening blocks, transaction prefix and attempt. -/
theorem usdc_sends_keep_usable_proved :
    usdc_sends_keep_usable Blanc.Lift.Usdc.Proxy.code Blanc.Lift.Usdc.Impl.code
      Blanc.Lift.Usdc.Lib.code := by
  intro hist freshAt readAt landing tx admitted execution c r
    forks read tried admin storage roles
  exact (Blanc.V4.Usdc.Trace.Live.of_read forks read tried admin storage).keeps tried roles

/-- USDC's deployed proxy, implementation and signature checker satisfy the
token statement with no restriction on the selected caller. -/
theorem usdc_behaves_proved :
    usdc_behaves Blanc.Lift.Usdc.Proxy.code Blanc.Lift.Usdc.Impl.code Blanc.Lift.Usdc.Lib.code := by
  intro hist freshAt readAt landing tx admitted execution c r payGas depth
    forks fresh read created tried conduct storage chosen
  have entry := Proof.execution_rootFacts forks fresh tried.1.1 tried.1.2.1
  have earlier := Proof.landing_rootFacts forks fresh landing
  have live := Blanc.V4.Usdc.Trace.Live.of_read forks read tried conduct.1 storage
  refine ⟨live.readsApart, (live.toCall entry earlier fresh created tried conduct.2).1,
    ?_, live.below created tried conduct.2, live.pays entry created tried conduct.2 chosen⟩
  by_cases ours : Lp.Ours c.made.call.message.context
  · rw [c.made.forRules_of_ours ours]
    exact live.inside entry tried ours
  · intro hit mem _
    simp only [CallMade.forRules, ite_eq_right ours, contractCalls, List.append_nil,
      List.mem_singleton] at mem
    subst hit
    exact live.effects entry tried

end Blanc.V4.Headline

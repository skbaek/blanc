import Blanc.Composition.Uniswap.V4.Proof.AlmProxyFrame
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalSubscribedRequest

/-! # The two requests that a controller can forward through ALMProxy -/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.AlmProxy.Walk Headline
open Blanc.Lift.UniswapV4.PositionManager.GasMulticall (bundle_length bundleResults)

/-- The controller funds the proxy and the position manager. Only the optional
unsubscribe changes the request length. `requestOf_length` verifies both sizes
against the encoder, so quoting the gas needs no calldata construction. -/
def Lp.proxyWalkFigure : Lp.GasFigure := fun fork w held ask =>
  Lp.almProxyFigure (if held.subscribed then 964 else 676) (Lp.walkFigure fork w held ask)

theorem almProxy_not_precompile {f : Fork} (hf : f ∈ managerForks) :
    ¬ f.ruleSet.isPrecompile almProxy := by
  simp only [managerForks, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem requestOf_length (held : Holding) (ask : Ask) :
    (requestOf held ask).length = if held.subscribed then 964 else 676 := by
  have removal : (removalCallWith held.pool held.t ask).length = 676 := by
    simp only [removalCallWith, List.length_append, List.length_drop, wordOf_length,
      Lp.abiBytes_length, Lp.unlockData_length]
  cases hs : held.subscribed
  · simp only [requestOf, hs, Bool.false_eq_true, ↓reduceIte, removal]
  · simp only [requestOf, hs, ↓reduceIte, bundle_unsubscribe_eq _ removal]
    exact bundle_length (Lp.unsubscribeCalldata_length _) removal

theorem requestOf_bounds (held : Holding) (ask : Ask) :
    (requestOf held ask).length < 2 ^ 32 ∧ 2 ≤ rounds (requestOf held ask).length := by
  rw [requestOf_length]
  split <;> decide

theorem supportedReply_of_request {held : Holding} {ask : Ask} {ctx : CallContext} {w : World}
    (target : ctx.calldata = doCallData Posm.addr (requestOf held ask))
    (stored : w.state.getCode Posm.addr = Posm.code) :
    SupportedReply (requestOf held ask).length ctx w
      (if held.subscribed then bundleResults else []) := by
  rw [requestOf_length]
  cases hs : held.subscribed
  · refine .inl ⟨rfl, ?_⟩
    rw [codeW, tgtW_doCall target, toAddress_toU256]
    change (w.state.getCode Posm.addr).size.toU256 ≠ 0
    rw [stored, show Posm.code.size = 23877 by decide +kernel]
    decide +kernel
  · exact .inr ⟨rfl, by decide +kernel⟩

end Blanc.V4

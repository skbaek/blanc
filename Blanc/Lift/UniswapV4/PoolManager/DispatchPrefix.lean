import Blanc.Lift.UniswapV4.PoolManager.DispatchSpine
import Blanc.Lift.SpinePrefixStep

/-! # The selector ladder over a prefix run

`SelectorRoute.enterSpine` with `SFunc.RunPrefix` for `SFunc.RunSpine`: the frame may stop on the
ladder (`SpineCut`). -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

/-- Follow the selector comparisons on the actual frame while preserving its position,
input words, memory, and world. -/
theorem SelectorRoute.enterPrefix {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [SpineStep R] [SpineCut R]
    {cert : Cert}
    {sel : U256} {tree target : SFunc} {idx : Nat} (route : SelectorRoute sel tree idx)
    {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {ctx : CallContext} {M : Memory} {W : World}
    (entry : cert.prog[idx]? = some target)
    (hs : SFunc.RunPrefix cert nd tree endN) (hc : nd.start.context = ctx) (hst : nd.start.state.stack = [sel])
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunPrefix cert nx target endN → nx.start.context = ctx → nx.start.state.stack = [sel] →
      nx.start.state.memory.ByteEq M → nx.start.state.world = W → R nx endN) : R nd endN := by
  induction route generalizing nd with
  | hit eq =>
    step_spine_all
    try norm_stack_runp hst
    apply cpsPre_branchTo hs hc hst hm hw
    · intro _ zero
      exact False.elim ((U256.eqCheck_eq_zero_iff.mp zero) eq.symm)
    · intro nx g _ found run cx st mem world
      cases Option.some.inj (found.symm.trans entry)
      exact k nx run cx st mem world
  | miss ne rest ih =>
    step_spine_all
    try norm_stack_runp hst
    apply cpsPre_branchTo hs hc hst hm hw
    · intro nx _ run cx st mem world
      exact ih entry run cx st mem world
    · intro _ _ nz
      exact False.elim (ne (U256.eqCheck_ne_zero_iff.mp nz).symm)


end Blanc.Lift.UniswapV4.PoolManager

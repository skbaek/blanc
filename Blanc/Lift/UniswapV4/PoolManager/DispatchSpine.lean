import Blanc.Lift.SpineStep
import Blanc.Lift.UniswapV4.PoolManager.DispatchEntry

/-! # The manager selector ladder on the actual frame spine -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

/-- Follow the selector comparisons on the actual frame while preserving its position,
input words, memory, and world. -/
theorem SelectorRoute.enterSpine {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [SpineStep R]
    {sel : U256} {tree target : SFunc} {idx : Nat} (route : SelectorRoute sel tree idx)
    {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {ctx : CallContext} {M : Memory} {W : World}
    (entry : cert.prog[idx]? = some target)
    (hs : SFunc.RunSpine cert nd tree endN) (hc : nd.start.context = ctx) (hst : nd.start.state.stack = [sel])
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunSpine cert nx target endN → nx.start.context = ctx → nx.start.state.stack = [sel] →
      nx.start.state.memory.ByteEq M → nx.start.state.world = W → R nx endN) : R nd endN := by
  induction route generalizing nd with
  | hit eq =>
    step_spine_all
    try norm_stack_runp hst
    apply cpsStep_branchTo hs hc hst hm hw
    · intro _ zero
      exact False.elim ((U256.eqCheck_eq_zero_iff.mp zero) eq.symm)
    · intro nx g _ found run cx st mem world
      cases Option.some.inj (found.symm.trans entry)
      exact k nx run cx st mem world
  | miss ne rest ih =>
    step_spine_all
    try norm_stack_runp hst
    apply cpsStep_branchTo hs hc hst hm hw
    · intro nx _ run cx st mem world
      exact ih entry run cx st mem world
    · intro _ _ nz
      exact False.elim (ne (U256.eqCheck_ne_zero_iff.mp nz).symm)

/-- From the deployed dispatcher to the selected body, before the first call or finish. -/
theorem manager_dispatch_spineWorld {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [SpineStep R]
    {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {ctx : CallContext} {sel : U256} {W : World}
    {idx fuel : Nat} {target : SFunc} (length : 4 ≤ ctx.calldata.length ∧ ctx.calldata.length < 2^128)
    (selector : Bytes.toU256 (ctx.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat = sel)
    (first : sel ≠ Bytes.toU256 [0xfd, 0xd5, 0x8e])
    (lookup : (findSelector sel fuel c0_dispatch_head).map Subtype.val = some idx)
    (entry : cert.prog[idx]? = some target)
    (hs : SFunc.RunSpine cert nd t_0000_c0 endN) (hc : nd.start.context = ctx) (hst : nd.start.state.stack = [])
    (hm : nd.start.state.memory.ByteEq Memory.empty) (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunSpine cert nx target endN → nx.start.context = ctx → nx.start.state.stack = [sel] →
      nx.start.state.memory.ByteEq c0InitMem → nx.start.state.world = W → R nx endN) : R nd endN := by
  cases hit : findSelector sel fuel c0_dispatch_head with
  | none => rw [hit] at lookup; cases lookup
  | some route =>
    have idxEq : route.val = idx := Option.some.inj (by simpa only [hit, Option.map_some] using lookup)
    subst idx
    dsimp only [t_0000_c0] at hs
    repeat step_spine_input
    have large : ctx.calldata.length.toU256.ltCheck (Bytes.toU256 [4]) = 0 := by
      rw [show Bytes.toU256 [4] = Nat.toU256 4 by decide, U256.ltCheck_eq_zero_iff,
        U256.lt_iff_toNat_lt_toNat, U256.toNat_toU256_of_lt (by omega), U256.toNat_toU256_of_lt (by decide)]
      omega
    rw [large] at hst
    apply cpsStep_branch hs hc hst hm hw
    · intro _ zero
      exact absurd zero (by decide)
    · intro nx _ hs hc hst hm hw
      dsimp only [t_0012_c0] at hs
      repeat step_spine_input
      try norm_stack_runp hst
      rw [show (Bytes.toU256 []).toNat = 0 from rfl, selector] at hst
      apply cpsStep_branch hs hc hst hm hw
      · intro nx _ hs hc hst hm hw
        dsimp only [t_0023_c0] at hs
        refine cpsStep_pop hs hc hst hm hw ?_
        intro nx hs hc hst hm hw
        exact route.property.enterSpine entry hs hc hst hm hw k
      · intro _ nz
        exact False.elim (first (U256.eqCheck_ne_zero_iff.mp nz).symm)

end Blanc.Lift.UniswapV4.PoolManager

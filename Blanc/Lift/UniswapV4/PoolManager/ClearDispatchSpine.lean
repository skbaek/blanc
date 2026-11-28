import Blanc.Lift.UniswapV4.PoolManager.DispatchEntry
import Blanc.Lift.SpineHashes

/-! The certified selector route preserves the actual hash-prefix obligations of the native spine. -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

syntax "step_clear_spine" : tactic

open Lean in
macro_rules
  | `(tactic| step_clear_spine) => do
    let hs := mkIdent `hs
    let hc := mkIdent `hc
    let hst := mkIdent `hst
    let hm := mkIdent `hm
    let node := mkIdent `nd
    `(tactic|
      first
      | (apply cpsH_dest $hs $hc $hst $hm; intro $node $hs $hc $hst $hm)
      | (apply cpsH_push $hs $hc $hst $hm; intro $node $hs $hc $hst $hm)
      | (apply cpsH_pop $hs $hc $hst $hm; intro $node $hs $hc $hst $hm)
      | (apply cpsH_dup $hs $hc $hst rfl $hm; intro $node $hs $hc $hst $hm)
      | (apply cpsH_swap $hs $hc $hst rfl $hm; intro $node $hs $hc $hst $hm)
      | (apply cpsH_unary rfl rfl $hs $hc $hst $hm; intro $node $hs $hc $hst $hm)
      | (apply cpsH_binary rfl rfl $hs $hc $hst $hm; intro $node $hs $hc $hst $hm)
      | (apply cpsH_binary_shift rfl rfl $hs $hc $hst $hm; intro $node $hs $hc $hst $hm)
      | (apply cpsH_mstore $hs $hc $hst $hm; intro $node $hs $hc $hst $hm)
      | (apply cpsH_calldatasize $hs $hc $hst $hm; intro $node $hs $hc $hst $hm)
      | (apply cpsH_calldataload $hs $hc $hst $hm; intro $node $hs $hc $hst $hm)
      | (apply cpsH_callvalue $hs $hc $hst $hm; intro $node $hs $hc $hst $hm)
      | (apply cpsH_caller $hs $hc $hst $hm; intro $node $hs $hc $hst $hm))

macro "step_clear_spine_all" : tactic => `(tactic| repeat step_clear_spine)

/-- Follow the checked comparisons without losing the caller's spine obligations. -/
theorem SelectorRoute.spine {sel : U256} {tree : SFunc} {index : Nat} (route : SelectorRoute sel tree index)
    {nd : Frame.Run.Node} {ctx : CallContext} {mem : Memory} {O : NodeOb} {H : List Bytes}
    (hs : SFunc.RunSpine cert nd tree none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = [sel]) (hm : nd.start.state.memory.ByteEq mem)
    (body : ∀ nx g, cert.prog[index]? = some g → SFunc.RunSpine cert nx g none →
      nx.start.context = ctx → nx.start.state.stack = [sel] → nx.start.state.memory.ByteEq mem →
      SpineSegH O (fun _ _ => False) H nx none) :
    SpineSegH O (fun _ _ => False) H nd none := by
  induction route generalizing nd with
  | hit eq =>
    step_clear_spine_all
    rw [← eq] at hst
    apply cpsH_branchTo hs hc hst hm
    · intro _ hz _ _ _ _
      exact (U256.eqCheck_eq_zero_iff.mp hz rfl).elim
    · intro nx g _ found run ctx stack mem
      exact body nx g found run ctx stack mem
  | miss ne remaining ih =>
    step_clear_spine_all
    apply cpsH_branchTo hs hc hst hm
    · intro nx _ run ctx stack mem
      exact ih run ctx stack mem body
    · intro _ _ hne _ _ _ _ _
      exact (ne (U256.eqCheck_ne_zero_iff.mp hne).symm).elim

/-- From the certified manager dispatcher, a selected entry suffices to establish an arbitrary
spine obligation. Inputs that are too short follow the checked revert branch. -/
theorem manager_dispatch_spine {sel : U256} {fuel index : Nat}
    {nd : Frame.Run.Node} {ctx : CallContext} {mem : Memory} {O : NodeOb} {H : List Bytes}
    (selector : Bytes.toU256 (ctx.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat = sel)
    (first : sel ≠ Bytes.toU256 [0xfd, 0xd5, 0x8e])
    (lookup : (findSelector sel fuel c0_dispatch_head).map Subtype.val = some index)
    (hs : SFunc.RunSpine cert nd t_0000_c0 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = []) (hm : nd.start.state.memory.ByteEq mem)
    (body : ∀ nx g, cert.prog[index]? = some g → SFunc.RunSpine cert nx g none →
      nx.start.context = ctx → nx.start.state.stack = [sel] →
      nx.start.state.memory.ByteEq (mem.write 0x40 (Bytes.toU256 [0xa0]).toBytes) →
      SpineSegH O (fun _ _ => False) H nx none) :
    SpineSegH O (fun _ _ => False) H nd none := by
  obtain ⟨route⟩ : Nonempty (SelectorRoute sel c0_dispatch_head index) := by
    cases hit : findSelector sel fuel c0_dispatch_head with
    | none => rw [hit] at lookup; cases lookup
    | some r =>
      have eq : r.val = index := Option.some.inj (by simpa only [hit, Option.map_some] using lookup)
      exact ⟨eq ▸ r.property⟩
  dsimp only [t_0000_c0] at hs
  step_clear_spine_all
  apply cpsH_branch hs hc hst hm
  · intro nd _ hs hc hst hm
    dsimp only [t_000f_c0] at hs
    step_clear_spine_all
    exact cpsH_last_revert hs
  · intro nd _ hs hc hst hm
    dsimp only [t_0012_c0] at hs
    step_clear_spine_all
    norm_stack_runp hst
    rw [show (Bytes.toU256 []).toNat = 0 from rfl, selector] at hst
    apply cpsH_branch hs hc hst hm
    · intro nd _ hs hc hst hm
      dsimp only [t_0023_c0] at hs
      apply cpsH_pop hs hc hst hm
      intro nd hs hc hst hm
      have hm' : nd.start.state.memory.ByteEq (mem.write 0x40 (Bytes.toU256 [0xa0]).toBytes) := by
        intro j
        rw [hm j, show (Bytes.toU256 [0x40]).toNat = 0x40 by decide]
      exact route.spine hs hc hst hm' body
    · intro _ hne _ _ _ _
      exact (first (U256.eqCheck_ne_zero_iff.mp hne).symm).elim

end Blanc.Lift.UniswapV4.PoolManager

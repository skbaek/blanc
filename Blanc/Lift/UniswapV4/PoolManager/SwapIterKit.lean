import Blanc.Lift.UniswapV4.PoolManager.SwapLoop
import Blanc.Lift.UniswapV4.PoolManager.SwapTickMath

/-!
# Slice 3 (`swap`), the iteration: world-carrying stepping combinators

Calls of entries with a rule (`cpsW_call_rule`), with the world carried, and the `step_w` tactics
that walk a tree with exact memory writes. The world-keeping checker and generic `cpsW_*` helpers
live in `Blanc.Lift.Store`, and `noWorldWriteMask` / `cpsW_callNext` live in `SwapWorldKit`.
-/


namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

variable [origin : SpineOrigin]

theorem entriesNoSStore_world_ok : entriesNoSStore cert.prog noWorldWriteMask = true := by
  decide +kernel

/-- A call of an entry described by a rule: the callee, entered with `args` and the return address
on top of `rest`, returns one word `r` satisfying `R` with memory unchanged. The world is carried
across the call by `noWorldWriteMask`. -/
theorem cpsW_call_rule {nd : Frame.Run.Node} {kIdx : Nat} {g f : SFunc}
    {endN : Option Frame.Run.Node} {P Q : Frame.Run.Node → Prop} {ctx : CallContext}
    {d retA : U256} {args rest : List U256} {mem : Memory} {W : Jaune.World} {R : U256 → Prop}
    (hmk : noWorldWriteMask.getD kIdx false = true) (hg : cert.prog[kIdx]? = some g)
    (hrule : ∀ nx endK, SFunc.RunSpine cert nx g endK → nx.start.context = ctx →
      nx.start.state.stack = args ++ retA :: rest → nx.start.state.memory.ByteEq mem →
      SpineSeg P (fun mid => ∃ r, R r ∧ mid.start.state.stack = r :: rest ∧
        mid.start.state.memory.ByteEq mem) nx endK)
    (hs : SFunc.RunSpine cert nd (.callNext kIdx f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: (args ++ retA :: rest))
    (hmem : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ nx r, R r → SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = r :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → SpineSegAt P Q nx endN) :
    SpineSegAt P Q nd endN :=
  cpsW_callNext (Qk := fun _ mid => ∃ r, R r ∧ mid.start.state.stack = r :: rest ∧
      mid.start.state.memory.ByteEq mem) hmk hs hctx hst hmem hw
    (fun nx g' endK hg' hs' hc' hst' hm' => by
      rw [hg] at hg'
      obtain ⟨rfl⟩ := Option.some.inj hg'
      exact hrule nx endK hs' hc' hst' hm')
    (fun _ mid _ _ _ _ _ _ hmctx hq hmw hs2 => by
      obtain ⟨r, hr, hstk, hmm⟩ := hq
      exact k mid r hr hs2 hmctx hstk hmm hmw)

/-- Membership of an entry in `noWorldWriteMask`, decided by the kernel. -/
macro "nw_ok" : term => `((by decide +kernel : noWorldWriteMask.getD _ false = true))

syntax "step_w" : tactic

open Lean in
macro_rules
  | `(tactic| step_w) => do
    let hs := mkIdent `hs
    let hc := mkIdent `hc
    let hst := mkIdent `hst
    let hm := mkIdent `hm
    let hw := mkIdent `hw
    let nx := mkIdent `nx
    `(tactic|
      first
      | (apply cpsW_push $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsW_dup $hs $hc $hst rfl $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsW_swap $hs $hc $hst rfl $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsW_binary (by decide) rfl $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsW_mstore $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsW_mload $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsW_unary (by decide) rfl $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsW_pop $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsW_dest $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsW_binary_shift (by decide) rfl $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsW_keccak256 $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsW_sload $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsW_ternary (by decide) rfl $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw))

/-- Repeats `step_w` (exact memory writes, the world carried) until a control-flow boundary. -/
macro "step_w_all" : tactic => `(tactic| repeat step_w)

end Blanc.Lift.UniswapV4.PoolManager

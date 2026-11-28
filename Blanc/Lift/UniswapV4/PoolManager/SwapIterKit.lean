import Blanc.Lift.UniswapV4.PoolManager.SwapLoop
import Blanc.Lift.UniswapV4.PoolManager.SwapTickMath

/-!
# Slice 3 (`swap`), the iteration: world-carrying stepping combinators

`SSTORE` (`cpsW_sstore`), `branchTo`, three-argument word operations and calls of entries with a
rule (`cpsW_call_rule`), each with the world carried, and the `step_w` tactics that walk a tree with
exact memory writes. The world-keeping checker itself is in `SwapWorldKit`.
-/


namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift in
/-- `SSTORE` with the world carried: the stored word is read back at its key, every other key of the
recipient and every other account keep their words. The store node itself must satisfy `P`. -/
theorem cpsW_sstore {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {slot val : U256} {rest : List U256}
    {mem : Memory} {W : Jaune.World}
    (hs : SFunc.RunSpine c nd (.next (.plain .sstore) f) endN)
    (hctx : nd.start.context = ctx) (hst : nd.start.state.stack = slot :: val :: rest)
    (hmem : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (hp : IsSStoreNode nd → P nd)
    (k : ∀ nx (W' : Jaune.World), SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem → nx.start.state.world = W' →
      (Jaune.State.get W'.state ctx.recipient).storage.get slot = val →
      (∀ k', k' ≠ slot → (Jaune.State.get W'.state ctx.recipient).storage.get k' =
        (Jaune.State.get W.state ctx.recipient).storage.get k') →
      SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', -, hget, hother, -, -⟩ := step_sstore_world hst hrun
    have hc' := (parentNext_context hpn).trans hctx
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    subst hctx hw
    have hnext := k _ _ hs' hc' hst' hm' rfl hget hother
    refine ⟨fun hend w hw' hwst => ?_, hnext.2⟩
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hw'
    rcases hw' with rfl | hw'
    · exact hp hwst
    · exact (hnext.1 hend) w hw' hwst

open Jaune Blanc.Lift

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
      nx.start.state.world = W → SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN :=
  cpsW_callNext (Qk := fun _ mid => ∃ r, R r ∧ mid.start.state.stack = r :: rest ∧
      mid.start.state.memory.ByteEq mem) hmk hs hctx hst hmem hw
    (fun nx g' endK hg' hs' hc' hst' hm' => by
      rw [hg] at hg'
      obtain ⟨rfl⟩ := Option.some.inj hg'
      exact hrule nx endK hs' hc' hst' hm')
    (fun _ mid _ _ _ _ _ _ hmctx hq hmw hs2 => by
      obtain ⟨r, hr, hstk, hmm⟩ := hq
      exact k mid r hr hs2 hmctx hstk hmm hmw)

/-- `branchTo` (a conditional jump to an entry) with the world carried. -/
theorem cpsW_branchTo {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {kIdx : Nat}
    {endN : Option Frame.Run.Node} {P Q : Frame.Run.Node → Prop} {ctx : CallContext}
    {d w : U256} {rest : List U256} {mem : Memory} {W : Jaune.World}
    (hs : SFunc.RunSpine c nd (.branchTo f kIdx) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: w :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (kz : ∀ nx, w = 0 → SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → SpineSeg P Q nx endN)
    (knz : ∀ nx g, w ≠ 0 → c.prog[kIdx]? = some g → SFunc.RunSpine c nx g endN →
      nx.start.context = ctx → nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  cases hs with
  | toZero d' hop hpn pb hs' =>
    have hc' := (parentNext_context hpn).trans hctx
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb
    obtain ⟨hw0, hst'⟩ := List.cons.inj hwr
    have hm1 : _ := fun j => (congrArg (fun m => m.byteAt j) (PopBurn.memory_eq pb)).trans (hmem j)
    exact spineSeg_step_non_sstore hop (by intro h; cases h) hpn
      (kz _ hw0 hs' hc' hst'.symm hm1 ((PopBurn.world_eq pb).trans hw))
  | toSucc d' w' hwnz hg hop hpn pb hs' =>
    have hc' := (parentNext_context hpn).trans hctx
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb
    obtain ⟨hweq, hst'⟩ := List.cons.inj hwr
    have hm1 : _ := fun j => (congrArg (fun m => m.byteAt j) (PopBurn.memory_eq pb)).trans (hmem j)
    exact spineSeg_step_non_sstore hop (by intro h; cases h) hpn
      (knz _ _ (by rw [hweq]; exact hwnz) hg hs' hc' hst'.symm hm1 ((PopBurn.world_eq pb).trans hw))

/-- A three-argument word operation (`addmod`, `mulmod`) with the world carried. -/
theorem cpsW_ternary {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {mem : Memory} {W : Jaune.World}
    {op : PlainOp} {fn : U256 → U256 → U256 → U256} {cost : Nat} {x y z : U256}
    {rest : List U256} (hne : op ≠ .sstore) (hf : PlainOp.family op = .word (.ternary fn cost))
    (hs : SFunc.RunSpine c nd (.next (.plain op) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: y :: z :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = fn x y z :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_ternary hf hst hrun
    have hc' := (parentNext_context hpn).trans hctx
    have hm' : _ := fun j => (congrArg (fun m => m.byteAt j) hmem').trans (hmem j)
    exact spineSeg_step_non_sstore hop (fun h => hne (by cases h; rfl)) hpn
      (k _ hs' hc' hst' hm' (hw'.trans hw))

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

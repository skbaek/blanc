import Blanc.Chain.DelegateRun
import Blanc.Chain.PlaceVisits
import Blanc.Chain.NestedCallRecord
import Blanc.Lift.DelegateReply
import Blanc.Composition.Uniswap.V4.Usdc.V2AuthorizationFrame
import Blanc.Composition.Uniswap.V4.Usdc.V22SignatureLibrary

/-! # A positive delegated reply records authorization in the USDC frame -/

namespace Blanc.V4.Usdc.Authorization.Signature

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.V4.Headline
open Blanc.Lift.UniswapV4.PoolManager (Memory.wordAt_write_take32)

variable {F x y : Frame.Run.Node} {fork : Fork} {act : Action} {a : Address} {m : Memory}

theorem Accepted.enclosing {i : Nat} (c : CallView.RanAt F i)
    (block : c.childNode.start.context.block = F.start.context.block)
    (ok : Accepted c.childNode a) : Accepted F a := by
  rcases ok with ⟨empty, early⟩ | ⟨d, mem, site, kind, stat, dest, sel, result⟩
  · refine .inl ⟨?_, fun scope => ?_⟩
    · by_cases size : (F.start.state.world.state.getCode a).size = 0
      · rw [size]; rfl
      have site := (spine_keep_code F.run size rfl).1 c.node c.node_mem
      have kept := (PlaceCarry.child_start_words size c.stepped c.entered site).2
      rw [← kept]
      exact empty
    obtain ⟨d, mem, site, child, result, nz⟩ := early (by rw [block]; exact scope)
    obtain ⟨e, recorded, node, same, out⟩ := c.recorded mem
    exact ⟨e, recorded, by rw [node]; exact site, by rw [same]; exact child,
      by rw [out]; exact result, nz⟩
  obtain ⟨e, recorded, node, same, out⟩ := c.recorded mem
  exact .inr ⟨e, recorded, by rw [node]; exact site, by rw [same]; exact kind,
    by rw [same]; exact stat, by rw [same]; exact dest, by rw [same]; exact sel,
    by rw [out]; exact result⟩

private theorem ordinary (b : BlockContext) : ¬ b.rules.isPrecompile usdcSignatureChecker := by
  unfold BlockContext.rules
  cases b.fork <;> decide +kernel

private theorem argument {ctx : CallContext} {i n : Nat}
    (data : ctx.calldata = (m.read i n).1) (fits : 36 ≤ n) :
    calldataWord ctx 4 = m.wordAt (i + 4) := by
  unfold BinaryDispatch.calldataWord
  rw [data, show (4 : U256).toNat = 4 from rfl, List.sliceD,
    List.takeD_eq_take 0 (by rw [List.length_drop, Memory.read_length]; omega)]
  conv => lhs; rw [show n = 4 + (32 + (n - 36)) by omega, Memory.read_append,
    List.drop_left' (Memory.read_length _ _ _), Memory.read_append,
    List.take_left' (Memory.read_length _ _ _)]
  rfl

private theorem copiedPositive {out : Bytes} {off : Nat} (full : 32 ≤ out.length)
    (positive : (m.write off (out.take 32)).wordAt off ≠ 0) : replyWord out 0 ≠ 0 := by
  rw [Memory.wordAt_write_take32 _ _ _ full] at positive
  simp only [replyWord, Nat.mul_zero, List.drop_zero, List.take_append_of_le_length full]
  exact U256.toNat_ne_zero positive

/-- On a successful delegated signature check the first word copied
back to the free pointer belongs to this exact execution. -/
theorem delegated {gas ptr size flag : U256} {rest : List U256}
    (scope : fork.ruleSet.stateGas = none) (frame : UsdcFrame mainnetCodes .v22 fork F)
    (guard : Guard F .v22 act) (mem : x ∈ Frame.Run.spine F.run)
    (op : x.start.getOp = some (.next (.message .delegatecall))) (next : x.parentNext = some y)
    (args : x.start.state.stack = gas :: usdcSignatureChecker.toU256 :: ptr :: size :: ptr :: 32 :: rest)
    (hm : x.start.state.memory.ByteEq m) (ptrEq : m.wordAt 64 = ptr)
    (above : 128 ≤ ptr.toNat) (fits : 36 ≤ size.toNat)
    (owner : (m.wordAt (ptr.toNat + 4)).toAddress = a)
    (stack : y.start.state.stack = flag :: rest) (success : flag ≠ 0)
    (full : 32 ≤ y.start.state.machine.returnData.length)
    (positive : y.start.state.memory.wordAt (y.start.state.memory.wordAt 64).toNat ≠ 0) :
    Accepted F a := by
  have rules : x.start.context.block.rules.stateGas = none := by
    rw [spine_context F.run x mem, BlockContext.rules, frame.fork]
    exact scope
  rcases delegateReply op next rules args with failed |
    ⟨sp, p, spawn, message, data, _, memory, g, meter, sub, trail, ok⟩
  · exact (success (List.cons.inj (stack.symm.trans failed)).1).elim
  have address := guard.linked scope frame.toUsdcRuns x mem rfl
  have direct : ¬ isValidDelegation mainnetCodes.lib :=
    fun bad => (show mainnetCodes.lib.size ≠ eoaDelegatedCodeLength by decide +kernel) bad.1
  obtain ⟨i, c, fresh, context, recipient, block, code, st, exit⟩ :=
    CallView.delegateRun frame.entered frame.committed mem op spawn message rules args
      address direct (ordinary _) ok
  have head : c.childNode.start.context.calldata = (m.read ptr.toNat size.toNat).1 := by
    rw [context, data, Memory.read_eq_of_agreeOn (hm.agreeOn _ _)]
  have input : (calldataWord c.childNode.start.context 4).toAddress = a := by
    rw [argument head fits, owner]
  rw [← input]
  have parent := spine_context F.run x mem
  apply Accepted.enclosing c (by rw [block, parent])
  refine library (by rw [block]; exact rules)
    (by unfold RunsAs; rw [recipient, parent]; exact frame.runsAs) ⟨_, _, exit, full, ?_⟩ code fresh
  rw [memory, Memory.wordAt_write_disjoint _ 64 _ _ (.inr (by omega))] at positive
  have same : (x.start.state.memory.extends [(ptr.toNat, size.toNat), (ptr.toNat, 32)]).wordAt 64 =
      ptr := by
    refine Eq.trans (Memory.wordAt_eq_of_agreeOn (m₂ := m) ?_) ptrEq
    intro j _ _
    rw [Memory.byteAt_extends]
    exact hm _
  rw [show (32 : U256).toNat = 32 from rfl, same] at positive
  exact copiedPositive full positive

end Blanc.V4.Usdc.Authorization.Signature

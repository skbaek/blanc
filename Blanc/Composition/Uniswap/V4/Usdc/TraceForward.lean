import Blanc.Chain.SpawnCaller
import Blanc.Lift.DelegateReply
import Blanc.Composition.Uniswap.V4.Usdc.TraceAllowed
import Blanc.Composition.Uniswap.V4.Usdc.TraceRoute

/-! # The implementation sees the request made to the proxy

The proxy copies exactly the caller's bytes. The VM keeps the original
sender, and the implementation starts with the same USDC storage.
-/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.Lift
open Blanc.V4.Headline ProxyWalk

variable {F : Frame.Run.Node} {i : Nat} {made : Call} {r : Address}

/-- Correspondence needed to apply a role holder's restriction. -/
structure Input (F : Frame.Run.Node) (made : Call) : Prop where
  caller : F.start.context.caller = sentBy made
  data : F.start.context.calldata = made.message.context.calldata
  words : wordsOf usdc F.start.state.world = wordsOf usdc made.start

theorem Input.forward (input : Input F made) (frm : Routed F)
    (proxy : F.start.context.code = PlacePoints.proxyCode)
    (c : RanAt F i) (op : c.r.getOp = some (.next (.message .delegatecall))) :
    Input c.childNode made := by
  have ctx : c.r.context = F.start.context := spine_context F.run c.node c.node_mem
  have rules : c.r.context.block.rules.stateGas = none := by rw [ctx]; exact frm.legacy
  obtain ⟨-, world, ⟨m, memory⟩, g, rest, stack⟩ :=
    (proxy_frame proxy frm.fresh c.node c.node_mem).2.2.2.2 op
  obtain ⟨kind, kindEq, step⟩ := spawn_opcode c.stepped
  rw [op] at kindEq
  cases kindEq
  obtain ⟨sender, data, -⟩ := delegateInputs rules stack step
  have entry : c.cr.context = c.f.message.context := Frame.enter_run_context c.entered
  constructor
  · change c.cr.context.caller = _
    rw [entry, sender, ctx]
    exact input.caller
  · change c.cr.context.calldata = _
    have len := U256.toNat_toU256_of_lt frm.fresh.calldata
    rw [entry, data, Memory.read_eq_of_agreeOn (memory.agreeOn _ _), len]
    rw [List.sliceD, List.drop_zero, List.takeD_eq_take 0 (Nat.le_refl _), List.take_length]
    exact (Memory.read_write_exact _ _ _).trans input.data
  · have code := (frm.codes.spine c.node_mem).proxy
    have same := (child_start_words ProxyCarry.code_size_ne c.stepped c.entered code).1
    exact same.trans ((congrArg (wordsOf usdc) world).trans input.words)

theorem Input.allowed {items inside : List Item} {after : World} (input : Input F made)
    (conduct : UsdcRolesSendNothing r items)
    (atCall : Item.call made inside after ∈ everywhere items)
    (entered : entersToken usdc made = true) : Usable.Allowed F r :=
  Usable.Allowed.of_call conduct atCall entered input.caller input.data input.words

end Blanc.V4.Usdc.Trace

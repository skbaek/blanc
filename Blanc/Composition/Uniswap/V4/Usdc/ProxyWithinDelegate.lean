import Blanc.Composition.Uniswap.V4.Usdc.PackedWithin
import Blanc.Composition.Uniswap.V4.Usdc.TraceForward
import Blanc.Composition.Uniswap.V4.Usdc.TraceSlots
import Blanc.Composition.Uniswap.V4.Usdc.V2BookKeys
import Blanc.Composition.Uniswap.V4.Proof.HashedBy

/-! # The balance budget across the proxy's implementation call -/

namespace Blanc.V4.Usdc.ProxyWithin

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.Lift
open Blanc.Lift.BinaryDispatch Blanc.V4.Headline ProxyWalk Trace
open Blanc.Lift.UniswapV4.PoolManager (calldataWord_eq)

abbrev managerBalance (w : World) : Nat := usdcToken.balance w manager

theorem balance_of_slot {pre post : World}
    (same : sload usdc post (v1BalanceSlot manager) = sload usdc pre (v1BalanceSlot manager)) :
    managerBalance post = managerBalance pre :=
  congrArg (· % 2 ^ 255) same

theorem fall_unchanged {pre post : World} (same : managerBalance pre = managerBalance post)
    (budget : Nat) : fallTo managerBalance budget pre post = some budget := by
  rw [fallTo, same, Nat.sub_self, ite_eq_left (Nat.zero_le _), Nat.sub_zero]

/-- A reverted or faulted child has no retained trace and restores the manager's slot. -/
theorem rolledBack {F : Frame.Run.Node} {i : Nat} (c : RanAt F i)
    (coded : (c.r.state.world.state.get usdc).code.size ≠ 0)
    (failed : succeeded c.made.result = false) (amount : Nat) :
    ∃ left last, within manager usdc managerBalance amount c.made.start
      (if succeeded c.made.result then did c.child else []) = some (left, last) ∧
      (fallTo managerBalance left last c.state.world).isSome := by
  have notKept : ¬ succeeded c.made.result = true := by rw [failed]; decide
  rw [ite_eq_right notKept]
  have entry := (callRan_entry_words (n := c.node) rfl coded).1 (v1BalanceSlot manager)
  have rolled := (c.rollback_words failed).2 usdc
  have balance : managerBalance c.made.start = managerBalance c.state.world := by
    apply balance_of_slot
    change sload usdc c.cr.state.world _ = sload usdc c.state.world _
    rw [entry]
    unfold sload
    rw [rolled.1]
    rfl
  exact ⟨amount, c.made.start, by rw [within], by rw [fall_unchanged balance]; rfl⟩

/-- The actual delegated frame runs the packed implementation in the proxy's storage. -/
private theorem implementationFrame {F : Frame.Run.Node} {i : Nat} (c : RanAt F i)
    (frm : Routed F) (proxy : F.start.context.code = PlacePoints.proxyCode)
    (who : F.start.context.recipient = usdc) (wired : UsdcWired F.start.state.world)
    (op : c.r.getOp = some (.next (.message .delegatecall)))
    (kept : succeeded c.made.result = true) :
    UsdcFrame mainnetCodes .v22 F.start.context.block.fork c.childNode := by
  have ctx : c.r.context = F.start.context := spine_context F.run c.node c.node_mem
  have legacy : c.r.context.block.rules.stateGas = none := by rw [ctx]; exact frm.legacy
  obtain ⟨kind, atKind, step⟩ := spawn_opcode c.stepped
  have same := Op.next.inj (Option.some.inj (atKind.symm.trans op))
  cases NextOp.message.inj same
  obtain ⟨_, _, _, gas, rest, stack⟩ := (proxy_frame proxy frm.fresh c.node c.node_mem).2.2.2.2 op
  rw [implementationWord who wired] at stack
  have atSite := frm.codes.spine c.node_mem
  have ordinary : ¬ isValidDelegation mainnetCodes.v22 :=
    mainnetMemberCodes.not_designator usdcImpl (by decide +kernel)
  have addr := delegatecall_spawn_codeAddress legacy stack atSite.impl ordinary step
  obtain ⟨recipient, code⟩ := delegate_spawn_route c.stepped legacy (.inl op)
  have context := Frame.enter_run_context c.entered
  have whoChild : c.cr.context.recipient = usdc := by rw [context, recipient, ctx, who]
  have codeChild : c.cr.context.code = mainnetCodes.v22 :=
    (congrArg CallContext.code context).trans ((code _ addr).trans atSite.impl)
  have block : c.cr.context.block = F.start.context.block := by
    rw [context, (delegatecall_spawn_fields legacy step).2.2, ctx]
  obtain ⟨pre, _, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F c.node).mpr c.node_mem
  have fresh := step_spawn_enter_entered c.stepped c.entered (pre.gasMeasure_le.trans_lt frm.fresh.gas)
  have commits : Frame.settlementCommits c.f c.raw = true :=
    (succeeded_bind_settle c.f c.raw).symm.trans kept
  exact ⟨⟨beq_iff_eq.mpr whoChild, codeChild, congrArg BlockContext.fork block,
    fresh, fun _ => (frm.codes.child c).checker⟩, Frame.finished_of_settlementCommits commits⟩

/-- The delegate's retained trace fits the original transfer amount through settlement.
A rolled-back delegate has an empty retained trace and leaves the observed balance unchanged. -/
theorem delegateWithin {F : Frame.Run.Node} {i : Nat} {made : Call}
    {hist : History} {items : List Item} {r : Address}
    (c : RanAt F i) (frm : Routed F) (proxy : F.start.context.code = PlacePoints.proxyCode)
    (who : F.start.context.recipient = usdc) (wired : UsdcWired F.start.state.world)
    (input : Input F made) (sender : sentBy made = manager)
    (selector : word made.message.context.calldata = 0xa9059cbb)
    (op : c.r.getOp = some (.next (.message .delegatecall)))
    (track : Tracks hist items F) (apart : UsdcSlotsApart hist items r) :
    let amount := calldataWord made.message.context.calldata 1
    ∃ left last, within manager usdc managerBalance amount c.made.start
      (if succeeded c.made.result then did c.child else []) = some (left, last) ∧
      (fallTo managerBalance left last c.state.world).isSome := by
  dsimp only
  have coded : (c.r.state.world.state.get usdc).code.size ≠ 0 := by
    change (c.r.state.world.state.getCode usdc).size ≠ 0
    rw [show c.r.state.world.state.getCode usdc = _ from (frm.codes.spine c.node_mem).proxy]
    exact ProxyCarry.code_size_ne
  by_cases kept : succeeded c.made.result = true
  · rw [ite_eq_left kept]
    have frame := implementationFrame c frm proxy who wired op kept
    have forwarded := input.forward frm proxy c op
    have selected : word c.childNode.start.context.calldata = 0xa9059cbb := by
      rw [forwarded.data, selector]
    have amount : (BoolFrame.quantity c.childNode).toNat = calldataWord made.message.context.calldata 1 := by
      unfold BoolFrame.quantity
      rw [forwarded.data]
      exact calldataWord_eq _ 1
    have traced : Tracks hist items c.childNode :=
      fun p hp => track p (hashedBy_sub (c.child_mem kept) p hp)
    have separated (b : Address) (other : b ≠ manager)
        (seen : (mapPre (addrWord b) 9, 0) ∈ usdcFrameRefs c.childNode) :
        v1BalanceSlot manager ≠ v1BalanceSlot b :=
      balance_ne apart (.inr (.inl rfl)) (traced.balance seen) (Ne.symm other)
    have ops := (v22Single frame.toUsdcRuns rfl
      (show word c.childNode.start.context.calldata ∈ singleSelectors .v22 by
        rw [selected]; decide +kernel)).internal
    obtain ⟨data, state, raw⟩ := rawFinished_form frame.committed
    have exit : exitWorld? c.childNode.exit = some state.world := by rw [raw]; rfl
    obtain ⟨left, last, within_, final⟩ := Packed.directWithin frame selected
      (forwarded.caller.trans sender) exit ops separated amount.le
    obtain ⟨e, atExit, returned⟩ := c.returned_kept coded kept
    change c.raw = _ at raw
    cases Except.ok.inj (atExit.symm.trans raw)
    have balance := balance_of_slot (returned.sload_eq (v1BalanceSlot manager))
    refine ⟨left, last, within_, ?_⟩
    rw [fallTo, balance]
    exact final
  · exact rolledBack c coded (Bool.eq_false_iff.mpr kept) _

end Blanc.V4.Usdc.ProxyWithin

import Blanc.Composition.Uniswap.V4.Usdc.ProxyWithinSpine
import Blanc.Lift.CalldataSelectorWord

/-! # The transfer rule for calls to the USDC proxy -/

namespace Blanc.V4.Usdc.ProxyWithin

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.Lift
open Blanc.Lift.BinaryDispatch Blanc.V4.Headline ProxyWalk ProxySuccess Trace

private theorem transferFields {F : Frame.Run.Node} {i amount : Nat} (c : RanAt F i)
    (sends : transferBy? manager usdc c.made = some amount) :
    c.r.context.recipient = manager ∧ c.f.message.kind = .call ∧
    c.f.message.context.recipient = usdc ∧ calldataSelector c.f.message.context.calldata = selTransfer ∧
    calldataWord c.f.message.context.calldata 1 = amount := by
  cases kind : c.f.message.kind with
  | create => simp only [transferBy?, RanAt.made, kind, reduceCtorEq] at sends
  | call =>
    simp only [transferBy?, RanAt.made, kind] at sends
    split at sends
    · rename_i checks
      exact ⟨beq_iff_eq.mp checks.1, rfl, checks.2.2.2.1, checks.2.2.2.2.2,
        Option.some.inj sends⟩
    · cases sends

/-- A manager transfer that entered the USDC proxy satisfies the cumulative balance bound,
including its settlement back into the caller. Failed transfers retain no child execution. -/
theorem ranAt {F : Frame.Run.Node} {i : Nat} {hist : History} {items : List Item} {r : Address}
    (c : RanAt F i) (frm : Routed F)
    (wired : succeeded c.made.result = true → UsdcWired c.cr.state.world)
    (track : succeeded c.made.result = true → Tracks hist items c.childNode)
    (apart : UsdcSlotsApart hist items r) :
    TransferTakesAtMost usdcBook c.made
      (if succeeded c.made.result then did c.child else []) c.state.world := by
  intro amount sends
  change transferBy? manager usdc c.made = some amount at sends
  change ∃ left last, within manager usdc managerBalance amount c.made.start
    (if succeeded c.made.result then did c.child else []) = some (left, last) ∧
    (fallTo managerBalance left last c.state.world).isSome
  have proxyAtSite : c.r.state.world.state.getCode usdc = PlacePoints.proxyCode :=
    (frm.codes.spine c.node_mem).proxy
  have coded : (c.r.state.world.state.get usdc).code.size ≠ 0 := by
    change (c.r.state.world.state.getCode usdc).size ≠ 0
    rw [proxyAtSite]
    exact ProxyCarry.code_size_ne
  by_cases kept : succeeded c.made.result = true
  · obtain ⟨managerSite, kind, recipient, selector, budget⟩ := transferFields c sends
    have other : c.r.context.recipient ≠ usdc := by rw [managerSite]; decide +kernel
    have siteContext : c.r.context = F.start.context := spine_context F.run c.node c.node_mem
    have legacy : c.r.context.block.rules.stateGas = none := by rw [siteContext]; exact frm.legacy
    have childContext : c.cr.context = c.f.message.context := Frame.enter_run_context c.entered
    have who : c.cr.context.recipient = usdc := (congrArg CallContext.recipient childContext).trans recipient
    have code := spawn_call_code_at_recipient c.stepped legacy recipient kind
      proxyAtSite ProxyCarry.code_not_designator
      (fun h => (other h).elim) (fun h => (other h).elim)
    have proxy : c.cr.context.code = PlacePoints.proxyCode :=
      (congrArg CallContext.code childContext).trans code
    obtain ⟨_, _, route⟩ := step_spawn_callerRoute c.stepped legacy
    have sender : sentBy c.made = manager := by
      rcases route with ordinary | ⟨_, _, inherited⟩
      · exact ordinary.trans managerSite
      · exact (other (inherited.symm.trans recipient)).elim
    obtain ⟨pre, _, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F c.node).mpr c.node_mem
    have fresh := step_spawn_enter_entered c.stepped c.entered (pre.gasMeasure_le.trans_lt frm.fresh.gas)
    obtain ⟨_, msg⟩ := step_spawn_message c.stepped
    have rules : c.cr.context.block.rules.stateGas = none := by
      rw [childContext, (MessageOp.step_spawn_context msg).1]
      exact legacy
    have routed : Routed c.childNode := ⟨fresh, rules, frm.codes.child c, fun _ => .inl proxy⟩
    have input : Input c.childNode c.made :=
      ⟨congrArg CallContext.caller childContext, congrArg CallContext.calldata childContext, rfl⟩
    have caller : c.cr.context.caller = manager := input.caller.trans sender
    have nonadmin : NotAdmin c.childNode := by
      change c.cr.context.caller.toU256 ≠ admW c.cr.context c.cr.state.world &&& mask160
      have admin := adminWord (F := c.childNode) who (wired kept)
      change admW c.cr.context c.cr.state.world &&& mask160 = usdcAdmin.toU256 at admin
      rw [caller, admin]
      decide +kernel
    have selected : word c.made.message.context.calldata = 0xa9059cbb := by
      have tag : selTransfer = 0xa9059cbb := by decide +kernel
      exact calldataSelectorWord_shr (selector.trans tag) (by decide)
    have commits : Frame.settlementCommits c.f c.raw = true :=
      (succeeded_bind_settle c.f c.raw).symm.trans kept
    obtain ⟨data, out, atExit⟩ := rawFinished_form (Frame.finished_of_settlementCommits commits)
    obtain ⟨left, last, walked, finalBalance⟩ :=
      proxyWithin routed proxy who nonadmin (wired kept) input sender selected (track kept) apart atExit
    obtain ⟨e, raw, returned⟩ := c.returned_kept coded kept
    cases Except.ok.inj (raw.symm.trans atExit)
    have balance := balance_of_slot (returned.sload_eq (v1BalanceSlot manager))
    rw [ite_eq_left kept]
    change within manager usdc managerBalance _ c.made.start (did c.child) = _ at walked
    rw [show calldataWord c.made.message.context.calldata 1 = amount from budget] at walked
    refine ⟨left, last, walked, ?_⟩
    have same : managerBalance last = managerBalance c.state.world := finalBalance.trans balance.symm
    rw [fall_unchanged same]
    rfl
  · exact rolledBack c coded (Bool.eq_false_iff.mpr kept) amount

/-- A call that finished at entry cannot qualify as a manager transfer. -/
theorem doneAt {F : Frame.Run.Node} {i : Nat} (c : DoneAt F i) :
    TransferTakesAtMost usdcBook
      ⟨some c.r.context, c.f.message, false, c.f.enteredWorld, c.result⟩ [] c.state.world := by
  intro amount sends
  rw [transferBy?_none_of (.inr rfl)] at sends
  cases sends

end Blanc.V4.Usdc.ProxyWithin

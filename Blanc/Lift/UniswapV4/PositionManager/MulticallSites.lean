import Blanc.Lift.UniswapV4.PositionManager.DelegateOperand

/-! # The position manager's multicall wrapper in every run -/

namespace Blanc.Lift.UniswapV4.PositionManager.MulticallSites

open Jaune Blanc.Chain Blanc.Lift

def sel : U256 := Bytes.toU256 [0xac, 0x96, 0x50, 0xd8]

private def entries : List Nat :=
  [6, 102, 113, 116, 118, 176, 182, 183, 184, 185, 186, 187, 188, 199, 200, 241, 242,
   243, 244, 361]

/-- The wrapper can delegate at its own site. It makes no other message call and writes
neither persistent nor transient storage in its own instructions. -/
def allowed (pc : Nat) (op : Option Op) : Bool :=
  match op with
  | some (.next (.message .delegatecall)) => pc == 0x1be1
  | some (.next (.message _)) | some (.next (.plain .sstore)) | some (.next (.plain .tstore)) =>
    false
  | _ => true

private def allowedAt (pc : Nat) := allowed pc (CallSites.decT pc)

/-- Instruction effects of the multicall wrapper, including failed and short-calldata paths. -/
theorem multicall_spine {F : Frame.Run.Node} (hc : F.start.context.code = code)
    (hp : F.start.pc = 0) (hs : F.start.state.stack = [])
    (selector : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>>
      (Bytes.toU256 [0xe0]).toNat = sel) {x : Frame.Run.Node} (hx : x ∈ Frame.Run.spine F.run) :
    allowed x.start.pc (x.start.context.code.getOp x.start.pc) = true := by
  rw [spine_context_of_mem hx, hc, ← CallSites.decT_apply]
  apply CallSites.selector_spine (Q := fun p => allowedAt p = true) _ _ _ hc hp hs selector x hx
  · exact List.all_eq_true.mp (show CallSites.selectorPrologue.all allowedAt = true by decide +kernel)
  · intro nd hcode hpc
    exact CallSites.short_scan (q := allowedAt) (by decide +kernel) (by decide +kernel) hcode hpc
  · intro nd hcode hpc base hst
    exact CallSites.dispatch_scan (q := allowedAt) (K := entries)
      (checkNode_of_fast codeTrie (by decide +kernel)) (by decide +kernel) (by decide +kernel)
      hcode hpc hst

/-- Every child the wrapper actually spawns is a delegate call at the verified site,
with the executing recipient in the stack's target slot. -/
theorem multicall_spawn {F x : Frame.Run.Node} {sp : Spawn} (hc : F.start.context.code = code)
    (hp : F.start.pc = 0) (hs : F.start.state.stack = [])
    (selector : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>>
      (Bytes.toU256 [0xe0]).toNat = sel) (hx : x ∈ Frame.Run.spine F.run)
    (spawn : nodeSpawn x = some sp) :
    x.start.context.code.getOp x.start.pc = some (.next (.message .delegatecall)) ∧
    x.start.pc = 0x1be1 ∧ ∃ rest, x.start.state.stack =
      x.start.state.gasLeft.toU256 :: F.start.context.recipient.toU256 :: rest := by
  obtain ⟨m, op⟩ := nodeSpawn_getOp spawn
  have permitted := multicall_spine hc hp hs selector hx
  rw [op] at permitted
  have hm : m = .delegatecall := by cases m <;> first | rfl | cases permitted
  subst m
  exact ⟨op, delegatecall_site_operand hc hp hx op⟩

end Blanc.Lift.UniswapV4.PositionManager.MulticallSites

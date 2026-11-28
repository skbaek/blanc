import Blanc.Lift.UniswapV4.PoolManager.ClaimPermissionApprove
import Blanc.Lift.UniswapV4.PoolManager.ClaimPermissionOperator
import Blanc.Lift.UniswapV4.PoolManager.SwapKeyHashed

/-! The deployed dispatcher binds the ERC-6909 permission selectors to their checked bodies. -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Chain Blanc.Lift Blanc.V4

private theorem permission_dispatch {F : Frame.Run.Node} {ex : Frame.Exit} {sel index : Nat}
    {O : NodeOb} (codeEq : F.start.context.code = managerCode) (entered : F.start.Entered)
    (exitEq : F.exit = .ok ex) (stops : Stops ex)
    (selector : calldataSelector F.start.context.calldata = sel) (bound : sel < 2 ^ 32)
    (first : sel.toU256 ≠ Bytes.toU256 [0xfd, 0xd5, 0x8e])
    (route : (findSelector sel.toU256 32 c0_dispatch_head).map Subtype.val = some index)
    (body : ∀ nd g mem, cert.prog[index]? = some g → SFunc.RunSpine cert nd g none →
      nd.start.context = F.start.context → nd.start.state.stack = [sel.toU256] →
      nd.start.state.memory.ByteEq mem → SpineSegH O (fun _ _ => False) [] nd none) :
    SpineHist O [] F := by
  have word := calldataWord_shr_of_selector selector bound
  rcases F with ⟨r, out, run⟩
  obtain rfl : out = .ok ex := exitEq
  obtain ⟨f, found, spine⟩ := lift_sound_spine cert_check (cert_law _)
    (codeEq.trans code_eq_managerCode.symm) entered.pc stops run
  obtain ⟨rfl⟩ := Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  exact (manager_dispatch_spine word first route spine rfl entered.stack (Memory.ByteEq.refl _)
    (fun _ _ found run context stack memory => body _ _ _ found run context stack memory)).spineHist

/-- The deployed approval frame runs the typed allowance write, including its checked reverts. -/
theorem approve_permission_spine {F : Frame.Run.Node} {ex : Frame.Exit}
    (codeEq : F.start.context.code = managerCode) (entered : F.start.Entered)
    (exitEq : F.exit = .ok ex) (stops : Stops ex)
    (selector : calldataSelector F.start.context.calldata = 0x426a8493) :
    SpineHist (approveWriteOb F.start.context) [] F := by
  refine permission_dispatch (index := 217) codeEq entered exitEq stops selector
    (by decide) (by decide) (by decide +kernel) ?_
  intro nd g mem found run context stack memory
  obtain ⟨rfl⟩ := Option.some.inj (found.symm.trans (show cert.prog[217]? = some t_24f5_c217 from rfl))
  exact c217_permission_spine run context stack memory

/-- The deployed setOperator frame runs the typed operator write, including its checked reverts. -/
theorem operator_permission_spine {F : Frame.Run.Node} {ex : Frame.Exit}
    (codeEq : F.start.context.code = managerCode) (entered : F.start.Entered)
    (exitEq : F.exit = .ok ex) (stops : Stops ex)
    (selector : calldataSelector F.start.context.calldata = 0x558a7297) :
    SpineHist (operatorWriteOb F.start.context) [] F := by
  refine permission_dispatch (index := 220) codeEq entered exitEq stops selector
    (by decide) (by decide) (by decide +kernel) ?_
  intro nd g mem found run context stack memory
  obtain ⟨rfl⟩ := Option.some.inj (found.symm.trans (show cert.prog[220]? = some t_207b_c220 from rfl))
  exact c220_permission_spine run context stack memory

end Blanc.Lift.UniswapV4.PoolManager

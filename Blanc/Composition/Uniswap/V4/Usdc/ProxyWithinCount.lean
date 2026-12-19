import Blanc.Lift.SpineStoreCount
import Blanc.Composition.Uniswap.V4.Usdc.ProxyWalk

/-! # At most one delegation on the proxy's own spine -/

namespace Blanc.V4.Usdc.ProxyWithin

open Jaune Blanc.Lift Blanc.Lift.Usdc.Proxy

/-- The proxy's delegated call instruction. -/
def isDelegate (n : Frame.Run.Node) : Bool :=
  match n.start.getOp with
  | some (.next (.message .delegatecall)) => true
  | _ => false

theorem isDelegate_eq {n : Frame.Run.Node} :
    isDelegate n = true ↔ n.start.getOp = some (.next (.message .delegatecall)) := by
  constructor
  · intro seen
    unfold isDelegate at seen
    split at seen
    · assumption
    · cases seen
  · intro opcode
    unfold isDelegate
    rw [opcode]

private def markDelegate (op : NextOp) (_ : SFunc) : Bool :=
  decide (op = .message .delegatecall)

/-- Entries allowed to reach the proxy's delegate instruction. -/
private def delegateBudgets (i : Nat) : Option Nat :=
  some (if [0, 1, 2, 3, 4, 5, 6, 7, 11, 13, 16, 19, 21, 23, 24, 26, 27, 28, 29, 30,
    33, 34, 35, 36, 37].contains i then 1 else 0)

private theorem delegateBounds : StoreCountBounds cert markDelegate delegateBudgets :=
  StoreCountBounds.of_check (by decide +kernel)

/-- A finished frame of the deployed proxy traverses at most one delegate instruction. -/
theorem delegateCount {F : Frame.Run.Node} (proxy : F.start.context.code = Blanc.Lift.Usdc.Proxy.code)
    (entered : F.start.Entered) (finished : Frame.rawFinished F.exit = true) :
    (Frame.Run.spine F.run).countP isDelegate ≤ 1 := by
  obtain ⟨tree, found, walk⟩ := lift_prefix_node cert_check proxy entered.pc
  obtain ⟨k, bound, le⟩ := delegateBounds 0 1 rfl tree found
  refine Nat.le_trans ((walk.toSpine_of_rawFinished finished).count_next_le_of_stop
    delegateBounds (fun n seen => ⟨.message .delegatecall, by decide, isDelegate_eq.mp seen⟩)
    (fun seen _ run => ?_) bound) le
  cases run with
  | next atOp _ _ _ _ =>
    cases Op.next.inj (Option.some.inj (atOp.symm.trans (isDelegate_eq.mp seen)))
    rfl

end Blanc.V4.Usdc.ProxyWithin

import Blanc.Chain.StaticSubtree
import Blanc.Composition.Uniswap.V4.Usdc.TraceInputs
import Blanc.Composition.Uniswap.V4.Usdc.TraceWhole

/-! # Availability at the end of any committed subtree

The implementation uses the original call's sender and calldata. A static
call preserves all storage. A rescue can change USDC only via a child, which
is covered by the same argument with that child's own enclosing call.
-/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.Lift
open Blanc.V4.Headline

variable {hist : History} {run items : List Item} {r : Address} {F T : Frame.Run.Node}

theorem Kept.usable (frm : Kept hist run T F) (silent : NoAdmin T)
    (apart : UsdcSlotsApart hist run r) (start : Ready (wordsOf usdc F.start.state.world))
    (listed : Listed items F) (conduct : UsdcRolesSendNothing r items)
    (prior : UsdcUsable F.start.state.world r) :
    ∀ e, F.exit = .ok e → UsdcUsable e.state.world r := by
  refine Kept.carry (Q := Listed items) silent apart readsUsable
    (fun c node ready h ok => h.child node.toRouted (ready_iff.mp ready).1 c ok)
    ?_ frm start listed prior
  intro G w node trace frame init exit before
  have who : G.start.context.recipient = usdc := beq_iff_eq.mp frame.runsAs
  by_cases fixed : G.start.context.isStatic = true
  · right
    have protectedAccount := protected_of_code (node.coded (spine_self_mem G))
    rw [← who] at protectedAccount
    obtain ⟨bytes, st, out⟩ := rawFinished_form node.finished
    rw [out] at exit
    cases Option.some.inj exit
    have kept := static_run_storage _ _ G.run ⟨fixed, .inr protectedAccount⟩ _ out
    exact readsUsable before (words_eq_of_storage (kept.2 usdc))
  have different : mainnetCodes.v22.size ≠ mainnetCodes.lib.size := by decide +kernel
  obtain ⟨made, inside, after, input, entered, seen⟩ := trace.origin who (Bool.eq_false_iff.mpr fixed)
    (fun eq => different (congrArg ByteArray.size (frame.code.symm.trans eq)))
  exact (Usable.classify apart node.track frame init exit (input.allowed conduct seen entered)
    node.legacy before).imp_left And.right

end Blanc.V4.Usdc.Trace

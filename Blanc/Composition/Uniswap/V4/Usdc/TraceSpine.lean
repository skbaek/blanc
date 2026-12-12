import Blanc.Composition.Uniswap.V4.Proof.RulesSpineMoves
import Blanc.Composition.Uniswap.V4.Usdc.TraceUse

/-! # USDC account movements throughout a committed frame -/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.Lift
open Blanc.V4.Headline Blanc.V4.Proof

variable {hist : History} {run : List Item} {r : Address} {root : TopLevel.Execution}

theorem reads_proxy : ∀ a ∈ usdcBook.readAccounts, a = usdc := by
  intro a mem
  change a ∈ [usdc] ++ [usdc] at mem
  exact (List.mem_append.mp mem).elim List.mem_singleton.mp List.mem_singleton.mp

theorem movements (entry : FrameEntryFacts (rootNode root)) (silent : NoAdmin (rootNode root))
    (apart : UsdcSlotsApart hist run r) :
    SpineMoveRules usdcBook (During hist run (rootNode root)) where
  finished h := h.finished
  coded h mem := h.coded mem
  sstore c h who st := h.store entry silent apart c who st
  halt := by
    intro use F i c h
    let x : Frame.Run.Node := ⟨c.r, c.out, .halt c.stepped⟩
    have mem : x ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
    apply c.storage_kept (protected_of_code (h.coded mem))
    exact or_iff_not_imp_left.mpr fun he =>
      h.noDestruct (by rw [← spine_context F.run x mem]; exact not_not.mp he) mem
  descend c h ok := h.childAt silent apart c ok

end Blanc.V4.Usdc.Trace

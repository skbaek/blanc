import Blanc.Uniswap.V4.Proof.SolvencyUndo
import Blanc.Chain.SegmentPlaces

/-!
# The step inside one manager frame that is an undoing (history part D7)

Goal `blanc-uniswap-line-v1`, unit hist-d7. `StepSegmentTokenStatement` covers every step between
two boundaries of one manager frame, among them the step from a call the frame makes to the return
boundary of a child that did not commit (every place of the child is unkept, so no boundary lies
between). The general undo lemmas apply directly to this return boundary.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

open Classical

/-- **The token step at an undone child of a manager frame's call**. -/
theorem stepSameUndo_token {hist : History} {c : Token} {p q a b : hist.Place}
    {L : Finset Bytes} (_hm : SameManagerFrame hist a b) (hres : (hist.pt b).restored = true) :
    TokenStepFrom hist c p q a b L := by
  cases hc : (hist.pt b).closes
  · exact stepRollback_token hc hres
  · exact stepUndoChild_token hc hres

/-- **The ether step at an undone child of a manager frame's call.** -/
theorem stepSameUndo_ether {hist : History} {p q a b : hist.Place} {L : Finset Bytes}
    (_hm : SameManagerFrame hist a b) (hres : (hist.pt b).restored = true) : EtherStepFrom hist p q a b L := by
  cases hc : (hist.pt b).closes
  · exact stepRollback_ether hc hres
  · exact stepUndoChild_ether hc hres

/-- **The ghost step at an undone child of a manager frame's call.** -/
theorem stepSameUndo_ghost {hist : History} {p q a b : hist.Place} {L : Finset Bytes}
    (_hm : SameManagerFrame hist a b) (hres : (hist.pt b).restored = true) : GhostStepFrom hist p q a b L := by
  cases hc : (hist.pt b).closes
  · exact stepRollback_ghost hc hres
  · exact stepUndoChild_ghost hc hres

end Blanc.V4.Proof

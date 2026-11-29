import Blanc.Uniswap.V4.Proof.SolvencyInterface
import Blanc.Lift.Store
import Blanc.Lift.NodeKinds
import Blanc.Chain.SpineNodes

/-!
# The spine before a call, and the preimages hashed there

A segment that resumes after a call `c` of a manager frame starts where every node before it,
`c` included, lies on the prefix of the frame's spine. The prefix's hashed preimages are among
those `PriorFrameHashes` lists, and they include the preimages the frame hashed from its entry up
to `c`: `segPreN F c`. A call node hashes nothing, so this holds as well for a segment that starts
at a call that finished at entry. `segmentRulesAt_donate` and the liquidity change's segments
after a hook call use these.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift

/-- A call node hashes nothing. -/
theorem hashedAt_none_of_callNode {w : Frame.Run.Node} (hc : IsCallNode w = true) :
    hashedAt? (bare w) = none := by
  obtain ⟨x, hx⟩ := isCallNode_getOp hc
  unfold hashedAt? bare Frame.Run.Node.start Frame.Running.getOp at *
  dsimp only at hx ⊢
  rw [hx]

/-- The preimages hashed from the entry up to a call `c` whose caller resumes at `u` are among those
hashed before `u`. -/
theorem PriorFrameHashes.segPreN_of_call {F c u : Frame.Run.Node} {S : List Bytes}
    (hmem : c ∈ Frame.Run.spine F.run) (hnext : c.parentNext = some u)
    (priorU : PriorFrameHashes F u S) :
    ∀ x ∈ segPreN F c, x ∈ S := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hmem
  have hdrop := spine_drop F.run j c hj
  have hlen : (Frame.Run.spine c.run).length = (Frame.Run.spine F.run).length - j := by
    rw [hdrop, List.length_drop]
  have hjlt : j < (Frame.Run.spine F.run).length := (List.getElem?_eq_some_iff.mp hj).1
  have hpos : 0 < (Frame.Run.spine c.run).length := by
    rw [spine_of_parentNext_some hnext, List.length_cons]; omega
  have hsp : Frame.Run.spine F.run = segNodes F c ++ Frame.Run.spine u.run := by
    unfold segNodes
    have hidx : (Frame.Run.spine F.run).length - (Frame.Run.spine c.run).length + 1 = j + 1 := by omega
    rw [hidx]
    have htake : Frame.Run.spine F.run = (Frame.Run.spine F.run).take j ++ Frame.Run.spine c.run := by
      rw [hdrop]; exact (List.take_append_drop j (Frame.Run.spine F.run)).symm
    have htake1 : (Frame.Run.spine F.run).take (j + 1) = (Frame.Run.spine F.run).take j ++ [c] := by
      rw [List.take_succ_eq_append_getElem hjlt]
      congr 2
      exact Option.some.inj ((List.getElem?_eq_getElem hjlt).symm.trans hj)
    rw [htake1, List.append_assoc, List.cons_append, List.nil_append, ← spine_of_parentNext_some hnext]
    exact htake
  exact priorU (segNodes F c) hsp

/-- The frame's spine splits before the node its call `c` resumes at, with `c` in the prefix. -/
theorem spine_prefix_of_call {F c u : Frame.Run.Node}
    (hmem : c ∈ Frame.Run.spine F.run) (hnext : c.parentNext = some u) :
    ∃ P, Frame.Run.spine F.run = P ++ Frame.Run.spine u.run ∧ c ∈ P := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hmem
  have hdrop := spine_drop F.run j c hj
  refine ⟨(Frame.Run.spine F.run).take j ++ [c], ?_, List.mem_append_right _ (List.mem_singleton_self c)⟩
  have htake : Frame.Run.spine F.run = (Frame.Run.spine F.run).take j ++ Frame.Run.spine c.run := by
    rw [hdrop]; exact (List.take_append_drop j (Frame.Run.spine F.run)).symm
  rw [List.append_assoc, List.singleton_append, ← spine_of_parentNext_some hnext]
  exact htake

/-- The preimages hashed from the entry up to a call `c` are among those hashed before `c` itself. -/
theorem PriorFrameHashes.segPreN_of_doneCall {F c : Frame.Run.Node} {S : List Bytes}
    (hmem : c ∈ Frame.Run.spine F.run) (hcall : IsCallNode c = true)
    (priorC : PriorFrameHashes F c S) :
    ∀ x ∈ segPreN F c, x ∈ S := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hmem
  have hdrop := spine_drop F.run j c hj
  have hlen : (Frame.Run.spine c.run).length = (Frame.Run.spine F.run).length - j := by
    rw [hdrop, List.length_drop]
  have hjlt : j < (Frame.Run.spine F.run).length := (List.getElem?_eq_some_iff.mp hj).1
  have hpos : 0 < (Frame.Run.spine c.run).length := by rw [hlen]; omega
  have hsp : Frame.Run.spine F.run = (Frame.Run.spine F.run).take j ++ Frame.Run.spine c.run := by
    rw [hdrop]; exact (List.take_append_drop j (Frame.Run.spine F.run)).symm
  have hpre : segNodes F c = (Frame.Run.spine F.run).take j ++ [c] := by
    unfold segNodes
    have hidx : (Frame.Run.spine F.run).length - (Frame.Run.spine c.run).length + 1 = j + 1 := by omega
    rw [hidx]
    exact List.take_succ_eq_append_getElem hjlt |>.trans (by
      congr 2
      exact Option.some.inj ((List.getElem?_eq_getElem hjlt).symm.trans hj))
  intro x hx
  unfold segPreN at hx
  rw [hpre, List.filterMap_append, List.filterMap_cons, hashedAt_none_of_callNode hcall,
    List.filterMap_nil, List.append_nil] at hx
  exact priorC ((Frame.Run.spine F.run).take j) hsp x hx

end Blanc.V4.Proof

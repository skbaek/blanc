import Blanc.Uniswap.V4.Proof.OwedFrames
import Blanc.Uniswap.V4.Proof.OwedSizes
import Blanc.Uniswap.V4.Proof.SegmentPriorHashes
import Blanc.Uniswap.V4.Proof.SegmentCover
import Blanc.Uniswap.V4.Proof.SolvencySegmentUndo
import Blanc.Uniswap.V4.Proof.HistoryCallsKeepUnlocked

/-! The history and bytecode facts needed to apply the manager's segment rules. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

/-- The code stored at the manager account is preserved from a manager-rooted place onward. -/
def ManagerStoredCodeStatement : Prop :=
  ∀ (hist : History), UnderManagerForks hist → ∀ (p b : hist.Place), ManagerRooted hist p → p ≤ b → ManagerCoded hist b

/-- The located kept entry supplies the frame premises of all three segment rules. -/
theorem LocatedSegment.frameFacts {hist : History} (hcov : UnderManagerForks hist) {p a b entry : hist.Place}
    {v : Frame.Run.Visit}
    {prev : Option Frame.Run.Node} {n m : Frame.Run.Node} (h : LocatedSegment hist p a b entry v prev n m)
    (hroot : ManagerRooted hist p) (hcode : ManagerCodeStatement) :
    ManagerFrame v.node ∧ Frame.rawFinished v.node.exit = true ∧
      AllStaticProtectedKept v.node ∧ FrameSized v.node :=
  ⟨Owed.manager_frames hcode hist hcov p entry v hroot h.fromRoot h.entryVisit h.entryStart h.runsAs,
    h.rawFinished, allStaticProtectedKept v.node,
    Owed.frame_sized hist hcov p entry v hroot h.fromRoot h.entryVisit h.entryStart h.runsAs⟩

/-- The ghost step across consecutive boundaries of one manager frame, including restored returns. -/
theorem stepSame_ghost (hrules : SegmentRulesDone) (hwalk : WalkOwedFacts)
    (hstored : ManagerStoredCodeStatement) (price : PriorKeepsPriceStatement) {hist : History}
    (hcov : UnderManagerForks hist) {p q a b : hist.Place} {L : Finset Bytes}
    (same : SameManagerFrame hist a b) : GhostStepFrom hist p q a b L := by
  cases hres : (hist.pt b).restored with
  | true => exact stepSameUndo_ghost same hres
  | false =>
    intro hroot hpa hbound hnext hbq hhash inv
    obtain ⟨vAt, v, prev, n, m, located⟩ := segLink_of_same_manager hcov hroot hpa hbound hnext hres same
      (Owed.manager_frames hwalk.1) hwalk.2.1 hwalk.2.2
    obtain ⟨hframe, hfin, hstatic, hsize⟩ := located.frameFacts hcov hroot hwalk.1
    exact segment_ghost hrules hframe hfin hstatic hsize located.start located.finish hroot hpa hbq hhash
      located.link located.priorSpineHashes (located.priorCallsKeepUnlocked hcov hroot hhash hbq)
      (price hist hcov _ _ _ _ _ _ _ _ _ _ located hroot hhash hbq hbound hpa).1
      (price hist hcov _ _ _ _ _ _ _ _ _ _ located hroot hhash hbq hbound hpa).2
      (history_recipients hist vAt v located.entryVisit) inv
      (hstored hist hcov p b hroot (le_trans hpa located.link.le))

end Blanc.V4.Proof

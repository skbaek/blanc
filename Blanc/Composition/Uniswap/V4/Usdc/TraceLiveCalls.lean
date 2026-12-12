import Blanc.Composition.Uniswap.V4.Usdc.TraceLive
import Blanc.Composition.Uniswap.V4.Usdc.TraceOpenSite
import Blanc.Composition.Uniswap.V4.Usdc.TraceReturned

/-! # Calls returning to an open frame outside USDC

The caller may revert later. Its visit supplies the child's attempted hashes and the
USDC words at this particular call supply the child's initial storage.
-/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.Lift
open Blanc.V4.Headline

variable {hist : History} {landing : BlockInProgress hist} {root : TopLevel.Execution}
    {freshAt readAt : Nat} {r : Address} {F : Frame.Run.Node} {i : Nat}

theorem Live.returned (live : Live landing root freshAt readAt r)
    (recent : root.running.context.block.fork ∈ managerForks)
    (frm : Routed F) (parent : VisitIn (rootNode root) F)
    (c : RanAt F i) (other : c.r.context.recipient ≠ usdc)
    (ready : Ready (wordsOf usdc c.r.state.world)) :
    Returned hist (observed landing root) root c := by
  have visit : VisitIn (rootNode root) c.childNode := visitIn_child parent c.node_mem rfl
  have track : Tracks hist (observed landing root) c.childNode := Tracks.of_visit visit
  have initial : Ready (wordsOf usdc c.cr.state.world) := by
    rw [(child_start_words ProxyCarry.code_size_ne c.stepped c.entered
      (frm.codes.spine c.node_mem).proxy).1]
    exact ready
  refine ⟨⟨frm, (ready_iff.mp initial).1, live.silent _ visit, ?_, fun _ => track⟩, ?_⟩
  · have block : c.cr.context.block = (rootNode root).start.context.block := by
      change c.childNode.start.context.block = _
      obtain ⟨v, mem, _, eq⟩ := visit
      rw [← eq]
      exact Frame.Run.visits_block (rootNode root).run mem
    rw [block]
    exact Payment.ordinary _ recent
  · intro ok
    refine ⟨⟨frm.outsideChild c.node_mem other rfl, visit,
      Frame.raw_commits_of_settlementCommits ((succeeded_bind_settle c.f c.raw).symm.trans ok),
      track⟩, initial, ?_⟩
    intro who mutableCall _
    have entered := Frame.enter_run_context c.entered
    have target : c.f.message.context.recipient = usdc :=
      (congrArg CallContext.recipient entered).symm.trans who
    obtain ⟨nd, nc⟩ := frm.outsideSpawnOps c.node_mem other c.stepped target
    have direct := frm.direct c who mutableCall nd nc
    exact ⟨c.made, ⟨congrArg CallContext.caller entered, congrArg CallContext.calldata entered, rfl⟩,
      direct, ite_eq_left direct⟩

end Blanc.V4.Usdc.Trace

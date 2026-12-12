import Blanc.Composition.Uniswap.V4.Usdc.TraceCarry
import Blanc.Composition.Uniswap.V4.Usdc.TraceFlat
import Blanc.Composition.Uniswap.V4.Usdc.TraceAccounting

/-! # USDC storage at the end of a committed subtree

An implementation handler proves the storage assertion at its own exit.
In a frame without stores of its own, carry the assertion through its
children in call order. A failed child resumes with the original words.
-/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.Lift
open Blanc.V4.Headline

variable {hist : History} {run : List Item} {r : Address} {F T : Frame.Run.Node}

theorem Kept.childReady (frm : Kept hist run T F) (silent : NoAdmin T)
    (apart : UsdcSlotsApart hist run r) (start : Ready (wordsOf usdc F.start.state.world))
    {i : Nat} (c : RanAt F i) : Ready (wordsOf usdc c.cr.state.world) := by
  have atSite := (frm.ready silent apart start).1 _ c.node_mem
  rw [(child_start_words ProxyCarry.code_size_ne c.stepped c.entered
    (frm.codes.spine c.node_mem).proxy).1]
  exact atSite

/-- The additional frame condition records any connection to the calling
trace required by the assertion being carried. -/
theorem Kept.carry {P : World → Prop} {Q : Frame.Run.Node → Prop}
    (silent : NoAdmin T) (apart : UsdcSlotsApart hist run r) (reads : ReadsUsdc P)
    (descend : ∀ {G : Frame.Run.Node} {i : Nat} (c : RanAt G i), Kept hist run T G →
      Ready (wordsOf usdc G.start.state.world) → Q G → succeeded c.made.result = true →
      Q c.childNode)
    (handler : ∀ {G : Frame.Run.Node} {w : World}, Kept hist run T G → Q G →
      UsdcFrame mainnetCodes .v22 G.start.context.block.fork G →
      UsdcInitialized G.start.state.world → exitWorld? G.exit = some w →
      P G.start.state.world → SpineSStoreP G (fun _ => False) ∨ P w)
    (frm : Kept hist run T F) (start : Ready (wordsOf usdc F.start.state.world))
    (condition : Q F) (prior : P F.start.state.world) :
    ∀ e, F.exit = .ok e → P e.state.world := by
  induction F using Frame.Run.Node.strongRec with
  | step F ih =>
    intro e out
    have wired := (ready_iff.mp start).1
    have quietOrDone : (F.start.context.recipient = usdc → SpineSStoreP F (fun _ => False)) ∨
        P e.state.world := by
      rcases frm.localCase silent wired with quiet | ⟨who, impl⟩
      · exact .inl quiet
      have exit : exitWorld? F.exit = some e.state.world := by rw [out]; cases e <;> rfl
      exact (handler frm condition (frm.implementation who impl) (ready_iff.mp start).2 exit prior).imp_left
        fun quiet _ => quiet
    rcases quietOrDone with quiet | done
    · refine (frm.flat reads quiet prior ?_).2 e out frm.finished
      intro i c ok childStart
      exact ih c.childNode c.lt (frm.child wired c ok) (frm.childReady silent apart start c)
        (descend c frm start condition ok) childStart
    exact done

theorem Kept.covered (frm : Kept hist run T F) (silent : NoAdmin T)
    (apart : UsdcSlotsApart hist run r) (start : Ready (wordsOf usdc F.start.state.world))
    (prior : Covered hist run r F.start.state.world) :
    ∀ e, F.exit = .ok e → Covered hist run r e.state.world := by
  refine Kept.carry (Q := fun _ => True) silent apart readsCovered
    (fun _ _ _ _ _ => trivial) ?_ frm start trivial prior
  intro G w node _ frame init exit before
  exact (classify apart node.track node.legacy frame init exit before).imp_left And.right

end Blanc.V4.Usdc.Trace

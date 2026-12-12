import Blanc.Chain.SpineItems
import Blanc.Composition.Uniswap.V4.Usdc.BalanceQueryCall
import Blanc.Composition.Uniswap.V4.Usdc.PaymentInput
import Blanc.Composition.Uniswap.V4.Usdc.TraceUse

/-! # Calls to USDC in a committed transaction

Recover the implementation and admin read at the call site, even if
the particular call to USDC fails. A successful child also contributes
its own storage-key hashes to the observed trace.
-/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.Lift
open Blanc.V4.Headline

variable {hist : History} {run : List Item} {r : Address} {F T : Frame.Run.Node}
    {use : Option Call} {i : Nat}

structure AtCall (hist : History) (run : List Item) {F : Frame.Run.Node} {i : Nat}
    (c : RanAt F i) : Prop where
  frm : Routed F
  wired : UsdcWired c.cr.state.world
  nonadmin : c.cr.context.caller ≠ usdcAdmin
  ordinary : ¬ c.cr.context.block.rules.isPrecompile usdcImpl
  track : succeeded c.made.result = true → Tracks hist run c.childNode

theorem During.atCall (h : During hist run T use F) (silent : NoAdmin T)
    (apart : UsdcSlotsApart hist run r) (recent : T.start.context.block.fork ∈ managerForks)
    (c : RanAt F i) : AtCall hist run c := by
  have visit : VisitIn T c.childNode := visitIn_child h.visit c.node_mem rfl
  refine ⟨h.toRouted, (ready_iff.mp (h.childReady silent apart h.readyAt c)).1,
    silent _ visit, ?_, fun ok => (h.childAt silent apart c ok).track⟩
  have block : c.cr.context.block = T.start.context.block := by
    change c.childNode.start.context.block = _
    obtain ⟨v, mem, _, eq⟩ := visit
    rw [← eq]
    exact Frame.Run.visits_block T.run mem
  rw [block]
  exact Payment.ordinary _ recent

theorem During.calls (h : During hist run T use F) (silent : NoAdmin T)
    (apart : UsdcSlotsApart hist run r) (recent : T.start.context.block.fork ∈ managerForks)
    {P : Call → List Item → World → Prop}
    (done : ∀ {G j} (c : DoneAt G j), Routed G →
      P ⟨some c.r.context, c.f.message, false, c.f.enteredWorld, c.result⟩ [] c.state.world)
    (ran : ∀ {G j} (c : RanAt G j), AtCall hist run c →
      P c.made (if succeeded c.made.result then did c.child else []) c.state.world) :
    ∀ made inside after, Item.call made inside after ∈ everywhere (did F.run) →
      P made inside after ∧ BalanceAnsweredTruly usdcBook made := by
  let seen : Item → Prop
    | .step _ => True
    | .call made inside after => P made inside after ∧ BalanceAnsweredTruly usdcBook made
  intro made inside after mem
  refine SpineCarry.each (H := fun G => ∃ u, During hist run T u G) (P := seen)
    (fun _ => trivial) ?_ ?_ ?_ (F := F) ⟨use, h⟩ _ mem
  · rintro G j c ⟨_, node⟩
    exact ⟨done c node.toRouted, BalanceQuery.doneAt c node.legacy⟩
  · rintro G j c ⟨_, node⟩
    have site := node.atCall silent apart recent c
    exact ⟨ran c site, BalanceQuery.ranAt c site.frm site.wired site.nonadmin site.ordinary⟩
  · rintro G j c ⟨_, node⟩ ok
    exact ⟨_, node.childAt silent apart c ok⟩

end Blanc.V4.Usdc.Trace

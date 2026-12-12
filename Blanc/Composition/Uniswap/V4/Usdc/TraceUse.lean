import Blanc.Chain.RootDeletion
import Blanc.Composition.Uniswap.V4.Usdc.ManagerSignature
import Blanc.Composition.Uniswap.V4.Usdc.TraceInputs
import Blanc.Composition.Uniswap.V4.Usdc.TraceMoves
import Blanc.Composition.Uniswap.V4.Usdc.TraceWhole

/-! # The call responsible for each USDC balance or allowance change

A direct call begins a use of USDC. Delegation from the proxy keeps that
use, so that the sender tested by the implementation belongs to the very
call recorded by the movement rules.
-/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.Lift
open Blanc.V4.Headline Blanc.V4.Proof

variable {hist : History} {run : List Item} {r : Address} {root : TopLevel.Execution}
    {T F : Frame.Run.Node} {use : Option Call} {i : Nat}

structure During (hist : History) (run : List Item) (T : Frame.Run.Node)
    (use : Option Call) (F : Frame.Run.Node) : Prop extends Kept hist run T F where
  readyAt : Ready (wordsOf usdc F.start.state.world)
  origin : Origin (fun made => use = some made) F

theorem During.childAt (h : During hist run T use F) (silent : NoAdmin T)
    (apart : UsdcSlotsApart hist run r) (c : RanAt F i) (ok : succeeded c.made.result = true) :
    During hist run T (if entersToken usdc c.made then some c.made else use) c.childNode := by
  have wired := (ready_iff.mp h.readyAt).1
  refine ⟨h.toKept.child wired c ok, h.childReady silent apart h.readyAt c,
    h.origin.child h.toRouted wired c (fun yes => ite_eq_left yes) ?_⟩
  intro no made same
  rw [ite_eq_right (by rw [no]; decide)]
  exact same

theorem During.store (h : During hist run (rootNode root) use F)
    (entry : FrameEntryFacts (rootNode root)) (silent : NoAdmin (rootNode root))
    (apart : UsdcSlotsApart hist run r) (c : NextAt F i) (who : c.r.context.recipient = usdc)
    (store : IsSStoreNode (nextNode c)) :
    MoveOK usdcBook ⟨c.r.state.world, c.state.world, use⟩ := by
  have mem : nextNode c ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
  have context := spine_context F.run (nextNode c) mem
  have recipient : F.start.context.recipient = usdc := by rw [← context]; exact who
  obtain ⟨wired, init⟩ := ready_iff.mp h.readyAt
  rcases h.localCase silent wired with quiet | ⟨_, impl⟩
  · exact (quiet recipient _ mem store).elim
  have mutableCall : F.start.context.isStatic = false := by
    rw [← context]
    exact sstore_not_static store
  have different : mainnetCodes.v22.size ≠ mainnetCodes.lib.size := by decide +kernel
  obtain ⟨made, input, _, same⟩ := h.origin recipient mutableCall
    (fun eq => different (congrArg ByteArray.size (impl.symm.trans eq)))
  obtain ⟨_, st, done⟩ := rawFinished_form h.finished
  have steps := moving apart h.track h.legacy (h.implementation recipient impl) init
    (w := st.world) (by rw [done]; rfl) (Books.manager_cannot_sign entry h.visit)
  have effect := steps (nextNode c) mem store ⟨_, c.out, c.rest⟩ rfl
  rw [same]
  exact effect.at_call input.caller input.data

end Blanc.V4.Usdc.Trace

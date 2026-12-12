import Blanc.Chain.SpineItems
import Blanc.Composition.Uniswap.V4.Usdc.TraceAvailable

/-! # Availability for each call in the committed trace

The claim is conditional at each call. No availability at the beginning
of the outer execution is needed. Failed children restore their original
storage, and calls that never entered the interpreter keep every slot.
-/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.Lift
open Blanc.V4.Headline

variable {hist : History} {run items : List Item} {r : Address} {F T : Frame.Run.Node}
    {i : Nat}

def Keeps (r : Address) : Item → Prop
  | .step _ => True
  | .call made _ after => RunsAs usdc made.message.context = true →
    UsdcUsable made.start r → UsdcUsable after r

structure Following (hist : History) (run items : List Item) (T F : Frame.Run.Node) : Prop
    extends Kept hist run T F where
  readyAt : Ready (wordsOf usdc F.start.state.world)
  calls : Listed items F

theorem Following.childAt (h : Following hist run items T F) (silent : NoAdmin T)
    (apart : UsdcSlotsApart hist run r) (c : RanAt F i) (ok : succeeded c.made.result = true) :
    Following hist run items T c.childNode := by
  have wired := (ready_iff.mp h.readyAt).1
  exact ⟨h.toKept.child wired c ok, h.childReady silent apart h.readyAt c,
    h.calls.child h.toRouted wired c ok⟩

/-- The parent need not finish if the child has its own recorded origin. -/
theorem Routed.callKeeps (h : Routed F) (silent : NoAdmin T)
    (apart : UsdcSlotsApart hist run r) (conduct : UsdcRolesSendNothing r items)
    (c : RanAt F i)
    (follows : succeeded c.made.result = true → Following hist run items T c.childNode) :
    Keeps r c.item := by
  intro _ prior
  by_cases ok : succeeded c.made.result = true
  · obtain ⟨e, out, same⟩ := c.returned_kept (h.coded c.node_mem) ok
    have child := follows ok
    exact readsUsable (child.usable silent apart child.readyAt child.calls conduct prior e out)
      (words_eq_of_storage same.storage)
  have rollback := (c.rollback_words (Bool.eq_false_iff.mpr ok)).2 usdc
  have entry := (child_start_words ProxyCarry.code_size_ne c.stepped c.entered
    (h.codes.spine c.node_mem).proxy).1
  exact readsUsable prior ((words_eq_of_storage rollback.1).trans entry.symm)

theorem Following.call (h : Following hist run items T F) (silent : NoAdmin T)
    (apart : UsdcSlotsApart hist run r) (conduct : UsdcRolesSendNothing r items)
    (c : RanAt F i) : Keeps r c.item :=
  h.toRouted.callKeeps silent apart conduct c (h.childAt silent apart c)

theorem Routed.done (h : Routed F) (c : DoneAt F i) : Keeps r c.item := by
  intro _ prior
  let n : Frame.Run.Node := ⟨c.r, c.out, .callDone c.stepped c.entered c.returned c.rest⟩
  have mem : n ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
  have same := c.kept.2 usdc (protected_of_code (h.coded mem))
  have equal (k : Nat) : sload usdc c.state.world k = sload usdc c.f.enteredWorld k :=
    (same.sload_eq k).trans (callDone_entry_words (n := n) rfl k).symm
  exact Usable.kept prior (equal _) (equal _) (fun _ _ => equal _)

theorem Following.each (h : Following hist run items T F) (silent : NoAdmin T)
    (apart : UsdcSlotsApart hist run r) (conduct : UsdcRolesSendNothing r items) :
    ∀ x ∈ everywhere (did F.run), Keeps r x := by
  exact SpineCarry.each (H := Following hist run items T) (P := Keeps r) (fun _ => trivial)
    (fun c node => node.done c) (fun c node => node.call silent apart conduct c)
    (fun c node ok => node.childAt silent apart c ok) h

end Blanc.V4.Usdc.Trace

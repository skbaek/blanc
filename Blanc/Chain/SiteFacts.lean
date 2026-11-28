import Blanc.Chain.SpineBridgeFacts
import Blanc.Chain.FrameFacts

/-!
# A call site's visit and its child's checkpoint

Contract-neutral facts about a history point that is a visit whose step spawns a child (goal
`blanc-uniswap-line-v1`, unit hist-d3):

* `visit_world`: a visit's point holds the visit's world;
* `spawnOf_step`: a spawning visit's step is a spawn of exactly the spawn's child;
* `site_keeps`: a spawning step of a frame not running as `a` keeps a protected `a` from the site's
  world to the child's checkpoint (J1's step form, `step_keeps`).
-/

namespace Blanc.Chain

open Jaune

/-- **A visit's point holds the visit's world.** -/
theorem visit_world (hist : History) (j : Nat) (pt : Point) (v : Frame.Run.Visit)
    (hj : hist.points[j]? = some pt) (hv : pt.visit = some v) :
    pt.world = v.node.start.state.world := by
  have h : VisitsInRoots hist.points := by
    unfold History.points
    rw [← List.singleton_append]
    refine vir_append (vir_of_none fun pt hpt => by rcases List.mem_singleton.mp hpt with rfl; rfl) ?_
    refine vir_flatMap _ _ fun x _ => ?_
    exact vir_append (vir_opsPoints _ _ _)
      (vir_of_none fun pt hpt => by rcases List.mem_singleton.mp hpt with rfl; rfl)
  obtain ⟨-, -, -, -, -, -, -, -, o, rfl⟩ := h j pt v hj hv
  rfl

/-- **A spawning visit's step spawns the spawn's child.** -/
theorem spawnOf_step {v : Frame.Run.Visit} {sp : Spawn} (h : spawnOf v = some sp) :
    ∃ pend pc, step v.node.start = .ok (.spawn sp.child pend pc) := by
  obtain ⟨⟨r, out, t⟩, path, kept, fs, enc⟩ := v
  cases t with
  | halt _ => cases h
  | next _ _ => cases h
  | callDone hs _ _ _ =>
    simp only [spawnOf, Frame.Run.Node.head, Option.some.injEq] at h
    subst h
    exact ⟨_, _, hs⟩
  | callRan hs _ _ _ _ =>
    simp only [spawnOf, Frame.Run.Node.head, Option.some.injEq] at h
    subst h
    exact ⟨_, _, hs⟩
  | callDoneEnd hs _ _ =>
    simp only [spawnOf, Frame.Run.Node.head, Option.some.injEq] at h
    subst h
    exact ⟨_, _, hs⟩
  | callRanEnd hs _ _ _ =>
    simp only [spawnOf, Frame.Run.Node.head, Option.some.injEq] at h
    subst h
    exact ⟨_, _, hs⟩

/-- **The child's checkpoint keeps what the site's frame does not own**: a spawning step of a frame
whose storage account is not `a` keeps a protected `a`, from the site's world to the child's
checkpoint. -/
theorem site_keeps (a : Address) {v : Frame.Run.Visit} {sp : Spawn} (h : spawnOf v = some sp)
    (hr : v.node.start.context.recipient ≠ a) (hp : v.node.start.state.world.state.Protected a) :
    AccountKept a v.node.start.state.world sp.child.checkpoint.world := by
  obtain ⟨pend, pc, hs⟩ := spawnOf_step h
  exact step_keeps a v.node.start _ hr hp hs

/-- The transient words of a kept account are unchanged. -/
theorem AccountKept.tload_eq {a : Address} {w w' : World} (h : AccountKept a w w') (k : Nat) :
    tload a w' k = tload a w k := by
  unfold tload
  rw [h.transient]

/-- The persistent words of a kept account are unchanged. -/
theorem AccountKept.sload_eq {a : Address} {w w' : World} (h : AccountKept a w w') (k : Nat) :
    sload a w' k = sload a w k := by
  unfold sload
  rw [h.storage]

end Blanc.Chain

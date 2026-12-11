import Blanc.Chain.SpineCarry
import Blanc.Chain.SpineBridge

/-!
# A successful spawn on a finished frame's spine ran a child that finished

Contract-neutral (goal `blanc-uniswap-line-v1`, WP1 lemma (i)). A node on the spine of a frame that
finished, whose step spawns a child (`nodeSpawn`) with a successful result, is a call whose child
ran code (`RanAt`) and finished, unless the child was entered to a successful result at once (a
precompile Jaune runs), which the caller excludes (`ran`):

* `spine_exit_eq`: every node of a frame's spine has the frame's exit;
* `spawn_ranAt`: the node is a `RanAt` of the frame, with the spawned child, its result kept, and
  the child's frame finished. A frame that finished ends with no `callRanEnd` or `callDoneEnd`
  (the caller would have failed taking its child's reply), so the node resumes its caller.
-/

namespace Blanc.Chain.CallView

open Jaune Blanc.Chain

/-- **Every node of a frame's spine has the frame's exit.** -/
theorem spine_exit_eq {F x : Frame.Run.Node} (hx : x ∈ Frame.Run.spine F.run) : x.exit = F.exit := by
  obtain ⟨_, h, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F x).mpr hx
  exact h

/-- **A successful spawn on a finished frame's spine ran a child that finished.** A node `x` of the
spine of a frame `F` that finished, whose step spawns `sp.child` with a successful result, is a call
`c` of `F` whose child ran code, unless `sp.child` is entered to a successful result at once
(`ran` excludes that): `c`'s node is `x`, its child frame is `sp.child`, its call's result is
`sp.result` and kept, and its child's frame finished. -/
theorem spawn_ranAt {F x : Frame.Run.Node} {sp : Spawn} (hx : x ∈ Frame.Run.spine F.run)
    (hsp : nodeSpawn x = some sp) (finished : Frame.rawFinished F.exit = true)
    (ran : ∀ res, enter sp.child ≠ .done (.ok res))
    (ok : ∃ out gl sg w sub tr, sp.result = .ok (.success out gl sg w sub tr)) :
    ∃ (i : Nat) (c : RanAt F i), c.node = x ∧ c.f = sp.child ∧ c.made.result = sp.result ∧
      succeeded c.made.result = true ∧ Frame.rawFinished c.childNode.exit = true := by
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp hx
  have exitEq := spine_exit_eq hx
  obtain ⟨out, gl, sg, w, sub, tr, success⟩ := ok
  rcases x with ⟨r, xout, run⟩
  cases run with
  | halt => simp only [nodeSpawn, spawnOf, bare, Frame.Run.Node.head, reduceCtorEq] at hsp
  | next => simp only [nodeSpawn, spawnOf, bare, Frame.Run.Node.head, reduceCtorEq] at hsp
  | callDone hs he hres rest =>
    simp only [nodeSpawn, spawnOf, bare, Frame.Run.Node.head, Option.some.injEq] at hsp
    subst hsp
    exact (ran _ (he.trans (congrArg Frame.Entry.done success))).elim
  | callDoneEnd hs he hres =>
    simp only [nodeSpawn, spawnOf, bare, Frame.Run.Node.head, Option.some.injEq] at hsp
    subst hsp
    exact (ran _ (he.trans (congrArg Frame.Entry.done success))).elim
  | callRanEnd hs he child hres =>
    change xout = F.exit at exitEq
    rw [← exitEq, resumeCaller_error_rawFinished hres] at finished
    cases finished
  | @callRan _ f pending pc cr raw state _ hs he child hres rest =>
    simp only [nodeSpawn, spawnOf, bare, Frame.Run.Node.head, Option.some.injEq] at hsp
    subst hsp
    have kept : succeeded (raw >>= settle f) = true := by
      have res : raw >>= settle f = .ok (.success out gl sg w sub tr) := success
      rw [res]
      rfl
    refine ⟨i, ⟨r, f, pending, pc, cr, raw, state, xout, hs, he, child, hres, rest, at_⟩, rfl, rfl, rfl,
      kept, ?_⟩
    exact Frame.finished_of_settlementCommits ((succeeded_bind_settle f raw).symm.trans kept)

end Blanc.Chain.CallView

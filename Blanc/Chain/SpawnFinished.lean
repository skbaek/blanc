import Blanc.Chain.SpineCarry
import Blanc.Chain.SpineBridge
import Blanc.Chain.SpineNodes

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

/-! A successful call before a later node of the spine ran its child. -/

/-- **A successful call from a spine node that is not the spine's last ran its child**, unless the
child was entered to a successful result at once (`ran` excludes that): the node is a `RanAt` of
the frame, with the call's child frame, and the call kept. -/
theorem call_ranAt {F x : Frame.Run.Node} {c : Frame.Run.Call} (hc : c ∈ Frame.Run.calls F.run)
    {i j : Nat} (hi : (Frame.Run.spine F.run)[i]? = some c.site.node)
    (hj : (Frame.Run.spine F.run)[j]? = some x) (hij : i < j)
    (ok : succeeded c.result = true) (ran : ∀ res, enter c.child ≠ .done (.ok res)) :
    ∃ rc : RanAt F i, rc.f = c.child ∧ rc.node = c.site.node ∧ succeeded rc.made.result = true := by
  obtain ⟨p0, pc0, hsp⟩ := Frame.Run.calls_step_spawn hc
  have hlen : 1 < (Frame.Run.spine c.site.node.run).length := by
    rw [spine_drop_length F.run hi]
    have := (List.getElem?_eq_some_iff.mp hj).1
    omega
  obtain ⟨n, hran⟩ : ∃ n, c.ran = some n := by
    cases hr : c.ran with
    | some n => exact ⟨n, rfl⟩
    | none =>
      have hd := (Frame.Run.calls_ran_eq_none_iff hc).mp hr
      cases hres : c.result with
      | error => rw [hres] at ok; cases ok
      | ok res => exact (ran res (hres ▸ hd)).elim
  obtain ⟨hentN, hresN⟩ := Frame.Run.calls_ran_eq_some hc hran
  revert hi hsp hlen
  rcases c.site.node with ⟨r, out, t⟩
  intro hi hsp hlen
  change step r = _ at hsp
  cases t with
  | halt => simp only [Frame.Run.spine, List.length_singleton, Nat.lt_irrefl] at hlen
  | callDoneEnd => simp only [Frame.Run.spine, List.length_singleton, Nat.lt_irrefl] at hlen
  | callRanEnd => simp only [Frame.Run.spine, List.length_singleton, Nat.lt_irrefl] at hlen
  | @next _ pc state _ hs rest => rw [hs] at hsp; cases hsp
  | @callDone _ f p pc result state _ hs he hres rest =>
    rw [hs] at hsp
    cases hsp
    rw [hentN] at he
    cases he
  | @callRan _ f p pc cr raw state _ hs he child hres rest =>
    rw [hs] at hsp
    cases hsp
    rw [hentN] at he
    cases he
    have hexit : n.exit = raw :=
      ((Jaune.Frame.run_iff _ _).mp ⟨n.run⟩).symm.trans ((Jaune.Frame.run_iff _ _).mp ⟨child⟩)
    refine ⟨⟨r, c.child, _, _, n.start, raw, state, out, hs, hentN, child, hres, rest, hi⟩, rfl, rfl, ?_⟩
    change succeeded (raw >>= settle c.child) = true
    rw [← hexit, ← hresN]
    exact ok

/-- The node a call's caller resumes at is the next node of the spine. -/
theorem RanAt.next_onSpine {F : Frame.Run.Node} {i : Nat} (rc : RanAt F i) :
    (Frame.Run.spine F.run)[i + 1]? = some ⟨⟨rc.pc, rc.r.context, rc.state⟩, rc.out, rc.rest⟩ := by
  have hd := spine_drop F.run i _ rc.onSpine
  have h1 : (Frame.Run.spine (Frame.Run.callRan rc.stepped rc.entered rc.child rc.returned rc.rest))[1]? =
      some ⟨⟨rc.pc, rc.r.context, rc.state⟩, rc.out, rc.rest⟩ := by
    rw [Frame.Run.spine, List.getElem?_cons_succ]
    exact spine_zero rc.rest
  change (Frame.Run.spine (Frame.Run.callRan rc.stepped rc.entered rc.child rc.returned rc.rest)) = _ at hd
  rw [hd, List.getElem?_drop] at h1
  exact h1

/-- Without a spawning step on a frame's spine, all its visits lie on that spine. -/
theorem visit_mem_spine_of_noSpawn {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out))
    (noSpawn : ∀ x ∈ Frame.Run.spine t, ∀ f p pc, step x.start ≠ .ok (.spawn f p pc))
    {v : Frame.Run.Visit} (hv : v ∈ Frame.Run.visits t) : v.node ∈ Frame.Run.spine t := by
  obtain ⟨ev, he, hx⟩ := List.mem_filterMap.mp hv
  cases ev with
  | exit => cases hx
  | visit u =>
    simp only [Frame.Run.Event.visit?, Option.some.injEq] at hx
    subst u
    exact go t noSpawn v he
where
  go {r : Frame.Running} {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out))
      (noSpawn : ∀ x ∈ Frame.Run.spine t, ∀ f p pc, step x.start ≠ .ok (.spawn f p pc))
      {path : List Nat} {kept start : Bool} {enc : List CallContext} {counter : Nat}
      (v : Frame.Run.Visit) (hv : Frame.Run.Event.visit v ∈ Frame.Run.eventsFrom t path kept start enc counter) :
      v.node ∈ Frame.Run.spine t := by
    cases t with
    | halt hs =>
      rw [Frame.Run.eventsFrom, List.mem_singleton] at hv
      cases hv
      exact List.mem_of_getElem? (spine_zero _)
    | next hs rest =>
      rw [Frame.Run.eventsFrom] at hv
      rcases List.mem_cons.mp hv with he | he
      · cases he
        exact List.mem_of_getElem? (spine_zero _)
      · rw [Frame.Run.spine] at noSpawn ⊢
        exact List.mem_cons_of_mem _ (go rest (fun x hx => noSpawn x (List.mem_cons_of_mem _ hx)) v he)
    | callDone hs he hres rest =>
      exact (noSpawn ⟨_, _, .callDone hs he hres rest⟩ (List.mem_of_getElem? (spine_zero _)) _ _ _ hs).elim
    | callRan hs he child hres rest =>
      exact (noSpawn ⟨_, _, .callRan hs he child hres rest⟩ (List.mem_of_getElem? (spine_zero _)) _ _ _ hs).elim
    | callDoneEnd hs he hres =>
      exact (noSpawn ⟨_, _, .callDoneEnd hs he hres⟩ (List.mem_of_getElem? (spine_zero _)) _ _ _ hs).elim
    | callRanEnd hs he child hres =>
      exact (noSpawn ⟨_, _, .callRanEnd hs he child hres⟩ (List.mem_of_getElem? (spine_zero _)) _ _ _ hs).elim
  termination_by sizeOf t

end Blanc.Chain.CallView

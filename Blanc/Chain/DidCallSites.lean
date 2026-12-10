import Blanc.Chain.HistoryFrames
import Blanc.Chain.SpineNodes

/-!
# Every call a frame's code did was spawned at a node of a frame's spine

Contract-neutral (goal `blanc-uniswap-line-v1`, D14 unit C3, the CALL-caller lemma).
`did_call_site`: for a property `P` of frames that every child a frame enters inherits (`child`),
every call listed in `everywhere (did F.run)` of a frame with `P` was spawned at a node `w` of the
spine of some frame `G` with `P`: the call's caller is `w`'s context and its message the spawned
child's. With `P` the facts a code walk needs at entry, a per-spawn fact of the walk becomes a fact
of every call in a history's blocks.
-/

namespace Blanc.Chain.CallView

open Jaune Blanc.Chain

/-- A node of the spine of a node on `F`'s spine is on `F`'s spine. -/
theorem spine_mem_trans {F a x : Frame.Run.Node} (ha : a ∈ Frame.Run.spine F.run)
    (hx : x ∈ Frame.Run.spine a.run) : x ∈ Frame.Run.spine F.run := by
  obtain ⟨j, hj, hja⟩ := List.getElem_of_mem ha
  rw [spine_drop F.run j a (by rw [List.getElem?_eq_getElem hj, hja])] at hx
  exact List.mem_of_mem_drop hx

/-- The node a node of `F`'s spine resumes at is on `F`'s spine. -/
theorem spine_mem_parentNext {F : Frame.Run.Node} {r : Frame.Running}
    {out : Except Fault Frame.Exit}
    {t : Frame.Run r (.exit out)} {r' : Frame.Running} {t' : Frame.Run r' (.exit out)}
    (wMem : (⟨r, out, t⟩ : Frame.Run.Node) ∈ Frame.Run.spine F.run)
    (next : (⟨r, out, t⟩ : Frame.Run.Node).parentNext = some ⟨r', out, t'⟩) :
    (⟨r', out, t'⟩ : Frame.Run.Node) ∈ Frame.Run.spine F.run := by
  refine spine_mem_trans wMem ?_
  have hs : Frame.Run.spine t = (⟨r, out, t⟩ : Frame.Run.Node) :: Frame.Run.spine t' := by
    rcases t <;> simp only [Frame.Run.Node.parentNext, Option.some.injEq, reduceCtorEq,
      Frame.Run.Node.mk.injEq] at next <;>
      (obtain ⟨rfl, -, h⟩ := next; obtain rfl := eq_of_heq h; simp only [Frame.Run.spine])
  change _ ∈ Frame.Run.spine t
  rw [hs]
  exact List.mem_cons_of_mem _ (by
    rcases t' <;> simp only [Frame.Run.spine, List.mem_cons, true_or])

/-- **The CALL-caller lemma.** For a property `P` of frames inherited by every child a frame
enters, every call listed in what a frame with `P` did was spawned at a node of the spine of a
frame with `P`, with that node's context as its caller and the spawned child's message. -/
theorem did_call_site {P : Frame.Run.Node → Prop}
    (child : ∀ {F w : Frame.Run.Node} {f : Frame} {p : Pending} {pc : Nat} {cr : Frame.Running}
      {out : Except Fault Frame.Exit} (run : Frame.Run cr (.exit out)), P F →
      w ∈ Frame.Run.spine F.run → step w.start = .ok (.spawn f p pc) → enter f = .run cr →
      P ⟨cr, out, run⟩) :
    ∀ F : Frame.Run.Node, P F → ∀ made inside after, Item.call made inside after ∈ everywhere (did F.run) →
      ∃ (G w : Frame.Run.Node) (sp : Spawn), P G ∧ w ∈ Frame.Run.spine G.run ∧ nodeSpawn w = some sp ∧
        made.caller = some w.start.context ∧ made.message = sp.child.message := by
  intro F
  induction F using Frame.Run.Node.strongRec with
  | step F ih =>
  intro hP
  suffices aux : ∀ {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e)
      (out : Except Fault Frame.Exit) (he : e = .exit out),
      (⟨r, out, he ▸ t⟩ : Frame.Run.Node) ∈ Frame.Run.spine F.run →
      ∀ made inside after, Item.call made inside after ∈ everywhere (did (he ▸ t)) →
        ∃ (G w : Frame.Run.Node) (sp : Spawn), P G ∧ w ∈ Frame.Run.spine G.run ∧
          nodeSpawn w = some sp ∧ made.caller = some w.start.context ∧ made.message = sp.child.message by
    rcases F with ⟨r, out, t⟩
    exact aux t out rfl (by rcases t <;> simp only [Frame.Run.spine, List.mem_cons, true_or])
  intro r e t
  induction t with
  | stop => intro _ he; cases he
  | halt hs =>
    intro out he _ made inside after hm
    cases he
    rw [did, everywhere] at hm
    rcases List.mem_cons.mp hm with h | h
    · cases h
    · rw [everywhere] at h; cases h
  | callDoneEnd hs hen hres | callRanEnd hs hen _ hres =>
    intro out he _ made inside after hm
    cases he
    rw [did, everywhere] at hm
    rcases List.mem_cons.mp hm with h | h
    · cases h
    · rw [everywhere] at h; cases h
  | next hs rest ih =>
    intro out he wMem made inside after hm
    cases he
    rw [did, everywhere] at hm
    rcases List.mem_cons.mp hm with h | h
    · cases h
    · exact ih out rfl (spine_mem_parentNext wMem rfl) made inside after h
  | @callDone r f pending pc result state _ hs hen hres rest ih =>
    intro out he wMem made inside after hm
    cases he
    rw [did, everywhere] at hm
    rcases List.mem_cons.mp hm with h | hm
    · cases h
    · rw [everywhere] at hm
      rcases List.mem_cons.mp hm with h | hm
      · cases h
        exact ⟨F, _, ⟨f, result, true, false⟩, hP, wMem, rfl, rfl, rfl⟩
      · rcases List.mem_append.mp hm with h | h
        · rw [everywhere] at h; cases h
        · exact ih out rfl (spine_mem_parentNext wMem rfl) made inside after h
  | @callRan r f pending pc cr raw state _ hs hen childRun hres rest _ ihRest =>
    intro out he wMem made inside after hm
    cases he
    rw [did, everywhere] at hm
    rcases List.mem_cons.mp hm with h | hm
    · cases h
    · rw [everywhere] at hm
      rcases List.mem_cons.mp hm with h | hm
      · cases h
        exact ⟨F, _, ⟨f, raw >>= settle f, false, Frame.settlementCommits f raw⟩, hP, wMem, rfl, rfl, rfl⟩
      · rcases List.mem_append.mp hm with h | h
        · by_cases hsucc : succeeded (raw >>= settle f) = true
          · rw [ite_eq_left hsucc] at h
            let w : Frame.Run.Node := ⟨r, out, .callRan hs hen childRun hres rest⟩
            have smaller : Frame.Run.Node.lt ⟨cr, raw, childRun⟩ F := by
              have sub : Frame.Run.Node.Sub ⟨cr, raw, childRun⟩ w := List.mem_cons_self
              by_cases same : w = F
              · exact .single (same ▸ sub)
              · exact Relation.TransGen.trans (.single sub)
                  (((Frame.Run.Node.prefix_iff_mem_spine F w).mpr wMem).lt same)
            exact ih _ smaller (child childRun hP wMem hs hen) made inside after h
          · rw [ite_eq_right hsucc, everywhere] at h
            cases h
        · exact ihRest out rfl (spine_mem_parentNext wMem rfl) made inside after h

end Blanc.Chain.CallView

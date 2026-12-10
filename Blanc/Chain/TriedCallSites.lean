import Blanc.Chain.DidCallSites

/-!
# Every call a frame's code tried was spawned at a node of a frame's spine

Contract-neutral (goal `blanc-uniswap-line-v1`, D14 unit C3, the CALL-caller lemma over what was
tried). `tried_call_site` is `did_call_site` for `tried`: every call listed in
`everywhere (tried F.run)` of a frame with an inherited property `P` was spawned at a node of the
spine of some frame with `P`. Unlike `did`, `tried` lists the calls whose caller fails taking the
reply (`callDoneEnd`, `callRanEnd`) and what a callee's code tried whether or not the call
succeeded, so the child step is unconditional.

`mem_everywhere_keeping`: a call listed in `everywhere (keeping followed items)` is listed in
`everywhere items` with the same call and world after (only what is listed inside it may differ).
-/

namespace Blanc.Chain.CallView

open Jaune Blanc.Chain

private theorem tried_mem_spine_trans {F a x : Frame.Run.Node} (ha : a ∈ Frame.Run.spine F.run)
    (hx : x ∈ Frame.Run.spine a.run) : x ∈ Frame.Run.spine F.run := by
  obtain ⟨j, hj, hja⟩ := List.getElem_of_mem ha
  rw [spine_drop F.run j a (by rw [List.getElem?_eq_getElem hj, hja])] at hx
  exact List.mem_of_mem_drop hx

private theorem tried_next_mem {F : Frame.Run.Node} {r : Frame.Running} {out : Except Fault Frame.Exit}
    {t : Frame.Run r (.exit out)} {r' : Frame.Running} {t' : Frame.Run r' (.exit out)}
    (wMem : (⟨r, out, t⟩ : Frame.Run.Node) ∈ Frame.Run.spine F.run)
    (next : (⟨r, out, t⟩ : Frame.Run.Node).parentNext = some ⟨r', out, t'⟩) :
    (⟨r', out, t'⟩ : Frame.Run.Node) ∈ Frame.Run.spine F.run := by
  refine tried_mem_spine_trans wMem ?_
  have hs : Frame.Run.spine t = (⟨r, out, t⟩ : Frame.Run.Node) :: Frame.Run.spine t' := by
    rcases t <;> simp only [Frame.Run.Node.parentNext, Option.some.injEq, reduceCtorEq,
      Frame.Run.Node.mk.injEq] at next <;>
      (obtain ⟨rfl, -, h⟩ := next; obtain rfl := eq_of_heq h; simp only [Frame.Run.spine])
  change _ ∈ Frame.Run.spine t
  rw [hs]
  exact List.mem_cons_of_mem _ (by
    rcases t' <;> simp only [Frame.Run.spine, List.mem_cons, true_or])

/-- **The CALL-caller lemma over what was tried.** For a property `P` of frames inherited by every
child a frame enters, every call listed in what a frame with `P` tried was spawned at a node of the
spine of a frame with `P`, with that node's context as its caller and the spawned child's
message. -/
theorem tried_call_site {P : Frame.Run.Node → Prop}
    (child : ∀ {F w : Frame.Run.Node} {f : Frame} {p : Pending} {pc : Nat} {cr : Frame.Running}
      {out : Except Fault Frame.Exit} (run : Frame.Run cr (.exit out)), P F →
      w ∈ Frame.Run.spine F.run → step w.start = .ok (.spawn f p pc) → enter f = .run cr →
      P ⟨cr, out, run⟩) :
    ∀ F : Frame.Run.Node, P F → ∀ made inside after, Item.call made inside after ∈ everywhere (tried F.run) →
      ∃ (G w : Frame.Run.Node) (sp : Spawn), P G ∧ w ∈ Frame.Run.spine G.run ∧ nodeSpawn w = some sp ∧
        made.caller = some w.start.context ∧ made.message = sp.child.message := by
  intro F
  induction F using Frame.Run.Node.strongRec with
  | step F ih =>
  intro hP
  suffices aux : ∀ {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e)
      (out : Except Fault Frame.Exit) (he : e = .exit out),
      (⟨r, out, he ▸ t⟩ : Frame.Run.Node) ∈ Frame.Run.spine F.run →
      ∀ made inside after, Item.call made inside after ∈ everywhere (tried (he ▸ t)) →
        ∃ (G w : Frame.Run.Node) (sp : Spawn), P G ∧ w ∈ Frame.Run.spine G.run ∧
          nodeSpawn w = some sp ∧ made.caller = some w.start.context ∧ made.message = sp.child.message by
    rcases F with ⟨r, out, t⟩
    exact aux t out rfl (by rcases t <;> simp only [Frame.Run.spine, List.mem_cons, true_or])
  -- A child the node at `w` entered, run as `childRun`, is below `F`.
  have below : ∀ {w : Frame.Run.Node} {cr : Frame.Running} {raw : Except Fault Frame.Exit}
      (childRun : Frame.Run cr (.exit raw)), Frame.Run.Node.Sub ⟨cr, raw, childRun⟩ w →
      w ∈ Frame.Run.spine F.run → Frame.Run.Node.lt ⟨cr, raw, childRun⟩ F := by
    intro w cr raw childRun sub wMem
    by_cases same : w = F
    · exact .single (same ▸ sub)
    · exact Relation.TransGen.trans (.single sub)
        (((Frame.Run.Node.prefix_iff_mem_spine F w).mpr wMem).lt same)
  intro r e t
  induction t with
  | stop => intro _ he; cases he
  | halt hs =>
    intro out he _ made inside after hm
    cases he
    rw [tried, everywhere] at hm
    rcases List.mem_cons.mp hm with h | h
    · cases h
    · rw [everywhere] at h; cases h
  | @callDoneEnd r f pending pc result out hs hen hres =>
    intro out' he wMem made inside after hm
    cases he
    rw [tried, everywhere] at hm
    rcases List.mem_cons.mp hm with h | hm
    · cases h
    · rw [everywhere] at hm
      rcases List.mem_cons.mp hm with h | hm
      · cases h
        exact ⟨F, _, ⟨f, result, true, false⟩, hP, wMem, rfl, rfl, rfl⟩
      · rw [everywhere, List.nil_append] at hm
        cases hm
  | @callRanEnd r f pending pc cr raw out hs hen childRun hres _ =>
    intro out' he wMem made inside after hm
    cases he
    rw [tried, everywhere] at hm
    rcases List.mem_cons.mp hm with h | hm
    · cases h
    · rw [everywhere] at hm
      rcases List.mem_cons.mp hm with h | hm
      · cases h
        exact ⟨F, _, ⟨f, raw >>= settle f, false, Frame.settlementCommits f raw⟩, hP, wMem, rfl, rfl, rfl⟩
      · rw [everywhere, List.append_nil] at hm
        exact ih _ (below childRun List.mem_cons_self wMem) (child childRun hP wMem hs hen)
          made inside after hm
  | next hs rest ih =>
    intro out he wMem made inside after hm
    cases he
    rw [tried, everywhere] at hm
    rcases List.mem_cons.mp hm with h | h
    · cases h
    · exact ih out rfl (tried_next_mem wMem rfl) made inside after h
  | @callDone r f pending pc result state _ hs hen hres rest ih =>
    intro out he wMem made inside after hm
    cases he
    rw [tried, everywhere] at hm
    rcases List.mem_cons.mp hm with h | hm
    · cases h
    · rw [everywhere] at hm
      rcases List.mem_cons.mp hm with h | hm
      · cases h
        exact ⟨F, _, ⟨f, result, true, false⟩, hP, wMem, rfl, rfl, rfl⟩
      · rcases List.mem_append.mp hm with h | h
        · rw [everywhere] at h; cases h
        · exact ih out rfl (tried_next_mem wMem rfl) made inside after h
  | @callRan r f pending pc cr raw state _ hs hen childRun hres rest _ ihRest =>
    intro out he wMem made inside after hm
    cases he
    rw [tried, everywhere] at hm
    rcases List.mem_cons.mp hm with h | hm
    · cases h
    · rw [everywhere] at hm
      rcases List.mem_cons.mp hm with h | hm
      · cases h
        exact ⟨F, _, ⟨f, raw >>= settle f, false, Frame.settlementCommits f raw⟩, hP, wMem, rfl, rfl, rfl⟩
      · rcases List.mem_append.mp hm with h | h
        · exact ih _ (below childRun List.mem_cons_self wMem) (child childRun hP wMem hs hen)
            made inside after h
        · exact ihRest out rfl (tried_next_mem wMem rfl) made inside after h

/-- **What `keeping` lists is listed without it.** A call listed in `everywhere` of what was tried
with failed calls' insides pruned is listed in `everywhere` of what was tried, with the same call
and world after. -/
theorem mem_everywhere_keeping :
    ∀ (followed : CallContext → Prop) (items : List Item) {made : Call} {inside : List Item}
      {after : World}, Item.call made inside after ∈ everywhere (keeping followed items) →
        ∃ inside', Item.call made inside' after ∈ everywhere items
  | _, [], _, _, _, hm => by
    rw [keeping, everywhere] at hm
    cases hm
  | followed, .step before :: rest, _, _, _, hm => by
    rw [keeping, everywhere] at hm
    rcases List.mem_cons.mp hm with h | h
    · cases h
    · obtain ⟨inside', h'⟩ := mem_everywhere_keeping followed rest h
      exact ⟨inside', by rw [everywhere]; exact List.mem_cons_of_mem _ h'⟩
  | followed, .call c i a :: rest, made, inside, after, hm => by
    rw [keeping, everywhere] at hm
    rcases List.mem_cons.mp hm with h | hm
    · cases h
      exact ⟨i, by rw [everywhere]; exact List.mem_cons_self⟩
    · rcases List.mem_append.mp hm with h | h
      · have inner : ∃ inside', Item.call made inside' after ∈ everywhere i := by
          by_cases hf : followed c.message.context
          · rw [ite_eq_left hf] at h
            exact mem_everywhere_keeping followed i h
          · rw [ite_eq_right hf] at h
            by_cases hs : succeeded c.result = true
            · rw [ite_eq_left hs] at h
              exact mem_everywhere_keeping (fun _ => False) i h
            · rw [ite_eq_right hs, everywhere] at h
              cases h
        obtain ⟨inside', h'⟩ := inner
        exact ⟨inside', by
          rw [everywhere]
          exact List.mem_cons_of_mem _ (List.mem_append_left _ h')⟩
      · obtain ⟨inside', h'⟩ := mem_everywhere_keeping followed rest h
        exact ⟨inside', by
          rw [everywhere]
          exact List.mem_cons_of_mem _ (List.mem_append_right _ h')⟩
termination_by _ items => sizeOf items

end Blanc.Chain.CallView

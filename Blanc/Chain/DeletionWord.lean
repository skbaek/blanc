import Blanc.Chain.PlaceVisitsD
import Blanc.Chain.PlaceRange
import Blanc.Chain.CodeHistoryNoDeletion
import Blanc.Chain.SpineNodes
import Blanc.Chain.SpineMembership

/-!
# A word that a scheduled deletion implies, and a word kept along a spine's suffix

Contract-neutral (goal `blanc-uniswap-line-v1`, the USDC upgraders). An account `a` may
self-destruct only after a word `k` of another account `b` was set to `v` (an upgrader hands the
proxy's admin back before it dies). Two carries:

* `spine_suffix_word`: if every `SSTORE` of `b`'s word `k` among the frames a run visits writes
  `v`, then once a node of a visited frame's spine sees the word at `v`, every later node of that
  spine does (rolled-back calls restore the call site's word; committed ones keep `v`);
* `frame_raw_deletion_word` (and `root_deletion_word` for a root's settlement): the frame-state
  invariant "`a` scheduled for deletion implies the word is `v`" is carried over (world, substate)
  through a run, given that every `SSTORE` of the word writes `v`, every visit running as `a` at
  `SELFDESTRUCT` sees the word at `v`, and a frame entered with the word at `v` finishes with it.
  A rolled-back call restores both the world and the deletion set of its call site.
-/

namespace Blanc.Chain.PlaceCarry

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift

/-! ## 1. Along a spine's suffix -/

/-- A node of the spine of a frame on a node's spine is on that spine. -/
theorem spine_mem_trans {y x z : Frame.Run.Node} (hx : x ∈ Frame.Run.spine y.run)
    (hz : z ∈ Frame.Run.spine x.run) : z ∈ Frame.Run.spine y.run := by
  obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hx
  rw [spine_drop y.run j x (by rw [List.getElem?_eq_getElem hj, hjx])] at hz
  exact List.mem_of_mem_drop hz

/-- A node on the spine of a frame among `T`'s visits. -/
def OnVisit (T G : Frame.Run.Node) : Prop :=
  ∃ F, VisitIn T F ∧ G ∈ Frame.Run.spine F.run

/-- A word set to its only admitted store value stays at that value through visited frames. -/
theorem onVisit_word_rules {T : Frame.Run.Node} {b : Address} {k v : U256}
    (hnsg : ∀ G, VisitIn T G → G.start.context.block.rules.stateGas = none)
    (stores : ∀ G, VisitIn T G → ∀ x ∈ Frame.Run.spine G.run, IsSStoreNode x →
      x.start.context.recipient = b → SStoreKey x = k → SStoreVal x = v) :
    PlaceRulesD b (fun wd => wd k = v) (OnVisit T) := by
  refine ⟨fun {G} {i'} c frm upTo hrec st => ?_, fun {G} frm => ?_, fun {G} {i'} c frm _ _ _ => ?_⟩
  · obtain ⟨F', hF', hG⟩ := frm
    have member : nextNode c ∈ Frame.Run.spine F'.run :=
      spine_mem_trans hG (List.mem_of_getElem? c.onSpine)
    by_cases hk : SStoreKey (nextNode c) = k
    · rw [hk, Function.update_self]
      exact stores F' hF' _ member st hrec hk
    · rw [Function.update_of_ne (Ne.symm hk)]
      exact upTo i' (Nat.le_refl _) (nextNode c) c.onSpine
  · obtain ⟨F', hF', hG⟩ := frm
    rw [spine_context F'.run G hG]
    exact hnsg F' hF'
  · obtain ⟨F', hF', hG⟩ := frm
    have hnode : c.node ∈ Frame.Run.spine F'.run := spine_mem_trans hG c.node_mem
    refine ⟨c.childNode, visitIn_child hF' hnode rfl, ?_⟩
    exact List.mem_of_getElem? (spine_zero c.child)

/-- **The word along a spine's suffix.** Among the frames `T`'s run visits (rolled back or not,
all under forks without state gas), if every `SSTORE` into `b`'s word `k` writes `v`, then once a
node of a visited frame's spine sees `b`'s word `k` at `v` (with `b` holding code there), every
later node of that spine does. -/
theorem spine_suffix_word {T : Frame.Run.Node} {b : Address} {k v : U256}
    (hnsg : ∀ G, VisitIn T G → G.start.context.block.rules.stateGas = none)
    (stores : ∀ G, VisitIn T G → ∀ x ∈ Frame.Run.spine G.run, IsSStoreNode x →
      x.start.context.recipient = b → SStoreKey x = k → SStoreVal x = v)
    {F : Frame.Run.Node} (hF : VisitIn T F) {i j : Nat} {ni nj : Frame.Run.Node}
    (hi : (Frame.Run.spine F.run)[i]? = some ni) (hj : (Frame.Run.spine F.run)[j]? = some nj)
    (hij : i ≤ j) (hcode : (ni.start.state.world.state.getCode b).size ≠ 0)
    (hw : wordsOf b ni.start.state.world k = v) : wordsOf b nj.start.state.world k = v := by
  have rules := onVisit_word_rules hnsg stores
  have frm : OnVisit T ni := ⟨F, hF, List.mem_of_getElem? hi⟩
  have carry := (place_carry_frameD rules hcode ni frm rfl hw).1
  exact carry nj (spine_mem_drop F.run hi hj hij)

/-! ## 2. A scheduled deletion implies the word -/

section

variable {a b : Address} {k v : U256}

private theorem spawn_block {r : Frame.Running} {f : Frame} {p : Pending} {pc : Nat}
    (h : step r = .ok (.spawn f p pc)) : f.message.context.block = r.context.block := by
  obtain ⟨_, hm⟩ := step_spawn_message h
  exact (MessageOp.step_spawn_context hm).1

private theorem enterWith_run_context {f : Frame} {start : Frame.State} {cr : Frame.Running}
    (h : enterWith f start = .run cr) : cr.context = f.message.context := by
  unfold enterWith at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h
      · cases h; rfl
    · cases h; rfl

private theorem pre_word {r : Frame.Running} {out : Step} (hn : r.context.block.rules.stateGas = none)
    (hs : a ∈ r.state.selfDestructs → wordsOf b r.state.world k = v)
    (sd : r.context.recipient = a → r.getOp = some (.halt .selfdestruct) → wordsOf b r.state.world k = v)
    (h : step r = .ok out) (hm : ¬ StepNoDeletion a out) : wordsOf b r.state.world k = v := by
  by_cases h1 : a ∈ r.state.selfDestructs
  · exact hs h1
  · by_cases h2 : r.context.recipient = a ∧ r.getOp = some (.halt .selfdestruct)
    · exact sd h2.1 h2.2
    · exact absurd (step_noDeletion hn h1 (fun hr hop => h2 ⟨hr, hop⟩) h) hm

private theorem next_word {r : Frame.Running} {pc : Nat} {s : Frame.State}
    {out : Except Fault Frame.Exit} (hcode : (r.state.world.state.get b).code.size ≠ 0)
    (hs : step r = .ok (.next pc s)) (rest : Frame.Run ⟨pc, r.context, s⟩ (.exit out))
    (stores : IsSStoreNode ⟨r, out, .next hs rest⟩ → r.context.recipient = b →
      SStoreKey ⟨r, out, .next hs rest⟩ = k → SStoreVal ⟨r, out, .next hs rest⟩ = v)
    (hw : wordsOf b r.state.world k = v) : wordsOf b s.world k = v := by
  by_cases hst : r.context.code.getOp r.pc = some (.next (.plain .sstore)) ∧ r.context.recipient = b ∧
      r.state.stack.headD 0 = k
  · have isStore : IsSStoreNode ⟨r, out, .next hs rest⟩ := ⟨hst.1, _, _, rfl⟩
    have post := (sstore_post_world isStore rfl hst.2.1).1
    have key : SStoreKey ⟨r, out, .next hs rest⟩ = k := hst.2.2
    unfold wordsOf
    rw [← key]
    exact post.trans (stores isStore hst.2.1 key)
  · unfold wordsOf at hw ⊢
    rw [next_sload_eq (.inl hcode) hs (fun hop hrec heq => hst ⟨hop, hrec, heq⟩)]
    exact hw

/-- **A scheduled deletion implies the word, at a finished exit.** Through a run under forks
without state gas: if `a` scheduled for deletion where the run starts implies `b`'s word `k` is
`v`, and among the run's visits (rolled back or not) `b` holds code, every `SSTORE` into its word
`k` writes `v`, every visit running as `a` at `SELFDESTRUCT` sees the word at `v`, and every frame
entered with the word at `v` finishes with it, then at a finished exit, `a` scheduled for deletion
implies the word is `v`. -/
theorem frame_raw_deletion_word {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (hn : r.context.block.rules.stateGas = none)
    (hs : a ∈ r.state.selfDestructs → wordsOf b r.state.world k = v)
    (path : List Nat) (kept start : Bool) (enc : List CallContext) (counter : Nat)
    (hcode : ∀ w, Frame.Run.Event.visit w ∈ Frame.Run.eventsFrom t path kept start enc counter →
      (w.node.start.state.world.state.get b).code.size ≠ 0)
    (stores : ∀ w, Frame.Run.Event.visit w ∈ Frame.Run.eventsFrom t path kept start enc counter →
      IsSStoreNode w.node → w.node.start.context.recipient = b → SStoreKey w.node = k →
      SStoreVal w.node = v)
    (sd : ∀ w, Frame.Run.Event.visit w ∈ Frame.Run.eventsFrom t path kept start enc counter →
      w.node.start.context.recipient = a → w.node.start.getOp = some (.halt .selfdestruct) →
      wordsOf b w.node.start.state.world k = v)
    (mono : ∀ w, Frame.Run.Event.visit w ∈ Frame.Run.eventsFrom t path kept start enc counter →
      w.frameStart = true → wordsOf b w.node.start.state.world k = v →
      ∀ e, w.node.exit = .ok e → Frame.rawFinished w.node.exit = true → wordsOf b e.state.world k = v) :
    ∀ e, out = .ok e → Frame.rawFinished out = true → a ∈ e.state.selfDestructs →
      wordsOf b e.state.world k = v := by
  cases t with
  | halt hstep =>
    intro e he fin ha
    cases he
    have hv : Frame.Run.Event.visit ⟨⟨r, .ok e, .halt hstep⟩, path, kept, start, enc⟩ ∈
        Frame.Run.eventsFrom (.halt hstep) path kept start enc counter := head_visit_mem _ _ _ _ _ _
    have hstep' : step r = .ok (.exit e) := by rw [hstep]; rfl
    have w0 := pre_word hn hs (sd _ hv) hstep' (fun h => h ha)
    let c : HaltAt ⟨r, .ok e, .halt hstep⟩ 0 := ⟨r, .ok e, hstep, spine_zero _⟩
    have kept := c.storage_kept_of_noStateGas (protected_of_code (hcode _ hv)) hn e rfl fin
    unfold wordsOf at w0 ⊢
    rw [kept]
    exact w0
  | next hstep rest =>
    have hv := head_visit_mem (.next hstep rest) path kept start enc counter
    have hsQ : a ∈ _ → _ := fun ha => next_word (hcode _ hv) hstep rest (stores _ hv)
      (pre_word hn hs (sd _ hv) hstep (fun h => h ha))
    exact frame_raw_deletion_word rest hn hsQ path kept false enc counter
      (fun w hw => hcode w (by rw [Frame.Run.eventsFrom]; exact List.mem_cons_of_mem _ hw))
      (fun w hw => stores w (by rw [Frame.Run.eventsFrom]; exact List.mem_cons_of_mem _ hw))
      (fun w hw => sd w (by rw [Frame.Run.eventsFrom]; exact List.mem_cons_of_mem _ hw))
      (fun w hw => mono w (by rw [Frame.Run.eventsFrom]; exact List.mem_cons_of_mem _ hw))
  | @callDone _ f _ _ res s _ hstep he hres rest =>
    have hv := head_visit_mem (.callDone hstep he hres rest) path kept start enc counter
    have hsQ : a ∈ s.selfDestructs → wordsOf b s.world k = v := by
      intro ha
      have hck : a ∈ f.checkpoint.selfDestructs := by
        by_contra hck
        refine resumeCaller_noDelete hres hck (fun _ _ _ _ _ _ hh => ?_) ha
        rw [hh] at he
        have hdel := enterWith_done_success_deletions (by rw [spawn_block hstep]; exact hn) he
        exact fun h => start_noDeletion hck (hdel ▸ h)
      have w0 := pre_word hn hs (sd _ hv) hstep (fun h => h hck)
      have keptB := parentNext_done_keeps (n := ⟨r, _, .callDone hstep he hres rest⟩) rfl rfl
        (protected_of_code (hcode _ hv))
      unfold wordsOf at w0 ⊢
      rw [keptB.storage]
      exact w0
    exact frame_raw_deletion_word rest hn hsQ path kept false enc (counter + 1)
      (fun w hw => hcode w (by rw [Frame.Run.eventsFrom]; exact List.mem_cons_of_mem _ hw))
      (fun w hw => stores w (by rw [Frame.Run.eventsFrom]; exact List.mem_cons_of_mem _ hw))
      (fun w hw => sd w (by rw [Frame.Run.eventsFrom]; exact List.mem_cons_of_mem _ hw))
      (fun w hw => mono w (by rw [Frame.Run.eventsFrom]; exact List.mem_cons_of_mem _ hw))
  | @callRan _ f _ _ cr raw s _ hstep he child hres rest =>
    have hv := head_visit_mem (.callRan hstep he child hres rest) path kept start enc counter
    have inChild : ∀ w, Frame.Run.Event.visit w ∈ Frame.Run.eventsFrom child (path ++ [counter])
        (kept && Frame.settlementCommits f raw) true (r.context :: enc) 0 →
        Frame.Run.Event.visit w ∈ Frame.Run.eventsFrom (.callRan hstep he child hres rest) path kept start
          enc counter := fun w hw => by
      rw [Frame.Run.eventsFrom]
      exact List.mem_cons_of_mem _ (List.mem_append_left _ hw)
    have inRest : ∀ w, Frame.Run.Event.visit w ∈ Frame.Run.eventsFrom rest path kept false enc (counter + 1) →
        Frame.Run.Event.visit w ∈ Frame.Run.eventsFrom (.callRan hstep he child hres rest) path kept start
          enc counter := fun w hw => by
      rw [Frame.Run.eventsFrom]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hw))
    have coded := hcode _ hv
    have hnf : f.message.context.block.rules.stateGas = none := by
      rw [spawn_block hstep]
      exact hn
    have hn' : cr.context.block.rules.stateGas = none := (step_spawn_enter_context hstep he).1 ▸ hn
    -- the word where the child starts is the call site's
    have hentry : wordsOf b cr.state.world k = wordsOf b r.state.world k := by
      obtain ⟨-, accounts⟩ := spawn_checkpoint_accounts hstep
      obtain ⟨hstorage, hcodeEq, -⟩ := accounts b
      have hp := protected_of_code (hcodeEq ▸ coded)
      have kent := (enter_keeps b _ hp (create_recipient_ne hstep coded)).1 _ he
      unfold wordsOf
      rw [kent.storage, hstorage]
    have hck_of : a ∈ f.checkpoint.selfDestructs → wordsOf b r.state.world k = v :=
      fun hck => pre_word hn hs (sd _ hv) hstep (fun h => h hck)
    have hsChild : a ∈ cr.state.selfDestructs → wordsOf b cr.state.world k = v := fun ha => by
      rw [hentry]
      by_cases hck : a ∈ f.checkpoint.selfDestructs
      · exact hck_of hck
      · exact absurd ha (enter_noDelete hck he)
    have hraw := frame_raw_deletion_word child hn' hsChild (path ++ [counter])
      (kept && Frame.settlementCommits f raw) true (r.context :: enc) 0
      (fun w hw => hcode w (inChild w hw)) (fun w hw => stores w (inChild w hw))
      (fun w hw => sd w (inChild w hw)) (fun w hw => mono w (inChild w hw))
    have hmonoChild := mono _ (inChild _ (head_visit_mem child _ _ _ _ _)) rfl
    have hsQ : a ∈ s.selfDestructs → wordsOf b s.world k = v := by
      intro ha
      obtain ⟨res, hres', hworld⟩ := resumeCaller_ok_world hres
      cases res with
      | success o g m w sub tr =>
        obtain ⟨e, he', hsettle⟩ := Except.bind_eq_ok hres'
        have fin : Frame.rawFinished raw = true :=
          Frame.finished_of_settlementCommits (Frame.settlementCommits_iff.mpr ⟨_, _, _, _, _, _, hres'⟩)
        have keptB := (settle_world hsettle).2 b (create_recipient_ne hstep coded)
        have hws : wordsOf b s.world k = wordsOf b e.state.world k := by
          rw [hworld]
          unfold afterWorld wordsOf
          rw [keptB.storage]
        rw [hws]
        by_cases hck : a ∈ f.checkpoint.selfDestructs
        · exact hmonoChild (by rw [hentry]; exact hck_of hck) e he' (he' ▸ fin)
        · have hae : a ∈ e.state.selfDestructs := by
            by_contra hae
            refine resumeCaller_noDelete hres hck (fun _ _ _ _ _ _ hh => ?_) ha
            rw [hres'] at hh
            cases hh
            rw [settle_success_deletions hnf hsettle]
            exact hae
          exact hraw e he' (he' ▸ fin) hae
      | revert =>
        have hck : a ∈ f.checkpoint.selfDestructs := by
          by_contra hck
          exact resumeCaller_noDelete hres hck (fun _ _ _ _ _ _ hh => by rw [hres'] at hh; cases hh) ha
        obtain ⟨-, accounts⟩ := spawn_checkpoint_accounts hstep
        rw [hworld]
        unfold afterWorld wordsOf
        rw [(accounts b).1]
        exact hck_of hck
      | halt =>
        have hck : a ∈ f.checkpoint.selfDestructs := by
          by_contra hck
          exact resumeCaller_noDelete hres hck (fun _ _ _ _ _ _ hh => by rw [hres'] at hh; cases hh) ha
        obtain ⟨-, accounts⟩ := spawn_checkpoint_accounts hstep
        rw [hworld]
        unfold afterWorld wordsOf
        rw [(accounts b).1]
        exact hck_of hck
    exact frame_raw_deletion_word rest hn hsQ path kept false enc (counter + 1)
      (fun w hw => hcode w (inRest w hw)) (fun w hw => stores w (inRest w hw))
      (fun w hw => sd w (inRest w hw)) (fun w hw => mono w (inRest w hw))
  | callDoneEnd hstep he hres =>
    intro e _ fin
    rw [resumeCaller_error_rawFinished hres] at fin
    cases fin
  | callRanEnd hstep he child hres =>
    intro e _ fin
    rw [resumeCaller_error_rawFinished hres] at fin
    cases fin
termination_by sizeOf t

/-- **A root's settled deletion of `a` implies the word.** `frame_raw_deletion_word` at a recorded
root entered with `a` not scheduled for deletion: if the root's settlement schedules `a` for
deletion, `b`'s word `k` is `v` in the world it settles to. -/
theorem root_deletion_word {root : TopLevel.Execution}
    (hn : root.running.context.block.rules.stateGas = none)
    (h0 : a ∉ root.running.state.selfDestructs)
    (hdep : root.frame.message.kind = .call ∨ root.frame.message.context.recipient ≠ b)
    (hcode : ∀ w ∈ root.run.visits, (w.node.start.state.world.state.get b).code.size ≠ 0)
    (stores : ∀ w ∈ root.run.visits, IsSStoreNode w.node → w.node.start.context.recipient = b →
      SStoreKey w.node = k → SStoreVal w.node = v)
    (sd : ∀ w ∈ root.run.visits, w.node.start.context.recipient = a →
      w.node.start.getOp = some (.halt .selfdestruct) → wordsOf b w.node.start.state.world k = v)
    (mono : ∀ w ∈ root.run.visits, w.frameStart = true → wordsOf b w.node.start.state.world k = v →
      ∀ e, w.node.exit = .ok e → Frame.rawFinished w.node.exit = true → wordsOf b e.state.world k = v)
    (hdel : a ∈ settledDeleting root) : wordsOf b (settledWorld root) k = v := by
  have lift : ∀ w, Frame.Run.Event.visit w ∈ Frame.Run.eventsFrom root.run [] true true [] 0 →
      w ∈ root.run.visits := fun w hw => List.mem_filterMap.mpr ⟨_, hw, rfl⟩
  have hraw := frame_raw_deletion_word root.run hn (fun h => absurd h h0) [] true true [] 0
    (fun w hw => hcode w (lift w hw)) (fun w hw => stores w (lift w hw)) (fun w hw => sd w (lift w hw))
    (fun w hw => mono w (lift w hw))
  unfold settledDeleting at hdel
  unfold settledWorld
  split at hdel
  · rename_i o g m w sub tr hs
    change root.outcome >>= settle root.frame = _ at hs
    obtain ⟨e, he, hsettle⟩ := Except.bind_eq_ok hs
    have fin : Frame.rawFinished root.outcome = true :=
      Frame.finished_of_settlementCommits (Frame.settlementCommits_iff.mpr ⟨_, _, _, _, _, _, hs⟩)
    have hnf : root.frame.message.context.block.rules.stateGas = none := by
      rw [← enterWith_run_context root.entered]
      exact hn
    have hae : a ∈ e.state.selfDestructs := by
      rw [← settle_success_deletions hnf hsettle]
      exact Std.HashSet.mem_toList.mp hdel
    have keptB := (settle_world hsettle).2 b hdep
    unfold wordsOf
    rw [keptB.storage]
    exact hraw e he (he ▸ fin) hae
  · cases hdel

end

end Blanc.Chain.PlaceCarry

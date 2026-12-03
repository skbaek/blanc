import Blanc.Uniswap.V4.Review.SolvencyProposedV4
import Blanc.Uniswap.V4.Review.SurfaceCheck
import Blanc.Uniswap.V4.Review.SolvencyProposedV2
import Blanc.Uniswap.V4.Review.SolvencyProposedV3
import Blanc.Chain.HistoryFrames
import Blanc.Chain.RunFacts
import Lean

/-!
# The fourth form of the solvency headline: what was proved about it (superseded)

The check itself now lives in `SurfaceCheck.lean`.

Beside `SolvencyProposedV4.lean`, which holds the statements. Nothing here is part of a statement's
assurance surface: this file may, and does, use the project's points and places and Jaune's views
of a frame run.

1. **The check.** `#assurance_surface X` walks everything reachable from `X` by opening
   definitions (the type of every name, the body of every definition, the constructors of every
   inductive type; never the proof of a theorem). It lists the names the walk meets that Blanc
   defines, and the names it meets in Jaune's frame-run modules, which hold Jaune's own
   vocabulary for one call's execution. `#assert_surface_clean X` fails if the walk meets the
   point list or a view that walks every instruction with bookkeeping (`viewNames`).
   `#frame_run_names X` prints the frame-run names alone; section 5 pins that list for both
   headlines, so the file fails if a headline starts to reach another.
2. **The bridges.** Each premise of the headline gives the frozen premise it replaces: the
   deployment gives a rooted place (`DeploysManager.rooted`), an observed world gives an observed
   place (`ObservedIn.place`, through `kept_of_enter`: a call of the trace that ran code and
   stands is one of Jaune's kept frames), a later block gives a later place
   (`place_le_of_block_lt`), the hash premise gives the frozen one over any stretch
   (`NoSlotCollision.hashesApart`, through `step_mem_blockTrace`: every instruction Jaune's view
   visits is a step of the trace), and so does the ether premise (`EtherFitsFrom.below`).
3. **The ether headline is proved** from the frozen `v4_solvent_ether`
   (`ether_headline_of_frozen`).
4. **The token headline is not.** `token_headline_with_frozen_premise` shows that the frozen
   `v4_solvent` gives the token headline once its premise `TokenHonest` is replaced by the frozen
   premise over points. So the token premise is the only thing between the frozen theorem and
   the headline. Both premises watch every instruction. They differ where no code runs: the
   frozen one watches each change a transaction's bookkeeping, a system operation or a withdrawal
   makes, `TokenHonest` only the net change from one trace item to the next. No implication
   between them is proved here in either direction.
-/


namespace Blanc.V4.HeadlineV4

open Jaune Blanc.Chain Blanc.V4

/-! ## 2. The bridges -/

/-! ### The deployment gives a rooted place -/

/-- Transient storage is empty in a world built from a state alone. -/
theorem tload_stateWorld (a : Address) (s : State) (k : Nat) : tload a (stateWorld s) k = 0 := by
  have h : ((stateWorld s).transientStorage.getD a Storage.empty).isEmpty = true := rfl
  unfold tload Storage.get
  rw [Std.TreeMap.getD_of_isEmpty h]
  rfl

theorem foldl_mem_scanl {α β : Type} (f : β → α → β) :
    ∀ (l : List α) (b : β), l.foldl f b ∈ l.scanl f b
  | [], b => by simp
  | x :: xs, b => by
    rw [List.scanl_cons, List.foldl_cons]
    exact List.mem_cons_of_mem _ (foldl_mem_scanl f xs (f b x))

theorem scanl_getElem?_length {α β : Type} (f : β → α → β) :
    ∀ (l : List α) (b : β), (l.scanl f b)[l.length]? = some (l.foldl f b)
  | [], b => by simp
  | x :: xs, b => by
    rw [List.scanl_cons, List.length_cons, List.getElem?_cons_succ, List.foldl_cons]
    exact scanl_getElem?_length f xs (f b x)

/-- The list shape of a transaction's settlement points holds one at the settled state with
nothing scheduled for deletion. -/
theorem settled_point_mem (b : Nat) (pre : List Point) (first : Point) (f g : State → Address → State)
    (s : State) (D T : List Address) :
    ∃ pt ∈ pre ++ [first, { world := stateWorld s, block := b, deleting := D }] ++
        List.map (fun x : State × Nat =>
            ({ world := stateWorld x.1, block := b, deleting := List.drop (x.2 + 1) D } : Point))
          (D.scanl f s).tail.zipIdx ++
        List.map (fun s' => ({ world := stateWorld s', block := b } : Point))
          (T.scanl g (D.foldl f s)).tail,
      pt.world = stateWorld (T.foldl g (D.foldl f s)) ∧ pt.block = b ∧ pt.kept = true ∧
        pt.openFrames = [] ∧ pt.deleting = [] := by
  cases T with
  | cons t ts =>
    refine ⟨{ world := stateWorld ((t :: ts).foldl g (D.foldl f s)), block := b },
      List.mem_append_right _ (List.mem_map.mpr ⟨_, ?_, rfl⟩), rfl, rfl, rfl, rfl, rfl⟩
    rw [List.scanl_cons, List.tail_cons, List.foldl_cons]
    exact foldl_mem_scanl g ts _
  | nil =>
    cases D with
    | nil =>
      exact ⟨{ world := stateWorld s, block := b, deleting := [] },
        List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_singleton_self _)))), rfl, rfl, rfl, rfl, rfl⟩
    | cons d ds =>
      refine ⟨{ world := stateWorld ((d :: ds).foldl f s), block := b,
                deleting := List.drop (ds.length + 1) (d :: ds) },
        List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr
          ⟨((d :: ds).foldl f s, ds.length), List.mem_zipIdx_iff_getElem?.mpr ?_, rfl⟩)),
        rfl, rfl, rfl, rfl, ?_⟩
      · rw [List.scanl_cons, List.tail_cons, List.foldl_cons]
        exact scanl_getElem?_length f ds _
      · show List.drop (ds.length + 1) (d :: ds) = []
        exact List.drop_length

/-- Among a transaction's points is one at its settled state, outside every frame, with nothing
scheduled for deletion. -/
theorem txPoints_settled (b : Nat) (run : Transaction.Result) :
    ∃ pt ∈ txPoints b run, pt.world = stateWorld (txSettledState run) ∧ pt.block = b ∧
      pt.kept = true ∧ pt.openFrames = [] ∧ pt.deleting = [] := by
  simp only [txPoints, txSettledState]
  generalize (run.message.settlement run.entry).touchedAccounts.toList = T
  generalize (run.message.settlement run.entry).accountsToDelete.toList = D
  rw [scanl_getLast, scanl_getLast]
  exact settled_point_mem b _ _ _ _ _ D T

/-- **The deployment gives a rooted place**, in the deploying block. -/
theorem DeploysManager.rooted {hist : History} {k : Nat} (d : DeploysManager hist k) :
    ∃ p : hist.Place, ManagerRooted hist p ∧ (hist.pt p).block = k := by
  obtain ⟨inHist, tx, hop, hcode, hstore⟩ := d
  obtain ⟨pt, hmem, hworld, hblock, hkept, hopen, hdel⟩ := txPoints_settled k tx
  obtain ⟨σ', hσ⟩ := Review.opsPoints_of_mem (b := k) (σ := hist.runs[k].parent.state) hop
  have hz : (hist.runs[k], k) ∈ hist.runs.zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem inHist)
  have hin : pt ∈ hist.points := by
    unfold History.points
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨(hist.runs[k], k), hz, List.mem_append_left _ (hσ _ hmem)⟩)
  obtain ⟨p, hp⟩ := List.get_of_mem hin
  have hp' : hist.pt p = pt := hp
  have hstate : txSettledState tx = tx.state := settle_steps hist.runs[k] tx hop
  have hw : hist.world p = stateWorld tx.state := by
    show (hist.pt p).world = _
    rw [hp', hworld, hstate]
  refine ⟨p, ?_, by rw [hp', hblock]⟩
  show Fresh manager managerCode OwnerOnly (hist.world p) ∧ Quiet manager (hist.pt p)
  rw [hw, hp']
  refine ⟨⟨hcode, hstore, fun k _ => tload_stateWorld _ _ k⟩, hkept, ?_, ?_⟩
  · rw [hopen]
    intro _ h
    cases h
  · rw [hdel]
    exact List.not_mem_nil

/-! ### The trace against Jaune's views -/

theorem succeeded_settle (f : Frame) (raw : Except Fault Frame.Exit) :
    succeeded (raw >>= settle f) = Frame.settlementCommits f raw := by
  unfold Frame.settlementCommits succeeded
  split <;> simp_all

theorem eventsFrom_head {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (path : List Nat) (kept fs : Bool) (enc : List CallContext)
    (counter : Nat) :
    ∃ rest, Frame.Run.eventsFrom t path kept fs enc counter =
      .visit ⟨⟨r, out, t⟩, path, kept, fs, enc⟩ :: rest := by
  cases t <;> rw [Frame.Run.eventsFrom] <;> exact ⟨_, rfl⟩

/-- **Every instruction Jaune's view visits is a step of the trace.** -/
theorem step_of_visit {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (standing : Bool) :
    ∀ (path : List Nat) (kept fs : Bool) (enc : List CallContext) (counter : Nat) (v : Frame.Run.Visit),
      Frame.Run.Event.visit v ∈ Frame.Run.eventsFrom t path kept fs enc counter →
      TraceItem.step v.node.start ∈ frameTrace standing t := by
  suffices aux : ∀ {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e)
      (out : Except Fault Frame.Exit) (he : e = .exit out) (standing : Bool) (path : List Nat)
      (kept fs : Bool) (enc : List CallContext) (counter : Nat) (v : Frame.Run.Visit),
      Frame.Run.Event.visit v ∈ Frame.Run.eventsFrom (he ▸ t) path kept fs enc counter →
      TraceItem.step v.node.start ∈ frameTrace standing t from aux t out rfl standing
  intro r e t
  induction t with
  | stop => intro out he; cases he
  | halt hs =>
    intro out he standing path kept fs enc counter v hv
    cases he
    rw [Frame.Run.eventsFrom] at hv
    rw [frameTrace]
    rcases List.mem_cons.mp hv with hv | hv
    · cases hv; exact List.mem_cons_self ..
    · cases hv
  | next hs rest ih =>
    intro out he standing path kept fs enc counter v hv
    subst he
    rw [Frame.Run.eventsFrom] at hv
    rw [frameTrace]
    rcases List.mem_cons.mp hv with hv | hv
    · cases hv; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih out rfl standing _ _ _ _ _ v hv)
  | callDone hs he' hr rest ih =>
    intro out he standing path kept fs enc counter v hv
    subst he
    rw [Frame.Run.eventsFrom] at hv
    rw [frameTrace]
    rcases List.mem_cons.mp hv with hv | hv
    · cases hv; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (ih out rfl standing _ _ _ _ _ v hv)))
  | callRan hs he' child hr rest ihc ih =>
    intro out he standing path kept fs enc counter v hv
    subst he
    rw [Frame.Run.eventsFrom] at hv
    rw [frameTrace]
    rcases List.mem_cons.mp hv with hv | hv
    · cases hv; exact List.mem_cons_self ..
    · rcases List.mem_append.mp hv with hv | hv
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
          (ihc _ rfl _ _ _ _ _ _ v hv)))
      · rcases List.mem_cons.mp hv with hv | hv
        · cases hv
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
            (List.mem_cons_of_mem _ (ih out rfl standing _ _ _ _ _ v hv))))
  | callDoneEnd hs he' hr =>
    intro out he standing path kept fs enc counter v hv
    cases he
    rw [Frame.Run.eventsFrom] at hv
    rw [frameTrace]
    rcases List.mem_cons.mp hv with hv | hv
    · cases hv; exact List.mem_cons_self ..
    · cases hv
  | callRanEnd hs he' child hr ihc =>
    intro out he standing path kept fs enc counter v hv
    cases he
    rw [Frame.Run.eventsFrom] at hv
    rw [frameTrace]
    rcases List.mem_cons.mp hv with hv | hv
    · cases hv; exact List.mem_cons_self ..
    · rcases List.mem_append.mp hv with hv | hv
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
          (ihc _ rfl _ _ _ _ _ _ v hv)))
      · rcases List.mem_cons.mp hv with hv | hv
        · cases hv
        · cases hv

/-- **A call of the trace that ran code and stands is a kept frame start of Jaune's view**, and
the frame it lies in stands too. -/
theorem visit_of_enter {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e) :
    ∀ (out : Except Fault Frame.Exit) (he : e = .exit out) (standing : Bool) (path : List Nat)
      (kept fs : Bool) (enc : List CallContext) (counter : Nat) (call : Call),
      TraceItem.enter call ∈ frameTrace standing t → call.ranCode = true → call.stands = true →
      (standing = true → kept = true) →
      standing = true ∧ ∃ v, Frame.Run.Event.visit v ∈ Frame.Run.eventsFrom (he ▸ t) path kept fs enc counter ∧
        v.kept = true ∧ v.frameStart = true ∧ v.path ≠ [] ∧ Frame.rawFinished v.node.exit = true ∧
        v.node.start.state.world = call.start := by
  induction t with
  | stop => intro out he; cases he
  | halt hs =>
    intro out he standing path kept fs enc counter call h
    rw [frameTrace] at h
    simp only [List.mem_cons, reduceCtorEq, List.not_mem_nil, or_self] at h
  | next hs rest ih =>
    intro out he standing path kept fs enc counter call h hran hst hk
    subst he
    rw [frameTrace] at h
    rcases List.mem_cons.mp h with h | h
    · cases h
    · obtain ⟨hs', v, hv, hrest⟩ := ih out rfl standing path kept false enc counter call h hran hst hk
      refine ⟨hs', v, ?_, hrest⟩
      rw [Frame.Run.eventsFrom]
      exact List.mem_cons_of_mem _ hv
  | callDone hs he' hr rest ih =>
    intro out he standing path kept fs enc counter call h hran hst hk
    subst he
    rw [frameTrace] at h
    rcases List.mem_cons.mp h with h | h
    · cases h
    · rcases List.mem_cons.mp h with h | h
      · cases h
        cases hran
      · rcases List.mem_cons.mp h with h | h
        · cases h
        · obtain ⟨hs', v, hv, hrest⟩ :=
            ih out rfl standing path kept false enc (counter + 1) call h hran hst hk
          refine ⟨hs', v, ?_, hrest⟩
          rw [Frame.Run.eventsFrom]
          exact List.mem_cons_of_mem _ hv
  | callRan hs he' child hr rest ihc ih =>
    rename_i r0 f pending pc cr raw state e0
    intro out he standing path kept fs enc counter call h hran hst hk
    subst he
    rw [frameTrace] at h
    rcases List.mem_cons.mp h with h | h
    · cases h
    · rcases List.mem_cons.mp h with h | h
      · cases h
        have hboth : standing = true ∧ succeeded (raw >>= settle f) = true := by
          simpa using hst
        have hsc : Frame.settlementCommits f raw = true := by
          rw [← succeeded_settle]; exact hboth.2
        obtain ⟨tail, htail⟩ := eventsFrom_head child (path ++ [counter])
          (kept && Frame.settlementCommits f raw) true (r0.context :: enc) 0
        refine ⟨hboth.1, ⟨⟨cr, raw, child⟩, path ++ [counter],
          kept && Frame.settlementCommits f raw, true, r0.context :: enc⟩, ?_, ?_, rfl, ?_, ?_, rfl⟩
        · rw [Frame.Run.eventsFrom, htail]
          exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_cons_self ..))
        · simp [hk hboth.1, hsc]
        · simp
        · exact Frame.finished_of_settlementCommits hsc
      · rcases List.mem_append.mp h with h | h
        · have hk' : (standing && succeeded (raw >>= settle f)) = true →
              (kept && Frame.settlementCommits f raw) = true := by
            intro hb
            have hboth : standing = true ∧ succeeded (raw >>= settle f) = true := by simpa using hb
            have hsc : Frame.settlementCommits f raw = true := by
              rw [← succeeded_settle]; exact hboth.2
            simp [hk hboth.1, hsc]
          obtain ⟨hs', v, hv, hrest⟩ := ihc raw rfl _ (path ++ [counter])
            (kept && Frame.settlementCommits f raw) true (r0.context :: enc) 0 call h hran hst hk'
          have hstanding : standing = true := by
            have : standing = true ∧ succeeded (raw >>= settle f) = true := by simpa using hs'
            exact this.1
          refine ⟨hstanding, v, ?_, hrest⟩
          rw [Frame.Run.eventsFrom]
          exact List.mem_cons_of_mem _ (List.mem_append_left _ hv)
        · rcases List.mem_cons.mp h with h | h
          · cases h
          · obtain ⟨hs', v, hv, hrest⟩ :=
              ih out rfl standing path kept false enc (counter + 1) call h hran hst hk
            refine ⟨hs', v, ?_, hrest⟩
            rw [Frame.Run.eventsFrom]
            exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hv))
  | callDoneEnd hs he' hr =>
    intro out he standing path kept fs enc counter call h hran hst hk
    cases he
    rw [frameTrace] at h
    rcases List.mem_cons.mp h with h | h
    · cases h
    · rcases List.mem_cons.mp h with h | h
      · cases h
        cases hran
      · rcases List.mem_cons.mp h with h | h
        · cases h
        · cases h
  | callRanEnd hs he' child hr ihc =>
    rename_i r0 f pending pc cr raw out0
    intro out he standing path kept fs enc counter call h hran hst hk
    cases he
    rw [frameTrace] at h
    rcases List.mem_cons.mp h with h | h
    · cases h
    · rcases List.mem_cons.mp h with h | h
      · cases h
        cases hst
      · rcases List.mem_append.mp h with h | h
        · obtain ⟨hs', -⟩ := ihc raw rfl false (path ++ [counter]) false true (r0.context :: enc) 0
            call h hran hst (fun hf => hf)
          cases hs'
        · rcases List.mem_cons.mp h with h | h
          · cases h
          · cases h

/-- **A call of a block's trace that ran code and stands is one of Jaune's kept frames of the
block**, starting in the same world. This is where `Frame.Run.Kept` and the views under it leave
the headline's surface. -/
theorem kept_of_enter {cfg : ChainConfig} {r : Block.Run cfg} {call : Call}
    (h : TraceItem.enter call ∈ blockTrace r) (hran : call.ranCode = true)
    (hst : call.stands = true) :
    ∃ k : Frame.Run.Kept, k ∈ r.body.frames ∧ k.node.start.state.world = call.start := by
  unfold blockTrace at h
  rcases List.mem_append.mp h with h | h
  swap
  · simp only [List.mem_cons, reduceCtorEq, List.not_mem_nil, or_self] at h
  obtain ⟨root, hroot, h⟩ := List.mem_flatMap.mp h
  unfold rootTrace at h
  have commits_of : succeeded root.settled = true →
      Frame.settlementCommits root.frame root.outcome = true := by
    intro hs
    rw [← succeeded_settle]
    exact hs
  rcases List.mem_cons.mp h with h | h
  · cases h
    have commits := commits_of hst
    refine ⟨⟨⟨root.running, root.outcome, root.run⟩, Frame.finished_of_settlementCommits commits⟩,
      ?_, rfl⟩
    unfold Block.BodyRecord.frames
    refine List.mem_flatMap.mpr ⟨root, hroot, ?_⟩
    rw [Root.frames_of_success commits]
    unfold Frame.Run.committedFrames
    rw [dif_pos (Frame.finished_of_settlementCommits commits)]
    exact List.mem_cons_self ..
  · rcases List.mem_append.mp h with h | h
    swap
    · simp only [List.mem_cons, reduceCtorEq, List.not_mem_nil, or_self] at h
    obtain ⟨hs', v, hv, hkept, hfs, hpath, hfin, hw⟩ :=
      visit_of_enter root.run root.outcome rfl _ [] true true [] 0 call h hran hst (fun _ => rfl)
    have commits := commits_of hs'
    refine ⟨⟨v.node, hfin⟩, ?_, hw⟩
    unfold Block.BodyRecord.frames
    refine List.mem_flatMap.mpr ⟨root, hroot, ?_⟩
    rw [Root.frames_of_success commits]
    unfold Frame.Run.committedFrames
    rw [dif_pos (Frame.finished_of_settlementCommits commits)]
    refine List.mem_cons_of_mem _ ?_
    unfold Frame.Run.descendantFrames
    refine List.mem_filterMap.mpr ⟨v, ?_, ?_⟩
    · unfold Frame.Run.visits
      exact List.mem_filterMap.mpr ⟨.visit v, hv, rfl⟩
    · have hne : v.path.isEmpty = false := by
        cases hp : v.path with
        | nil => exact absurd hp hpath
        | cons _ _ => rfl
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      unfold Frame.Run.Visit.toKept?
      rw [dif_pos ⟨hkept, hfs, hfin⟩]

/-- **Every instruction of a top-level call that Jaune's view visits is a step of its block's
trace.** -/
theorem step_mem_blockTrace {cfg : ChainConfig} {r : Block.Run cfg} {root : Root}
    (hroot : root ∈ r.body.roots) {v : Frame.Run.Visit} (hv : v ∈ root.run.visits) :
    TraceItem.step v.node.start ∈ blockTrace r := by
  unfold Frame.Run.visits at hv
  obtain ⟨e, he, hev⟩ := List.mem_filterMap.mp hv
  cases e with
  | exit _ => simp [Frame.Run.Event.visit?] at hev
  | visit w =>
    have hw : w = v := by simpa [Frame.Run.Event.visit?] using hev
    subst hw
    unfold blockTrace
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨root, hroot, ?_⟩)
    unfold rootTrace
    exact List.mem_cons_of_mem _ (List.mem_append_left _
      (step_of_visit root.run _ [] true true [] 0 w he))

/-! ### An observed world is the world of an observed place -/

/-- **An observed world gives an observed place** with that world, in block `n` or at its end. -/
theorem ObservedIn.place {hist : History} {n : Nat} {w : World} (o : ObservedIn hist n w) :
    ∃ q : hist.Place, hist.Observed q ∧ hist.world q = w ∧ n ≤ (hist.pt q).block := by
  cases o with
  | blockEnd inHist =>
    obtain ⟨⟨what, place, located⟩, hm⟩ := Review.Moment.exists_blockEnd hist n inHist
    have hm' : what = .blockEnd n inHist := hm
    subst hm'
    have h : hist.pt place = tipPoint (n + 1) hist.runs[n].post.state := located
    refine ⟨place, Or.inl (by rw [h]; rfl), ?_, ?_⟩
    · show (hist.pt place).world = _
      rw [h]
      rfl
    · rw [h]
      exact Nat.le_succ n
  | callStart inHist call inBlock ranCode stands =>
    obtain ⟨kept, committed, hstart⟩ := kept_of_enter inBlock ranCode stands
    obtain ⟨⟨what, place, located⟩, hm⟩ := Review.Moment.exists_callStart hist n inHist kept committed
    have hm' : what = .callStart n inHist kept committed := hm
    subst hm'
    obtain ⟨hb, hroot, v, hv, -, hfs, hkept, hw⟩ := located
    exact ⟨place, Or.inr ⟨v, hv, hfs, hkept, hroot⟩, hw.trans hstart, by rw [hb]⟩

/-! ### A later block is a later place -/

theorem place_le_of_block_lt {hist : History} {p q : hist.Place}
    (h : (hist.pt p).block < (hist.pt q).block) : p ≤ q := by
  by_contra hlt
  have := hist.block_mono (le_of_lt (not_le.mp hlt))
  omega

/-! ### The hash premise -/

/-- What the manager hashed over a stretch of places is among what it hashed in the history. -/
theorem spanPre_subset {hist : History} {p q : hist.Place} {x : Bytes}
    (hx : x ∈ spanPre manager hist p q) : x ∈ managerHashed hist := by
  unfold spanPre at hx
  obtain ⟨⟨pt, j⟩, hmem, hval⟩ := List.mem_filterMap.mp hx
  have hget : hist.points[j]? = some pt := List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp hmem).1
  obtain ⟨hj, hjpt⟩ := List.getElem?_eq_some_iff.mp hget
  dsimp only at hval
  cases hv : pt.visit with
  | none =>
    simp only [hv] at hval
    cases hval
  | some v =>
    simp only [hv] at hval
    by_cases hrun : RunsAs manager v.node.start.context = true
    · simp only [hrun, ↓reduceIte] at hval
      have hvis : (hist.pt ⟨j, hj⟩).visit = some v := by
        show (hist.points.get ⟨j, hj⟩).visit = some v
        rw [List.get_eq_getElem, hjpt]
        exact hv
      obtain ⟨r, hr, root, hroot, hvm⟩ := hist.visit_mem_roots hvis
      unfold managerHashed
      refine List.mem_flatMap.mpr ⟨r, hr, List.mem_filterMap.mpr
        ⟨.step v.node.start, step_mem_blockTrace hroot hvm, ?_⟩⟩
      show (if RunsAs manager v.node.start.context = true then hashInput? v.node.start else none) = some x
      simp only [hrun, ↓reduceIte]
      exact hval
    · simp only [hrun, ↓reduceIte, reduceCtorEq] at hval

/-- **The hash premise gives the frozen one**, over any stretch. -/
theorem NoSlotCollision.hashesApart {hist : History} {listed : Finset Bytes}
    (h : NoSlotCollision hist listed) (p q : hist.Place) : HashesApart hist p q listed := by
  have hP : ∀ x, x ∈ spanPre manager hist p q ++ listed.toList ++ constantPres →
      x ∈ managerHashed hist ++ listed.toList ++ constantPres := by
    intro x hx
    simp only [List.mem_append] at hx ⊢
    rcases hx with (hx | hx) | hx
    · exact Or.inl (Or.inl (spanPre_subset hx))
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx
  unfold NoSlotCollision at h
  obtain ⟨h1, h2⟩ := h
  unfold HashesApart SlotsApart
  exact ⟨fun x hx y hy i hi j hj he => h1 x (hP x hx) y (hP y hy) i hi j hj he,
    fun x hx i hi m hm => h2 x (hP x hx) i hi m hm⟩

/-! ### The ether premise -/

/-- **The ether premise gives the frozen one**, from any place of block `k`. -/
theorem EtherFitsFrom.below {hist : History} {k : Nat} (h : EtherFitsFrom hist k) {p : hist.Place}
    (hp : (hist.pt p).block = k) : hist.EtherBelowFrom p := by
  intro i hi hle
  exact h i hi (by rw [← hp]; exact hle)

/-! ## 3. The ether headline is proved -/

/-- **The frozen ether statement gives the ether headline.** -/
theorem ether_headline_of_frozen (frozen : v4_solvent_ether) : v4_solvent_ether_headline := by
  intro hist covered k n w deployed later observed locked fits holders positions apart
  obtain ⟨p, rooted, hp⟩ := deployed.rooted
  obtain ⟨q, hobs, hw, hq⟩ := observed.place
  have hpq : p ≤ q := place_le_of_block_lt (by omega)
  have h := frozen hist covered p q rooted hpq hobs (by rw [hw]; exact locked) (fits.below hp)
    holders positions (apart.hashesApart p q)
  rw [hw] at h
  exact h

/-! ## 4. The token headline: everything but its token premise -/

/-- **The frozen token statement gives the token headline with the frozen token premise.** The
premise here is the frozen instruction-level one, asked from every place at which the manager is
rooted to every observed place. With `TokenHonest` in its place this is `v4_solvent_headline`. -/
theorem token_headline_with_frozen_premise (frozen : v4_solvent) :
    ∀ (hist : History), UnderManagerForks hist → ∀ (c : Token) (k n : Nat) (w : World),
      DeploysManager hist k → k < n → ObservedIn hist n w → Locked w →
      (∀ p q : hist.Place, ManagerRooted hist p → hist.Observed q → Token.HonestOn manager c hist p q) →
      ∀ (holders : Finset Address) (positions : Finset Pos),
        NoSlotCollision hist (listedPre c.addr holders positions) →
        Solvent c w holders positions := by
  intro hist covered c k n w deployed later observed locked honest holders positions apart
  obtain ⟨p, rooted, hp⟩ := deployed.rooted
  obtain ⟨q, hobs, hw, hq⟩ := observed.place
  have hpq : p ≤ q := place_le_of_block_lt (by omega)
  have h := frozen hist covered c p q rooted hpq hobs (by rw [hw]; exact locked)
    (honest p q rooted hobs) holders positions (apart.hashesApart p q)
  rw [hw] at h
  exact h

/-! ## 5. The surfaces -/

#assert_surface_clean Blanc.V4.HeadlineV4.v4_solvent_headline
#assert_surface_clean Blanc.V4.HeadlineV4.v4_solvent_ether_headline

#assurance_surface Blanc.V4.HeadlineV4.v4_solvent_headline
#assurance_surface Blanc.V4.HeadlineV4.v4_solvent_ether_headline

-- For comparison, the frozen statement.
#assurance_surface Blanc.V4.v4_solvent

/-! What the headlines still reach of Jaune's own vocabulary for one call's execution: the record
of a run (`Frame.Run`, with how a caller resumes), a top-level call (`Root`), and how a block's
top-level calls are collected. Pinned: the file fails if either list changes. -/

/--
info: Jaune.Block.BodyRecord.roots Jaune.Body.OperationResult.enteredRoot Jaune.Frame.Run Jaune.Frame.Run.End Jaune.Frame.Run.canonical Jaune.Frame.Run.ofFueled Jaune.Root Jaune.Root.ofEntry Jaune.Root.settled Jaune.TopLevel.Result.enteredRoot Jaune.resumeCaller
-/
#guard_msgs in
#frame_run_names Blanc.V4.HeadlineV4.v4_solvent_headline

/--
info: Jaune.Block.BodyRecord.roots Jaune.Body.OperationResult.enteredRoot Jaune.Frame.Run Jaune.Frame.Run.End Jaune.Frame.Run.canonical Jaune.Frame.Run.ofFueled Jaune.Root Jaune.Root.ofEntry Jaune.Root.settled Jaune.TopLevel.Result.enteredRoot Jaune.resumeCaller
-/
#guard_msgs in
#frame_run_names Blanc.V4.HeadlineV4.v4_solvent_ether_headline

/-! The check bites: it fails on the frozen statement and on the two previous drafts.
`#guard_msgs` keeps this file green only while they do fail. -/

/--
error: the assurance surface of Blanc.V4.v4_solvent reaches 6 of the 6 point-list names and 7 of the 21 view names
-/
#guard_msgs in
#assert_surface_clean Blanc.V4.v4_solvent

/--
error: the assurance surface of Blanc.V4.Review.v4_solvent_at_moments reaches 5 of the 6 point-list names and 14 of the 21 view names
-/
#guard_msgs in
#assert_surface_clean Blanc.V4.Review.v4_solvent_at_moments

/--
error: the assurance surface of Blanc.V4.HeadlineV3.v4_solvent_headline reaches 0 of the 6 point-list names and 13 of the 21 view names
-/
#guard_msgs in
#assert_surface_clean Blanc.V4.HeadlineV3.v4_solvent_headline

end Blanc.V4.HeadlineV4

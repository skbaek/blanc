import Blanc.Chain.StorageCarry
import Blanc.Chain.SpineMembership
import Blanc.Chain.WordsHistoryMessage
import Blanc.Lift.SpineStorage

/-!
# A member's storage through quiet frames of its own

Contract-neutral (goal `blanc-uniswap-line-v1`, the USDC history: rescue handlers). `StorageCarry`
asks every committed frame whose storage owner is `b` to carry `P` from its start to its exit.
Some frames of `b` give no such fact of their own: they store nothing on their own spine but make
calls (USDC's rescue handlers, a library delegate-called into `b`'s storage). Their effect on `b`'s
storage is that of their children only.

* `quiet_frame_carry`: a frame running as `b` whose own spine has no successful `SSTORE` and no
  `SELFDESTRUCT` carries any words-respecting `P` from its start to a finished exit, given the frame
  condition on the frames inside it. Its own steps keep `b`'s words; a child of `b` carries `P` by
  the condition; a child of another account by `frame_carry`; a rolled-back child leaves the words
  of the call site.
* `ownFramesCarry_of_quiet`: the frame condition follows from the weaker one that every committed
  frame of `b`, from `P` at its start, is quiet or carries `P` (`OwnFramesQuietOrCarry`); the
  quiet ones are discharged by `quiet_frame_carry`, inner frames first.
* `history_storage_carry_of_quiet_members`: the history-level form of
  `history_storage_carry_of_members` with the weaker frame condition.
-/

namespace Blanc.Chain

open Jaune

variable {b : Address} {P : Storage → Prop}

/-- **`P` reads a storage only through its words.** -/
def WordsRespect (P : Storage → Prop) : Prop :=
  ∀ s s' : Storage, (∀ k, s'.get k = s.get k) → P s → P s'

/-- **A quiet frame**: its own spine has no successful `SSTORE` and no `SELFDESTRUCT`, and its block
has no state gas. Calls are allowed. -/
structure QuietFrame (F : Frame.Run.Node) : Prop where
  noStore : Blanc.Lift.SpineSStoreP F (fun _ => False)
  noDelete : ∀ m ∈ Frame.Run.spine F.run, m.start.getOp ≠ some (.halt .selfdestruct)
  noStateGas : F.start.context.block.rules.stateGas = none

/-- **The weaker frame condition**: every committed frame among the events whose storage owner is
`b`, from `P` at its start, is quiet or carries `P` to its exit. -/
def OwnFramesQuietOrCarry (b : Address) (P : Storage → Prop) (evs : List Frame.Run.Event) : Prop :=
  ∀ u, Frame.Run.Event.visit u ∈ evs → u.frameStart = true → u.node.start.context.recipient = b →
    ∀ x, u.node.exit = .ok x → Frame.rawFinished u.node.exit = true →
      P (u.node.start.state.world.state.get b).storage →
      QuietFrame u.node ∨ P (x.state.world.state.get b).storage

private theorem spine_head_mem {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) : (⟨r, out, t⟩ : Frame.Run.Node) ∈ Frame.Run.spine t := by
  cases t <;> rw [Frame.Run.spine] <;> simp

/-- **A quiet frame of `b` carries `P`**: from its start to a finished exit, given that `b` holds
nonempty code where it starts and the frame condition on the frames inside it (its events with
the head not counted as a frame start). -/
theorem quiet_frame_carry (hresp : WordsRespect P) {code : ByteArray} (hsize : code.size ≠ 0)
    {r : Frame.Running} {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out))
    (hn : r.context.block.rules.stateGas = none) (hr : r.context.recipient = b)
    (hcode : r.state.world.state.getCode b = code)
    (quiet : ∀ m ∈ Frame.Run.spine t, ¬ Blanc.Lift.IsSStoreNode m ∧
      m.start.getOp ≠ some (.halt .selfdestruct))
    (path : List Nat) (kept : Bool) (enc : List CallContext) (counter : Nat)
    (hF : OwnFramesCarry b P (Frame.Run.eventsFrom t path kept false enc counter)) :
    ∀ x, out = .ok x → Frame.rawFinished out = true →
      P (r.state.world.state.get b).storage → P (x.state.world.state.get b).storage := by
  have hc : (r.state.world.state.get b).code.size ≠ 0 := by
    change (r.state.world.state.getCode b).size ≠ 0
    rw [hcode]
    exact hsize
  have here := quiet _ (spine_head_mem t)
  cases t with
  | halt hs =>
    intro x hx hfin hP
    subst hx
    cases x with
    | finished data s =>
      have same := (finished_step_state here.2 hs).1
      refine hresp _ _ (fun k => ?_) hP
      change (s.world.state.get b).storage.get k = _
      rw [same]
    | reverted | halted => cases hfin
  | callDoneEnd hs he hres =>
    intro x _ finished
    rw [resumeCaller_error_rawFinished hres] at finished
    cases finished
  | callRanEnd hs he child hres =>
    intro x _ finished
    rw [resumeCaller_error_rawFinished hres] at finished
    cases finished
  | @next _ pc st _ hs rest =>
    intro x hx hfin hP
    have words (k : U256) : (st.world.state.get b).storage.get k =
        (r.state.world.state.get b).storage.get k :=
      Blanc.Lift.next_sload_eq (.inl hc) hs (fun hop _ => (here.1 ⟨hop, _, _, rfl⟩).elim)
    have hP' : P (st.world.state.get b).storage := hresp _ _ words hP
    have hF' : OwnFramesCarry b P (Frame.Run.eventsFrom rest path kept false enc counter) :=
      fun u hu => hF u (by rw [Frame.Run.eventsFrom]; exact List.mem_cons_of_mem _ hu)
    exact quiet_frame_carry hresp hsize rest hn hr ((step_code hc hs : _ = _).trans hcode)
      (fun m hm => quiet m (by rw [Frame.Run.spine]; exact List.mem_cons_of_mem _ hm))
      path kept enc counter hF' x hx hfin hP'
  | @callDone _ child pending pc result st _ hs he hres rest =>
    intro x hx hfin hP
    have hk := create_recipient_ne hs hc
    obtain ⟨-, accounts⟩ := spawn_checkpoint_accounts hs
    obtain ⟨hstorage, hcodeck, -⟩ := accounts b
    have hp : child.checkpoint.world.state.Protected b := by
      refine protected_of_code ?_
      rw [hcodeck]
      exact hc
    obtain ⟨res, rfl, hw⟩ := resumeCaller_ok_world hres
    have kmid : (st.world.state.get b).storage = (r.state.world.state.get b).storage := by
      rw [hw]
      cases res with
      | success o g m w sub tr =>
        exact ((enter_keeps b child hp hk).2 o g m w sub tr he).storage.trans hstorage
      | revert => exact hstorage
      | halt => exact hstorage
    have hF' : OwnFramesCarry b P (Frame.Run.eventsFrom rest path kept false enc (counter + 1)) :=
      fun u hu => hF u (by rw [Frame.Run.eventsFrom]; exact List.mem_cons_of_mem _ hu)
    exact quiet_frame_carry hresp hsize rest hn hr (spawn_resume_done_code hsize hcode hs he hres)
      (fun m hm => quiet m (by rw [Frame.Run.spine]; exact List.mem_cons_of_mem _ hm))
      path kept enc (counter + 1) hF' x hx hfin (by rw [kmid]; exact hP)
  | @callRan _ child pending pc cr raw st _ hs he run hres rest =>
    intro x hx hfin hP
    have hk := create_recipient_ne hs hc
    obtain ⟨-, accounts⟩ := spawn_checkpoint_accounts hs
    obtain ⟨hstorage, hcodeck, -⟩ := accounts b
    have hp : child.checkpoint.world.state.Protected b := by
      refine protected_of_code ?_
      rw [hcodeck]
      exact hc
    have kent : AccountKept b child.checkpoint.world cr.state.world :=
      (enter_keeps b child hp hk).1 cr he
    have hchild : cr.state.world.state.getCode b = code := ((enter_code hs hc).1 _ he).trans hcode
    have hccr : (cr.state.world.state.get b).code.size ≠ 0 := by
      change (cr.state.world.state.getCode b).size ≠ 0
      rw [hchild]
      exact hsize
    have hFc : OwnFramesCarry b P (Frame.Run.eventsFrom run (path ++ [counter])
        (kept && Frame.settlementCommits child raw) true (r.context :: enc) 0) :=
      fun u hu => hF u (by
        rw [Frame.Run.eventsFrom]
        exact List.mem_cons_of_mem _ (List.mem_append_left _ hu))
    have hraw := (frame_events_keep_code run hsize hchild (path ++ [counter])
      (kept && Frame.settlementCommits child raw) true (r.context :: enc) 0).1
    have hPst : P (st.world.state.get b).storage := by
      obtain ⟨res, hres', hw⟩ := resumeCaller_ok_world hres
      have hPr : P (child.checkpoint.world.state.get b).storage := by rw [hstorage]; exact hP
      rw [hw]
      cases res with
      | revert => exact hPr
      | halt => exact hPr
      | success o g m w sub tr =>
        obtain ⟨y, hraw', hsettle⟩ := Except.bind_eq_ok hres'
        have finished : Frame.rawFinished raw = true := by
          rw [hraw']
          exact settle_success_rawFinished hsettle
        have hPcr : P (cr.state.world.state.get b).storage := by rw [kent.storage]; exact hPr
        have hPy : P (y.state.world.state.get b).storage := by
          by_cases hcb : cr.context.recipient = b
          · exact hFc _ (head_visit_mem run _ _ _ _ _) rfl hcb y hraw' finished hPcr
          · have hn' : cr.context.block.rules.stateGas = none := by
              rw [(step_spawn_enter_context hs he).1]
              exact hn
            exact (frame_carry run hn' hcb hccr _ _ _ _ _ hFc y hraw' finished).2 hPcr
        change P (w.state.get b).storage
        rw [((settle_world hsettle).2 b hk).storage]
        exact hPy
    have hF' : OwnFramesCarry b P (Frame.Run.eventsFrom rest path kept false enc (counter + 1)) :=
      fun u hu => hF u (by
        rw [Frame.Run.eventsFrom]
        exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hu)))
    exact quiet_frame_carry hresp hsize rest hn hr (spawn_resume_ran_code hsize hcode hs hraw hres)
      (fun m hm => quiet m (by rw [Frame.Run.spine]; exact List.mem_cons_of_mem _ hm))
      path kept enc (counter + 1) hF' x hx hfin hPst
termination_by sizeOf t

/-- The head visit and the rest of a run's events: the rest does not depend on whether the head
counts as a frame start. -/
private theorem eventsFrom_split {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (path : List Nat) (kept : Bool) (enc : List CallContext)
    (counter : Nat) : ∃ T, ∀ s : Bool, Frame.Run.eventsFrom t path kept s enc counter =
      .visit ⟨⟨r, out, t⟩, path, kept, s, enc⟩ :: T := by
  cases t <;> exact ⟨_, fun s => by rw [Frame.Run.eventsFrom]⟩

/-- The head case: a run whose inner frames satisfy the frame condition satisfies it, the head
included, when the head is quiet or carries `P`. -/
private theorem carry_head (hresp : WordsRespect P) {code : ByteArray} (hsize : code.size ≠ 0)
    {r : Frame.Running} {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out))
    (hcode : r.state.world.state.getCode b = code) (path : List Nat) (kept s : Bool)
    (enc : List CallContext) (counter : Nat) {T : List Frame.Run.Event}
    (hev : ∀ s : Bool, Frame.Run.eventsFrom t path kept s enc counter =
      .visit ⟨⟨r, out, t⟩, path, kept, s, enc⟩ :: T)
    (hT : OwnFramesCarry b P T)
    (hQ : OwnFramesQuietOrCarry b P (Frame.Run.eventsFrom t path kept s enc counter)) :
    OwnFramesCarry b P (Frame.Run.eventsFrom t path kept s enc counter) := by
  have hfalse : OwnFramesCarry b P (Frame.Run.eventsFrom t path kept false enc counter) := by
    intro u hu hs
    rw [hev false] at hu
    rcases List.mem_cons.mp hu with he | hu
    · cases he
      cases hs
    · exact hT u hu hs
  intro u hu hs hrec x hx hfin hP
  rw [hev s] at hu
  rcases List.mem_cons.mp hu with he | hu'
  · cases he
    rcases hQ _ (by rw [hev s]; exact List.mem_cons_self) hs hrec x hx hfin hP with q | done
    · exact quiet_frame_carry hresp hsize t q.noStateGas hrec hcode
        (fun m hm => ⟨fun st => q.noStore m hm st, q.noDelete m hm⟩) path kept enc counter hfalse
        x hx hfin hP
    · exact done
  · exact hT u hu' hs hrec x hx hfin hP

/-- **The frame condition from the weaker one**, over the events of a run where `b` holds
nonempty code: every committed frame of `b` that is quiet carries `P` by `quiet_frame_carry`,
the frames inside it first. -/
theorem ownFramesCarry_of_quiet (hresp : WordsRespect P) {code : ByteArray} (hsize : code.size ≠ 0)
    {r : Frame.Running} {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out))
    (hcode : r.state.world.state.getCode b = code) (path : List Nat) (kept s : Bool)
    (enc : List CallContext) (counter : Nat)
    (hQ : OwnFramesQuietOrCarry b P (Frame.Run.eventsFrom t path kept s enc counter)) :
    OwnFramesCarry b P (Frame.Run.eventsFrom t path kept s enc counter) := by
  obtain ⟨T, hev⟩ := eventsFrom_split t path kept enc counter
  have hc : (r.state.world.state.get b).code.size ≠ 0 := by
    change (r.state.world.state.getCode b).size ≠ 0
    rw [hcode]
    exact hsize
  have sub : ∀ L, (∀ e ∈ L, e ∈ T) → OwnFramesQuietOrCarry b P L := fun L hL u hu =>
    hQ u (by rw [hev s]; exact List.mem_cons_of_mem _ (hL _ hu))
  refine carry_head hresp hsize t hcode path kept s enc counter hev ?_ hQ
  have hT : ∀ s', T = (Frame.Run.eventsFrom t path kept s' enc counter).tail := fun s' => by
    rw [hev s']; rfl
  cases t with
  | halt hs =>
    rw [hT false, Frame.Run.eventsFrom]
    intro u hu
    cases hu
  | callDoneEnd hs he hres =>
    rw [hT false, Frame.Run.eventsFrom]
    intro u hu
    cases hu
  | next hs rest =>
    have hrest := ownFramesCarry_of_quiet hresp hsize rest ((step_code hc hs : _ = _).trans hcode)
      path kept false enc counter (sub _ fun e he => by
        rw [hT false, Frame.Run.eventsFrom]; exact he)
    rw [hT false, Frame.Run.eventsFrom]
    exact hrest
  | callDone hs he hres rest =>
    have hrest := ownFramesCarry_of_quiet hresp hsize rest
      (spawn_resume_done_code hsize hcode hs he hres) path kept false enc (counter + 1)
      (sub _ fun e he => by rw [hT false, Frame.Run.eventsFrom]; exact he)
    rw [hT false, Frame.Run.eventsFrom]
    exact hrest
  | @callRan _ child pending pc cr raw st _ hs he run hres rest =>
    have hchild : cr.state.world.state.getCode b = code := ((enter_code hs hc).1 _ he).trans hcode
    have hraw := (frame_events_keep_code run hsize hchild (path ++ [counter])
      (kept && Frame.settlementCommits child raw) true (r.context :: enc) 0).1
    have hc1 := ownFramesCarry_of_quiet hresp hsize run hchild (path ++ [counter])
      (kept && Frame.settlementCommits child raw) true (r.context :: enc) 0
      (sub _ fun e he => by
        rw [hT false, Frame.Run.eventsFrom]; exact List.mem_append_left _ he)
    have hrest := ownFramesCarry_of_quiet hresp hsize rest
      (spawn_resume_ran_code hsize hcode hs hraw hres) path kept false enc (counter + 1)
      (sub _ fun e he => by
        rw [hT false, Frame.Run.eventsFrom]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ he))
    rw [hT false, Frame.Run.eventsFrom]
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact hc1 u hu
    · rcases List.mem_cons.mp hu with he | hu
      · cases he
      · exact hrest u hu
  | @callRanEnd _ child pending pc cr raw _ hs he run hres =>
    have hchild : cr.state.world.state.getCode b = code := ((enter_code hs hc).1 _ he).trans hcode
    have hc1 := ownFramesCarry_of_quiet hresp hsize run hchild (path ++ [counter]) false true
      (r.context :: enc) 0 (sub _ fun e he => by
        rw [hT false, Frame.Run.eventsFrom]; exact List.mem_append_left _ he)
    rw [hT false, Frame.Run.eventsFrom]
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact hc1 u hu
    · rcases List.mem_singleton.mp hu with he
      cases he
termination_by sizeOf t

/-! ## A history -/

variable {A : List Address} {codeOf : Address → ByteArray}

/-- **The weaker frame condition from a condition on committed member frames**, as
`ownFramesCarry_of_members` gives the frame condition. -/
theorem ownFramesQuietOrCarry_of_members (hm : MemberCodes A codeOf) (hb : b ∈ A)
    {root : TopLevel.Execution} (hroot : CodesAtRoot A codeOf root) (hent : root.running.Entered)
    (hg : MemberGuarded A codeOf root.run.visits)
    (hP : ∀ F : Frame.Run.Node, F.start.Entered → F.start.context.recipient = b →
      RunsMemberCode A codeOf F.start.context →
      F.start.context.block = root.running.context.block →
      ∀ x, F.exit = .ok x → Frame.rawFinished F.exit = true →
      P (F.start.state.world.state.get b).storage →
      QuietFrame F ∨ P (x.state.world.state.get b).storage) :
    OwnFramesQuietOrCarry b P (Frame.Run.events root.run) := by
  intro u hu hs hrec x hx hfin
  have hvr : u.node.start.context.recipient ∈ A := hrec ▸ hb
  have hv : u ∈ root.run.visits := List.mem_filterMap.mpr ⟨_, hu, rfl⟩
  exact hP u.node (Frame.Run.visits_entered root.run hent hv hs) hrec
    (frame_visit_member_code hm root.run (hroot _ hvr).noStateGas (fun c hcA => (hroot c hcA).entry)
      (fun hr' => ⟨_, hr', (hroot _ hr').executes rfl⟩) [] true true [] 0 hg hu hvr)
    (Frame.Run.visits_block root.run hv) x hx hfin

/-- **The storage carry with quiet member frames.** As `history_storage_carry_of_members`, for a
words-respecting `P`, with the weaker frame condition: every frame entered fresh that runs as `b`
a member's code, with a finished raw exit, from `P` at its start, is quiet or carries `P`. -/
theorem history_storage_carry_of_quiet_members (hist : History) (hcov : hist.ForksSatisfy HistoryFork)
    (hresp : WordsRespect P) (hm : MemberCodes A codeOf) (hb : b ∈ A)
    (hs : MemberOperandSafe A codeOf) (k : Nat)
    (hP : ∀ F : Frame.Run.Node, F.start.Entered → F.start.context.recipient = b →
      RunsMemberCode A codeOf F.start.context →
      ∀ x, F.exit = .ok x → Frame.rawFinished F.exit = true →
      P (F.start.state.world.state.get b).storage →
      QuietFrame F ∨ P (x.state.world.state.get b).storage)
    (h0 : k = 0 → CodesHeld A codeOf hist.start.state ∧ P (hist.start.state.get b).storage)
    (hseed : ∀ i r, hist.runs[i]? = some r → i + 1 = k →
      CodesHeld A codeOf r.post.state ∧ P (r.post.state.get b).storage) :
    (∀ i r, hist.runs[i]? = some r → k ≤ i → P (r.post.state.get b).storage) ∧
      (k ≤ hist.runs.length → P (hist.now.state.get b).storage) := by
  have hroot : ∀ i (r : Block.Run hist.cfg), hist.runs[i]? = some r → ∀ root ∈ r.body.executions,
      root ∈ hist.executions := fun i r hr root hroot =>
    List.mem_flatMap.mpr ⟨r, List.mem_of_getElem? hr, hroot⟩
  have hguard : ∀ root ∈ hist.executions, CodesAtRoot A codeOf root →
      MemberGuarded A codeOf root.run.visits := fun root hr hc =>
    memberGuarded_of_operands hm hc (hist.executions_run_entered root hr).2
      (fun u _ _ he hrec hcode => hs u.node he hrec hcode)
  refine history_storage_carry hist hcov hm hb k
    (fun i r hr _ root hrt hc => hguard root (hroot i r hr root hrt) hc)
    (fun i r hr _ root hrt hc => ownFramesCarry_of_quiet hresp (hm.size_ne b hb) root.run
      (hc b hb).entry [] true true [] 0
      (ownFramesQuietOrCarry_of_members hm hb hc (hist.executions_run_entered root (hroot i r hr root hrt)).2
        (hguard root (hroot i r hr root hrt) hc) fun F he hrec hcode _ => hP F he hrec hcode))
    h0 hseed

end Blanc.Chain

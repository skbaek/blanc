import Blanc.Chain.StorageCarry
import Blanc.Chain.PlaceCarry
import Blanc.Chain.SpineMembership
import Blanc.Chain.WordsHistoryMessage
import Blanc.Lift.SpineStorage
import Blanc.Lift.Store

/-! # Storage preservation through nested calls

A frame that makes no persistent writes can still call children that do.
For properties determined by storage words, `quiet_frame_carry` reduces
such a frame to the committed calls inside it. A rolled-back child leaves
the words at the call site unchanged. The induction in
`ownFramesCarry_of_quiet` handles nested calls from the inside out. -/

namespace Blanc.Chain

open Jaune

variable {b : Address} {P : Storage → Prop}

/-- `P` reads a storage only through its words. -/
def WordsRespect (P : Storage → Prop) : Prop :=
  ∀ s s' : Storage, (∀ k, s'.get k = s.get k) → P s → P s'

/-- A quiet frame has no successful `SSTORE` or `SELFDESTRUCT` on its own spine.
Its block has no state gas. Calls are allowed. -/
structure QuietFrame (F : Frame.Run.Node) : Prop where
  noStore : Blanc.Lift.SpineSStoreP F (fun _ => False)
  noDelete : ∀ m ∈ Frame.Run.spine F.run, m.start.getOp ≠ some (.halt .selfdestruct)
  noStateGas : F.start.context.block.rules.stateGas = none

/-- Each committed frame for `b` starting with `P` is quiet or preserves `P`. -/
def OwnFramesQuietOrCarry (b : Address) (P : Storage → Prop) (evs : List Frame.Run.Event) : Prop :=
  ∀ u, Frame.Run.Event.visit u ∈ evs → u.frameStart = true → u.node.start.context.recipient = b →
    ∀ x, u.node.exit = .ok x → Frame.rawFinished u.node.exit = true →
      P (u.node.start.state.world.state.get b).storage →
      QuietFrame u.node ∨ P (x.state.world.state.get b).storage

/-- Storage words on which the predicate depends. -/
def RespectsKeys (keys : U256 → Prop) (P : Storage → Prop) : Prop :=
  ∀ s s' : Storage, (∀ k, keys k → s'.get k = s.get k) → P s → P s'

/-- A frame can update unrelated words while leaving all watched keys to its children. -/
structure SparesKeys (keys : U256 → Prop) (F : Frame.Run.Node) : Prop where
  spared : Blanc.Lift.SpineSStoreP F (fun m => ¬ keys (Blanc.Lift.SStoreKey m))
  noDelete : ∀ m ∈ Frame.Run.spine F.run, m.start.getOp ≠ some (.halt .selfdestruct)
  noStateGas : F.start.context.block.rules.stateGas = none

variable {keys : U256 → Prop}

theorem QuietFrame.spares {F : Frame.Run.Node} (q : QuietFrame F) : SparesKeys keys F :=
  ⟨fun m hm st => (q.noStore m hm st).elim, q.noDelete, q.noStateGas⟩

def OwnFramesOnOrCarry (keys : U256 → Prop) (b : Address) (P : Storage → Prop) (evs : List Frame.Run.Event) : Prop :=
  ∀ u, Frame.Run.Event.visit u ∈ evs → u.frameStart = true → u.node.start.context.recipient = b →
    ∀ x, u.node.exit = .ok x → Frame.rawFinished u.node.exit = true →
      P (u.node.start.state.world.state.get b).storage →
      SparesKeys keys u.node ∨ P (x.state.world.state.get b).storage

/-- A property preserved by simultaneous changes of individual words.
The relation takes the key, previous value and new value in that order. -/
def RespectsWrites (R : U256 → U256 → U256 → Prop) (P : Storage → Prop) : Prop :=
  ∀ s t : Storage, (∀ k, t.get k = s.get k ∨ R k (s.get k) (t.get k)) → P s → P t

variable {R : U256 → U256 → U256 → Prop}

def WriteAllowed (R : U256 → U256 → U256 → Prop) (b : Address) (m : Frame.Run.Node) : Prop :=
  let k := Blanc.Lift.SStoreKey m
  R k ((m.start.state.world.state.get b).storage.get k) (Blanc.Lift.SStoreVal m)

structure WritesOnly (R : U256 → U256 → U256 → Prop) (b : Address) (F : Frame.Run.Node) : Prop where
  writes : Blanc.Lift.SpineSStoreP F (WriteAllowed R b)
  noDelete : ∀ m ∈ Frame.Run.spine F.run, m.start.getOp ≠ some (.halt .selfdestruct)
  noStateGas : F.start.context.block.rules.stateGas = none

def OwnFramesWriteOrCarry (R : U256 → U256 → U256 → Prop) (b : Address) (P : Storage → Prop) (evs : List Frame.Run.Event) : Prop :=
  ∀ u, Frame.Run.Event.visit u ∈ evs → u.frameStart = true → u.node.start.context.recipient = b →
    ∀ x, u.node.exit = .ok x → Frame.rawFinished u.node.exit = true →
      P (u.node.start.state.world.state.get b).storage →
      WritesOnly R b u.node ∨ P (x.state.world.state.get b).storage

/-- Carry a storage property through a frame with permitted local writes
and child calls preserving the property. -/
theorem frame_carry_writes (hresp : RespectsWrites R P) {code : ByteArray} (hsize : code.size ≠ 0)
    {r : Frame.Running} {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out))
    (hn : r.context.block.rules.stateGas = none) (hr : r.context.recipient = b)
    (hcode : r.state.world.state.getCode b = code)
    (quiet : ∀ m ∈ Frame.Run.spine t,
      (Blanc.Lift.IsSStoreNode m → WriteAllowed R b m) ∧
      m.start.getOp ≠ some (.halt .selfdestruct))
    (path : List Nat) (kept : Bool) (enc : List CallContext) (counter : Nat)
    (hF : OwnFramesCarry b P (Frame.Run.eventsFrom t path kept false enc counter)) :
    ∀ x, out = .ok x → Frame.rawFinished out = true →
      P (r.state.world.state.get b).storage → P (x.state.world.state.get b).storage := by
  have hc : (r.state.world.state.get b).code.size ≠ 0 := by
    change (r.state.world.state.getCode b).size ≠ 0
    rw [hcode]
    exact hsize
  have here := quiet _ (Blanc.Lift.spine_self_mem ⟨r, out, t⟩)
  cases t with
  | halt hs =>
    intro x hx hfin hP
    subst hx
    cases x with
    | finished data s =>
      have same := (finished_step_state here.2 hs).1
      refine hresp _ _ (fun k => Or.inl ?_) hP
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
    let c : CallView.NextAt ⟨r, _, .next hs rest⟩ 0 := ⟨r, pc, st, _, hs, rest, spine_zero _⟩
    have words (k : U256) :
        (st.world.state.get b).storage.get k = (r.state.world.state.get b).storage.get k ∨
          R k ((r.state.world.state.get b).storage.get k) ((st.world.state.get b).storage.get k) := by
      rcases PlaceCarry.nextAt_word c hc hr k with same | ⟨store, key, value⟩
      · exact .inl same
      right
      change (st.world.state.get b).storage.get k = _ at value
      rw [value, ← key]
      exact here.1 store
    have hP' : P (st.world.state.get b).storage := hresp _ _ words hP
    have hF' : OwnFramesCarry b P (Frame.Run.eventsFrom rest path kept false enc counter) :=
      fun u hu => hF u (by rw [Frame.Run.eventsFrom]; exact List.mem_cons_of_mem _ hu)
    exact frame_carry_writes hresp hsize rest hn hr ((step_code hc hs : _ = _).trans hcode)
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
    exact frame_carry_writes hresp hsize rest hn hr (spawn_resume_done_code hsize hcode hs he hres)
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
    exact frame_carry_writes hresp hsize rest hn hr (spawn_resume_ran_code hsize hcode hs hraw hres)
      (fun m hm => quiet m (by rw [Frame.Run.spine]; exact List.mem_cons_of_mem _ hm))
      path kept enc (counter + 1) hF' x hx hfin hPst
termination_by sizeOf t

/-- Changing the head's frame-start flag also changes its exit event.
Only membership of visits after the head is independent of the flag. -/
private theorem visits_split {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (path : List Nat) (kept : Bool) (enc : List CallContext)
    (counter : Nat) (s : Bool) (u : Frame.Run.Visit) :
    Frame.Run.Event.visit u ∈ Frame.Run.eventsFrom t path kept s enc counter ↔
      u = ⟨⟨r, out, t⟩, path, kept, s, enc⟩ ∨
      Frame.Run.Event.visit u ∈ (Frame.Run.eventsFrom t path kept false enc counter).tail := by
  cases t <;> simp only [Frame.Run.eventsFrom, List.mem_cons, List.tail_cons,
    List.mem_append, Frame.Run.Event.visit.injEq, reduceCtorEq, false_or]

/-- The head case: a run whose inner frames satisfy the frame condition satisfies it, the head
included, when the head is quiet or carries `P`. -/
private theorem carry_head (hresp : RespectsWrites R P) {code : ByteArray} (hsize : code.size ≠ 0)
    {r : Frame.Running} {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out))
    (hcode : r.state.world.state.getCode b = code) (path : List Nat) (kept s : Bool)
    (enc : List CallContext) (counter : Nat)
    (hT : OwnFramesCarry b P (Frame.Run.eventsFrom t path kept false enc counter).tail)
    (hQ : OwnFramesWriteOrCarry R b P (Frame.Run.eventsFrom t path kept s enc counter)) :
    OwnFramesCarry b P (Frame.Run.eventsFrom t path kept s enc counter) := by
  have hfalse : OwnFramesCarry b P (Frame.Run.eventsFrom t path kept false enc counter) := by
    intro u hu hs
    rcases (visits_split t path kept enc counter false u).mp hu with he | hu
    · cases he
      cases hs
    · exact hT u hu hs
  intro u hu hs hrec x hx hfin hP
  rcases (visits_split t path kept enc counter s u).mp hu with he | hu'
  · cases he
    rcases hQ _ (head_visit_mem t _ _ _ _ _) hs hrec x hx hfin hP with q | done
    · exact frame_carry_writes hresp hsize t q.noStateGas hrec hcode
        (fun m hm => ⟨q.writes m hm, q.noDelete m hm⟩) path kept enc counter hfalse
        x hx hfin hP
    · exact done
  · exact hT u hu' hs hrec x hx hfin hP

/-- Discharge frames that make only permitted writes, inside out. -/
theorem ownFramesCarry_writes (hresp : RespectsWrites R P) {code : ByteArray} (hsize : code.size ≠ 0)
    {r : Frame.Running} {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out))
    (hcode : r.state.world.state.getCode b = code) (path : List Nat) (kept s : Bool)
    (enc : List CallContext) (counter : Nat)
    (hQ : OwnFramesWriteOrCarry R b P (Frame.Run.eventsFrom t path kept s enc counter)) :
    OwnFramesCarry b P (Frame.Run.eventsFrom t path kept s enc counter) := by
  have hc : (r.state.world.state.get b).code.size ≠ 0 := by
    change (r.state.world.state.getCode b).size ≠ 0
    rw [hcode]
    exact hsize
  have sub : ∀ L, (∀ u, Frame.Run.Event.visit u ∈ L →
      Frame.Run.Event.visit u ∈ (Frame.Run.eventsFrom t path kept false enc counter).tail) →
      OwnFramesWriteOrCarry R b P L := fun L hL u hu =>
    hQ u ((visits_split t path kept enc counter s u).mpr (.inr (hL u hu)))
  refine carry_head hresp hsize t hcode path kept s enc counter ?_ hQ
  cases t with
  | halt hs =>
    rw [Frame.Run.eventsFrom, List.tail_cons]
    intro u hu
    cases hu
  | callDoneEnd hs he hres =>
    rw [Frame.Run.eventsFrom, List.tail_cons]
    intro u hu
    cases hu
  | next hs rest =>
    have hrest := ownFramesCarry_writes hresp hsize rest ((step_code hc hs : _ = _).trans hcode)
      path kept false enc counter (sub _ fun e he => by
        rw [Frame.Run.eventsFrom, List.tail_cons]; exact he)
    rw [Frame.Run.eventsFrom, List.tail_cons]
    exact hrest
  | callDone hs he hres rest =>
    have hrest := ownFramesCarry_writes hresp hsize rest
      (spawn_resume_done_code hsize hcode hs he hres) path kept false enc (counter + 1)
      (sub _ fun e he => by rw [Frame.Run.eventsFrom, List.tail_cons]; exact he)
    rw [Frame.Run.eventsFrom, List.tail_cons]
    exact hrest
  | @callRan _ child pending pc cr raw st _ hs he run hres rest =>
    have hchild : cr.state.world.state.getCode b = code := ((enter_code hs hc).1 _ he).trans hcode
    have hraw := (frame_events_keep_code run hsize hchild (path ++ [counter])
      (kept && Frame.settlementCommits child raw) true (r.context :: enc) 0).1
    have hc1 := ownFramesCarry_writes hresp hsize run hchild (path ++ [counter])
      (kept && Frame.settlementCommits child raw) true (r.context :: enc) 0
      (sub _ fun e he => by
        rw [Frame.Run.eventsFrom, List.tail_cons]; exact List.mem_append_left _ he)
    have hrest := ownFramesCarry_writes hresp hsize rest
      (spawn_resume_ran_code hsize hcode hs hraw hres) path kept false enc (counter + 1)
      (sub _ fun e he => by
        rw [Frame.Run.eventsFrom, List.tail_cons]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ he))
    rw [Frame.Run.eventsFrom, List.tail_cons]
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact hc1 u hu
    · rcases List.mem_cons.mp hu with he | hu
      · cases he
      · exact hrest u hu
  | @callRanEnd _ child pending pc cr raw _ hs he run hres =>
    have hchild : cr.state.world.state.getCode b = code := ((enter_code hs hc).1 _ he).trans hcode
    have hc1 := ownFramesCarry_writes hresp hsize run hchild (path ++ [counter]) false true
      (r.context :: enc) 0 (sub _ fun e he => by
        rw [Frame.Run.eventsFrom, List.tail_cons]; exact List.mem_append_left _ he)
    rw [Frame.Run.eventsFrom, List.tail_cons]
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact hc1 u hu
    · rcases List.mem_singleton.mp hu with he
      cases he
termination_by sizeOf t

theorem RespectsKeys.writes (hresp : RespectsKeys keys P) :
    RespectsWrites (fun k _ _ => ¬keys k) P := by
  intro s t writes
  exact hresp s t (fun k read => (writes k).resolve_right (fun h => h read))

/-- Storage properties that read only the spared words pass through the frame
when its committed child calls preserve the property. -/
theorem frame_carry_on (hresp : RespectsKeys keys P) {code : ByteArray} (hsize : code.size ≠ 0)
    {r : Frame.Running} {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out))
    (hn : r.context.block.rules.stateGas = none) (hr : r.context.recipient = b)
    (hcode : r.state.world.state.getCode b = code)
    (quiet : ∀ m ∈ Frame.Run.spine t,
      (Blanc.Lift.IsSStoreNode m → ¬keys (Blanc.Lift.SStoreKey m)) ∧
      m.start.getOp ≠ some (.halt .selfdestruct))
    (path : List Nat) (kept : Bool) (enc : List CallContext) (counter : Nat)
    (hF : OwnFramesCarry b P (Frame.Run.eventsFrom t path kept false enc counter)) :
    ∀ x, out = .ok x → Frame.rawFinished out = true →
      P (r.state.world.state.get b).storage → P (x.state.world.state.get b).storage := by
  exact frame_carry_writes (RespectsKeys.writes hresp) hsize t hn hr hcode
    quiet path kept enc counter hF

/-- Discharge frames that spare all the keys read by the property, inside out. -/
theorem ownFramesCarry_on (hresp : RespectsKeys keys P) {code : ByteArray} (hsize : code.size ≠ 0)
    {r : Frame.Running} {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out))
    (hcode : r.state.world.state.getCode b = code) (path : List Nat) (kept s : Bool)
    (enc : List CallContext) (counter : Nat)
    (hQ : OwnFramesOnOrCarry keys b P (Frame.Run.eventsFrom t path kept s enc counter)) :
    OwnFramesCarry b P (Frame.Run.eventsFrom t path kept s enc counter) := by
  refine ownFramesCarry_writes (RespectsKeys.writes hresp) hsize t hcode path kept s enc counter ?_
  intro u hu hs hrec x hx hfin hP
  exact (hQ u hu hs hrec x hx hfin hP).imp_left fun q => ⟨q.spared, q.noDelete, q.noStateGas⟩

/-- A quiet frame of `b` carries `P`: from its start to a finished exit, given that `b` holds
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
  exact frame_carry_on (keys := fun _ => True) (fun s s' same => hresp s s' fun k => same k trivial)
    hsize t hn hr hcode (fun m hm => ⟨fun hs => ((quiet m hm).1 hs).elim, (quiet m hm).2⟩)
    path kept enc counter hF

/-- The frame condition from the weaker one, over the events of a run where `b` holds
nonempty code: every committed frame of `b` that is quiet carries `P` by `quiet_frame_carry`,
the frames inside it first. -/
theorem ownFramesCarry_of_quiet (hresp : WordsRespect P) {code : ByteArray} (hsize : code.size ≠ 0)
    {r : Frame.Running} {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out))
    (hcode : r.state.world.state.getCode b = code) (path : List Nat) (kept s : Bool)
    (enc : List CallContext) (counter : Nat)
    (hQ : OwnFramesQuietOrCarry b P (Frame.Run.eventsFrom t path kept s enc counter)) :
    OwnFramesCarry b P (Frame.Run.eventsFrom t path kept s enc counter) := by
  refine ownFramesCarry_on (keys := fun _ => True) (fun s s' same => hresp s s' fun k => same k trivial)
    hsize t hcode path kept s enc counter ?_
  intro u hu hs hrec x hx hfin hP
  exact (hQ u hu hs hrec x hx hfin hP).imp_left QuietFrame.spares

/-! ## A history -/

variable {A : List Address} {codeOf : Address → ByteArray}

/-- The weaker frame condition from a condition on committed member frames, as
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

/-- The storage carry with quiet member frames. As `history_storage_carry_of_members`, for a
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

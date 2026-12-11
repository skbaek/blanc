import Blanc.Chain.MemberPlaces
import Blanc.Chain.TransientKept
import Blanc.Chain.WordsHistorySettlement
import Blanc.Chain.DelegateSpine

/-!
# A member's storage changes only through its own committed frames

Contract-neutral (goal `blanc-uniswap-line-v1`, the USDC pre-Cancun history, part 2 (c)). For an
account `b` holding nonempty code and any property `P` of its persistent storage: if every
**committed frame whose storage owner is `b`** (a frame of the history running as `b` whose raw
exit finishes, `Frame.rawFinished`) carries `P` from where it starts to where it exits, then `P`
is carried through every frame of another account, every root, every transaction with its
settlement, every block operation and every block, under any fork without state gas.

This is the storage half of the USDC carry. The frame condition is read at a visit of the history
that starts a frame (`u.frameStart`) with `u.node.start.context.recipient = b` and
`Frame.rawFinished u.node.exit`; together with `MemberPlaces` (the frame runs a member's code) and
Jaune's `Frame.Run.visits_entered` (it is entered fresh), it is what the interface's `UsdcFrame`
names: `UsdcRuns` (runs as USDC, code `codes.code I`, its block's fork, `Entered`) and
`Frame.rawFinished`.

Which existing lemma gives which part:

* a step of a frame of another account: J1, `FrameFacts.step_keeps` (every opcode, the spawned
  child's checkpoint, an exit's state);
* entering a child, and a child that finishes at entry: `FrameFacts.enter_keeps`; a creation never
  lands on `b` (`FrameFacts.spawn_kind_or`, EIP-684);
* a child's return: `FrameFacts.settle_world` (a successful settlement keeps the exit world unless
  it deposits code at `b`) and `FrameFacts.resumeCaller_ok_world` (the caller resumes in the
  settled world, or, **rollback**, in the child's checkpoint world, `afterWorld`);
* a top-level message's preparation and settlement: `WordsHistorySettlement.topLevel_settlement_storage`;
* a transaction's fee preparation: `WordsHistorySettlement.transaction_prepare_storageUnchanged`;
* its fee credits, deletion scan and touched-account sweep:
  `WordsHistorySettlement.txSettledState_storageUnchanged` (needs `b` off the deletion set, from
  part 1's `NoSelfdestructAs`/`MemberGuarded`);
* withdrawals and pre-merge rewards: `WordsHistorySettlement.addBalance_storageUnchanged`.

The code of `b` across its own frames is `CodeHistoryFrame.frame_events_keep_code` (no premise).
-/

namespace Blanc.Chain

open Jaune

variable {b : Address} {P : Storage → Prop}

/-- **`P` of `b`'s storage is carried from one world to another**, and `b`'s code is the same. -/
def StoreCarry (b : Address) (P : Storage → Prop) (w w' : World) : Prop :=
  (w'.state.get b).code = (w.state.get b).code ∧
    (P (w.state.get b).storage → P (w'.state.get b).storage)

theorem StoreCarry.of_kept {w w' : World} (h : AccountKept b w w') : StoreCarry b P w w' :=
  ⟨h.code, fun hp => by rw [h.storage]; exact hp⟩

theorem StoreCarry.refl (w : World) : StoreCarry b P w w := ⟨rfl, id⟩

theorem StoreCarry.trans {w₁ w₂ w₃ : World} (h₁ : StoreCarry b P w₁ w₂) (h₂ : StoreCarry b P w₂ w₃) :
    StoreCarry b P w₁ w₃ :=
  ⟨h₂.1.trans h₁.1, fun hp => h₂.2 (h₁.2 hp)⟩

/-- **The frame condition**: every committed frame among the events whose storage owner is `b`
carries `P` from its start to its exit. -/
def OwnFramesCarry (b : Address) (P : Storage → Prop) (evs : List Frame.Run.Event) : Prop :=
  ∀ u, Frame.Run.Event.visit u ∈ evs → u.frameStart = true → u.node.start.context.recipient = b →
    ∀ x, u.node.exit = .ok x → Frame.rawFinished u.node.exit = true →
      P (u.node.start.state.world.state.get b).storage → P (x.state.world.state.get b).storage

private theorem head_mem {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (path : List Nat) (kept fs : Bool) (enc : List CallContext)
    (counter : Nat) :
    Frame.Run.Event.visit ⟨⟨r, out, t⟩, path, kept, fs, enc⟩ ∈
      Frame.Run.eventsFrom t path kept fs enc counter := by
  cases t <;> rw [Frame.Run.eventsFrom] <;> exact List.mem_cons_self

/-- A committed own frame: its code stays, and `P` is carried by the frame condition. -/
private theorem own_frame_carry {cr : Frame.Running} {raw : Except Fault Frame.Exit}
    (t : Frame.Run cr (.exit raw)) (hb : cr.context.recipient = b)
    (hc : (cr.state.world.state.get b).code.size ≠ 0) {path : List Nat} {kept : Bool}
    {enc : List CallContext} {counter : Nat}
    (hF : OwnFramesCarry b P (Frame.Run.eventsFrom t path kept true enc counter))
    {x : Frame.Exit} (hx : raw = .ok x) (hfin : Frame.rawFinished raw = true) :
    StoreCarry b P cr.state.world x.state.world :=
  ⟨(frame_events_keep_code t hc rfl path kept true enc counter).1 x hx,
    hF _ (head_mem t path kept true enc counter) rfl hb x hx hfin⟩

/-- **A frame of another account carries `P`**: through a finished exit of a frame run whose
storage owner is not `b`, from a world where `b` holds nonempty code, given the frame condition
on its events. Steps keep `b` (J1); a child of another account recurses; a committed child of `b`
carries `P` by the condition; a failed child is rolled back to its checkpoint. -/
theorem frame_carry {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (hn : r.context.block.rules.stateGas = none)
    (hr : r.context.recipient ≠ b) (hc : (r.state.world.state.get b).code.size ≠ 0)
    (path : List Nat) (kept start : Bool) (enc : List CallContext) (counter : Nat)
    (hF : OwnFramesCarry b P (Frame.Run.eventsFrom t path kept start enc counter)) :
    ∀ x, out = .ok x → Frame.rawFinished out = true → StoreCarry b P r.state.world x.state.world := by
  have hp : r.state.world.state.Protected b := Or.inr hc
  cases t with
  | halt hs =>
    intro x hx _
    subst hx
    exact .of_kept (step_keeps b r (.exit x) hr hp hs)
  | callDoneEnd hs he hres =>
    intro x _ finished
    rw [resumeCaller_error_rawFinished hres] at finished
    cases finished
  | callRanEnd hs he child hres =>
    intro x _ finished
    rw [resumeCaller_error_rawFinished hres] at finished
    cases finished
  | @next _ pc st _ hs rest =>
    intro x hx hfin
    have k : AccountKept b r.state.world st.world := step_keeps b r (.next pc st) hr hp hs
    have hF' : OwnFramesCarry b P (Frame.Run.eventsFrom rest path kept false enc counter) :=
      fun u hu => hF u (by rw [Frame.Run.eventsFrom]; exact List.mem_cons_of_mem _ hu)
    exact (StoreCarry.of_kept k).trans
      (frame_carry rest hn hr (by rw [k.code]; exact hc) path kept false enc counter hF' x hx hfin)
  | @callDone _ child pending pc result st _ hs he hres rest =>
    intro x hx hfin
    have k0 : AccountKept b r.state.world child.checkpoint.world :=
      step_keeps b r (.spawn child pending pc) hr hp hs
    have hk := spawn_kind_or hs hr (k0.prot hp)
    obtain ⟨res, rfl, hw⟩ := resumeCaller_ok_world hres
    have kmid : AccountKept b r.state.world st.world := by
      rw [hw]
      cases res with
      | success o g m w sub tr =>
        exact k0.trans ((enter_keeps b child (k0.prot hp) hk).2 o g m w sub tr he)
      | revert => exact k0
      | halt => exact k0
    have hF' : OwnFramesCarry b P (Frame.Run.eventsFrom rest path kept false enc (counter + 1)) :=
      fun u hu => hF u (by rw [Frame.Run.eventsFrom]; exact List.mem_cons_of_mem _ hu)
    exact (StoreCarry.of_kept kmid).trans
      (frame_carry rest hn hr (by rw [kmid.code]; exact hc) path kept false enc (counter + 1) hF'
        x hx hfin)
  | @callRan _ child pending pc cr raw st _ hs he run hres rest =>
    intro x hx hfin
    have k0 : AccountKept b r.state.world child.checkpoint.world :=
      step_keeps b r (.spawn child pending pc) hr hp hs
    have hp0 := k0.prot hp
    have hk := spawn_kind_or hs hr hp0
    have kent : AccountKept b child.checkpoint.world cr.state.world :=
      (enter_keeps b child hp0 hk).1 cr he
    have hccr : (cr.state.world.state.get b).code.size ≠ 0 := by
      rw [kent.code, k0.code]
      exact hc
    have hFc : OwnFramesCarry b P (Frame.Run.eventsFrom run (path ++ [counter])
        (kept && Frame.settlementCommits child raw) true (r.context :: enc) 0) :=
      fun u hu => hF u (by
        rw [Frame.Run.eventsFrom]
        exact List.mem_cons_of_mem _ (List.mem_append_left _ hu))
    obtain ⟨res, hres', hw⟩ := resumeCaller_ok_world hres
    have cmid : StoreCarry b P r.state.world st.world := by
      rw [hw]
      cases res with
      | revert => exact .of_kept k0
      | halt => exact .of_kept k0
      | success o g m w sub tr =>
        obtain ⟨y, hraw, hsettle⟩ := Except.bind_eq_ok hres'
        have finished : Frame.rawFinished raw = true := by
          rw [hraw]
          exact settle_success_rawFinished hsettle
        have cchild : StoreCarry b P cr.state.world y.state.world := by
          by_cases hcb : cr.context.recipient = b
          · exact own_frame_carry run hcb hccr hFc hraw finished
          · have hn' : cr.context.block.rules.stateGas = none := by
              rw [(step_spawn_enter_context hs he).1]
              exact hn
            exact frame_carry run hn' hcb hccr _ _ _ _ _ hFc y hraw finished
        have hk' : child.message.kind = .call ∨ child.message.context.recipient ≠ b := hk
        exact (StoreCarry.of_kept k0).trans ((StoreCarry.of_kept kent).trans
          (cchild.trans (.of_kept ((settle_world hsettle).2 b hk'))))
    have hF' : OwnFramesCarry b P (Frame.Run.eventsFrom rest path kept false enc (counter + 1)) :=
      fun u hu => hF u (by
        rw [Frame.Run.eventsFrom]
        exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hu)))
    exact cmid.trans (frame_carry rest hn hr (by rw [cmid.1]; exact hc) path kept false enc
      (counter + 1) hF' x hx hfin)
termination_by sizeOf t

/-- **A root carries `P`** from its checkpoint to its settled world, given the members' code at
`b` where it is entered and the frame condition on its visits. If the root runs as `b`, it is
itself a frame of `b`; otherwise `frame_carry`. A failed root leaves its checkpoint. -/
theorem root_carry {root : TopLevel.Execution} {code : ByteArray} (hsize : code.size ≠ 0)
    (hroot : RootCodeAt root b code)
    (hF : OwnFramesCarry b P (Frame.Run.events root.run)) :
    StoreCarry b P root.frame.checkpoint.world (settledWorld root) := by
  unfold settledWorld
  split
  · rename_i hs
    obtain ⟨e, he, hsettle⟩ := Except.bind_eq_ok hs
    have hcp : (root.frame.checkpoint.world.state.get b).code.size ≠ 0 := by
      change (root.frame.checkpoint.world.state.getCode b).size ≠ 0
      rw [hroot.checkpoint]
      exact hsize
    have kent : AccountKept b root.frame.checkpoint.world root.running.state.world :=
      (enterWith_keeps_account b root.frame root.frame.checkpoint (Or.inr hcp)
        hroot.depositOther).1 root.running root.entered
    have hcr : (root.running.state.world.state.get b).code.size ≠ 0 := by
      rw [kent.code]
      exact hcp
    have hfin : Frame.rawFinished root.outcome = true := by
      rw [he]
      exact settle_success_rawFinished hsettle
    have crun : StoreCarry b P root.running.state.world e.state.world := by
      by_cases hrb : root.running.context.recipient = b
      · exact own_frame_carry root.run hrb hcr hF he hfin
      · exact frame_carry root.run hroot.noStateGas hrb hcr [] true true [] 0 hF e he hfin
    exact (StoreCarry.of_kept kent).trans
      (crun.trans (.of_kept ((settle_world hsettle).2 b hroot.depositOther)))
  · exact .refl _

/-- **The frame condition from a condition on committed member frames, `UsdcFrame`-shaped.** At a
root entered with the members' codes (`CodesAtRoot`) and guarded, a frame among its visits whose
storage owner is a member `b` is entered fresh (Jaune's `Frame.Run.visits_entered`) and runs a
member's code (`DelegateClosed.frame_visit_member_code`); its block is the root's. So it is enough
to carry `P` through every frame that is entered fresh, runs as `b`, runs a member's code, has the
root's block and a finished raw exit: what the interface's `UsdcFrame` names (`UsdcRuns` with
`Frame.rawFinished`), with `codes.code I` for the member's code. -/
theorem ownFramesCarry_of_members {A : List Address} {codeOf : Address → ByteArray}
    (hm : MemberCodes A codeOf) (hb : b ∈ A) {root : TopLevel.Execution}
    (hroot : CodesAtRoot A codeOf root) (hent : root.running.Entered)
    (hg : MemberGuarded A codeOf root.run.visits)
    (hP : ∀ F : Frame.Run.Node, F.start.Entered → F.start.context.recipient = b →
      RunsMemberCode A codeOf F.start.context →
      F.start.context.block = root.running.context.block →
      ∀ x, F.exit = .ok x → Frame.rawFinished F.exit = true →
      P (F.start.state.world.state.get b).storage → P (x.state.world.state.get b).storage) :
    OwnFramesCarry b P (Frame.Run.events root.run) := by
  intro u hu hs hrec x hx hfin
  have hvr : u.node.start.context.recipient ∈ A := hrec ▸ hb
  have hv : u ∈ root.run.visits := List.mem_filterMap.mpr ⟨_, hu, rfl⟩
  exact hP u.node (Frame.Run.visits_entered root.run hent hv hs) hrec
    (frame_visit_member_code hm root.run (hroot _ hvr).noStateGas (fun c hcA => (hroot c hcA).entry)
      (fun hr' => ⟨_, hr', (hroot _ hr').executes rfl⟩) [] true true [] 0 hg hu hvr)
    (Frame.Run.visits_block root.run hv) x hx hfin

/-! ## Messages, operations, blocks, a history -/

private theorem foldl_credit_storage {α : Type} (f : α → Address) (v : α → U256) {code : ByteArray}
    (hsize : code.size ≠ 0) :
    ∀ (xs : List α) (s : State), s.getCode b = code →
      (xs.foldl (fun acc x => acc.addBalance (f x) (v x)) s).getCode b = code ∧
        StorageUnchanged b s (xs.foldl (fun acc x => acc.addBalance (f x) (v x)) s)
  | [], s, hc => ⟨hc, StorageUnchanged.refl b s⟩
  | x :: xs, s, hc => by
    have h1 := code_addBalance hsize hc (f x) (v x)
    have hs1 := addBalance_storageUnchanged b
      (Or.inr (by change (s.getCode b).size ≠ 0; rw [hc]; exact hsize)) (f x) (v x)
    obtain ⟨h2, hs2⟩ := foldl_credit_storage f v hsize xs _ h1
    exact ⟨h2, hs1.trans hs2⟩

/-- **A top-level message carries `P`** from its input's checkpoint to its settlement
(`topLevel_settlement_storage`, then `root_carry`). -/
theorem top_carry {input : TopLevel.Input} {run : TopLevel.Result} {code : ByteArray}
    (hsize : code.size ≠ 0) (hnd : ¬ isValidDelegation code)
    (hn : input.message.context.block.rules.stateGas = none)
    (hck : input.checkpoint.world.state.getCode b = code) (h : TopLevel.run input = .ok run)
    (hroot : ∀ root, run.execution? = some root → RootCodeAt root b code)
    (hF : ∀ root, run.execution? = some root → OwnFramesCarry b P (Frame.Run.events root.run)) :
    P (input.checkpoint.world.state.get b).storage → P ((run.settlement input).state.get b).storage := by
  have contract : HoldsContractCode input.checkpoint.world b :=
    ⟨by change (input.checkpoint.world.state.getCode b).size ≠ 0; rw [hck]; exact hsize,
      by change ¬ isValidDelegation (input.checkpoint.world.state.getCode b); rw [hck]; exact hnd⟩
  intro hp
  rcases topLevel_settlement_storage contract hn h with ⟨_, hu⟩ | ⟨root, hr, _, hu, hset⟩
  · change ((run.settlement input).state.get b).storage = (input.checkpoint.world.state.get b).storage at hu
    rw [hu]
    exact hp
  · rw [hset]
    change (root.frame.checkpoint.world.state.get b).storage =
      (input.checkpoint.world.state.get b).storage at hu
    exact (root_carry hsize (hroot root hr) (hF root hr)).2 (by rw [hu]; exact hp)

variable {A : List Address} {codeOf : Address → ByteArray}

/-- **A body operation carries `P` of a member's storage**, given the members' codes where it
starts, the guard and the frame condition on its root. -/
theorem op_carry (hm : MemberCodes A codeOf) (hb : b ∈ A) {block : BlockContext}
    {q next : Jaune.Body.InterimResult} {op : BodyOperation} {rec : Body.OperationResult}
    (hn : block.rules.stateGas = none) (hc : CodesHeld A codeOf q.state)
    (h : Body.stepRecorded block q op = .ok (rec, next))
    (hg : ∀ root, rec.execution? = some root → CodesAtRoot A codeOf root →
      MemberGuarded A codeOf root.run.visits)
    (hF : ∀ root, rec.execution? = some root → CodesAtRoot A codeOf root →
      OwnFramesCarry b P (Frame.Run.events root.run)) :
    P (q.state.get b).storage → P (next.state.get b).storage := by
  have hsize := hm.size_ne b hb
  have hnd := hm.not_designator b hb
  have hroots : ∀ root, rec.execution? = some root → CodesAtRoot A codeOf root :=
    fun root hr c hcA => stepRun_root_code (hm.size_ne c hcA) (hm.not_designator c hcA) hn (hc c hcA) h hr
  have hroot : ∀ root, rec.execution? = some root → RootCodeAt root b (codeOf b) :=
    fun root hr => hroots root hr b hb
  have hF' : ∀ root, rec.execution? = some root → OwnFramesCarry b P (Frame.Run.events root.run) :=
    fun root hr => hF root hr (hroots root hr)
  rw [stepRecorded_opAfter h]
  cases op with
  | transaction tx i =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨⟨run, bout⟩, hrun, h⟩ := Except.bind_eq_ok h
    cases h
    obtain ⟨_, prepared, hp, hentry, htop⟩ := transaction_run_input hrun
    obtain ⟨_, hb', hin, hinit⟩ := transaction_prepare_start hp
    have hck := (transaction_prepare_code hsize (hc b hb) hp).2.2
    have hpre := transaction_prepare_storageUnchanged (by rw [hc b hb]; exact hsize) hp
    rw [← hentry] at hb' hin hinit hck hpre
    have hn' : run.entry.message.context.block.rules.stateGas = none := by rw [hb']; exact hn
    obtain ⟨hset, hdel⟩ := topLevel_settlement_code_noDeletion hsize hnd hn' hin hck (hinit b) htop
      (fun root hr => root_noSelfdestruct hm (hroots root hr) (hg root hr (hroots root hr)) hb)
    have hfin := txSettledState_storageUnchanged hsize hn' hset hdel
    change P _ → P (run.state.get b).storage
    rw [← txSettledState_of_run hrun]
    intro hp0
    change ((txSettledState run).get b).storage =
      ((run.messageResult.settlement run.entry).state.get b).storage at hfin
    rw [hfin]
    exact top_carry hsize hnd hn' hck htop hroot hF' (by
      change (run.entry.checkpoint.world.state.get b).storage = (q.state.get b).storage at hpre
      rw [hpre]
      exact hp0)
  | systemCall addr d i =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨data, _, h⟩ := Except.bind_eq_ok h
    obtain ⟨sr, hr, h⟩ := Except.bind_eq_ok h
    cases h
    obtain ⟨hstate, hb', hin, _, htop⟩ := systemRun_input (Except.mapError_eq_ok_iff.mp hr)
    have hn' : sr.input.message.context.block.rules.stateGas = none := by rw [hb']; exact hn
    have hck : sr.input.checkpoint.world.state.getCode b = codeOf b := by rw [hstate]; exact hc b hb
    intro hp0
    exact top_carry hsize hnd hn' hck htop hroot hF' (by rw [hstate]; exact hp0)
  | requestCall kind addr i =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨sr, hr, h⟩ := Except.bind_eq_ok h
    cases h
    obtain ⟨hstate, hb', hin, _, htop⟩ := systemRun_input (requestCall_native hr)
    have hn' : sr.input.message.context.block.rules.stateGas = none := by rw [hb']; exact hn
    have hck : sr.input.checkpoint.world.state.getCode b = codeOf b := by rw [hstate]; exact hc b hb
    intro hp0
    exact top_carry hsize hnd hn' hck htop hroot hF' (by rw [hstate]; exact hp0)
  | withdrawals ws i =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    cases h
    have hu := (foldl_credit_storage (fun wd : Withdrawal => wd.address)
      (fun wd => wd.amount * (10 ^ 9).toU256) hsize ws q.state (hc b hb)).2
    intro hp0
    change ((processWithdrawalsState q.state ws).get b).storage = (q.state.get b).storage at hu
    change P ((processWithdrawalsState q.state ws).get b).storage
    rw [hu]
    exact hp0
  | rewards cb reward credits =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    cases h
    have h1 := code_addBalance hsize (hc b hb) cb reward.toU256
    have hs1 := addBalance_storageUnchanged b
      (Or.inr (by change (q.state.getCode b).size ≠ 0; rw [hc b hb]; exact hsize)) cb reward.toU256
    have hu := (foldl_credit_storage (fun c : Address × Nat => c.1) (fun c => c.2.toU256) hsize
      credits _ h1).2
    intro hp0
    change ((creditAll credits (q.state.addBalance cb reward.toU256)).get b).storage =
      ((q.state.addBalance cb reward.toU256).get b).storage at hu
    change P ((creditAll credits (q.state.addBalance cb reward.toU256)).get b).storage
    change ((q.state.addBalance cb reward.toU256).get b).storage = (q.state.get b).storage at hs1
    rw [hu, hs1]
    exact hp0
  | depositRequests =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h
    exact id
  | buildAccessList =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    cases h
    exact id
  | checkAccessListLimit =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h
    exact id

theorem body_carry (hm : MemberCodes A codeOf) (hb : b ∈ A) {block : BlockContext}
    {q : Jaune.Body.InterimResult} {ops : List BodyOperation} {res : Body.RecordedResult}
    (hn : block.rules.stateGas = none) (hc : CodesHeld A codeOf q.state)
    (h : Body.runRecorded block q ops = .ok res)
    (hg : ∀ root ∈ res.records.filterMap Body.OperationResult.execution?,
      CodesAtRoot A codeOf root → MemberGuarded A codeOf root.run.visits)
    (hF : ∀ root ∈ res.records.filterMap Body.OperationResult.execution?,
      CodesAtRoot A codeOf root → OwnFramesCarry b P (Frame.Run.events root.run)) :
    P (q.state.get b).storage → P (res.final.state.get b).storage := by
  induction ops generalizing q res with
  | nil =>
    cases h
    exact id
  | cons op ops ih =>
    unfold Body.runRecorded at h
    obtain ⟨⟨rec, next⟩, hstep, h⟩ := Except.bind_eq_ok h
    obtain ⟨⟨tail, endPrefix⟩, hbody, h⟩ := Except.bind_eq_ok h
    cases h
    have hhead := List.mem_cons_self (a := rec) (l := tail)
    have hg1 : ∀ root, rec.execution? = some root → CodesAtRoot A codeOf root →
        MemberGuarded A codeOf root.run.visits :=
      fun root hr => hg root (List.mem_filterMap.mpr ⟨rec, hhead, hr⟩)
    have tailOf {root : TopLevel.Execution}
        (hr : root ∈ tail.filterMap Body.OperationResult.execution?) :
        root ∈ (rec :: tail).filterMap Body.OperationResult.execution? := by
      obtain ⟨x, hx, hxr⟩ := List.mem_filterMap.mp hr
      exact List.mem_filterMap.mpr ⟨x, List.mem_cons_of_mem _ hx, hxr⟩
    have step1 := op_carry hm hb hn hc hstep hg1
      (fun root hr => hF root (List.mem_filterMap.mpr ⟨rec, hhead, hr⟩))
    have hnext := (stepRun_member_codes hm hn hc hstep hg1).1
    exact fun hp => ih (res := ⟨tail, endPrefix⟩) hnext hbody (fun root hr => hg root (tailOf hr))
      (fun root hr => hF root (tailOf hr)) (step1 hp)

theorem block_carry (hm : MemberCodes A codeOf) (hb : b ∈ A) {cfg : ChainConfig} (r : Block.Run cfg)
    (hf : HistoryFork r.fork) (hc : CodesHeld A codeOf r.parent.state)
    (hg : ∀ root ∈ r.body.executions, CodesAtRoot A codeOf root →
      MemberGuarded A codeOf root.run.visits)
    (hF : ∀ root ∈ r.body.executions, CodesAtRoot A codeOf root →
      OwnFramesCarry b P (Frame.Run.events root.run)) :
    P (r.parent.state.get b).storage → P (r.post.state.get b).storage := by
  have hb' := r.run_eq
  unfold Block.runBodyRecorded at hb'
  obtain ⟨_, _, hb'⟩ := Except.bind_eq_ok hb'
  obtain ⟨⟨records, final⟩, hbody, hb'⟩ := Except.bind_eq_ok hb'
  have hr := (Except.ok.inj hb').symm
  have hn : (initBlockContext r.fork r.parent r.block.header).rules.stateGas = none := hf
  have hstate := r.post_state
  have hg' : ∀ root ∈ r.body.executions, CodesAtRoot A codeOf root →
      MemberGuarded A codeOf root.run.visits := hg
  have hF' : ∀ root ∈ r.body.executions, CodesAtRoot A codeOf root →
      OwnFramesCarry b P (Frame.Run.events root.run) := hF
  rw [hr] at hstate hg' hF'
  rw [← hstate]
  exact body_carry (res := ⟨records, final⟩) hm hb hn hc hbody hg' hF'

private theorem isHistory_carry (hm : MemberCodes A codeOf) (hb : b ∈ A) {cfg : ChainConfig}
    {start now : BlockChain} {runs : List (Block.Run cfg)} (h : IsHistory cfg start runs now)
    (covered : ∀ r ∈ runs, HistoryFork r.fork) (k : Nat)
    (hg : ∀ i r, runs[i]? = some r → k ≤ i → ∀ root ∈ r.body.executions,
      CodesAtRoot A codeOf root → MemberGuarded A codeOf root.run.visits)
    (hF : ∀ i r, runs[i]? = some r → k ≤ i → ∀ root ∈ r.body.executions,
      CodesAtRoot A codeOf root → OwnFramesCarry b P (Frame.Run.events root.run))
    (h0 : k = 0 → CodesHeld A codeOf start.state ∧ P (start.state.get b).storage)
    (hs : ∀ i r, runs[i]? = some r → i + 1 = k →
      CodesHeld A codeOf r.post.state ∧ P (r.post.state.get b).storage) :
    (∀ i r, runs[i]? = some r → k ≤ i → P (r.post.state.get b).storage) ∧
      (k ≤ runs.length → CodesHeld A codeOf now.state ∧ P (now.state.get b).storage) := by
  induction h with
  | refl =>
    refine ⟨fun _ _ h => (by rw [List.getElem?_nil] at h; cases h), fun hk => h0 ?_⟩
    rw [List.length_nil] at hk
    omega
  | @step runs last hpre ih =>
    have lift : ∀ i r, runs[i]? = some r → (runs ++ [last])[i]? = some r := fun i r hi => by
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]
      exact hi
    have hlastIdx : (runs ++ [last])[runs.length]? = some last := by
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    have hlast := List.mem_append_right runs (List.mem_singleton_self last)
    obtain ⟨hposts, hnow⟩ := ih (fun r hr => covered r (List.mem_append_left _ hr))
      (fun i r hi hk => hg i r (lift i r hi) hk) (fun i r hi hk => hF i r (lift i r hi) hk)
      (fun i r hi hk => hs i r (lift i r hi) hk)
    have hpost : k ≤ runs.length + 1 →
        CodesHeld A codeOf last.post.state ∧ P (last.post.state.get b).storage := fun hk => by
      rcases Nat.lt_or_ge runs.length k with hlt | hle
      · exact hs runs.length last hlastIdx (by omega)
      · obtain ⟨hc, hp⟩ := hnow hle
        exact ⟨(blockRun_member_codes hm last (covered last hlast) hc
            (hg runs.length last hlastIdx hle)).1,
          block_carry hm hb last (covered last hlast) hc (hg runs.length last hlastIdx hle)
            (hF runs.length last hlastIdx hle) hp⟩
    refine ⟨fun i r hi hk => ?_,
      fun hk => hpost (by rw [List.length_append, List.length_singleton] at hk; exact hk)⟩
    rcases Nat.lt_or_ge i runs.length with hlt | hge
    · rw [List.getElem?_append_left hlt] at hi
      exact hposts i r hi hk
    · rw [List.getElem?_append_right hge] at hi
      rcases Nat.eq_or_lt_of_le hge with heq | hgt
      · rw [← heq, Nat.sub_self] at hi
        cases hi
        exact (hpost (by omega)).2
      · rw [List.getElem?_eq_none (by rw [List.length_singleton]; omega)] at hi
        cases hi

/-- **A member's storage property is carried from a seed through a history.** Under the forks
without state gas (every mainnet record Byzantium..BPO2): let the members hold their codes and `P`
hold of member `b`'s storage at the seed (the history's start, `k = 0`, or the end of block
`k - 1`); let every root of the blocks from `k` on be guarded and satisfy the frame condition
(every committed frame of `b` among its visits carries `P`). Then `P` holds of `b`'s storage at
the end of every block from `k` on, and where the history ends. -/
theorem history_storage_carry (hist : History) (hcov : hist.ForksSatisfy HistoryFork)
    (hm : MemberCodes A codeOf) (hb : b ∈ A) (k : Nat)
    (hg : ∀ i r, hist.runs[i]? = some r → k ≤ i → ∀ root ∈ r.body.executions,
      CodesAtRoot A codeOf root → MemberGuarded A codeOf root.run.visits)
    (hF : ∀ i r, hist.runs[i]? = some r → k ≤ i → ∀ root ∈ r.body.executions,
      CodesAtRoot A codeOf root → OwnFramesCarry b P (Frame.Run.events root.run))
    (h0 : k = 0 → CodesHeld A codeOf hist.start.state ∧ P (hist.start.state.get b).storage)
    (hs : ∀ i r, hist.runs[i]? = some r → i + 1 = k →
      CodesHeld A codeOf r.post.state ∧ P (r.post.state.get b).storage) :
    (∀ i r, hist.runs[i]? = some r → k ≤ i → P (r.post.state.get b).storage) ∧
      (k ≤ hist.runs.length → P (hist.now.state.get b).storage) := by
  obtain ⟨h1, h2⟩ := isHistory_carry hm hb hist.isHistory hcov k hg hF h0 hs
  exact ⟨h1, fun hk => (h2 hk).2⟩

/-- **From a seed read at the end of block `i`**: the members' codes and `P` of `b`'s storage in
`runs[i].post`, with the guard and the frame condition on the later blocks, give `P` at the end of
every later block and where the history ends. -/
theorem history_storage_carry_after (hist : History) (hcov : hist.ForksSatisfy HistoryFork)
    (hm : MemberCodes A codeOf) (hb : b ∈ A) {i : Nat} {r : Block.Run hist.cfg}
    (hr : hist.runs[i]? = some r) (hseed : CodesHeld A codeOf r.post.state)
    (hP : P (r.post.state.get b).storage)
    (hg : ∀ i' r', hist.runs[i']? = some r' → i < i' → ∀ root ∈ r'.body.executions,
      CodesAtRoot A codeOf root → MemberGuarded A codeOf root.run.visits)
    (hF : ∀ i' r', hist.runs[i']? = some r' → i < i' → ∀ root ∈ r'.body.executions,
      CodesAtRoot A codeOf root → OwnFramesCarry b P (Frame.Run.events root.run)) :
    (∀ i' r', hist.runs[i']? = some r' → i < i' → P (r'.post.state.get b).storage) ∧
      P (hist.now.state.get b).storage := by
  have hlen : i + 1 ≤ hist.runs.length := (List.getElem?_eq_some_iff.mp hr).1
  obtain ⟨h1, h2⟩ := history_storage_carry hist hcov hm hb (i + 1) (fun i' r' h hle => hg i' r' h hle)
    (fun i' r' h hle => hF i' r' h hle) (fun h => nomatch h) (fun i' r' h he => by
      cases Nat.succ.inj he
      rw [hr, Option.some.injEq] at h
      exact h ▸ ⟨hseed, hP⟩)
  exact ⟨fun i' r' h hlt => h1 i' r' h hlt, h2 hlen⟩

/-- **The USDC-shaped storage carry.** Under the forks without state gas, for a delegation-closed
set `A` whose members' frames are `OperandSafe` along their spines (`MemberOperandSafe`, the lift
certificate's operand facts), with the members' codes and `P` of member `b`'s storage at the
seed: if every frame entered fresh that runs as `b` a member's code, with a finished raw exit,
carries `P` (the frames `UsdcFrame` names), then `P` holds of `b`'s storage at the end of every
block from `k` on and where the history ends. -/
theorem history_storage_carry_of_members (hist : History) (hcov : hist.ForksSatisfy HistoryFork)
    (hm : MemberCodes A codeOf) (hb : b ∈ A) (hs : MemberOperandSafe A codeOf) (k : Nat)
    (hP : ∀ F : Frame.Run.Node, F.start.Entered → F.start.context.recipient = b →
      RunsMemberCode A codeOf F.start.context →
      ∀ x, F.exit = .ok x → Frame.rawFinished F.exit = true →
      P (F.start.state.world.state.get b).storage → P (x.state.world.state.get b).storage)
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
    (fun i r hr _ root hrt hc => hguard root (hroot i r hr root hrt) hc) (fun i r hr _ root hrt hc => ownFramesCarry_of_members hm hb hc
      (hist.executions_run_entered root (hroot i r hr root hrt)).2
      (hguard root (hroot i r hr root hrt) hc) fun F he hrec hcode _ => hP F he hrec hcode) h0 hseed
end Blanc.Chain

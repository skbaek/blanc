import Blanc.Lift.SpineHashes
import Blanc.Lift.StoreKeys
import Blanc.Lift.StepFacts
import Blanc.Chain.DoneCallFacts
import Blanc.Uniswap.V4.Proof.Interface

/-!
# World-word preservation for call-free steps and done-at-entry calls

Reusable spine-level preservation facts that do not require `code.size ≠ 0`:
1. `sfuncNoMessage` / `entriesNoMessage`: syntactic certificate check ruling out
   `.next (.message _)` operations anywhere on an entry's reachable tree.
2. `step_next_sload_eq_of_noMsg` and `step_next_world_words_of_noMsg`: non-branching `step`
   preservation without `code.size ≠ 0`.
3. `callFree_sload_eq_of_sstore_ne` and `callFree_transient_eq`: segment-level preservation when
   every strict prefix node is non-call and non-message.
4. `doneCall_storage_dichotomy`: a call that finishes at entry (`IsDoneCall`) leaves
   `world.transientStorage` unchanged and either keeps `(world.state.get a).storage` or erases it
   to `.empty` (via `State.setBalance`).
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

/-- A spine node executes a `.next (.message _)` instruction. -/
def IsMessageOp (w : Frame.Run.Node) : Prop :=
  ∃ m, w.start.context.code.getOp w.start.pc = some (.next (.message m))

/-- Decides conservatively that every path of `f` executes no `.next (.message _)`,
and stays within entries marked by `mask`. -/
def sfuncNoMessage (mask : List Bool) : SFunc → Bool
  | .next (.message _) _ => false
  | .next _ f => sfuncNoMessage mask f
  | .pcAt _ f => sfuncNoMessage mask f
  | .dest f => sfuncNoMessage mask f
  | .branch f g => sfuncNoMessage mask f && sfuncNoMessage mask g
  | .branchTo f k => sfuncNoMessage mask f && mask.getD k false
  | .jump k => mask.getD k false
  | .callNext k f => mask.getD k false && sfuncNoMessage mask f
  | .last _ => true
  | .ret => true
  | .undefined => true

/-- `mask` marks entries, closed under calls and jumps, that satisfy `sfuncNoMessage`. -/
def entriesNoMessage (fs : List SFunc) (mask : List Bool) : Bool :=
  mask.length == fs.length &&
    (List.range fs.length).all fun k => !mask.getD k false || (fs[k]?.elim false (sfuncNoMessage mask))

theorem entry_noMessage_of_mask {fs : List SFunc} {mask : List Bool} {k : Nat} {g : SFunc}
    (hent : entriesNoMessage fs mask = true) (hmk : mask.getD k false = true)
    (hg : fs[k]? = some g) : sfuncNoMessage mask g = true := by
  unfold entriesNoMessage at hent
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at hent
  have hk : k < fs.length := (List.getElem?_eq_some_iff.mp hg).1
  rcases hent.2 k hk with hfalse | hok
  · rw [hmk] at hfalse; cases hfalse
  · simp only [hg, Option.elim_some] at hok
    exact hok

theorem quietH_implies_noMessage (mask : List Bool) :
    ∀ f : SFunc, f.quietH mask = true → sfuncNoMessage mask f = true
  | .next n f, h => by
    cases n with
    | message m =>
      simp only [SFunc.quietH, OpQuietH, Bool.false_and, Bool.false_eq_true] at h
    | plain _ | push _ _ | dupn _ | swapn _ | exchange _ =>
      simp only [SFunc.quietH, Bool.and_eq_true] at h
      exact quietH_implies_noMessage mask f h.2
  | .pcAt _ f, h => quietH_implies_noMessage mask f h
  | .dest f, h => quietH_implies_noMessage mask f h
  | .branch f g, h => by
    simp only [SFunc.quietH, Bool.and_eq_true] at h
    simp only [sfuncNoMessage, Bool.and_eq_true]
    exact ⟨quietH_implies_noMessage mask f h.1, quietH_implies_noMessage mask g h.2⟩
  | .branchTo f k, h => by
    simp only [SFunc.quietH, Bool.and_eq_true] at h
    simp only [sfuncNoMessage, Bool.and_eq_true]
    exact ⟨quietH_implies_noMessage mask f h.1, h.2⟩
  | .jump _, h => h
  | .callNext k f, h => by
    simp only [SFunc.quietH, Bool.and_eq_true] at h
    simp only [sfuncNoMessage, Bool.and_eq_true]
    exact ⟨h.1, quietH_implies_noMessage mask f h.2⟩
  | .last _, _ => rfl
  | .ret, _ => rfl
  | .undefined, _ => rfl

/-- Any spine run under `sfuncNoMessage` has no `.next (.message _)` node prior to `endN`. -/
theorem SFunc.RunSpine.noMessage_spine {c : Cert} {mask : List Bool}
    {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    (hent : entriesNoMessage c.prog mask = true)
    (hs : SFunc.RunSpine c nd f endN) (hf : sfuncNoMessage mask f = true)
    (hend : ∀ mid w, endN = some mid → w ∈ Frame.Run.spine mid.run → ¬ IsMessageOp w) :
    ∀ w ∈ Frame.Run.spine nd.run, ¬ IsMessageOp w := by
  induction hs with
  | zero d hop hpn pb _ ih =>
    simp only [sfuncNoMessage, Bool.and_eq_true] at hf
    intro w hw
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
    rcases hw with rfl | hw
    · rintro ⟨m, hm⟩; rw [hop] at hm; cases hm
    · exact ih hf.1 hend w hw
  | succ d x hx hop hpn pb _ ih =>
    simp only [sfuncNoMessage, Bool.and_eq_true] at hf
    intro w hw
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
    rcases hw with rfl | hw
    · rintro ⟨m, hm⟩; rw [hop] at hm; cases hm
    · exact ih hf.2 hend w hw
  | toZero d hop hpn pb _ ih =>
    simp only [sfuncNoMessage, Bool.and_eq_true] at hf
    intro w hw
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
    rcases hw with rfl | hw
    · rintro ⟨m, hm⟩; rw [hop] at hm; cases hm
    · exact ih hf.1 hend w hw
  | toSucc d x hx hg hop hpn pb _ ih =>
    simp only [sfuncNoMessage, Bool.and_eq_true] at hf
    intro w hw
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
    rcases hw with rfl | hw
    · rintro ⟨m, hm⟩; rw [hop] at hm; cases hm
    · exact ih (entry_noMessage_of_mask hent hf.2 hg) hend w hw
  | last hop hrun hpn hex =>
    intro w hw
    rw [spine_of_parentNext_none hpn, List.mem_singleton] at hw
    rcases hw with rfl
    rintro ⟨m, hm⟩
    rw [show w.start.context.code.getOp w.start.pc = _ from hop] at hm
    cases hm
  | @next nd nx n f' endN' hAt hrun hpn hstep hs' ih =>
    cases n with
    | message m => simp only [sfuncNoMessage, Bool.false_eq_true] at hf
    | plain _ | push _ _ | dupn _ | swapn _ | exchange _ =>
      intro w hw
      rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
      rcases hw with rfl | hw
      · rintro ⟨m, hm⟩
        rw [show w.start.context.code.getOp w.start.pc = _ from hAt] at hm
        cases hm
      · exact ih hf hend w hw
  | dest hop hpn hb _ ih =>
    intro w hw
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
    rcases hw with rfl | hw
    · rintro ⟨m, hm⟩; rw [hop] at hm; cases hm
    · exact ih hf hend w hw
  | jump d hg hop hpn pb _ ih =>
    intro w hw
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
    rcases hw with rfl | hw
    · rintro ⟨m, hm⟩; rw [hop] at hm; cases hm
    · exact ih (entry_noMessage_of_mask hent hf hg) hend w hw
  | ret d hop hpn pb =>
    intro w hw
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
    rcases hw with rfl | hw
    · rintro ⟨m, hm⟩; rw [hop] at hm; cases hm
    · exact hend _ w rfl hw
  | callHalt d hg hop hpn pb _ ih =>
    simp only [sfuncNoMessage, Bool.and_eq_true] at hf
    intro w hw
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
    rcases hw with rfl | hw
    · rintro ⟨m, hm⟩; rw [hop] at hm; cases hm
    · exact ih (entry_noMessage_of_mask hent hf.1 hg) (fun _ _ hc => by cases hc) w hw
  | callRet d he hg hop hpn pb hs1 hstk hs2 ih1 ih2 =>
    simp only [sfuncNoMessage, Bool.and_eq_true] at hf
    intro w hw
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
    rcases hw with rfl | hw
    · rintro ⟨m, hm⟩; rw [hop] at hm; cases hm
    · exact ih1 (entry_noMessage_of_mask hent hf.1 hg)
        (fun _ u he => by cases he; exact ih2 hf.2 hend u) w hw
  | pcAt hAt hrun hpn hstep hpc hs' ih =>
    intro w hw
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
    rcases hw with rfl | hw
    · rintro ⟨m, hm⟩
      rw [show w.start.context.code.getOp w.start.pc = _ from hAt] at hm
      cases hm
    · exact ih hf hend w hw

private theorem plainOp_family_persistent {op : PlainOp}
    (h : PlainOp.family op = .store .persistent) : op = .sstore := by
  cases op <;> (try exact rfl) <;> cases h

private theorem plainOp_family_transient {op : PlainOp}
    (h : PlainOp.family op = .store .transient) : op = .tstore := by
  cases op <;> (try exact rfl) <;> cases h

private theorem applyStoreTouch_state_of_transient (rules : ForkRules) (recipient : Address)
    {touch : StoreTouch} {k v : U256} (hw : touch.write = some (.transient k v)) (s : Frame.State) :
    (s.applyStoreTouch rules recipient touch).world.state = s.world.state := by
  unfold Frame.State.applyStoreTouch
  rcases touch with ⟨rs, wk, nr, ra, wr⟩
  dsimp only at hw ⊢
  subst hw
  cases rs <;> cases wk <;> cases nr <;> cases ra <;> rfl

/-- Any non-branching `step` without `.next (.message _)` and without `.sstore` preserves
`world.state`; without `.tstore` it preserves `world.transientStorage`. -/
theorem step_next_world_words_of_noMsg {r : Frame.Running} {pc' : Nat} {s' : Frame.State}
    (hs : step r = .ok (.next pc' s'))
    (hnomsg : ∀ m, r.getOp ≠ some (.next (.message m))) :
    (r.getOp ≠ some (.next (.plain .sstore)) → s'.world.state = r.state.world.state) ∧
    (r.getOp ≠ some (.next (.plain .tstore)) → s'.world.transientStorage = r.state.world.transientStorage) := by
  unfold step at hs
  cases hgo : r.getOp with
  | none => rw [hgo] at hs; cases hs
  | some op =>
    rw [hgo] at hs
    cases op with
    | halt _ =>
      simp only [Except.map] at hs
      split at hs <;> cases hs
    | jump j =>
      have hj := JumpOp.runCore_wk
        (R := fun st τ => st = r.state.world.state ∧ τ = r.state.world.transientStorage)
        r.pc r.context ⟨rfl, rfl⟩ j
      have hs_eq := Except.ok.inj hs
      unfold JumpOp.run at hs_eq
      split at hs_eq
      · cases hs_eq
      · rename_i pc s he
        rw [he] at hj
        cases hs_eq
        exact ⟨fun _ => hj.1, fun _ => hj.2⟩
    | next n =>
      have hs_next := Except.ok.inj hs
      simp only [NextOp.step] at hs_next
      cases n with
      | push _ _ | dupn _ | swapn _ | exchange _ =>
        obtain ⟨hok, -⟩ := ofHalt_next hs_next
        obtain ⟨m, -, rfl⟩ := liftMachine_ok hok
        exact ⟨fun _ => rfl, fun _ => rfl⟩
      | message m =>
        exact False.elim (hnomsg m hgo)
      | plain popOp =>
        obtain ⟨hok, -⟩ := ofHalt_next hs_next
        simp only [PlainOp.run, PlainOp.runCore] at hok
        cases hfam : PlainOp.family popOp with
        | word row | shuffle row | memory row =>
          rw [hfam] at hok
          obtain ⟨m, -, rfl⟩ := liftMachine_ok hok
          exact ⟨fun _ => rfl, fun _ => rfl⟩
        | log row =>
          rw [hfam] at hok
          have hk := Frame.State.liftLog_keeps r.state (row.step r.context r.state.machine)
          change r.state.liftLog (row.step r.context r.state.machine) = .ok s' at hok
          rw [hok] at hk
          exact ⟨fun _ => by rw [hk.1], fun _ => by rw [hk.1]⟩
        | read row =>
          rw [hfam] at hok
          have hk := Frame.State.liftRead_keeps r.context.block.rules
            (row.step r.context.block.rules r.context r.state.readView) r.state
          change r.state.liftRead r.context.block.rules
            (row.step r.context.block.rules r.context r.state.readView) = .ok s' at hok
          rw [hok] at hk
          exact ⟨fun _ => by rw [hk.1], fun _ => by rw [hk.1]⟩
        | store kind =>
          cases kind with
          | persistent =>
            have hpop := plainOp_family_persistent hfam
            subst hpop
            rw [hfam] at hok
            simp only [Family.run, Frame.State.liftStore] at hok
            split at hok
            · cases hok
            · rename_i m t hm
              have hst_eq := Except.ok.inj hok
              subst hst_eq
              obtain ⟨k, v, rest, -, hstk, -, -⟩ := SstoreRow.step_ok hm
              obtain ⟨_, _, htr, -⟩ := step_sstore_world hstk ⟨r.pc, _, .inl hs_next⟩
              exact ⟨fun hns => False.elim (hns rfl), fun _ => htr⟩
          | transient =>
            have hpop := plainOp_family_transient hfam
            subst hpop
            rw [hfam] at hok
            simp only [Family.run, Frame.State.liftStore] at hok
            split at hok
            · cases hok
            · rename_i m t hm
              cases hok
              obtain ⟨k, v, _, -, -, -, -, -, htw⟩ := TstoreRow.step_ok hm
              exact ⟨fun _ => applyStoreTouch_state_of_transient _ _ (congrArg StoreTouch.write htw) _,
                fun hnt => False.elim (hnt rfl)⟩

/-- Any non-branching `step` without `.next (.message _)` preserves `(world.state.get a).storage.get k`
unless it executes `.sstore` at recipient `a` with slot key `k`, without requiring `code.size ≠ 0`. -/
theorem step_next_sload_eq_of_noMsg {r : Frame.Running} {pc' : Nat} {s' : Frame.State}
    {a : Address} {k : U256}
    (hs : step r = .ok (.next pc' s'))
    (hnomsg : ∀ m, r.getOp ≠ some (.next (.message m)))
    (hne : r.getOp = some (.next (.plain .sstore)) →
      r.context.recipient = a → r.state.stack.headD 0 ≠ k) :
    (s'.world.state.get a).storage.get k = (r.state.world.state.get a).storage.get k := by
  by_cases hss : r.getOp = some (.next (.plain .sstore))
  · unfold step at hs
    rw [hss] at hs
    dsimp only at hs
    have hs_next := Except.ok.inj hs
    simp only [NextOp.step] at hs_next
    obtain ⟨hrun, -⟩ := ofHalt_next hs_next
    simp only [PlainOp.run, PlainOp.runCore, PlainOp.family, Family.run,
      Frame.State.liftStore] at hrun
    split at hrun
    · cases hrun
    · rename_i m t ht
      have hst_eq := Except.ok.inj hrun
      subst hst_eq
      obtain ⟨key, val, rest, -, hstk, -, -⟩ := SstoreRow.step_ok ht
      have hstk' : r.state.stack = key :: val :: rest := hstk
      obtain ⟨_, _, _, _, hsl_ne, hsl_other, _⟩ :=
        step_sstore_world hstk' ⟨r.pc, _, .inl hs_next⟩
      by_cases ha : r.context.recipient = a
      · subst ha
        refine hsl_ne k fun eq => ?_
        exact hne hss rfl (by rw [hstk', List.headD_cons]; exact eq.symm)
      · rw [hsl_other a (Ne.symm ha)]
  · rw [(step_next_world_words_of_noMsg hs hnomsg).1 hss]

private theorem parentNext_quiet_words {nd nx : Frame.Run.Node}
    (hpn : nd.parentNext = some nx)
    (hns : nd.start.context.code.getOp nd.start.pc ≠ some (.next (.plain .sstore)))
    (hnt : nd.start.context.code.getOp nd.start.pc ≠ some (.next (.plain .tstore)))
    (hnomsg : ∀ m, nd.start.context.code.getOp nd.start.pc ≠ some (.next (.message m))) :
    nx.start.state.world.state = nd.start.state.world.state ∧
    nx.start.state.world.transientStorage = nd.start.state.world.transientStorage := by
  rcases nd with ⟨r, ex, run⟩
  cases run with
  | next hst _ =>
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at hpn
    subst nx
    have hw := step_next_world_words_of_noMsg hst hnomsg
    exact ⟨hw.1 hns, hw.2 hnt⟩
  | callDone hs _ _ _ =>
    exfalso
    unfold step at hs
    cases hgo : r.getOp with
    | none => rw [hgo] at hs; cases hs
    | some op =>
      rw [hgo] at hs
      cases op with
      | halt _ =>
        simp only [Except.map] at hs
        split at hs <;> cases hs
      | jump j =>
        have hs' := Except.ok.inj hs
        unfold Step.ofJump at hs'
        split at hs' <;> cases hs'
      | next n =>
        cases n with
        | message m => exact hnomsg m hgo
        | plain _ | push _ _ | dupn _ | swapn _ | exchange _ =>
          have hs' := Except.ok.inj hs
          dsimp only [NextOp.step] at hs'
          unfold Step.ofHalt at hs'
          split at hs' <;> cases hs'
  | callRan hs _ _ _ _ =>
    exfalso
    unfold step at hs
    cases hgo : r.getOp with
    | none => rw [hgo] at hs; cases hs
    | some op =>
      rw [hgo] at hs
      cases op with
      | halt _ =>
        simp only [Except.map] at hs
        split at hs <;> cases hs
      | jump j =>
        have hs' := Except.ok.inj hs
        unfold Step.ofJump at hs'
        split at hs' <;> cases hs'
      | next n =>
        cases n with
        | message m => exact hnomsg m hgo
        | plain _ | push _ _ | dupn _ | swapn _ | exchange _ =>
          have hs' := Except.ok.inj hs
          dsimp only [NextOp.step] at hs'
          unfold Step.ofHalt at hs'
          split at hs' <;> cases hs'
  | halt | callDoneEnd | callRanEnd => cases hpn

private theorem quietH_runSpine_words_aux {c : Cert} {mask : List Bool}
    (hm_ent : entriesQuietH c.prog mask = true) :
    ∀ {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node},
      SFunc.RunSpine c nd f endN → f.quietH mask = true →
      ∀ mid, endN = some mid →
        mid.start.state.world.state = nd.start.state.world.state ∧
        mid.start.state.world.transientStorage = nd.start.state.world.transientStorage := by
  intro nd f endN hs hf mid hmid
  induction hs generalizing mid with
  | zero d hop hpn pb _ ih =>
    simp only [SFunc.quietH, Bool.and_eq_true] at hf
    have hw := parentNext_quiet_words hpn
      (by rw [hop]; intro h; cases h) (by rw [hop]; intro h; cases h) (by rw [hop]; intro m h; cases h)
    have ih' := ih hf.1 _ hmid
    exact ⟨ih'.1.trans hw.1, ih'.2.trans hw.2⟩
  | succ d x hx hop hpn pb _ ih =>
    simp only [SFunc.quietH, Bool.and_eq_true] at hf
    have hw := parentNext_quiet_words hpn
      (by rw [hop]; intro h; cases h) (by rw [hop]; intro h; cases h) (by rw [hop]; intro m h; cases h)
    have ih' := ih hf.2 _ hmid
    exact ⟨ih'.1.trans hw.1, ih'.2.trans hw.2⟩
  | toZero d hop hpn pb _ ih =>
    simp only [SFunc.quietH, Bool.and_eq_true] at hf
    have hw := parentNext_quiet_words hpn
      (by rw [hop]; intro h; cases h) (by rw [hop]; intro h; cases h) (by rw [hop]; intro m h; cases h)
    have ih' := ih hf.1 _ hmid
    exact ⟨ih'.1.trans hw.1, ih'.2.trans hw.2⟩
  | toSucc d x hx hg hop hpn pb _ ih =>
    simp only [SFunc.quietH, Bool.and_eq_true] at hf
    have hw := parentNext_quiet_words hpn
      (by rw [hop]; intro h; cases h) (by rw [hop]; intro h; cases h) (by rw [hop]; intro m h; cases h)
    have ih' := ih (entry_quietH_of_mask hm_ent hf.2 hg) _ hmid
    exact ⟨ih'.1.trans hw.1, ih'.2.trans hw.2⟩
  | last => cases hmid
  | @next nd nx n f' endN' hAt hrun hpn hstep hs' ih =>
    simp only [SFunc.quietH, Bool.and_eq_true] at hf
    have hns : nd.start.context.code.getOp nd.start.pc ≠ some (.next (.plain .sstore)) := by
      intro h; rw [show nd.start.context.code.getOp nd.start.pc = some (.next n) from hAt] at h
      cases h; simp only [OpQuietH] at hf; cases hf.1
    have hnt : nd.start.context.code.getOp nd.start.pc ≠ some (.next (.plain .tstore)) := by
      intro h; rw [show nd.start.context.code.getOp nd.start.pc = some (.next n) from hAt] at h
      cases h; simp only [OpQuietH] at hf; cases hf.1
    have hnomsg : ∀ m, nd.start.context.code.getOp nd.start.pc ≠ some (.next (.message m)) := by
      intro m h; rw [show nd.start.context.code.getOp nd.start.pc = some (.next n) from hAt] at h
      cases h; simp only [OpQuietH] at hf; cases hf.1
    have hw := parentNext_quiet_words hpn hns hnt hnomsg
    have ih' := ih hf.2 _ hmid
    exact ⟨ih'.1.trans hw.1, ih'.2.trans hw.2⟩
  | dest hop hpn hb _ ih =>
    have hw := parentNext_quiet_words hpn
      (by rw [hop]; intro h; cases h) (by rw [hop]; intro h; cases h) (by rw [hop]; intro m h; cases h)
    have ih' := ih hf _ hmid
    exact ⟨ih'.1.trans hw.1, ih'.2.trans hw.2⟩
  | jump d hg hop hpn pb _ ih =>
    have hw := parentNext_quiet_words hpn
      (by rw [hop]; intro h; cases h) (by rw [hop]; intro h; cases h) (by rw [hop]; intro m h; cases h)
    have ih' := ih (entry_quietH_of_mask hm_ent hf hg) _ hmid
    exact ⟨ih'.1.trans hw.1, ih'.2.trans hw.2⟩
  | ret d hop hpn pb =>
    obtain ⟨rfl⟩ := Option.some.inj hmid
    exact parentNext_quiet_words hpn
      (by rw [hop]; intro h; cases h) (by rw [hop]; intro h; cases h) (by rw [hop]; intro m h; cases h)
  | callHalt => cases hmid
  | callRet d he hg hop hpn pb hs1 hstk hs2 ih1 ih2 =>
    simp only [SFunc.quietH, Bool.and_eq_true] at hf
    have hw := parentNext_quiet_words hpn
      (by rw [hop]; intro h; cases h) (by rw [hop]; intro h; cases h) (by rw [hop]; intro m h; cases h)
    have ih1' := ih1 (entry_quietH_of_mask hm_ent hf.1 hg) _ rfl
    have ih2' := ih2 hf.2 _ hmid
    exact ⟨ih2'.1.trans (ih1'.1.trans hw.1), ih2'.2.trans (ih1'.2.trans hw.2)⟩
  | pcAt hAt hrun hpn hstep hpc hs' ih =>
    have hpc_eq : _ = some (Op.next (.plain .pc)) := hAt
    have hw := parentNext_quiet_words hpn
      (by rw [hpc_eq]; intro h; cases h)
      (by rw [hpc_eq]; intro h; cases h)
      (by rw [hpc_eq]; intro m h; cases h)
    have ih' := ih hf mid hmid
    exact ⟨ih'.1.trans hw.1, ih'.2.trans hw.2⟩

/-- Any `SFunc.RunSpine` whose function tree and transitive entries satisfy `quietH` preserves
`world.state` and `world.transientStorage` up to `mid`. -/
theorem quietH_runSpine_words {c : Cert} {mask : List Bool}
    {nd mid : Frame.Run.Node} {f : SFunc}
    (hm_ent : entriesQuietH c.prog mask = true)
    (hf : f.quietH mask = true)
    (hs : SFunc.RunSpine c nd f (some mid)) :
    mid.start.state.world.state = nd.start.state.world.state ∧
    mid.start.state.world.transientStorage = nd.start.state.world.transientStorage :=
  quietH_runSpine_words_aux hm_ent hs hf mid rfl

private theorem mem_spine_length_le :
    ∀ {r : Frame.Running} {ex : Except Fault Frame.Exit} (t : Frame.Run r (.exit ex))
      {m : Frame.Run.Node}, m ∈ Frame.Run.spine t →
      (Frame.Run.spine m.run).length ≤ (Frame.Run.spine t).length
  | _, _, .halt _, _, hm => by
    simp only [Frame.Run.spine, List.mem_singleton] at hm
    subst hm; exact Nat.le_refl _
  | _, _, .callDoneEnd _ _ _, _, hm => by
    simp only [Frame.Run.spine, List.mem_singleton] at hm
    subst hm; exact Nat.le_refl _
  | _, _, .callRanEnd _ _ _ _, _, hm => by
    simp only [Frame.Run.spine, List.mem_singleton] at hm
    subst hm; exact Nat.le_refl _
  | _, _, .next _ rest, _, hm => by
    simp only [Frame.Run.spine, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact Nat.le_refl _
    · simp only [Frame.Run.spine, List.length_cons]
      exact Nat.le_succ_of_le (mem_spine_length_le rest hm)
  | _, _, .callDone _ _ _ rest, _, hm => by
    simp only [Frame.Run.spine, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact Nat.le_refl _
    · simp only [Frame.Run.spine, List.length_cons]
      exact Nat.le_succ_of_le (mem_spine_length_le rest hm)
  | _, _, .callRan _ _ _ _ rest, _, hm => by
    simp only [Frame.Run.spine, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact Nat.le_refl _
    · simp only [Frame.Run.spine, List.length_cons]
      exact Nat.le_succ_of_le (mem_spine_length_le rest hm)

private theorem segNodes_cons_of_pn {n nx m : Frame.Run.Node}
    (hpn : n.parentNext = some nx) (hm : m ∈ Frame.Run.spine nx.run) :
    Blanc.V4.Proof.segNodes n m = n :: Blanc.V4.Proof.segNodes nx m := by
  have hlen : (Frame.Run.spine m.run).length ≤ (Frame.Run.spine nx.run).length :=
    mem_spine_length_le nx.run hm
  unfold Blanc.V4.Proof.segNodes
  rw [spine_of_parentNext_some hpn, List.length_cons,
    show (Frame.Run.spine nx.run).length + 1 - (Frame.Run.spine m.run).length + 1 =
      ((Frame.Run.spine nx.run).length - (Frame.Run.spine m.run).length + 1) + 1 by omega,
    List.take_succ_cons]

private theorem callFree_sload_aux :
    ∀ len (n m : Frame.Run.Node) {a : Address} {k : U256},
      (Frame.Run.spine n.run).length ≤ len →
      m ∈ Frame.Run.spine n.run →
      (∀ x ∈ Blanc.V4.Proof.segNodes n m, x ≠ m → IsCallNode x = false) →
      (∀ x ∈ Blanc.V4.Proof.segNodes n m, x ≠ m → ¬ IsMessageOp x) →
      (∀ x ∈ Blanc.V4.Proof.segNodes n m, x ≠ m → IsSStoreNode x → SStoreKey x ≠ k) →
      (m.start.state.world.state.get a).storage.get k =
        (n.start.state.world.state.get a).storage.get k
  | 0, n, m, _, _, hl, hm, _, _, _ => by
    rw [Nat.le_zero, List.length_eq_zero_iff] at hl
    rw [hl] at hm; cases hm
  | len + 1, n, m, a, k, hl, hm, hnocall, hnomsg, hnos => by
    by_cases hmn : m = n
    · subst hmn; rfl
    · have hne_nm : n ≠ m := Ne.symm hmn
      cases hpn : n.parentNext with
      | none =>
        rw [spine_of_parentNext_none hpn, List.mem_singleton] at hm
        exact absurd hm hmn
      | some nx =>
        have hmx : m ∈ Frame.Run.spine nx.run := by
          rw [spine_of_parentNext_some hpn] at hm
          exact (List.mem_cons.mp hm).resolve_left hmn
        have hn_seg : n ∈ Blanc.V4.Proof.segNodes n m := by
          rw [segNodes_cons_of_pn hpn hmx]
          exact List.mem_cons_self
        have hnc : IsCallNode n = false := hnocall n hn_seg hne_nm
        have hnm : ¬ IsMessageOp n := hnomsg n hn_seg hne_nm
        have hstep : (nx.start.state.world.state.get a).storage.get k =
            (n.start.state.world.state.get a).storage.get k := by
          rcases n with ⟨st, ex, run⟩
          cases run with
          | next hst_step rest =>
            rename_i pcNext stNext
            simp only [Frame.Run.Node.parentNext, Option.some.injEq] at hpn
            subst hpn
            refine step_next_sload_eq_of_noMsg hst_step (fun msg hm_eq => hnm ⟨msg, hm_eq⟩)
              fun hgo _ => ?_
            have his : IsSStoreNode ⟨st, ex, .next hst_step rest⟩ :=
              ⟨by change st.context.code.getOp st.pc = _; exact hgo, pcNext, stNext, rfl⟩
            exact hnos ⟨st, ex, .next hst_step rest⟩ hn_seg hne_nm his
          | halt => cases hpn
          | callDone | callRan =>
            simp only [IsCallNode, Frame.Run.Node.head, Frame.Run.Head.spawned?,
              Option.isSome_some, Bool.true_eq_false] at hnc
          | callDoneEnd | callRanEnd => cases hpn
        have hseg_tail : ∀ x ∈ Blanc.V4.Proof.segNodes nx m, x ∈ Blanc.V4.Proof.segNodes n m := by
          intro x hx
          rw [segNodes_cons_of_pn hpn hmx]
          exact List.mem_cons_of_mem _ hx
        have ih := callFree_sload_aux len nx m (a := a) (k := k)
          (by rw [spine_of_parentNext_some hpn, List.length_cons] at hl; omega)
          hmx (fun x hx => hnocall x (hseg_tail x hx))
          (fun x hx => hnomsg x (hseg_tail x hx)) (fun x hx => hnos x (hseg_tail x hx))
        exact ih.trans hstep

/-- Call-free segment `sload` preservation without requiring `code.size ≠ 0`. -/
theorem callFree_sload_eq_of_sstore_ne {n m : Frame.Run.Node} {a : Address} {k : U256}
    (hm : m ∈ Frame.Run.spine n.run)
    (hnocall : ∀ x ∈ Blanc.V4.Proof.segNodes n m, x ≠ m → IsCallNode x = false)
    (hnomsg : ∀ x ∈ Blanc.V4.Proof.segNodes n m, x ≠ m → ¬ IsMessageOp x)
    (hnos : ∀ x ∈ Blanc.V4.Proof.segNodes n m, x ≠ m → IsSStoreNode x → SStoreKey x ≠ k) :
    (m.start.state.world.state.get a).storage.get k =
      (n.start.state.world.state.get a).storage.get k :=
  callFree_sload_aux _ n m (Nat.le_refl _) hm hnocall hnomsg hnos

private theorem callFree_tload_aux :
    ∀ len (n m : Frame.Run.Node),
      (Frame.Run.spine n.run).length ≤ len →
      m ∈ Frame.Run.spine n.run →
      (∀ x ∈ Blanc.V4.Proof.segNodes n m, x ≠ m → IsCallNode x = false) →
      (∀ x ∈ Blanc.V4.Proof.segNodes n m, x ≠ m → ¬ IsMessageOp x) →
      (∀ x ∈ Blanc.V4.Proof.segNodes n m, x ≠ m → ¬ IsTStoreNode x) →
      m.start.state.world.transientStorage = n.start.state.world.transientStorage
  | 0, n, m, hl, hm, _, _, _ => by
    rw [Nat.le_zero, List.length_eq_zero_iff] at hl
    rw [hl] at hm; cases hm
  | len + 1, n, m, hl, hm, hnocall, hnomsg, hnot => by
    by_cases hmn : m = n
    · subst hmn; rfl
    · have hne_nm : n ≠ m := Ne.symm hmn
      cases hpn : n.parentNext with
      | none =>
        rw [spine_of_parentNext_none hpn, List.mem_singleton] at hm
        exact absurd hm hmn
      | some nx =>
        have hmx : m ∈ Frame.Run.spine nx.run := by
          rw [spine_of_parentNext_some hpn] at hm
          exact (List.mem_cons.mp hm).resolve_left hmn
        have hn_seg : n ∈ Blanc.V4.Proof.segNodes n m := by
          rw [segNodes_cons_of_pn hpn hmx]
          exact List.mem_cons_self
        have hnc : IsCallNode n = false := hnocall n hn_seg hne_nm
        have hnm : ¬ IsMessageOp n := hnomsg n hn_seg hne_nm
        have hnt : ¬ IsTStoreNode n := hnot n hn_seg hne_nm
        have hstep : nx.start.state.world.transientStorage = n.start.state.world.transientStorage := by
          rcases n with ⟨st, ex, run⟩
          cases run with
          | next hst_step rest =>
            simp only [Frame.Run.Node.parentNext, Option.some.injEq] at hpn
            subst hpn
            exact (step_next_world_words_of_noMsg hst_step (fun msg hm_eq => hnm ⟨msg, hm_eq⟩)).2 hnt
          | halt => cases hpn
          | callDone | callRan =>
            simp only [IsCallNode, Frame.Run.Node.head, Frame.Run.Head.spawned?,
              Option.isSome_some, Bool.true_eq_false] at hnc
          | callDoneEnd | callRanEnd => cases hpn
        have hseg_tail : ∀ x ∈ Blanc.V4.Proof.segNodes nx m, x ∈ Blanc.V4.Proof.segNodes n m := by
          intro x hx
          rw [segNodes_cons_of_pn hpn hmx]
          exact List.mem_cons_of_mem _ hx
        have ih := callFree_tload_aux len nx m
          (by rw [spine_of_parentNext_some hpn, List.length_cons] at hl; omega)
          hmx (fun x hx => hnocall x (hseg_tail x hx))
          (fun x hx => hnomsg x (hseg_tail x hx)) (fun x hx => hnot x (hseg_tail x hx))
        exact ih.trans hstep

/-- Call-free, `TSTORE`-free segment preservation of `transientStorage` without `code.size ≠ 0`. -/
theorem callFree_transient_eq {n m : Frame.Run.Node}
    (hm : m ∈ Frame.Run.spine n.run)
    (hnocall : ∀ x ∈ Blanc.V4.Proof.segNodes n m, x ≠ m → IsCallNode x = false)
    (hnomsg : ∀ x ∈ Blanc.V4.Proof.segNodes n m, x ≠ m → ¬ IsMessageOp x)
    (hnot : ∀ x ∈ Blanc.V4.Proof.segNodes n m, x ≠ m → ¬ IsTStoreNode x) :
    m.start.state.world.transientStorage = n.start.state.world.transientStorage :=
  callFree_tload_aux _ n m (Nat.le_refl _) hm hnocall hnomsg hnot

private theorem world_subtractBalance_storage_or (w w' : World) (b a : Address) (v : U256)
    (h : w.subtractBalance b v = some w') :
    w'.transientStorage = w.transientStorage ∧
      ((w'.state.get a).storage = (w.state.get a).storage ∨ (w'.state.get a).storage = .empty) := by
  unfold World.subtractBalance at h
  simp only [bind, Option.bind] at h
  cases hs : w.state.subtractBalance b v with
  | none => rw [hs] at h; cases h
  | some st' =>
    rw [hs] at h
    obtain ⟨rfl⟩ := Option.some.inj h
    obtain ⟨-, rfl⟩ := State.of_subtractBalance hs
    refine ⟨rfl, ?_⟩
    change ((w.state.setBalance b _).get a).storage = (w.state.get a).storage ∨
      ((w.state.setBalance b _).get a).storage = .empty
    rw [State.setBalance_get_storage]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl

private theorem world_addBalance_storage_or (w : World) (b a : Address) (v : U256) :
    (w.addBalance b v).transientStorage = w.transientStorage ∧
      (((w.addBalance b v).state.get a).storage = (w.state.get a).storage ∨
        ((w.addBalance b v).state.get a).storage = .empty) := by
  unfold World.addBalance World.clearStorageWritesIfEmpty State.addBalance
  refine ⟨rfl, ?_⟩
  change ((w.state.setBalance b _).get a).storage = (w.state.get a).storage ∨
    ((w.state.setBalance b _).get a).storage = .empty
  rw [State.setBalance_get_storage]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

private theorem runPrecompile_settle_world {f : Frame} {w0 w : World} {addr : Address}
    {out : Bytes} {gas : Nat} {meters : StateGasMeter} {sub : Substate} {trail : Trail}
    (hk : f.message.kind = .call)
    (h : (runPrecompile (Frame.entered f f.startState w0) addr >>= settle f) =
      .ok (.success out gas meters w sub trail)) :
    w = w0 := by
  unfold runPrecompile Frame.Exit.ofPrecompileResult at h
  dsimp only [bind, Except.bind] at h
  cases hp : Precompile.run (Frame.entered f f.startState w0).precompileInput addr with
  | error reason =>
    rw [hp] at h
    cases reason with
    | revert | halt _ => simp only [settle, Except.ok.injEq, reduceCtorEq] at h
    | crypto _ | internal _ => simp only [reduceCtorEq] at h
  | ok p =>
    rw [hp] at h
    simp only [settle, hk, Frame.State.recordTouch, Frame.entered,
      Frame.Result.ofSuccess, Except.ok.injEq, Frame.Result.success.injEq] at h
    exact h.2.2.2.1.symm

private theorem enter_done_world_dichotomy {f : Frame} {res : Frame.Result} {a : Address}
    (hk : f.message.kind = .call) (he : enter f = .done (.ok res)) :
    (afterWorld f.checkpoint res).transientStorage = f.checkpoint.world.transientStorage ∧
      (((afterWorld f.checkpoint res).state.get a).storage = (f.checkpoint.world.state.get a).storage ∨
        ((afterWorld f.checkpoint res).state.get a).storage = .empty) := by
  cases res with
  | revert | halt => exact ⟨rfl, Or.inl rfl⟩
  | success out gas meters w sub trail =>
    unfold enter enterWith at he
    dsimp only at he
    cases ht : f.message.transfer f.enteredWorld with
    | error fault => rw [ht] at he; cases he
    | ok w0 =>
      rw [ht] at he
      cases hc : f.message.codeAddress with
      | none => rw [hc] at he; cases he
      | some addr =>
        rw [hc] at he
        dsimp only at he
        by_cases hpc : (!f.message.disablePrecompiles &&
            f.message.context.block.rules.isPrecompile addr) = true
        · rw [ite_eq_left hpc] at he
          have hw_eq := runPrecompile_settle_world hk (Frame.Entry.done.inj he)
          have hew : f.enteredWorld = f.checkpoint.world := by
            unfold Frame.enteredWorld; rw [hk]
          rw [hew] at ht
          have htr : w0.transientStorage = f.checkpoint.world.transientStorage ∧
              ((w0.state.get a).storage = (f.checkpoint.world.state.get a).storage ∨
                (w0.state.get a).storage = .empty) := by
            unfold Message.transfer at ht
            split at ht
            · cases hs : f.checkpoint.world.subtractBalance f.message.context.caller f.message.context.value with
              | none => rw [hs] at ht; cases ht
              | some w1 =>
                rw [hs] at ht
                obtain ⟨rfl⟩ := Except.ok.inj ht
                obtain ⟨ht1, hs1⟩ := world_subtractBalance_storage_or _ _ f.message.context.caller a _ hs
                obtain ⟨ht2, hs2⟩ := world_addBalance_storage_or w1 f.message.context.recipient a f.message.context.value
                refine ⟨ht2.trans ht1, ?_⟩
                rcases hs2 with hs2 | hs2
                · rcases hs1 with hs1 | hs1
                  · exact Or.inl (hs2.trans hs1)
                  · exact Or.inr (hs2.trans hs1)
                · exact Or.inr hs2
            · obtain ⟨rfl⟩ := Except.ok.inj ht
              exact ⟨rfl, Or.inl rfl⟩
          unfold afterWorld
          rw [hw_eq]
          exact htr
        · rw [ite_eq_right hpc] at he; cases he

private theorem spawn_enter_call_kind {r : Frame.Running} {child : Frame} {p : Pending}
    {pc : Nat} {res : Frame.Result} (hs : step r = .ok (.spawn child p pc))
    (he : enter child = .done (.ok res)) : child.message.kind = .call := by
  cases hk : child.message.kind with
  | call => rfl
  | create =>
    have ha := (step_spawn_kindCoherent hs).mp hk
    unfold enter enterWith at he
    dsimp only at he
    rw [ha] at he
    split at he <;> cases he

/-- Resuming from a call that finished at entry (`IsDoneCall`) preserves `transientStorage` and
either keeps `(world.state.get a).storage` or erases it to `.empty`, without `code.size ≠ 0`. -/
theorem doneCall_storage_dichotomy {n nx : Frame.Run.Node} {a : Address}
    (hd : IsDoneCall n = true) (hpn : n.parentNext = some nx) :
    nx.start.state.world.transientStorage = n.start.state.world.transientStorage ∧
      ((nx.start.state.world.state.get a).storage = (n.start.state.world.state.get a).storage ∨
        (nx.start.state.world.state.get a).storage = .empty) := by
  rcases n with ⟨r, out, run⟩
  cases run with
  | callDone hs he hres rest =>
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at hpn
    subst nx
    obtain ⟨res, rfl, hworld⟩ := resumeCaller_ok_world hres
    have hk := spawn_enter_call_kind hs he
    obtain ⟨htc, hsc⟩ := spawn_checkpoint_accounts hs
    obtain ⟨htd, hsd⟩ := enter_done_world_dichotomy hk he
    rw [hworld]
    refine ⟨htd.trans htc, ?_⟩
    rcases hsd with hsd | hsd
    · exact Or.inl (hsd.trans (hsc a).1)
    · exact Or.inr hsd
  | halt | next | callRan | callDoneEnd | callRanEnd =>
    simp only [IsDoneCall, Frame.Run.Node.head, reduceCtorEq] at hd

end Blanc.Lift.UniswapV4.PoolManager

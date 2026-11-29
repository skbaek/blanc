import Blanc.Chain.DoneCallFacts
import Blanc.Lift.SpineOps
import Blanc.Lift.SpineHashes

/-! # Persistent storage between external calls on a frame's execution spine -/

namespace Blanc.Lift

open Jaune Blanc.Chain

private theorem plainOp_family_persistent {op : PlainOp} (h : PlainOp.family op = .store .persistent) :
    op = .sstore := by
  cases op <;> simp only [PlainOp.family, reduceCtorEq, Family.store.injEq] at h ⊢

private theorem applyStoreTouch_state_of_transient (rules : ForkRules) (recipient : Address)
    {touch : StoreTouch} {k v : U256} (hw : touch.write = some (.transient k v)) (s : Frame.State) :
    (s.applyStoreTouch rules recipient touch).world.state = s.world.state := by
  unfold Frame.State.applyStoreTouch
  rcases touch with ⟨rs, wk, nr, ra, wr⟩
  dsimp only at hw ⊢
  subst hw
  cases rs <;> cases wk <;> cases nr <;> cases ra <;> rfl

private theorem sloadCodeRel_nonce (a : Address) (k val : U256) (ctx : CallContext) :
    NonceClosed (fun st _ => (st.get a).storage.get k = val ∧ (st.get a).code.size ≠ 0) ctx where
  nonce _ st τ h := by
    by_cases hb : ctx.recipient = a
    · subst hb
      unfold State.incrementNonce
      rw [State.get_writeAccount_erase_self _ _ _ h.2]
      exact h
    · unfold State.incrementNonce
      rw [State.get_writeAccount_ne _ _ hb _]
      exact h

private theorem sstore_world_state (rules : ForkRules) (recipient : Address)
    {touch : StoreTouch} {k v : U256} (hw : touch.write = some (.storage k v)) (s : Frame.State) :
    (s.applyStoreTouch rules recipient touch).world.state =
      s.world.state.setStorageValue recipient k v := by
  unfold Frame.State.applyStoreTouch
  rcases touch with ⟨rs, wk, nr, ra, wr⟩
  dsimp only at hw ⊢
  subst hw
  cases rs <;> cases wk <;> cases nr <;> cases ra <;> rfl

/-- A straight step keeps a storage word outside its writes. For a CALL-family message,
the result also holds when the storage account has empty code. -/
theorem next_sload_eq {r : Frame.Running} {pc' : Nat} {s' : Frame.State}
    {a : Address} {k : U256}
    (message : (r.state.world.state.get a).code.size ≠ 0 ∨ ∀ op,
      r.getOp = some (.next (.message op)) → op ∈ [MessageOp.call, .staticcall])
    (hs : step r = .ok (.next pc' s'))
    (hne : r.context.code.getOp r.pc = some (.next (.plain .sstore)) →
      r.context.recipient = a → r.state.stack.headD 0 ≠ k) :
    (s'.world.state.get a).storage.get k = (r.state.world.state.get a).storage.get k := by
  by_cases hss : r.getOp = some (.next (.plain .sstore))
  · unfold step at hs
    rw [hss] at hs
    dsimp only at hs
    have hs_next := Except.ok.inj hs
    simp only [NextOp.step] at hs_next
    obtain ⟨hrun, -⟩ := ofHalt_next hs_next
    simp only [PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step,
      Frame.State.liftStore] at hrun
    split at hrun
    · cases hrun
    · rename_i m t ht
      have hst_eq := Except.ok.inj hrun
      subst hst_eq
      obtain ⟨key, val, rest, -, hstk, -, -, -, -, -, -, htw⟩ := SstoreRow.step_ok ht
      rw [sstore_world_state _ _ (by rw [htw])]
      by_cases ha : r.context.recipient = a
      · subst ha
        rw [State.setStorageValue_get_self]
        have hne_key : k ≠ key := Ne.symm (by
          change r.state.machine.stack = key :: val :: rest at hstk
          have hhead := hne hss rfl
          change r.state.machine.stack.headD 0 ≠ k at hhead
          rw [hstk, List.headD_cons] at hhead
          exact hhead)
        dsimp only
        rw [Storage.get_set_ne _ hne_key.symm]
        rfl
      · rw [State.setStorageValue_get_ne _ ha]
        rfl
  · unfold step at hs
    cases hgo : r.getOp with
    | none => rw [hgo] at hs; cases hs
    | some op =>
      rw [hgo] at hs
      cases op with
      | halt l =>
        simp only [Except.map] at hs
        split at hs <;> cases hs
      | jump j =>
        have hj := JumpOp.runCore_wk
          (R := fun st _ => (st.get a).storage.get k = (r.state.world.state.get a).storage.get k)
          r.pc r.context rfl j
        have hs_eq := Except.ok.inj hs
        unfold JumpOp.step at hs_eq
        split at hs_eq
        · cases hs_eq
        · rename_i pc s he
          rw [he] at hj
          cases hs_eq
          exact hj
      | next n =>
        have hs_next := Except.ok.inj hs
        simp only [NextOp.step] at hs_next
        cases n with
        | push xs hb =>
          obtain ⟨hok, -⟩ := ofHalt_next hs_next
          obtain ⟨m, -, rfl⟩ := liftMachine_ok hok
          rfl
        | dupn imm =>
          obtain ⟨hok, -⟩ := ofHalt_next hs_next
          obtain ⟨m, -, rfl⟩ := liftMachine_ok hok
          rfl
        | swapn imm =>
          obtain ⟨hok, -⟩ := ofHalt_next hs_next
          obtain ⟨m, -, rfl⟩ := liftMachine_ok hok
          rfl
        | exchange imm =>
          obtain ⟨hok, -⟩ := ofHalt_next hs_next
          obtain ⟨m, -, rfl⟩ := liftMachine_ok hok
          rfl
        | message m =>
          rcases message with hcode | calls
          · have hm := MessageOp.step_wkn r.context
              (sloadCodeRel_nonce a k ((r.state.world.state.get a).storage.get k) r.context)
              r.state ⟨rfl, hcode⟩ m
            have result := MessageOp.Outcome.toStep_wk (pc := r.pc + (NextOp.message m).size) hm
            dsimp only at hs_next
            rw [hs_next] at result
            exact result.1
          · let R : State → TransientStorage → Prop := fun st _ => (st.get a).storage.get k = (r.state.world.state.get a).storage.get k
            have here : WK R r.state := rfl
            have hm : OutcomeWK R (MessageOp.step r.context r.state m) := by
              rcases List.mem_cons.mp (calls m hgo) with rfl | later
              · exact call_open_wk _ _ here
              · cases List.mem_singleton.mp later
                exact staticcall_open_wk _ _ here
            have result := MessageOp.Outcome.toStep_wk (pc := r.pc + (NextOp.message m).size) hm
            dsimp only at hs_next
            rw [hs_next] at result
            exact result
        | plain op =>
          have hop : op ≠ .sstore := fun he => hss (by rw [hgo, he])
          obtain ⟨hok, -⟩ := ofHalt_next hs_next
          simp only [PlainOp.step, PlainOp.stepCore] at hok
          cases hfam : PlainOp.family op with
          | word row =>
            rw [hfam] at hok; obtain ⟨m, -, rfl⟩ := liftMachine_ok hok; rfl
          | shuffle row =>
            rw [hfam] at hok; obtain ⟨m, -, rfl⟩ := liftMachine_ok hok; rfl
          | memory row =>
            rw [hfam] at hok; obtain ⟨m, -, rfl⟩ := liftMachine_ok hok; rfl
          | log row =>
            rw [hfam] at hok
            have hk := Frame.State.liftLog_keeps r.state (row.step r.context r.state.machine)
            change r.state.liftLog (row.step r.context r.state.machine) = .ok s' at hok
            rw [hok] at hk
            rw [hk.1]
          | read row =>
            rw [hfam] at hok
            have hk := Frame.State.liftRead_keeps r.context.block.rules
              (row.step r.context.block.rules r.context r.state.readView) r.state
            change r.state.liftRead r.context.block.rules
              (row.step r.context.block.rules r.context r.state.readView) = .ok s' at hok
            rw [hok] at hk
            rw [hk.1]
          | store kind =>
            cases kind with
            | persistent => exact absurd (plainOp_family_persistent hfam) hop
            | transient =>
              rw [hfam] at hok
              simp only [Family.step, Frame.State.liftStore] at hok
              split at hok
              · cases hok
              · rename_i m touch ht
                cases hok
                obtain ⟨key, v, _, -, -, -, -, -, htw⟩ := TstoreRow.step_ok ht
                rw [applyStoreTouch_state_of_transient _ _ (by rw [htw])]
                rfl


private theorem noncall_parentNext_step {n nx : Frame.Run.Node} (hn : n.parentNext = some nx)
    (quiet : IsCallNode n = false) :
    ∃ pc, step n.start = .ok (.next pc nx.start.state) ∧ n.head = .next pc nx.start.state := by
  rcases n with ⟨r, out, run⟩
  cases run with
  | halt | callDoneEnd | callRanEnd => cases hn
  | callDone | callRan => cases quiet
  | next hs tail =>
    cases Option.some.inj hn
    exact ⟨_, hs, rfl⟩

/-- Storage is unchanged through an interval with no successful persistent write or
spawn before its endpoint. The frame may execute ordinary calls or static calls.
Their pre-dispatch steps preserve storage even for an account without installed code. -/
theorem sload_before_call {n m : Frame.Run.Node} (member : m ∈ Frame.Run.spine n.run)
    (quiet : ∀ x ∈ Frame.Run.spine n.run, m ∈ Frame.Run.spine x.run → x ≠ m → IsCallNode x = false)
    (noStore : SpineSStoreP n (fun _ => False))
    (ops : ∀ x ∈ Frame.Run.spine n.run, ∀ op, x.start.getOp = some (.next (.message op)) →
      op ∈ [MessageOp.call, .staticcall]) (a : Address) (k : U256) :
    (m.start.state.world.state.get a).storage.get k = (n.start.state.world.state.get a).storage.get k := by
  by_cases eq : n = m
  · cases eq; rfl
  have self : n ∈ Frame.Run.spine n.run := List.mem_of_getElem? (spine_zero n.run)
  cases hn : n.parentNext with
  | none =>
    rw [spine_of_parentNext_none hn, List.mem_singleton] at member
    exact (eq member.symm).elim
  | some nx =>
    have nodes := spine_of_parentNext_some hn
    have later := (List.mem_cons.mp (nodes ▸ member)).resolve_left (Ne.symm eq)
    obtain ⟨pc, stepEq, headEq⟩ := noncall_parentNext_step hn (quiet n self member eq)
    have one := next_sload_eq (a := a) (k := k) (.inr (ops n self)) stepEq
      (fun op _ => (noStore n self ⟨op, pc, _, headEq⟩).elim)
    have lift (x : Frame.Run.Node) (hx : x ∈ Frame.Run.spine nx.run) : x ∈ Frame.Run.spine n.run := by
      rw [nodes]; exact List.mem_cons_of_mem _ hx
    exact (sload_before_call later (fun x h => quiet x (lift x h))
      (fun x h => noStore x (lift x h)) (fun x h => ops x (lift x h)) a k).trans one
termination_by (Frame.Run.spine n.run).length
decreasing_by rw [nodes, List.length_cons]; omega

end Blanc.Lift

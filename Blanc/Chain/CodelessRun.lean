import Blanc.Chain.PlainKept
import Blanc.Chain.CodeHistorySchedule
import Blanc.Chain.CodeHistoryDeletion
import Blanc.Chain.CodeHistoryNoDeletion

/-!
# An account with no code that is never created at, through a frame run, on every fork

Contract-neutral (goal `blanc-uniswap-line-v1`, the USDC admin facts). `PlainKept` keeps a plain
account (no code, a nonzero nonce) exactly through a frame run that is not its own; it needs the
account protected (a nonzero nonce), so that no creation can land on it. This file drops that
need, for every fork without state gas (pre-Cancun `SELFDESTRUCT` included), in exchange for a
premise that no creation in the run lands on the account (`NoCreateAt`):

* `Bare a n s`: `a` has no code and a nonce of at least `n`. A balance write keeps it, emptied
  account included (an emptied account has nonce `0`, so `n = 0`);
* `run_bare`: a frame run keeps `Bare a n` at its cut and at a finished exit, and keeps `a` off the
  deletion set, if the frame is not `a`'s or runs empty code, and no creation it tries is at `a`.
  A frame running as `a` runs `a`'s empty code and stops at once, so `a` never runs an instruction
  and never schedules itself for deletion.
-/

namespace Blanc.Chain

open Jaune CallView

/-! ## 1. The relation -/

/-- **`a` has no code and a nonce of at least `n`** in state `s`. -/
def Bare (a : Address) (n : Nat) (s : State) : Prop :=
  (s.get a).code.size = 0 ∧ n ≤ (s.get a).nonce.toNat

theorem Bare.of_get {a : Address} {n : Nat} {s s' : State} (h : Bare a n s)
    (hg : (s'.get a).code = (s.get a).code ∧ (s'.get a).nonce = (s.get a).nonce) : Bare a n s' :=
  ⟨by rw [hg.1]; exact h.1, by rw [hg.2]; exact h.2⟩

theorem Bare.of_accountKept {a : Address} {n : Nat} {w w' : World} (h : Bare a n w.state)
    (k : AccountKept a w w') : Bare a n w'.state :=
  h.of_get ⟨k.code, k.nonce⟩

theorem Bare.setBalance {a : Address} {n : Nat} {s : State} (h : Bare a n s) (b : Address)
    (v : U256) : Bare a n (s.setBalance b v) := by
  by_cases hb : b = a
  · subst hb
    rw [Bare, State.setBalance_get_self]
    unfold Account.clearIfEmpty
    split
    · rename_i he
      have h0 : n = 0 := by
        have := h.2
        rw [show (s.get b).nonce = 0 from he.2.1] at this
        exact Nat.le_zero.mp this
      subst h0
      exact ⟨rfl, Nat.zero_le _⟩
    · exact h
  · exact h.of_get (by rw [State.setBalance_get_ne hb]; exact ⟨rfl, rfl⟩)

theorem Bare.addBalance {a : Address} {n : Nat} {s : State} (h : Bare a n s) (b : Address)
    (v : U256) : Bare a n (s.addBalance b v) :=
  h.setBalance b _

theorem Bare.subtractBalance {a : Address} {n : Nat} {s s' : State} (h : Bare a n s) {b : Address}
    {v : U256} (hs : s.subtractBalance b v = some s') : Bare a n s' := by
  unfold State.subtractBalance at hs
  split at hs
  · cases hs
  · cases hs
    exact h.setBalance b _

theorem Bare.transfer {a : Address} {n : Nat} {m : Message} {w w' : World} (h : Bare a n w.state)
    (ht : m.transfer w = .ok w') : Bare a n w'.state := by
  unfold Message.transfer at ht
  split at ht
  · split at ht
    · cases ht
    · rename_i w1 h1
      cases ht
      unfold World.subtractBalance at h1
      cases hs : w.state.subtractBalance m.context.caller m.context.value with
      | none => rw [hs] at h1; cases h1
      | some st =>
        simp only [hs] at h1
        cases h1
        exact (h.subtractBalance hs).addBalance _ _
  · cases ht
    exact h

/-- The step relation: `Bare` on the state, whatever the transient storage. -/
def BareRel (a : Address) (n : Nat) (st : State) (_ : TransientStorage) : Prop := Bare a n st

theorem bareRel_closed {a : Address} {n : Nat} {ctx : CallContext} (hr : ctx.recipient ≠ a) :
    Closed (BareRel a n) ctx where
  storage _ st τ k v h := h.of_get (by rw [State.setStorageValue_get_ne st hr k v]; exact ⟨rfl, rfl⟩)
  transient _ st τ k v h := h
  nonce _ st τ h := by
    have hg : (st.incrementNonce ctx.recipient).get a = st.get a := State.get_writeAccount_ne _ _ hr _
    exact h.of_get (by rw [hg]; exact ⟨rfl, rfl⟩)
  balance _ st τ b v h := Bare.setBalance h b v
  present _ st τ b v h := by
    by_cases hb : b = a
    · subst hb
      exact h.of_get (by rw [State.get_setPresent_self]; exact ⟨rfl, rfl⟩)
    · exact h.of_get (by rw [State.get_setPresent_ne _ hb]; exact ⟨rfl, rfl⟩)

/-- **A step of a frame that is not `a`'s keeps `Bare a n`** on every outcome. -/
theorem step_bare {a : Address} {n : Nat} {r : Frame.Running} {out : Step}
    (hr : r.context.recipient ≠ a) (h : Bare a n r.state.world.state) (hs : step r = .ok out) :
    match out with
    | .next _ s => Bare a n s.world.state
    | .exit e => Bare a n e.state.world.state
    | .spawn child _ _ => Bare a n child.checkpoint.world.state := by
  have hw := step_wk (R := BareRel a n) (bareRel_closed hr) h hs
  cases out <;> exact hw

/-- A frame running empty code stops at its next step, at any program counter. -/
theorem step_emptyCode_any {r : Frame.Running} (hcode : r.context.code.size = 0) :
    step r = .ok (.exit (.finished [] r.state)) := by
  unfold step
  have hop : r.getOp = some (.halt .stop) := by
    show r.context.code.getOp r.pc = _
    simp only [ByteArray.getOp, hcode, Nat.not_lt_zero, ↓reduceDIte]
  rw [hop]
  rfl

/-! ## 2. Entering a child -/

/-- **Entering a child keeps `Bare a n`**, unless it is a creation at `a`. -/
theorem enter_bare {a : Address} {n : Nat} {f : Frame} (h : Bare a n f.checkpoint.world.state)
    (hdep : f.message.kind = .call ∨ f.message.context.recipient ≠ a) :
    (∀ cr, enter f = .run cr → Bare a n cr.state.world.state) ∧
      (∀ out gas meters w sub trail, enter f = .done (.ok (.success out gas meters w sub trail)) →
        Bare a n w.state) := by
  have hset : Bare a n f.enteredWorld.state := by
    unfold Frame.enteredWorld
    cases hk : f.message.kind with
    | call => exact h
    | create =>
      rw [hk] at hdep
      rcases hdep with h' | h'
      · cases h'
      · exact h.of_accountKept (createSetUp_kept h')
  unfold enter enterWith
  dsimp only
  split
  · exact ⟨fun _ h => (nomatch h), fun _ _ _ _ _ _ h => (nomatch h)⟩
  · rename_i world ht
    have htr := hset.transfer ht
    split
    · split
      · rename_i b _ _
        refine ⟨fun _ h => (nomatch h), fun out gas meter w sub trail hd => ?_⟩
        cases he : runPrecompile (Frame.entered f f.startState world) b with
        | error fault => rw [he] at hd; cases hd
        | ok e =>
          rw [he] at hd
          simp only [Frame.Entry.done.injEq] at hd
          have hs := (settle_world hd).2 a hdep
          rw [runPrecompile_world b he] at hs
          exact htr.of_accountKept hs
      · exact ⟨fun _ h => by cases h; exact htr, fun _ _ _ _ _ _ h => nomatch h⟩
    · exact ⟨fun _ h => by cases h; exact htr, fun _ _ _ _ _ _ h => nomatch h⟩

/-! ## 3. A frame run -/

/-- **No creation among the items lands on `a`**, at any depth. -/
def NoCreateAt (a : Address) (items : List Item) : Prop :=
  ∀ made inside after, Item.call made inside after ∈ everywhere items →
    made.message.kind = .create → made.message.context.recipient ≠ a

/-- **What the end of a run keeps**: `Bare a n`, and `a` off the deletion set, at the cut or at a
finished exit. -/
def EndBare (a : Address) (n : Nat) : Frame.Run.End → Prop
  | .at s => Bare a n s.state.world.state ∧ a ∉ s.state.selfDestructs
  | .exit out => ∀ x, out = .ok x → Frame.rawFinished out = true →
      Bare a n x.state.world.state ∧ a ∉ x.state.selfDestructs

private theorem child_block {r : Frame.Running} {child : Frame} {p : Pending} {pc : Nat}
    (hn : r.context.block.rules.stateGas = none) (hs : step r = .ok (.spawn child p pc)) :
    child.message.context.block.rules.stateGas = none := by
  obtain ⟨_, hm⟩ := step_spawn_message hs
  rw [(MessageOp.step_spawn_context hm).1]
  exact hn

private theorem not_own {a : Address} {r : Frame.Running} {o : Step}
    (hra : r.context.recipient ≠ a ∨ r.context.code.size = 0) (hs : step r = .ok o)
    (hne : ∀ e, o ≠ .exit e) : r.context.recipient ≠ a := by
  rcases hra with h | h
  · exact h
  · rw [step_emptyCode_any h] at hs
    cases hs
    exact absurd rfl (hne _)

/-- **A frame run keeps `Bare a n` and keeps `a` off the deletion set**, under a fork without state
gas, if the frame is not `a`'s or runs empty code, and no creation the run tries lands on `a`.
Every frame running as `a` runs `a`'s empty code and stops at once. -/
theorem run_bare {a : Address} {n : Nat} {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e) :
    r.context.block.rules.stateGas = none → ¬ r.context.block.rules.isPrecompile a →
      (r.context.recipient ≠ a ∨ r.context.code.size = 0) → Bare a n r.state.world.state →
      a ∉ r.state.selfDestructs → NoCreateAt a (tried t) → EndBare a n e := by
  induction t with
  | stop r =>
    intro _ _ _ h hsd _
    exact ⟨h, hsd⟩
  | @halt r o hs =>
    intro legacy _ hra h hsd _ x hx _
    subst hx
    rcases hra with hr | hc
    · exact ⟨step_bare (out := .exit x) hr h hs,
        step_noDeletion (out := .exit x) legacy hsd (fun he => absurd he hr) hs⟩
    · rw [step_emptyCode_any hc] at hs
      cases hs
      exact ⟨h, hsd⟩
  | @next r pc st e hs rest ih =>
    intro legacy hpre hra h hsd hnc
    have hr := not_own hra hs (fun _ h => by cases h)
    have hb : Bare a n st.world.state := step_bare (out := .next pc st) hr h hs
    have hd : a ∉ st.selfDestructs :=
      step_noDeletion (out := .next pc st) legacy hsd (fun he => absurd he hr) hs
    refine ih legacy hpre (.inl hr) hb hd (fun made inside after hm => hnc made inside after ?_)
    rw [tried]
    simp only [everywhere, List.mem_cons]
    exact .inr hm
  | @callDone r child pending pc result st e hs he hres rest ih =>
    intro legacy hpre hra h hsd hnc
    have hr := not_own hra hs (fun _ h => by cases h)
    have hck : Bare a n child.checkpoint.world.state :=
      step_bare (out := .spawn child pending pc) hr h hs
    have hckd : a ∉ child.checkpoint.selfDestructs :=
      step_noDeletion (out := .spawn child pending pc) legacy hsd (fun he => absurd he hr) hs
    have hdep : child.message.kind = .call ∨ child.message.context.recipient ≠ a := by
      cases hk : child.message.kind with
      | call => exact .inl rfl
      | create =>
        refine .inr (hnc ⟨some r.context, child.message, false, child.enteredWorld, result⟩ [] st.world
          ?_ hk)
        rw [tried]
        simp only [everywhere, List.mem_cons, true_or, or_true]
    have hbn := child_block legacy hs
    obtain ⟨res, rfl, hw⟩ := resumeCaller_ok_world hres
    have hb : Bare a n st.world.state := by
      rw [hw]
      cases res with
      | success o g m w sub tr => exact (enter_bare hck hdep).2 o g m w sub tr he
      | revert => exact hck
      | halt => exact hck
    have hd : a ∉ st.selfDestructs := resumeCaller_noDelete hres hckd (fun _ _ _ _ _ _ hh => by
      rw [hh] at he
      rw [enterWith_done_success_deletions hbn he]
      exact start_noDeletion hckd)
    refine ih legacy hpre (.inl hr) hb hd (fun made inside after hm => hnc made inside after ?_)
    rw [tried]
    simp only [everywhere, List.mem_cons, List.nil_append]
    exact .inr (.inr hm)
  | @callRan r child pending pc cr raw st e hs he run hres rest ihc ih =>
    intro legacy hpre hra h hsd hnc
    have hr := not_own hra hs (fun _ h => by cases h)
    have hck : Bare a n child.checkpoint.world.state :=
      step_bare (out := .spawn child pending pc) hr h hs
    have hckd : a ∉ child.checkpoint.selfDestructs :=
      step_noDeletion (out := .spawn child pending pc) legacy hsd (fun he => absurd he hr) hs
    have hmem : ∀ x, x ∈ everywhere (tried run) ∨ x ∈ everywhere (tried rest) ∨
        x = Item.call ⟨some r.context, child.message, true, cr.state.world, raw >>= settle child⟩
          (tried run) st.world → x ∈ everywhere (tried (Frame.Run.callRan hs he run hres rest)) := by
      intro x hx
      rw [tried]
      simp only [everywhere, List.mem_cons, List.mem_append, reduceCtorEq, false_or]
      rcases hx with hx | hx | hx
      · exact .inr (.inr (.inl hx))
      · exact .inr (.inr (.inr hx))
      · exact .inr (.inl hx)
    have hdep : child.message.kind = .call ∨ child.message.context.recipient ≠ a := by
      cases hk : child.message.kind with
      | call => exact .inl rfl
      | create => exact .inr (hnc _ _ _ (hmem _ (.inr (.inr rfl))) hk)
    have hbn := child_block legacy hs
    have hcr : Bare a n cr.state.world.state := (enter_bare hck hdep).1 cr he
    have hcrd : a ∉ cr.state.selfDestructs := by
      change a ∉ cr.state.substate.selfDestructs
      rw [enterWith_selfDestructs he]
      exact start_noDeletion hckd
    have hctx := step_spawn_enter_context hs he
    have hown : cr.context.recipient ≠ a ∨ cr.context.code.size = 0 := by
      by_cases hrec : child.message.context.recipient = a
      · have hkind : child.message.kind = .call := hdep.resolve_right (fun hne => hne hrec)
        exact .inr (spawn_plain_emptyCode legacy hs he hr h.1 hkind hrec).1
      · exact .inl (by rw [Frame.enter_run_context he]; exact hrec)
    have hexit := ihc (hctx.1 ▸ legacy) (hctx.1 ▸ hpre) hown hcr hcrd
      (fun made inside after hm => hnc made inside after (hmem _ (.inl hm)))
    obtain ⟨res, hres', hw⟩ := resumeCaller_ok_world hres
    have hb : Bare a n st.world.state := by
      rw [hw]
      cases res with
      | revert => exact hck
      | halt => exact hck
      | success o g m w sub tr =>
        obtain ⟨x, hraw, hsettle⟩ := Except.bind_eq_ok hres'
        have hfin : Frame.rawFinished raw = true := by
          rw [hraw]
          exact settle_success_rawFinished hsettle
        exact (hexit x hraw hfin).1.of_accountKept ((settle_world hsettle).2 a hdep)
    have hd : a ∉ st.selfDestructs := resumeCaller_noDelete hres hckd (fun _ _ _ _ _ _ hh => by
      obtain ⟨x, hraw, hsettle⟩ := Except.bind_eq_ok hh
      rw [settle_success_deletions hbn hsettle]
      have hfin : Frame.rawFinished raw = true := by
        rw [hraw]
        exact settle_success_rawFinished hsettle
      exact (hexit x hraw hfin).2)
    exact ih legacy hpre (.inl hr) hb hd
      (fun made inside after hm => hnc made inside after (hmem _ (.inr (.inl hm))))
  | @callDoneEnd r child pending pc result o hs he hres =>
    intro _ _ _ _ _ _ x _ finished
    rw [resumeCaller_error_rawFinished hres] at finished
    cases finished
  | @callRanEnd r child pending pc cr raw o hs he run hres ihc =>
    intro _ _ _ _ _ _ x _ finished
    rw [resumeCaller_error_rawFinished hres] at finished
    cases finished

theorem NoCreateAt.mono {a : Address} {l l' : List Item} (h : NoCreateAt a l)
    (hsub : ∀ x ∈ everywhere l', x ∈ everywhere l) : NoCreateAt a l' :=
  fun made inside after hm => h made inside after (hsub _ hm)

/-- **Every visit running as `a` runs empty code**: in the events of a run as in `run_bare`, every
visited node whose recipient is `a` runs `a`'s empty code. So `a` runs no instruction. -/
theorem eventsFrom_bare_code {a : Address} {n : Nat} {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (path : List Nat) (kept fs : Bool) (enc : List CallContext)
    (counter : Nat) (legacy : r.context.block.rules.stateGas = none)
    (hpre : ¬ r.context.block.rules.isPrecompile a)
    (hra : r.context.recipient ≠ a ∨ r.context.code.size = 0) (h : Bare a n r.state.world.state)
    (hsd : a ∉ r.state.selfDestructs) (hnc : NoCreateAt a (tried t)) {v : Frame.Run.Visit}
    (hv : Frame.Run.Event.visit v ∈ Frame.Run.eventsFrom t path kept fs enc counter) :
    v.node.start.context.recipient = a → v.node.start.context.code.size = 0 := by
  have own : r.context.recipient = a → r.context.code.size = 0 := fun he => hra.resolve_left (· he)
  cases t with
  | halt hs =>
    rw [Frame.Run.eventsFrom] at hv
    cases List.mem_singleton.mp hv
    exact own
  | callDoneEnd hs he hres =>
    rw [Frame.Run.eventsFrom] at hv
    cases List.mem_singleton.mp hv
    exact own
  | @next _ pc st _ hs rest =>
    rw [Frame.Run.eventsFrom] at hv
    rcases List.mem_cons.mp hv with here | hv
    · cases here
      exact own
    · have hr := not_own hra hs (fun _ h => by cases h)
      refine eventsFrom_bare_code rest path kept false enc counter legacy hpre (.inl hr)
        (step_bare (out := .next pc st) hr h hs)
        (step_noDeletion (out := .next pc st) legacy hsd (fun he => absurd he hr) hs)
        (hnc.mono fun x hx => ?_) hv
      rw [tried]
      simp only [everywhere, List.mem_cons]
      exact .inr hx
  | @callDone _ child pending pc result st _ hs he hres rest =>
    rw [Frame.Run.eventsFrom] at hv
    rcases List.mem_cons.mp hv with here | hv
    · cases here
      exact own
    · have hr := not_own hra hs (fun _ h => by cases h)
      have hst := run_bare (Frame.Run.callDone hs he hres (.stop ⟨pc, r.context, st⟩)) legacy hpre hra
        h hsd (hnc.mono fun x hx => by
          simp only [tried, everywhere, List.mem_cons, List.nil_append, List.not_mem_nil,
            or_false] at hx ⊢
          rcases hx with hx | hx
          · exact .inl hx
          · exact .inr (.inl hx))
      refine eventsFrom_bare_code rest path kept false enc (counter + 1) legacy hpre (.inl hr) hst.1
        hst.2 (hnc.mono fun x hx => ?_) hv
      rw [tried]
      simp only [everywhere, List.mem_cons, List.nil_append]
      exact .inr (.inr hx)
  | @callRan _ child pending pc cr raw st _ hs he run hres rest =>
    rw [Frame.Run.eventsFrom] at hv
    rcases List.mem_cons.mp hv with here | hv
    · cases here
      exact own
    · have hr := not_own hra hs (fun _ h => by cases h)
      have hsub : ∀ x, x ∈ everywhere (tried run) ∨ x ∈ everywhere (tried rest) ∨
          x = Item.call ⟨some r.context, child.message, true, cr.state.world, raw >>= settle child⟩
            (tried run) st.world → x ∈ everywhere (tried (Frame.Run.callRan hs he run hres rest)) := by
        intro x hx
        rw [tried]
        simp only [everywhere, List.mem_cons, List.mem_append, reduceCtorEq, false_or]
        rcases hx with hx | hx | hx
        · exact .inr (.inr (.inl hx))
        · exact .inr (.inr (.inr hx))
        · exact .inr (.inl hx)
      rcases List.mem_append.mp hv with hv | hv
      · have hck : Bare a n child.checkpoint.world.state :=
          step_bare (out := .spawn child pending pc) hr h hs
        have hckd : a ∉ child.checkpoint.selfDestructs :=
          step_noDeletion (out := .spawn child pending pc) legacy hsd (fun he => absurd he hr) hs
        have hdep : child.message.kind = .call ∨ child.message.context.recipient ≠ a := by
          cases hk : child.message.kind with
          | call => exact .inl rfl
          | create => exact .inr (hnc _ _ _ (hsub _ (.inr (.inr rfl))) hk)
        have hctx := step_spawn_enter_context hs he
        have hown : cr.context.recipient ≠ a ∨ cr.context.code.size = 0 := by
          by_cases hrec : child.message.context.recipient = a
          · have hkind : child.message.kind = .call := hdep.resolve_right (fun hne => hne hrec)
            exact .inr (spawn_plain_emptyCode legacy hs he hr h.1 hkind hrec).1
          · exact .inl (by rw [Frame.enter_run_context he]; exact hrec)
        have hcrd : a ∉ cr.state.selfDestructs := by
          change a ∉ cr.state.substate.selfDestructs
          rw [enterWith_selfDestructs he]
          exact start_noDeletion hckd
        exact eventsFrom_bare_code run _ _ true _ 0 (hctx.1 ▸ legacy) (hctx.1 ▸ hpre) hown
          ((enter_bare hck hdep).1 cr he) hcrd (hnc.mono fun x hx => hsub _ (.inl hx)) hv
      · rcases List.mem_cons.mp hv with here | hv
        · cases here
        · have hst := run_bare (Frame.Run.callRan hs he run hres (.stop ⟨pc, r.context, st⟩)) legacy
            hpre hra h hsd (hnc.mono fun x hx => by
              simp only [tried, everywhere, List.mem_cons, List.mem_append, List.not_mem_nil,
                or_false, List.append_nil] at hx
              rcases hx with hx | hx | hx
              · rw [hx, tried]
                simp only [everywhere, List.mem_cons, true_or]
              · exact hsub _ (.inr (.inr hx))
              · exact hsub _ (.inl hx))
          refine eventsFrom_bare_code rest path kept false enc (counter + 1) legacy hpre (.inl hr)
            hst.1 hst.2 (hnc.mono fun x hx => hsub _ (.inr (.inl hx))) hv
  | @callRanEnd _ child pending pc cr raw _ hs he run hres =>
    rw [Frame.Run.eventsFrom] at hv
    rcases List.mem_cons.mp hv with here | hv
    · cases here
      exact own
    · have hr := not_own hra hs (fun _ h => by cases h)
      rcases List.mem_append.mp hv with hv | hv
      · have hck : Bare a n child.checkpoint.world.state :=
          step_bare (out := .spawn child pending pc) hr h hs
        have hckd : a ∉ child.checkpoint.selfDestructs :=
          step_noDeletion (out := .spawn child pending pc) legacy hsd (fun he => absurd he hr) hs
        have hin : ∀ x, x ∈ everywhere (tried run) ∨ x = Item.call ⟨some r.context, child.message,
            true, cr.state.world, raw >>= settle child⟩ (tried run) cr.state.world →
            x ∈ everywhere (tried (Frame.Run.callRanEnd hs he run hres)) := by
          intro x hx
          rw [tried]
          simp only [everywhere, List.mem_cons, List.mem_append, reduceCtorEq, false_or,
            List.append_nil]
          rcases hx with hx | hx
          · exact .inr (.inr hx)
          · exact .inr (.inl hx)
        have hdep : child.message.kind = .call ∨ child.message.context.recipient ≠ a := by
          cases hk : child.message.kind with
          | call => exact .inl rfl
          | create => exact .inr (hnc _ _ _ (hin _ (.inr rfl)) hk)
        have hctx := step_spawn_enter_context hs he
        have hown : cr.context.recipient ≠ a ∨ cr.context.code.size = 0 := by
          by_cases hrec : child.message.context.recipient = a
          · have hkind : child.message.kind = .call := hdep.resolve_right (fun hne => hne hrec)
            exact .inr (spawn_plain_emptyCode legacy hs he hr h.1 hkind hrec).1
          · exact .inl (by rw [Frame.enter_run_context he]; exact hrec)
        have hcrd : a ∉ cr.state.selfDestructs := by
          change a ∉ cr.state.substate.selfDestructs
          rw [enterWith_selfDestructs he]
          exact start_noDeletion hckd
        exact eventsFrom_bare_code run _ _ true _ 0 (hctx.1 ▸ legacy) (hctx.1 ▸ hpre) hown
          ((enter_bare hck hdep).1 cr he) hcrd (hnc.mono fun x hx => hin _ (.inl hx)) hv
      · cases List.mem_singleton.mp hv
termination_by sizeOf t

end Blanc.Chain

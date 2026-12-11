import Blanc.Chain.PlainKept
import Blanc.Chain.EtherHistoryBalance
import Blanc.Chain.EtherHistoryFrames
import Blanc.Chain.EtherHistoryTerminal
import Blanc.Chain.EtherEnterFacts
import Blanc.Chain.SystemCallsQuiet

/-!
# A plain account's balance does not fall while others run

Goal `blanc-uniswap-line-v1`, section 8, flag F5 (the balance half). An account with no code,
that is not a precompile, whose code no frame runs as (it is not the recipient of the frame in
question), can only be credited: by a call's value, by a `SELFDESTRUCT` naming it, by a refund or a
tip. Each credit adds exactly while the total ether in existence is below `2^256` (`Ether.lean`'s
frame invariant `run_fle` and Lemma T, `transaction_bound`), so its balance never falls:

* along a whole frame run, reverts and nested calls included (`run_balMono_plain`), and where any
  call tried inside it starts (`tried_starts_balMono`);
* across a top-level message (`runTop_balMono`, `topLevel_settlement_balMono`), a transaction it
  does not send and authorizes nothing in (`transaction_balMono`), a system call to another account
  (`systemRun_balMono`), and a recorded run of such operations (`body_balMono`).

Nothing in a block body other than its sender's own transaction debits the account: the fee debit
is the sender's, a transaction's self-destruct settlement and empty-account sweep remove only the
accounts scheduled (it is not: its nonce is not zero) or empty ones (its balance is then zero), and
the only debit inside a frame (`SELFDESTRUCT`'s, a call's value) is of the frame's own account.
-/

namespace Blanc.Chain

open Jaune CallView

open private callDone_balance_mono_native from Blanc.Chain.EtherHistoryFrames
open private balance_destroyAccount_ne from Blanc.Chain.EtherHistoryBalance

/-! ## 1. Along a frame run -/

/-- **What the end of a run keeps of a balance `b`**: at a stop, the balance is at least `b`; at a
finished exit, so is the balance in its state. (A failed exit's state is discarded: the caller
resumes from its checkpoint.) -/
def EndBal (a : Address) (b : Nat) : Frame.Run.End → Prop
  | .at s => b ≤ bal s.state.world.state a
  | .exit out => ∀ x, out = .ok x → Frame.rawFinished out = true → b ≤ bal x.state.world.state a

theorem EndBal.of_le {a : Address} {b c : Nat} {e : Frame.Run.End} (h : b ≤ c) (k : EndBal a c e) :
    EndBal a b e :=
  match e, k with
  | .at _, k => Nat.le_trans h k
  | .exit _, k => fun x hx hf => Nat.le_trans h (k x hx hf)

/-- A step that is not a terminal one moves no balance. -/
theorem next_step_balance {r : Frame.Running} {pc : Nat} {st : Frame.State}
    (hs : step r = .ok (.next pc st)) (a : Address) : bal st.world.state a = bal r.state.world.state a := by
  have hsafe : r.getOp ≠ some (.halt .selfdestruct) := by
    intro hget
    rw [step_of_halt hget] at hs
    cases hhalt : HaltOp.step r.context r.state .selfdestruct <;> rw [hhalt] at hs <;> cases hs
  exact congrArg U256.toNat (step_balance a r _ hs hsafe)

/-- Entering a child spawned by another account's frame cannot lower `a`'s balance: the value
moves from the spawning frame's account. -/
theorem spawn_entry_balMono {r cr : Frame.Running} {f : Frame} {p : Pending} {pc : Nat}
    {a : Address} (hs : step r = .ok (.spawn f p pc)) (he : enter f = .run cr)
    (hn : r.context.block.rules.stateGas = none) (hB : totalEther r.state.world.state < 2 ^ 256)
    (hr : r.context.recipient ≠ a) : bal r.state.world.state a ≤ bal cr.state.world.state a := by
  have h := spawn_entry_balance_ledger hs he hn hB (fun he' => absurd he' hr)
  rw [ite_eq_right hr, Nat.add_zero] at h
  rw [← h]
  exact Nat.le_add_right _ _

/-- **Along a frame run that is not `a`'s, the balance of a plain account `a` does not fall**:
it is at least its start at the run's stop and at its finished exit, under a fork without state
gas, with the total ether at most `B < 2^256`. -/
theorem run_balMono_plain {a : Address} {B : Nat} (hB : B < 2 ^ 256) {r : Frame.Running}
    {e : Frame.Run.End} (t : Frame.Run r e) :
    r.context.block.rules.stateGas = none → ¬ r.context.block.rules.isPrecompile a →
      r.context.recipient ≠ a → r.state.world.state.Protected a →
      (r.state.world.state.get a).code.size = 0 → FLe B r.state →
      EndBal a (bal r.state.world.state a) e := by
  induction t with
  | stop r =>
    intro _ _ _ _ _ _
    exact Nat.le_refl _
  | @halt r o hs =>
    intro legacy _ hr _ _ hf x hx finished
    subst hx
    cases x with
    | finished out s =>
      exact finished_step_balance_mono legacy (Nat.lt_of_le_of_lt hf hB)
        (fun he => absurd he hr) hs
    | halted | reverted => cases finished
  | @next r pc st e hs rest ih =>
    intro legacy hpre hr hp hcode hf
    have k : AccountKept a r.state.world st.world := step_keeps a r (.next pc st) hr hp hs
    rw [← next_step_balance hs a]
    exact ih legacy hpre hr (k.prot hp) (by rw [k.code]; exact hcode) (step_fle hf hB hs)
  | @callDone r child pending pc result st e hs he hres rest ih =>
    intro legacy hpre hr hp hcode hf
    have hcf : FLe B child.checkpoint := step_fle hf hB hs
    have kmid : AccountKept a r.state.world st.world :=
      run_endKept_plain (Frame.Run.callDone hs he hres (.stop ⟨pc, r.context, st⟩)) legacy hpre hr
        hp hcode
    have bmid : bal r.state.world.state a ≤ bal st.world.state a :=
      callDone_balance_mono_native hs he hres legacy (Nat.lt_of_le_of_lt hf hB) hr
    exact EndBal.of_le bmid (ih legacy hpre hr (kmid.prot hp) (by rw [kmid.code]; exact hcode)
      ((resumeCaller_fle hcf (done_fle hB hcf he)).1 _ hres))
  | @callRan r child pending pc cr raw st e hs he run hres rest ihc ih =>
    intro legacy hpre hr hp hcode hf
    have hcf : FLe B child.checkpoint := step_fle hf hB hs
    have hcrf : FLe B cr.state := run_start_fle hB hcf he
    have k0 : AccountKept a r.state.world child.checkpoint.world :=
      step_keeps a r (.spawn child pending pc) hr hp hs
    have hp0 := k0.prot hp
    have hk := spawn_kind_or hs hr hp0
    have kent : AccountKept a child.checkpoint.world cr.state.world :=
      (enter_keeps a child hp0 hk).1 cr he
    have bent := spawn_entry_balMono hs he legacy (Nat.lt_of_le_of_lt hf hB) hr
    have kmid : AccountKept a r.state.world st.world :=
      run_endKept_plain (Frame.Run.callRan hs he run hres (.stop ⟨pc, r.context, st⟩)) legacy hpre
        hr hp hcode
    obtain ⟨res, hres', hw⟩ := resumeCaller_ok_world hres
    have bmid : bal r.state.world.state a ≤ bal st.world.state a := by
      rw [hw]
      cases res with
      | revert | halt => exact (spawn_checkpoint_balance hs a).ge
      | success o g m w sub tr =>
        obtain ⟨x, hraw, hsettle⟩ := Except.bind_eq_ok hres'
        change bal r.state.world.state a ≤ bal w.state a
        rw [settle_success_balance hsettle a]
        by_cases hrec : child.message.context.recipient = a
        · have hkind : child.message.kind = .call := hk.resolve_right (fun hne => hne hrec)
          obtain ⟨hcc, hpc⟩ := spawn_plain_emptyCode legacy hs he hr hcode hkind hrec
          rw [run_emptyCode hcc hpc run] at hraw
          cases hraw
          exact bent
        · have hctx := step_spawn_enter_context hs he
          have hcr : cr.context.recipient ≠ a := by
            rw [Frame.enter_run_context he]
            exact hrec
          have finished : Frame.rawFinished raw = true := by
            rw [hraw]
            exact settle_success_rawFinished hsettle
          exact Nat.le_trans bent (ihc (hctx.1 ▸ legacy) (hctx.1 ▸ hpre) hcr (kent.prot hp0)
            (by rw [kent.code, k0.code]; exact hcode) hcrf x hraw finished)
    exact EndBal.of_le bmid (ih legacy hpre hr (kmid.prot hp) (by rw [kmid.code]; exact hcode)
      ((resumeCaller_fle hcf (settled_fle (run_fle hB run hcrf))).1 _ hres))
  | @callDoneEnd r child pending pc result o hs he hres =>
    intro _ _ _ _ _ _ x _ finished
    rw [resumeCaller_error_rawFinished hres] at finished
    cases finished
  | @callRanEnd r child pending pc cr raw o hs he run hres ihc =>
    intro _ _ _ _ _ _ x _ finished
    rw [resumeCaller_error_rawFinished hres] at finished
    cases finished

/-- A child entered at a spawn has, in the world it is entered on, the spawning frame's
balances. -/
theorem spawn_enteredWorld_balance {r : Frame.Running} {f : Frame} {p : Pending} {pc : Nat}
    (hs : step r = .ok (.spawn f p pc)) (a : Address) :
    bal f.enteredWorld.state a = bal r.state.world.state a := by
  have hbal := congrArg U256.toNat (enteredWorld_balance a f)
  change bal f.enteredWorld.state a = bal f.checkpoint.world.state a at hbal
  rw [hbal, spawn_checkpoint_balance hs a]

/-- **Where any call tried in a run that is not `a`'s starts, the plain account's balance is at
least its balance at the run's start**: every call listed at any depth in what the run tried, kept
or not. -/
theorem tried_starts_balMono {a : Address} {B : Nat} (hB : B < 2 ^ 256) {r : Frame.Running}
    {e : Frame.Run.End} (t : Frame.Run r e) :
    r.context.block.rules.stateGas = none → ¬ r.context.block.rules.isPrecompile a →
      r.context.recipient ≠ a → r.state.world.state.Protected a →
      (r.state.world.state.get a).code.size = 0 → FLe B r.state →
      ∀ made inside after, Item.call made inside after ∈ everywhere (tried t) →
        bal r.state.world.state a ≤ bal made.start.state a := by
  induction t with
  | stop r =>
    intro _ _ _ _ _ _ made inside after seen
    simp only [tried, everywhere, List.not_mem_nil] at seen
  | halt hs =>
    intro _ _ _ _ _ _ made inside after seen
    simp only [tried, everywhere, List.mem_cons, List.not_mem_nil, reduceCtorEq, or_false] at seen
  | @next r pc st e hs rest ih =>
    intro legacy hpre hr hp hcode hf made inside after seen
    have k : AccountKept a r.state.world st.world := step_keeps a r (.next pc st) hr hp hs
    rw [tried] at seen
    simp only [everywhere, List.mem_cons, reduceCtorEq, false_or] at seen
    rw [← next_step_balance hs a]
    exact ih legacy hpre hr (k.prot hp) (by rw [k.code]; exact hcode) (step_fle hf hB hs)
      made inside after seen
  | @callDone r child pending pc result st e hs he hres rest ih =>
    intro legacy hpre hr hp hcode hf made inside after seen
    have hcf : FLe B child.checkpoint := step_fle hf hB hs
    have kmid : AccountKept a r.state.world st.world :=
      run_endKept_plain (Frame.Run.callDone hs he hres (.stop ⟨pc, r.context, st⟩)) legacy hpre hr
        hp hcode
    have bmid : bal r.state.world.state a ≤ bal st.world.state a :=
      callDone_balance_mono_native hs he hres legacy (Nat.lt_of_le_of_lt hf hB) hr
    rw [tried] at seen
    simp only [everywhere, List.mem_cons, reduceCtorEq, false_or, List.nil_append] at seen
    rcases seen with same | later
    · rw [Item.call.injEq] at same
      rw [same.1]
      exact (spawn_enteredWorld_balance hs a).ge
    · exact Nat.le_trans bmid (ih legacy hpre hr (kmid.prot hp) (by rw [kmid.code]; exact hcode)
        ((resumeCaller_fle hcf (done_fle hB hcf he)).1 _ hres) made inside after later)
  | @callRan r child pending pc cr raw st e hs he run hres rest ihc ih =>
    intro legacy hpre hr hp hcode hf made inside after seen
    have hcf : FLe B child.checkpoint := step_fle hf hB hs
    have hcrf : FLe B cr.state := run_start_fle hB hcf he
    have k0 : AccountKept a r.state.world child.checkpoint.world :=
      step_keeps a r (.spawn child pending pc) hr hp hs
    have hp0 := k0.prot hp
    have hk := spawn_kind_or hs hr hp0
    have kent : AccountKept a child.checkpoint.world cr.state.world :=
      (enter_keeps a child hp0 hk).1 cr he
    have bent := spawn_entry_balMono hs he legacy (Nat.lt_of_le_of_lt hf hB) hr
    have kmid : AccountKept a r.state.world st.world :=
      run_endKept_plain (Frame.Run.callRan hs he run hres (.stop ⟨pc, r.context, st⟩)) legacy hpre
        hr hp hcode
    rw [tried] at seen
    simp only [everywhere, List.mem_cons, List.mem_append, reduceCtorEq, false_or] at seen
    rcases seen with same | inChild | later
    · rw [Item.call.injEq] at same
      rw [same.1]
      exact bent
    · by_cases hrec : child.message.context.recipient = a
      · have hkind : child.message.kind = .call := hk.resolve_right (fun hne => hne hrec)
        obtain ⟨hcc, hpc⟩ := spawn_plain_emptyCode legacy hs he hr hcode hkind hrec
        exact (tried_emptyCode hcc hpc run made inside after inChild).elim
      · have hctx := step_spawn_enter_context hs he
        have hcr : cr.context.recipient ≠ a := by
          rw [Frame.enter_run_context he]
          exact hrec
        exact Nat.le_trans bent (ihc (hctx.1 ▸ legacy) (hctx.1 ▸ hpre) hcr (kent.prot hp0)
          (by rw [kent.code, k0.code]; exact hcode) hcrf made inside after inChild)
    · have bmid : bal r.state.world.state a ≤ bal st.world.state a := by
        have h := run_balMono_plain hB (Frame.Run.callRan hs he run hres (.stop ⟨pc, r.context, st⟩))
          legacy hpre hr hp hcode hf
        exact h
      exact Nat.le_trans bmid (ih legacy hpre hr (kmid.prot hp) (by rw [kmid.code]; exact hcode)
        ((resumeCaller_fle hcf (settled_fle (run_fle hB run hcrf))).1 _ hres) made inside after later)
  | @callDoneEnd r child pending pc result o hs he hres =>
    intro legacy hpre hr hp hcode hf made inside after seen
    simp only [tried, everywhere, List.mem_cons, List.not_mem_nil, reduceCtorEq,
      false_or, or_false, List.nil_append] at seen
    rw [Item.call.injEq] at seen
    rw [seen.1]
    exact (spawn_enteredWorld_balance hs a).ge
  | @callRanEnd r child pending pc cr raw o hs he run hres ihc =>
    intro legacy hpre hr hp hcode hf made inside after seen
    have hcf : FLe B child.checkpoint := step_fle hf hB hs
    have hcrf : FLe B cr.state := run_start_fle hB hcf he
    have k0 : AccountKept a r.state.world child.checkpoint.world :=
      step_keeps a r (.spawn child pending pc) hr hp hs
    have hp0 := k0.prot hp
    have hk := spawn_kind_or hs hr hp0
    have kent : AccountKept a child.checkpoint.world cr.state.world :=
      (enter_keeps a child hp0 hk).1 cr he
    have bent := spawn_entry_balMono hs he legacy (Nat.lt_of_le_of_lt hf hB) hr
    simp only [tried, everywhere, List.mem_cons, reduceCtorEq,
      false_or, List.append_nil] at seen
    rcases seen with same | inChild
    · rw [Item.call.injEq] at same
      rw [same.1]
      exact bent
    · by_cases hrec : child.message.context.recipient = a
      · have hkind : child.message.kind = .call := hk.resolve_right (fun hne => hne hrec)
        obtain ⟨hcc, hpc⟩ := spawn_plain_emptyCode legacy hs he hr hcode hkind hrec
        exact (tried_emptyCode hcc hpc run made inside after inChild).elim
      · have hctx := step_spawn_enter_context hs he
        have hcr : cr.context.recipient ≠ a := by
          rw [Frame.enter_run_context he]
          exact hrec
        exact Nat.le_trans bent (ihc (hctx.1 ▸ legacy) (hctx.1 ▸ hpre) hcr (kent.prot hp0)
          (by rw [kent.code, k0.code]; exact hcode) hcrf made inside after inChild)

/-! ## 2. A top-level message -/

/-- A value transfer from another account, or of no value, cannot lower `a`'s balance. -/
theorem transfer_balMono {m : Message} {w w' : World} {a : Address} (h : m.transfer w = .ok w')
    (hB : totalEther w.state < 2 ^ 256) (hc : m.context.caller ≠ a ∨ messageEther m = 0) :
    bal w.state a ≤ bal w'.state a := by
  have hl := transfer_balance_ledger (a := a) h hB
  have hz : (if m.context.caller = a then messageEther m else 0) = 0 := by
    rcases hc with hc | hc
    · exact ite_eq_right hc
    · rw [hc, ite_self]
  rw [hz, Nat.add_zero] at hl
  rw [← hl]
  exact Nat.le_add_right _ _

/-- **A top-level frame that is not a plain account's own cannot lower its balance**: from its
checkpoint to the world it succeeds in. Its caller is another account, or it carries no value. -/
theorem runTop_balMono {f : Frame} {a : Address} {out : Bytes} {gas : Nat}
    {meter : StateGasMeter} {w : World} {sub : Substate} {trail : Trail}
    (hn : f.message.context.block.rules.stateGas = none)
    (hpre : ¬ f.message.context.block.rules.isPrecompile a)
    (hp : f.checkpoint.world.state.Protected a)
    (hcode : (f.checkpoint.world.state.get a).code.size = 0)
    (hdep : f.message.kind = .call ∨ f.message.context.recipient ≠ a)
    (hself : f.message.context.recipient = a → f.message.context.code.size = 0)
    (hcaller : f.message.context.caller ≠ a ∨ messageEther f.message = 0)
    (hB : totalEther f.checkpoint.world.state < 2 ^ 256)
    (h : f.runTop = .ok (.success out gas meter w sub trail)) :
    bal f.checkpoint.world.state a ≤ bal w.state a := by
  have hew : totalEther f.enteredWorld.state < 2 ^ 256 := by rw [totalEther_enteredWorld]; exact hB
  have hbal := congrArg U256.toNat (enteredWorld_balance a f)
  change bal f.enteredWorld.state a = bal f.checkpoint.world.state a at hbal
  have keeps := enterWith_keeps_account a f f.checkpoint hp hdep
  rw [Frame.runTop_eq] at h
  split at h
  · rename_i result henter
    rw [h] at henter
    obtain ⟨t, ht, hb⟩ := enterWith_done_balance henter a
    rw [hb, ← hbal]
    exact transfer_balMono ht hew hcaller
  · rename_i r henter
    obtain ⟨x, hx, hs⟩ := Except.bind_eq_ok h
    have kent := keeps.1 r henter
    have bent : bal f.checkpoint.world.state a ≤ bal r.state.world.state a := by
      rw [← hbal]
      exact transfer_balMono (enterWith_running_world henter) hew hcaller
    obtain ⟨hpc, hctx, -⟩ := Frame.enterWith_run henter
    have t : Frame.Run r (.exit (Frame.run r)) := Frame.Run.canonical r
    rw [settle_success_balance hs a]
    by_cases hrec : f.message.context.recipient = a
    · have hempty : r.context.code.size = 0 := by rw [hctx]; exact hself hrec
      rw [run_emptyCode hempty hpc t] at hx
      cases hx
      exact bent
    · have hr : r.context.recipient ≠ a := by rw [hctx]; exact hrec
      have hf : FLe (totalEther f.checkpoint.world.state) r.state := by
        have := enterWith_fle (B := totalEther f.checkpoint.world.state) (Nat.le_refl _) hB
          f.checkpoint
        rw [henter] at this
        exact this
      exact Nat.le_trans bent (run_balMono_plain hB t (by rw [hctx]; exact hn)
        (by rw [hctx]; exact hpre) hr (kent.prot hp) (by rw [kent.code]; exact hcode) hf x hx
        (by rw [hx]; exact settle_success_rawFinished hs))

/-- **At the settlement of a top-level message, a plain account's balance is at least where the
message starts**, if no authorization of the message recovers to it, it is not a precompile, and
the message's caller is another account or it carries no value. -/
theorem topLevel_settlement_balMono {input : TopLevel.Input} {run : TopLevel.Result} {a : Address}
    (hn : input.message.context.block.rules.stateGas = none)
    (hpre : ¬ input.message.context.block.rules.isPrecompile a)
    (hauth : NoAuthorizationBy a input.authorizationList) (hin : InputCodeOK input)
    (hcn : (input.checkpoint.world.state.get a).nonce ≠ 0)
    (hcode : (input.checkpoint.world.state.get a).code.size = 0)
    (hcaller : input.message.context.caller ≠ a ∨ messageEther input.message = 0)
    (hB : totalEther input.checkpoint.world.state < 2 ^ 256)
    (h : TopLevel.run input = .ok run) :
    bal input.checkpoint.world.state a ≤ bal (run.settlement input).state a := by
  unfold TopLevel.run at h
  obtain ⟨prepared, hp, h⟩ := Except.bind_eq_ok h
  cases prepared with
  | refused refusal =>
    cases h
    cases refusal <;> exact Nat.le_refl _
  | frame m cp refund =>
    have kept := prepare_kept_of_not hauth hn hp
    have hb := prepare_checkpoint_block hn hp
    obtain ⟨hcpb, -, hmc, hmv, hmt⟩ := topPrepare_etherCuts hn hp a
      (code := ⟨Array.replicate 24 0⟩) (by decide)
    have hcp0 : (cp.world.state.get a).nonce ≠ 0 := by rw [kept.nonce]; exact hcn
    have hdep := prepared_dep_of_nonce hcp0 hp
    have hself := prepare_plain_code hn hin hauth hcode hp
    have hcpB : totalEther cp.world.state < 2 ^ 256 :=
      Nat.lt_of_le_of_lt (prepare_fle hn (Nat.le_refl _) hp) hB
    change (Frame.mk m cp).runTop.map (.frame ⟨m, cp⟩ refund) = .ok run at h
    obtain ⟨top, htop, rfl⟩ := map_ok_source h
    rw [← hcpb]
    cases top with
    | halt | revert =>
      simp only [TopLevel.Result.settlement, hn]
      exact Nat.le_refl _
    | success out gas meter world sub trail =>
      have hmcaller : m.context.caller ≠ a ∨ messageEther m = 0 := by
        rcases hcaller with hc | hc
        · exact .inl (by rw [hmc]; exact hc)
        · refine .inr ?_
          unfold messageEther at hc ⊢
          rw [hmt, hmv]
          exact hc
      have k := runTop_balMono (f := ⟨m, cp⟩) (by rw [hb]; exact hn) (by rw [hb]; exact hpre)
        (kept.prot (Or.inl hcn))
        (by rw [kept.code]; exact hcode) hdep
        (fun hrec => hself (hdep.resolve_right (fun hne => hne hrec)) hrec) hmcaller hcpB htop
      simp only [TopLevel.Result.settlement, hn]
      exact k

/-! ## 3. A transaction, a system call, a block's operations -/

/-- A legacy deletion of another account leaves `a`'s balance. -/
theorem selfDestructStep_bal_ne {rules : ForkRules} (hn : rules.stateGas = none) {s : State}
    {a b : Address} (hne : b ≠ a) : bal (selfDestructStep rules s b) a = bal s a := by
  unfold selfDestructStep
  rw [hn]
  exact balance_destroyAccount_ne hne

/-- A fold whose every step leaves `a`'s balance leaves it. -/
theorem bal_foldl_eq {α : Type} {a : Address} {f : State → α → State} :
    ∀ {xs : List α} {s : State}, (∀ st x, x ∈ xs → bal (f st x) a = bal st a) →
      bal (xs.foldl f s) a = bal s a
  | [], _, _ => rfl
  | x :: xs, s, h => by
    rw [List.foldl_cons, bal_foldl_eq (fun st y hy => h st y (List.mem_cons_of_mem _ hy)),
      h s x List.mem_cons_self]

/-- **A transaction cannot lower the balance of a plain account that neither sends it nor
authorizes in it**, under the forks without state gas whose `SELFDESTRUCT` schedules only an
account created in the same transaction, if the account is not a precompile and the total ether
where the transaction starts is below `2^256`. It may be the coinbase, a value recipient or a
`SELFDESTRUCT` beneficiary: those are credits. -/
theorem transaction_balMono {block : BlockContext} {q : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {run : Transaction.Result} {next : BlockOutput}
    {a : Address} {n : UInt64} {code : ByteArray} (hn : block.rules.stateGas = none)
    (honly : block.rules.settlement.selfdestructOnlyCreated = true)
    (hpre : ¬ block.rules.isPrecompile a) (hsender : recoverSender block.chainId tx ≠ .ok a)
    (hauth : NoAuthorizationBy a tx.authorizationList) (hn0 : n ≠ 0) (hsize : code.size = 0)
    (hc : KeptAs a n code q) (hB : totalEther q < 2 ^ 256)
    (h : Transaction.run block q bout tx index = .ok (run, next)) :
    bal q a ≤ bal run.state a := by
  have hb := transaction_bound hn hB h
  rw [← txSettledState_of_run h]
  unfold Transaction.run at h
  obtain ⟨admitted, had, h⟩ := Except.bind_eq_ok h
  obtain ⟨prepared, hp, h⟩ := Except.bind_eq_ok h
  obtain ⟨message, hm, h⟩ := Except.bind_eq_ok h
  unfold Transaction.settle at h
  obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
  cases h
  have hne : admitted.sender ≠ a := by
    intro he
    apply hsender
    rw [← he]
    exact transaction_admitted_sender had
  have hin := transaction_prepare_keptAs hn0 hc hne hp
  obtain ⟨-, hauths, hblk, hsd, hca⟩ :=
    transaction_prepare_nonce (code := code) ⟨by rw [hc.1]; exact hn0, hc.2⟩
      (transaction_admitted_sender_nonce had) hp
  obtain ⟨-, -, hcodeOK, -⟩ := transaction_prepare_start hp
  obtain ⟨hcaller, -, -, hbalp⟩ := transaction_prepare_etherCuts hp
  have hrun := Except.mapError_eq_ok_iff.mp hm
  have notDeleted := (topLevel_settlement_plainKept (by rw [hblk]; exact hn)
    (by rw [hblk]; exact honly) (by rw [hblk]; exact hpre) (hauths ▸ hauth) hcodeOK hn0 hsize hin
    hsd hca hrun).2
  obtain ⟨B1, hf1, -, hle⟩ := hb.frames
  have hset := topLevel_settlement_balMono (by rw [hblk]; exact hn) (by rw [hblk]; exact hpre)
    (hauths ▸ hauth) hcodeOK (by rw [hin.1]; exact hn0) (by rw [hin.2]; exact hsize)
    (.inl (by rw [hcaller]; exact hne)) (Nat.lt_of_le_of_lt hf1 (by have := hb.lt; omega)) hrun
  unfold txSettledState
  dsimp only
  rw [scanl_getLast, scanl_getLast, bal_foldl_eq (fun st x _ => sweepStep_balance st a x),
    bal_foldl_eq (fun st x hx => selfDestructStep_bal_ne (by rw [hblk]; exact hn)
      (fun he : x = a => notDeleted (by rw [← he]; exact Std.HashSet.mem_toList.mp hx)))]
  rw [← hbalp a hne]
  exact Nat.le_trans hset (Nat.le_trans (hb.refund_balance_mono a) (hb.tip_balance_mono a))

/-- A system call's input is the system call's message on the state it starts from. -/
theorem systemRun_input_eq {block : BlockContext} {q : State} {target : Address} {data : Bytes}
    {sr : SystemCall.Result} (h : SystemCall.run block q target (q.getCode target) data = .ok sr) :
    sr.input = TopLevel.systemInput block q target (q.getCode target) data := by
  unfold SystemCall.run at h
  obtain ⟨run, _, h⟩ := Except.bind_eq_ok h
  obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
  cases h
  rfl

/-- **A system call cannot lower a plain account's balance**, whatever code it runs: it carries
no value. -/
theorem systemRun_balMono {block : BlockContext} {q : State} {target a : Address}
    {data : Bytes} {sr : SystemCall.Result} {n : UInt64} {code : ByteArray}
    (hn : block.rules.stateGas = none) (hpre : ¬ block.rules.isPrecompile a) (hn0 : n ≠ 0)
    (hsize : code.size = 0) (hc : KeptAs a n code q) (hB : totalEther q < 2 ^ 256)
    (h : SystemCall.run block q target (q.getCode target) data = .ok sr) :
    bal q a ≤ bal sr.settlement.state a := by
  obtain ⟨hq, hb, hin, -, hrun⟩ := systemRun_input h
  have hinput := systemRun_input_eq h
  have hstate : sr.settlement.state = (sr.messageResult.settlement sr.input).state := rfl
  rw [hstate]
  have hv := (systemInput_message block q target (q.getCode target) data).2.2.2.2
  have k := topLevel_settlement_balMono (by rw [hb]; exact hn) (by rw [hb]; exact hpre)
    (by rw [hinput]; intro auth hauth; exact nomatch hauth) hin
    (by rw [hq, hc.1]; exact hn0) (by rw [hq, hc.2]; exact hsize)
    (.inr (by rw [hinput]; unfold messageEther; rw [hv]; exact ite_self 0))
    (by rw [hq]; exact hB) hrun
  rw [hq] at k
  exact k

/-- **A recorded run of operations that leave a plain account alone cannot lower its balance**,
under the forks without state gas whose `SELFDESTRUCT` schedules only an account created in the
same transaction, if the account is not a precompile and the total ether where the run starts is
below `2^256`. Its nonce and code are kept too (`body_plainKept`), and the total stays below
`2^256`. -/
theorem body_balMono {block : BlockContext} {q : Jaune.Body.InterimResult}
    {ops : List BodyOperation} {res : Body.RecordedResult} {a : Address} {n : UInt64}
    {code : ByteArray} (hn : block.rules.stateGas = none)
    (honly : block.rules.settlement.selfdestructOnlyCreated = true)
    (hpre : ¬ block.rules.isPrecompile a) (hn0 : n ≠ 0) (hsize : code.size = 0)
    (hops : ∀ op ∈ ops, OpLeavesPlain block a op)
    (hc : KeptAs a n code q.state) (hB : totalEther q.state < 2 ^ 256)
    (h : Body.runRecorded block q ops = .ok res) :
    bal q.state a ≤ bal res.final.state a ∧ totalEther res.final.state < 2 ^ 256 := by
  induction ops generalizing q res with
  | nil =>
    cases h
    exact ⟨Nat.le_refl _, hB⟩
  | cons op ops ih =>
    unfold Body.runRecorded at h
    obtain ⟨⟨rec, next⟩, hstep, h⟩ := Except.bind_eq_ok h
    obtain ⟨⟨tail, endPrefix⟩, hbody, h⟩ := Except.bind_eq_ok h
    cases h
    have hop := hops op List.mem_cons_self
    have hstep' : Body.runRecorded block q [op] = .ok ⟨[rec], next⟩ := by
      simp only [Body.runRecorded, hstep, bind, Except.bind, pure, Except.pure]
    have hkept : KeptAs a n code next.state :=
      body_plainKept (ops := [op]) (res := ⟨[rec], next⟩) hn honly hpre hn0 hsize
        (fun o ho => by rw [List.mem_singleton.mp ho]; exact hop) hc hstep'
    have hnext : bal q.state a ≤ bal next.state a ∧ totalEther next.state < 2 ^ 256 := by
      cases op with
      | transaction tx idx =>
        simp only [Body.stepRecorded, Body.stepWith] at hstep
        obtain ⟨⟨run, bout⟩, hrun, hstep⟩ := Except.bind_eq_ok hstep
        cases hstep
        refine ⟨transaction_balMono hn honly hpre hop.1 hop.2 hn0 hsize hc hB hrun, ?_⟩
        have hb := transaction_bound hn hB hrun
        exact Nat.lt_of_le_of_lt (hb.final_le (by rw [transaction_block hrun]; exact hn)) hB
      | systemCall address data idx =>
        simp only [Body.stepRecorded, Body.stepWith] at hstep
        obtain ⟨bytes, _, hstep⟩ := Except.bind_eq_ok hstep
        obtain ⟨sr, hsr, hstep⟩ := Except.bind_eq_ok hstep
        cases hstep
        have hsr' := Except.mapError_eq_ok_iff.mp hsr
        refine ⟨systemRun_balMono hn hpre hn0 hsize hc hB hsr', ?_⟩
        obtain ⟨heq, hok⟩ := systemRun_bound hn hB hsr'
        have hle := settlement_le (B := totalEther q.state) (le_of_eq heq) hok
        exact Nat.lt_of_le_of_lt hle hB
      | _ => exact hop.elim
    obtain ⟨b1, t1⟩ := hnext
    obtain ⟨b2, t2⟩ := ih (res := ⟨tail, endPrefix⟩)
      (fun o ho => hops o (List.mem_cons_of_mem _ ho)) hkept t1 hbody
    exact ⟨Nat.le_trans b1 b2, t2⟩

end Blanc.Chain

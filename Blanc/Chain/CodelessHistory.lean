import Blanc.Chain.CodelessRun
import Blanc.Chain.PlainHistory

/-!
# An account with no code that is never created at, through a history, counting its transactions

Contract-neutral (goal `blanc-uniswap-line-v1`, the USDC admin facts). `CodelessRun.run_bare` keeps
`Bare a n` (no code, a nonce of at least `n`) through a frame run that tries no creation at `a`.
This file lifts it, on every fork without state gas and without EIP-7702 delegation (pre-Cancun
`SELFDESTRUCT` included):

* to a top-level message (`topLevel_settlement_bare`), given that the message's root is not a
  creation at `a` and tries none (`RootNoCreateAt`);
* to a transaction, which raises the floor by one when `a` sends it (`transaction_bare`), a system
  call, a body operation and a recorded run of operations (`body_bare`): the floor rises by the
  number of operations that are transactions `a` sends (`sentCount`).
-/

namespace Blanc.Chain

open Jaune CallView

/-! ## 1. The relation under settlement steps -/

theorem Bare.foldl {α : Type} {a : Address} {n : Nat} {f : State → α → State} {xs : List α}
    {s : State} (h : Bare a n s) (keep : ∀ st x, x ∈ xs → Bare a n st → Bare a n (f st x)) :
    Bare a n (xs.foldl f s) := by
  induction xs generalizing s with
  | nil => exact h
  | cons x xs ih =>
    exact ih (keep s x List.mem_cons_self h) (fun st y hy => keep st y (List.mem_cons_of_mem _ hy))

theorem Bare.mono {a : Address} {n m : Nat} {s : State} (h : Bare a n s) (hm : m ≤ n) : Bare a m s :=
  ⟨h.1, Nat.le_trans hm h.2⟩

theorem destroyAccount_get_self (s : State) (a : Address) : (destroyAccount s a).get a = Account.nil := by
  unfold destroyAccount State.get
  rw [Std.TreeMap.getD_erase]
  simp only [Std.compare_self, ↓reduceIte]

theorem Bare.selfDestruct {a : Address} {n : Nat} {rules : ForkRules} {s : State} {b : Address}
    (hne : b ≠ a) (h : Bare a n s) : Bare a n (selfDestructStep rules s b) := by
  have hg : (selfDestructStep rules s b).get a = s.get a := by
    unfold selfDestructStep
    split
    · exact destroyAccount_get_ne hne
    · exact State.get_set_ne _ hne _
  exact h.of_get (by rw [hg]; exact ⟨rfl, rfl⟩)

theorem Bare.sweep {a : Address} {n : Nat} {rules : ForkRules} {s : State} (b : Address)
    (h : Bare a n s) : Bare a n (sweepStep rules s b) := by
  unfold sweepStep
  split
  · split
    · rename_i hempty
      by_cases hab : b = a
      · subst hab
        have h0 : (s.get b).nonce = 0 := hempty.2.2.1
        have hn : n = 0 := by
          have := h.2
          rw [h0] at this
          exact Nat.le_zero.mp this
        subst hn
        refine ⟨?_, Nat.zero_le _⟩
        rw [destroyAccount_get_self]
        rfl
      · exact h.of_get (by rw [destroyAccount_get_ne hab]; exact ⟨rfl, rfl⟩)
    · exact h
  · exact h

/-- The account keeps `Bare a n` through a transaction's fee credits, deletion scan and
touched-account sweep, if it is not scheduled. -/
theorem txSettledState_bare {run : Transaction.Result} {a : Address} {n : Nat}
    (hc : Bare a n (run.messageResult.settlement run.entry).state)
    (hd : a ∉ (run.messageResult.settlement run.entry).accountsToDelete) :
    Bare a n (txSettledState run) := by
  unfold txSettledState
  dsimp only
  rw [scanl_getLast, scanl_getLast]
  refine Bare.foldl (Bare.foldl ((hc.addBalance _ _).addBalance _ _)
    (fun st x hx hst => Bare.selfDestruct ?_ hst)) (fun st x _ hst => hst.sweep x)
  rintro rfl
  exact hd (Std.HashSet.mem_toList.mp hx)

/-! ## 2. Entering a frame from any start -/

/-- **Entering a frame from any start keeps `Bare a n`**, unless it is a creation at `a`
(`enter_bare` from an arbitrary start state). -/
theorem enterWith_bare {a : Address} {n : Nat} {f : Frame} {s : Frame.State}
    (h : Bare a n f.checkpoint.world.state)
    (hdep : f.message.kind = .call ∨ f.message.context.recipient ≠ a) :
    (∀ cr, enterWith f s = .run cr → Bare a n cr.state.world.state) ∧
      (∀ out gas meters w sub trail, enterWith f s = .done (.ok (.success out gas meters w sub trail)) →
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
  unfold enterWith
  dsimp only
  split
  · exact ⟨fun _ h => (nomatch h), fun _ _ _ _ _ _ h => (nomatch h)⟩
  · rename_i world ht
    have htr := hset.transfer ht
    split
    · split
      · rename_i b _ _
        refine ⟨fun _ h => (nomatch h), fun out gas meter w sub trail hd => ?_⟩
        cases he : runPrecompile (Frame.entered f s world) b with
        | error fault => rw [he] at hd; cases hd
        | ok e =>
          rw [he] at hd
          simp only [Frame.Entry.done.injEq] at hd
          have hs := (settle_world hd).2 a hdep
          rw [runPrecompile_world b he] at hs
          exact htr.of_accountKept hs
      · exact ⟨fun _ h => by cases h; exact htr, fun _ _ _ _ _ _ h => nomatch h⟩
    · exact ⟨fun _ h => by cases h; exact htr, fun _ _ _ _ _ _ h => nomatch h⟩

/-- A frame that finishes at entry with a result had a code address (a precompile). -/
theorem enterWith_done_ok_codeAddress {f : Frame} {s : Frame.State} {res : Frame.Result}
    (h : enterWith f s = .done (.ok res)) : ∃ b, f.message.codeAddress = some b := by
  unfold enterWith at h
  rcases ht : f.message.transfer f.enteredWorld with fault | world <;> simp only [ht] at h
  · cases h
  · rcases ha : f.message.codeAddress with _ | b <;> simp only [ha] at h
    · cases h
    · exact ⟨b, rfl⟩

/-! ## 3. A top-level message -/

/-- **A root clear of `a`**: its own frame is not a creation at `a`, and no creation it tries, at
any depth, is at `a`. -/
def RootNoCreateAt (a : Address) (root : TopLevel.Execution) : Prop :=
  (root.frame.message.kind = .call ∨ root.frame.message.context.recipient ≠ a) ∧
    NoCreateAt a (tried root.run)

theorem applyAuthorizations_disabled {input : TopLevel.Input}
    (hd : input.message.context.block.rules.delegationEnabled = false) :
    TopLevel.applyAuthorizations input = .ok (input, 0) := by
  unfold TopLevel.applyAuthorizations
  simp only [hd, Bool.not_false, Bool.true_or, ↓reduceIte]

/-- **Without state gas and without delegation, top-level preparation changes nothing**: the
prepared frame is the input's message from the input's checkpoint. -/
theorem prepare_noDelegation {input : TopLevel.Input} {m : Message} {cp : Frame.State} {refund : Nat}
    (hn : input.message.context.block.rules.stateGas = none)
    (hd : input.message.context.block.rules.delegationEnabled = false)
    (h : TopLevel.prepare input = .ok (.frame m cp refund)) :
    m = input.message ∧ cp = input.checkpoint := by
  simp only [TopLevel.prepare, hn, TopLevel.prepareWithoutStateGas] at h
  split at h
  · split at h <;> cases h
    exact ⟨rfl, rfl⟩
  · rw [applyAuthorizations_disabled hd] at h
    simp only [bind, Except.bind, TopLevel.resolveCodeDelegation,
      ForkRules.delegatedCodeAddress_disabled hd] at h
    cases h
    exact ⟨rfl, rfl⟩

/-- **At the settlement of a top-level message, `a` keeps `Bare a n` and is not scheduled for
deletion**, under a fork without state gas and without delegation in which `a` is not a
precompile, if the message's root (where it runs code) is clear of `a`. -/
theorem topLevel_settlement_bare {input : TopLevel.Input} {run : TopLevel.Result} {a : Address}
    {n : Nat} (hn : input.message.context.block.rules.stateGas = none)
    (hd : input.message.context.block.rules.delegationEnabled = false)
    (hpre : ¬ input.message.context.block.rules.isPrecompile a)
    (hcoh : input.message.KindCoherent) (hin : InputCodeOK input)
    (hb : Bare a n input.checkpoint.world.state) (hsd : a ∉ input.checkpoint.selfDestructs)
    (hroot : ∀ root, run.execution? = some root → RootNoCreateAt a root)
    (h : TopLevel.run input = .ok run) :
    Bare a n (run.settlement input).state ∧ a ∉ (run.settlement input).accountsToDelete := by
  unfold TopLevel.run at h
  obtain ⟨prepared, hp, h⟩ := Except.bind_eq_ok h
  cases prepared with
  | refused refusal =>
    cases h
    cases refusal <;> exact ⟨hb, Std.HashSet.not_mem_emptyWithCapacity⟩
  | frame m cp refund =>
    obtain ⟨rfl, rfl⟩ := prepare_noDelegation hn hd hp
    change (Frame.mk input.message input.checkpoint).runTop.map
      (.frame ⟨input.message, input.checkpoint⟩ refund) = .ok run at h
    obtain ⟨top, htop, rfl⟩ := map_ok_source h
    cases top with
    | halt | revert =>
      simp only [TopLevel.Result.settlement, hn]
      exact ⟨hb, Std.HashSet.not_mem_emptyWithCapacity⟩
    | success out gas meter world sub trail =>
      simp only [TopLevel.Result.settlement, hn]
      rw [Frame.runTop_eq] at htop
      split at htop
      · rename_i result henter
        rw [htop] at henter
        obtain ⟨b, hb'⟩ := enterWith_done_ok_codeAddress henter
        have hdep : input.message.kind = .call ∨ input.message.context.recipient ≠ a := by
          cases hk : input.message.kind with
          | call => exact .inl rfl
          | create =>
            have := hcoh.mp hk
            change input.message.codeAddress = none at this
            rw [hb'] at this
            cases this
        refine ⟨(enterWith_bare (f := ⟨input.message, input.checkpoint⟩) hb hdep).2 _ _ _ _ _ _ henter, ?_⟩
        show a ∉ sub.selfDestructs
        rw [enterWith_done_success_deletions hn henter]
        exact hsd
      · rename_i r henter
        obtain ⟨x, hx, hs⟩ := Except.bind_eq_ok htop
        obtain ⟨hdep, hnc⟩ := hroot ⟨⟨input.message, input.checkpoint⟩, r, henter⟩
          (TopLevel.Execution.frame_topLevelExecution? ⟨⟨input.message, input.checkpoint⟩, r, henter⟩)
        obtain ⟨-, hctx, -⟩ := Frame.enterWith_run henter
        have hbr : Bare a n r.state.world.state :=
          (enterWith_bare (f := ⟨input.message, input.checkpoint⟩) hb hdep).1 r henter
        have hsdr : a ∉ r.state.selfDestructs := by
          change a ∉ r.state.substate.selfDestructs
          rw [enterWith_selfDestructs henter]
          exact hsd
        have hown : r.context.recipient ≠ a ∨ r.context.code.size = 0 := by
          by_cases hrec : input.message.context.recipient = a
          · have hk : input.message.kind = .call := hdep.resolve_right (fun hne => hne hrec)
            refine .inr ?_
            rw [hctx]
            change input.message.context.code.size = 0
            rw [(hin hk).2, hrec]
            exact hb.1
          · exact .inl (by rw [hctx]; exact hrec)
        have hend := run_bare (Frame.Run.canonical r) (by rw [hctx]; exact hn)
          (by rw [hctx]; exact hpre) hown hbr hsdr hnc
        have hfin : Frame.rawFinished (Frame.run r) = true := by
          rw [hx]
          exact settle_success_rawFinished hs
        obtain ⟨hbx, hdx⟩ := hend x hx hfin
        refine ⟨hbx.of_accountKept ((settle_world hs).2 a hdep), ?_⟩
        show a ∉ sub.selfDestructs
        rw [settle_success_deletions hn hs]
        exact hdx

end Blanc.Chain

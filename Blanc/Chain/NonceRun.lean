import Blanc.Chain.PlainHistory

/-! A positive account nonce bound persists through native frame execution, including calls
tried in children whose results are rolled back. -/

namespace Blanc.Chain

open Jaune CallView

open private spawn_from_nonce from Blanc.Chain.CodeHistoryConstructor

/-- The account's nonce, read as a natural number, is at least `n`. -/
def NonceAtLeast (a : Address) (n : Nat) (s : State) : Prop :=
  n ≤ (s.get a).nonce.toNat

theorem NonceAtLeast.nonce_ne_zero {a : Address} {n : Nat} {s : State}
    (h : NonceAtLeast a n s) (hn : 0 < n) : (s.get a).nonce ≠ 0 := by
  intro hz
  unfold NonceAtLeast at h
  rw [hz, UInt64.toNat_zero] at h
  exact Nat.not_lt_of_ge h hn

theorem NonceAtLeast.of_accountKept {a : Address} {n : Nat} {w w' : World}
    (h : NonceAtLeast a n w.state) (kept : AccountKept a w w') : NonceAtLeast a n w'.state := by
  unfold NonceAtLeast
  rw [kept.nonce]
  exact h

theorem NonceAtLeast.setBalance {a : Address} {n : Nat} {s : State}
    (h : NonceAtLeast a n s) (hn : 0 < n) (b : Address) (v : U256) :
    NonceAtLeast a n (s.setBalance b v) := by
  unfold NonceAtLeast
  rw [(State.setBalance_get_protected (Or.inl (h.nonce_ne_zero hn)) b v).2.2]
  exact h

/-- The increment guard makes the word increment a natural-number increment at its address. -/
theorem incrementNonce_get_toNat_self {s : State} {b : Address}
    (hmax : (s.get b).nonce ≠ UInt64.max) :
    ((s.incrementNonce b).get b).nonce.toNat = (s.get b).nonce.toNat + 1 := by
  rw [State.incrementNonce_get_self hmax]
  change ((s.get b).nonce + 1).toNat = _
  have hlt : (s.get b).nonce.toNat < 2 ^ 64 := (s.get b).nonce.toBitVec.isLt
  have hne : (s.get b).nonce.toNat ≠ 2 ^ 64 - 1 := fun he =>
    hmax (UInt64.toNat_inj.mp (he.trans (by decide)))
  have hadd : (s.get b).nonce.toNat + 1 < 2 ^ 64 := by omega
  rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt hadd]

theorem NonceAtLeast.incrementNonce {a b : Address} {n : Nat} {s : State}
    (h : NonceAtLeast a n s) (hmax : (s.get b).nonce ≠ UInt64.max) :
    NonceAtLeast a n (s.incrementNonce b) := by
  unfold NonceAtLeast
  by_cases hab : b = a
  · subst b
    rw [incrementNonce_get_toNat_self hmax]
    exact Nat.le_trans h (Nat.le_succ _)
  · rw [show (s.incrementNonce b).get a = s.get a from State.get_writeAccount_ne _ _ hab _]
    exact h

private theorem nonceBound_closed (a : Address) (n : Nat) (hn : 0 < n) (ctx : CallContext) :
    ClosedG (fun s _ => NonceAtLeast a n s) ctx where
  storage _ s _ k v h := by
    unfold NonceAtLeast
    by_cases ha : ctx.recipient = a
    · subst a; rw [State.setStorageValue_get_self]; exact h
    · rw [State.setStorageValue_get_ne _ ha]; exact h
  transient _ _ _ _ _ h := h
  nonce _ _ _ h hmax := h.incrementNonce hmax
  balance _ _ _ b v h := h.setBalance hn b v
  present _ s _ b v h := by
    unfold NonceAtLeast
    by_cases hb : b = a
    · subst b; rw [State.get_setPresent_self]; exact h
    · rw [State.get_setPresent_ne _ hb]; exact h

private theorem step_nonce_atLeast {a : Address} {n : Nat} {r : Frame.Running} {out : Step}
    (hn : 0 < n) (h : NonceAtLeast a n r.state.world.state) (hs : step r = .ok out) :
    StepWK (fun s _ => NonceAtLeast a n s) out :=
  step_wkG (nonceBound_closed a n hn r.context) h hs

private theorem spawn_nonce_atLeast {a : Address} {n : Nat} {r : Frame.Running}
    {f : Frame} {p : Pending} {pc : Nat} (hn : 0 < n)
    (legacy : r.context.block.rules.stateGas = none)
    (h : NonceAtLeast a n r.state.world.state) (hs : step r = .ok (.spawn f p pc)) :
    NonceAtLeast a n f.checkpoint.world.state ∧
      (f.message.kind = .call ∨ f.message.context.recipient ≠ a) :=
  ⟨step_nonce_atLeast hn h hs, (spawn_from_nonce legacy (h.nonce_ne_zero hn) hs).2⟩

private theorem enteredWorld_nonce_atLeast {a : Address} {n : Nat} {f : Frame}
    (h : NonceAtLeast a n f.checkpoint.world.state)
    (hd : f.message.kind = .call ∨ f.message.context.recipient ≠ a) :
    NonceAtLeast a n f.enteredWorld.state := by
  unfold Frame.enteredWorld
  cases hk : f.message.kind with
  | call => exact h
  | create => exact h.of_accountKept (createSetUp_kept (hd.resolve_left (by rw [hk]; decide)))

private theorem afterWorld_nonce_atLeast {a : Address} {n : Nat} {cp : Frame.State} {res : Frame.Result}
    (h : NonceAtLeast a n cp.world.state)
    (hres : ∀ o g m w sub tr, res = .success o g m w sub tr → NonceAtLeast a n w.state) :
    NonceAtLeast a n (afterWorld cp res).state := by
  cases res with
  | success o g m w sub tr => exact hres o g m w sub tr rfl
  | revert | halt => exact h

private def EndNonce (a : Address) (n : Nat) : Frame.Run.End → Prop
  | .at r => NonceAtLeast a n r.state.world.state
  | .exit out => ∀ e, out = .ok e → NonceAtLeast a n e.state.world.state

private theorem settled_nonce_atLeast {a : Address} {n : Nat} {f : Frame} {raw : Except Fault Frame.Exit}
    (hd : f.message.kind = .call ∨ f.message.context.recipient ≠ a)
    (hraw : EndNonce a n (.exit raw)) {o g m w sub tr}
    (h : raw >>= settle f = .ok (.success o g m w sub tr)) : NonceAtLeast a n w.state := by
  obtain ⟨e, hr, hs⟩ := Except.bind_eq_ok h
  exact (hraw e hr).of_accountKept ((settle_world hs).2 a hd)

/-- Both the reached endpoint and every tried call's start preserve the same positive bound.
On a child rollback, continuation uses the child checkpoint's bound. -/
private theorem run_nonce_atLeast {a : Address} {n : Nat} {r : Frame.Running} {end_ : Frame.Run.End}
    (t : Frame.Run r end_) (hn : 0 < n) :
    r.context.block.rules.stateGas = none →
    NonceAtLeast a n r.state.world.state →
    EndNonce a n end_ ∧
      ∀ made inside after, Item.call made inside after ∈ everywhere (tried t) →
        NonceAtLeast a n made.start.state := by
  induction t with
  | stop r =>
    intro _ h
    refine ⟨h, ?_⟩
    intro made inside after seen
    simp only [tried, everywhere, List.not_mem_nil] at seen
  | halt hs =>
    intro _ h
    refine ⟨fun e he => step_nonce_atLeast (out := .exit e) hn h (by rw [hs, he]; rfl), ?_⟩
    intro made inside after seen
    simp only [tried, everywhere, List.mem_cons, List.not_mem_nil, reduceCtorEq, or_false] at seen
  | @next r pc s end_ hs rest ih =>
    intro legacy h
    obtain ⟨hEnd, hTried⟩ := ih legacy (step_nonce_atLeast hn h hs)
    refine ⟨hEnd, ?_⟩
    intro made inside after seen
    apply hTried made inside after
    simpa only [tried, everywhere, List.mem_cons, reduceCtorEq, false_or] using seen
  | @callDone r f p pc res s end_ hs he hres rest ih =>
    intro legacy h
    obtain ⟨hcp, hd⟩ := spawn_nonce_atLeast hn legacy h hs
    have kept := enterWith_keeps_account a f f.startState (.inl (hcp.nonce_ne_zero hn)) hd
    obtain ⟨result, rfl, hw⟩ := resumeCaller_ok_world hres
    have hmid : NonceAtLeast a n s.world.state := by
      rw [hw]
      exact afterWorld_nonce_atLeast hcp fun _ _ _ _ _ _ hr =>
        hcp.of_accountKept (kept.2 _ _ _ _ _ _ (hr ▸ he))
    obtain ⟨hEnd, hTried⟩ := ih legacy hmid
    refine ⟨hEnd, ?_⟩
    intro made inside after seen
    simp only [tried, everywhere, List.mem_cons, reduceCtorEq, false_or, List.nil_append] at seen
    rcases seen with same | later
    · rw [Item.call.injEq] at same
      rw [same.1]
      exact enteredWorld_nonce_atLeast hcp hd
    · exact hTried made inside after later
  | @callRan r f p pc cr raw s end_ hs he child hres rest ihc ih =>
    intro legacy h
    obtain ⟨hcp, hd⟩ := spawn_nonce_atLeast hn legacy h hs
    have kept := enterWith_keeps_account a f f.startState (.inl (hcp.nonce_ne_zero hn)) hd
    have hcr := hcp.of_accountKept (kept.1 cr he)
    obtain ⟨hRaw, hChild⟩ := ihc ((step_spawn_enter_context hs he).1 ▸ legacy) hcr
    obtain ⟨result, hr, hw⟩ := resumeCaller_ok_world hres
    have hmid : NonceAtLeast a n s.world.state := by
      rw [hw]
      exact afterWorld_nonce_atLeast hcp fun _ _ _ _ _ _ hr' =>
        settled_nonce_atLeast hd hRaw (hr.trans (congrArg Except.ok hr'))
    obtain ⟨hEnd, hTried⟩ := ih legacy hmid
    refine ⟨hEnd, ?_⟩
    intro made inside after seen
    simp only [tried, everywhere, List.mem_cons, List.mem_append, reduceCtorEq, false_or] at seen
    rcases seen with same | inChild | later
    · rw [Item.call.injEq] at same
      rw [same.1]
      exact hcr
    · exact hChild made inside after inChild
    · exact hTried made inside after later
  | @callDoneEnd r f p pc res out hs he hres =>
    intro legacy h
    obtain ⟨hcp, hd⟩ := spawn_nonce_atLeast hn legacy h hs
    refine ⟨?_, ?_⟩
    · intro e he'
      subst out
      obtain ⟨result, rfl, hw⟩ := resumeCaller_error_world hres
      rw [hw]
      have kept := enterWith_keeps_account a f f.startState (.inl (hcp.nonce_ne_zero hn)) hd
      exact afterWorld_nonce_atLeast hcp fun _ _ _ _ _ _ hr =>
        hcp.of_accountKept (kept.2 _ _ _ _ _ _ (hr ▸ he))
    · intro made inside after seen
      simp only [tried, everywhere, List.mem_cons, List.not_mem_nil, reduceCtorEq,
        false_or, or_false, List.nil_append] at seen
      rw [Item.call.injEq] at seen
      rw [seen.1]
      exact enteredWorld_nonce_atLeast hcp hd
  | @callRanEnd r f p pc cr raw out hs he child hres ihc =>
    intro legacy h
    obtain ⟨hcp, hd⟩ := spawn_nonce_atLeast hn legacy h hs
    have kept := enterWith_keeps_account a f f.startState (.inl (hcp.nonce_ne_zero hn)) hd
    have hcr := hcp.of_accountKept (kept.1 cr he)
    obtain ⟨hRaw, hChild⟩ := ihc ((step_spawn_enter_context hs he).1 ▸ legacy) hcr
    refine ⟨?_, ?_⟩
    · intro e he'
      subst out
      obtain ⟨result, hr, hw⟩ := resumeCaller_error_world hres
      rw [hw]
      exact afterWorld_nonce_atLeast hcp fun _ _ _ _ _ _ hr' =>
        settled_nonce_atLeast hd hRaw (hr.trans (congrArg Except.ok hr'))
    · intro made inside after seen
      simp only [tried, everywhere, List.mem_cons, reduceCtorEq, false_or, List.append_nil] at seen
      rcases seen with same | inChild
      · rw [Item.call.injEq] at same
        rw [same.1]
        exact hcr
      · exact hChild made inside after inChild

/-- A native frame run's raw exit, including a revert or halt, preserves the nonce bound. -/
theorem frame_raw_nonce_atLeast {a : Address} {n : Nat} {r : Frame.Running}
    {out : Except Fault Frame.Exit} {e : Frame.Exit} (t : Frame.Run r (.exit out))
    (hn : 0 < n) (legacy : r.context.block.rules.stateGas = none)
    (h : NonceAtLeast a n r.state.world.state) (he : out = .ok e) :
    NonceAtLeast a n e.state.world.state :=
  (run_nonce_atLeast t hn legacy h).1 e he

/-- The call start view keeps a positive nonce bound through every tried child, at any depth. -/
theorem tried_starts_nonce_atLeast {a : Address} {n : Nat} {r : Frame.Running} {end_ : Frame.Run.End}
    (t : Frame.Run r end_) (hn : 0 < n) (legacy : r.context.block.rules.stateGas = none)
    (h : NonceAtLeast a n r.state.world.state) :
    ∀ made inside after, Item.call made inside after ∈ everywhere (tried t) →
      NonceAtLeast a n made.start.state :=
  (run_nonce_atLeast t hn legacy h).2

end Blanc.Chain

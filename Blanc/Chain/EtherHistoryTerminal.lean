import Blanc.Chain.EtherHistoryBalance
import Blanc.Chain.WordsHistoryMessage

/-! Balance at the successful halt and settlement of a native frame. -/

namespace Blanc.Chain

open Jaune

private theorem creditBeneficiary_balance_mono (a b : Address) {s : Frame.State}
    {v : U256} (rules : ForkRules) (hlt : totalEther s.world.state + v.toNat < 2 ^ 256) :
    bal s.world.state a ≤ bal (s.creditBeneficiary rules b v).world.state a := by
  unfold Frame.State.creditBeneficiary
  split
  · change bal s.world.state a ≤ bal (s.world.state.addBalance b v) a
    by_cases ha : b = a
    · subst b
      rw [(totalEther_addBalance_of_lt hlt).2]
      exact Nat.le_add_right _ _
    · unfold bal State.addBalance
      rw [setBalance_balance, ite_eq_right ha]
  · change bal s.world.state a ≤ bal (s.world.state.setPresent b _) a
    by_cases ha : b = a
    · subst b
      have hfit := Nat.lt_of_le_of_lt (Nat.add_le_add_right (bal_le_totalEther s.world.state a) _) hlt
      unfold bal State.setPresent State.writeAccount
      simp only [Bool.false_eq_true, ↓reduceIte, State.get_insert_self]
      change _ ≤ (s.world.state.balance a + v).toNat
      have hfit' : (s.world.state.balance a).toNat + v.toNat < 2 ^ 256 := hfit
      rw [U256.toNat_add, Nat.lowBits, Nat.mod_eq_of_lt hfit']
      exact Nat.le_add_right _ _
    · have hget := State.get_writeAccount_ne s.world.state .keep ha
        (fun _ => (s.world.state.get b).withBalance (s.world.state.balance b + v))
      exact le_of_eq (congrArg (fun ac : Account => ac.balance.toNat) hget).symm

private theorem debit_credit_balance_mono {s : Frame.State} {w : World} {a donor : Address} {v : U256}
    (hB : totalEther s.world.state < 2 ^ 256) (hd : donor ≠ a)
    (hsub : s.world.subtractBalance donor v = some w) (rules : ForkRules) (beneficiary : Address) :
    bal s.world.state a ≤ bal ((s.withWorld w).creditBeneficiary rules beneficiary v).world.state a := by
  have htotal := totalEther_world_subtractBalance hsub
  have heq := wkb_subtractBalance (s := s) hd (v₀ := balOf s.world a) rfl hsub
  have hbal : bal w.state a = bal s.world.state a :=
    congrArg U256.toNat (show (w.state.get a).balance = (s.world.state.get a).balance from heq)
  exact hbal.ge.trans (creditBeneficiary_balance_mono a beneficiary (s := s.withWorld w)
    (v := v) rules (by change totalEther w.state + v.toNat < _; omega))

private theorem successful_selfdestruct_balance_mono {ctx : CallContext} {s : Frame.State}
    {a : Address} {out : Bytes} {t : Frame.State}
    (hn : ctx.block.rules.stateGas = none) (hB : totalEther s.world.state < 2 ^ 256)
    (hd : ctx.recipient ≠ a) (h : HaltOp.step ctx s .selfdestruct = .ok (.finished out t)) :
    bal s.world.state a ≤ bal t.world.state a := by
  let R : State → TransientStorage → Prop := fun state _ => state = s.world.state
  let M : State → TransientStorage → Prop := fun state _ => bal s.world.state a ≤ bal state a
  have hMR : ∀ u, WK R u → WK M u := by
    intro u hu
    change bal s.world.state a ≤ bal u.world.state a
    rw [show u.world.state = s.world.state from hu]
  have charge (u : Frame.State) (n : Nat) (hu : WK R u) :
      Walk (WK M) (WK R) (u.chargeGas n) :=
    (wk_liftMachine hu _).mono' hMR (fun _ h => h)
  have hrun : ExitWK M (HaltOp.step ctx s .selfdestruct) := by
    simp only [HaltOp.step, hn]
    apply catchHalt_wk
    refine Walk.bind ((wk_popTop (R := R) (s := s) rfl).mono' hMR (fun _ h => h)) ?_
    rintro ⟨beneficiary, p⟩ ⟨hp, _⟩
    cases ctx.block.rules.access <;> simp only
    all_goals repeat' split
    all_goals
      refine Walk.bind (charge _ _ (by exact hp)) ?_
      intro u hu
      refine Walk.bind ((wk_assertDynamic ctx hu).mono' hMR (fun _ h => h)) ?_
      intro _ _
      unfold Frame.State.subtractBalance
      cases hsub : u.world.subtractBalance ctx.recipient _ with
      | none => trivial
      | some w =>
        simp only [Option.map]
        have heq : u.world.state = s.world.state := hu
        have huB : totalEther u.world.state < 2 ^ 256 := by rwa [heq]
        have hmono := debit_credit_balance_mono huB hd hsub ctx.block.rules beneficiary
        have hmove : WK M ((u.withWorld w).creditBeneficiary ctx.block.rules beneficiary (p.balance ctx.recipient)) := by
          change bal s.world.state a ≤ _
          rw [← heq]
          exact hmono
        split
        · apply selfdestructRefund_wk (R := M) _ _ _ _
          unfold WK M
          change _ ≤ bal (((u.withWorld w).creditBeneficiary _ _ _).world.state.setBalance _ _) _
          unfold bal
          rw [setBalance_balance, ite_eq_right hd]
          exact hmove
        · exact hmove
  rw [h] at hrun
  exact hrun

/-- In a covered interpreter, a successful terminal instruction can only lower the balance of
the account executing SELFDESTRUCT. Any beneficiary credit fits under the world bound. -/
theorem finished_step_balance_mono {a : Address} {r : Frame.Running} {out : Bytes} {s : Frame.State}
    (hn : r.context.block.rules.stateGas = none) (hB : totalEther r.state.world.state < 2 ^ 256)
    (hsafe : r.context.recipient = a → r.getOp ≠ some (.halt .selfdestruct))
    (h : step r = .ok (.exit (.finished out s))) :
    bal r.state.world.state a ≤ bal s.world.state a := by
  by_cases hx : r.getOp = some (.halt .selfdestruct)
  · have hne : r.context.recipient ≠ a := fun he => hsafe he hx
    rw [step_of_halt hx] at h
    have hrun : HaltOp.step r.context r.state .selfdestruct = .ok (.finished out s) := by
      cases he : HaltOp.step r.context r.state .selfdestruct with
      | error f => rw [he] at h; cases h
      | ok e => rw [he] at h; cases h; rfl
    exact successful_selfdestruct_balance_mono hn hB hne hrun
  · have he := step_balance a r (.exit (.finished out s)) h hx
    exact le_of_eq (congrArg U256.toNat he).symm

/-- A finished node at an actual terminal visit has the same balance guarantee as its step. -/
theorem finished_node_balance_mono {a : Address} {n : Frame.Run.Node} {out : Bytes} {s : Frame.State}
    (hn : n.start.context.block.rules.stateGas = none) (hB : totalEther n.start.state.world.state < 2 ^ 256)
    (hsafe : n.start.context.recipient = a → n.start.getOp ≠ some (.halt .selfdestruct))
    (hh : n.head = .halt (.ok (.finished out s))) :
    bal n.start.state.world.state a ≤ bal s.world.state a := by
  rcases n with ⟨r, o, t⟩
  cases t with
  | halt h => cases hh; exact finished_step_balance_mono hn hB hsafe h
  | next | callDone | callRan | callDoneEnd | callRanEnd => cases hh

/-- Native successful settlement changes no balance. Code deposit may change an account's code. -/
theorem settle_success_balance {f : Frame} {e : Frame.Exit} {out : Bytes} {gas : Nat}
    {meter : StateGasMeter} {w : World} {sub : Substate} {trail : Trail}
    (h : settle f e = .ok (.success out gas meter w sub trail)) (a : Address) :
    bal w.state a = bal e.state.world.state a := by
  cases e with
  | halted | reverted => cases h
  | finished bytes s =>
    simp only [settle] at h
    split at h
    · cases h; rfl
    · split at h
      · rename_i t ht
        unfold depositCode at ht
        cases hd : chargeDeposit _ _ _ with
        | error p => rw [hd] at ht; cases ht
        | ok d =>
          rw [hd] at ht
          cases ht
          cases h
          change bal (d.world.state.setCode f.message.context.recipient _) a = _
          unfold State.setCode bal
          have hb : ((d.world.state.writeAccount .erase f.message.context.recipient
              (fun ac => { ac with code := ⟨⟨out⟩⟩ })).get a).balance = (d.world.state.get a).balance := by
            by_cases ha : f.message.context.recipient = a
            · rw [← ha]
              exact State.get_writeAccount_balance _ _ _ _ rfl
            · exact congrArg Account.balance (State.get_writeAccount_ne _ _ ha _)
          rw [hb, chargeDeposit_world hd]
          rfl
      · cases h

end Blanc.Chain

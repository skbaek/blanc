import Blanc.Chain.Ether
import Blanc.Chain.EtherMoves
import Blanc.Chain.ScanUndoPlaces

/-! Ether balances on quiet nodes and on calls that finish at entry. -/

namespace Blanc.Chain

open Jaune

private theorem transfer_loss_bound {msg : Message} {w w' : World}
    (ht : msg.transfer w = .ok w') (hB : totalEther w.state < 2 ^ 256) (a : Address) :
    (balOf w a).toNat ≤ (balOf w' a).toNat + (if msg.transfersValue then msg.context.value.toNat else 0) := by
  by_cases hv : msg.transfersValue = true ∧ msg.context.value ≠ 0
  · rw [ite_eq_left hv.1]
    obtain ⟨away, self, _, debit⟩ := transfer_balance ht a
    by_cases hsame : msg.context.caller = msg.context.recipient
    · rw [self hsame]; omega
    by_cases hca : a = msg.context.caller
    · have hh := debit hsame hca
      rw [ite_eq_left hv.1] at hh
      rw [hh]
      by_cases le : msg.context.value ≤ balOf w a
      · have hle := U256.le_iff_toNat_le_toNat.mp le
        rw [U256.toNat_sub_eq_of_le _ _ le]
        omega
      · have hlt : (balOf w a).toNat < msg.context.value.toNat :=
          Nat.lt_of_not_ge fun h => le (U256.le_iff_toNat_le_toNat.mpr h)
        omega
    by_cases hre : a = msg.context.recipient
    · subst a
      have hcredit := transfer_credit_exact ht hB hv hsame
      change (balOf w' msg.context.recipient).toNat =
        (balOf w msg.context.recipient).toNat + msg.context.value.toNat at hcredit
      omega
    · rw [away hca hre]; omega
  · unfold Message.transfer at ht
    rw [ite_eq_right hv] at ht
    cases ht
    omega

/-- A spine edge from a non-call is a plain step and preserves every balance. -/
theorem quiet_parentNext_balance {n m : Frame.Run.Node} (hc : IsCallNode n = false)
    (hn : n.parentNext = some m) (a : Address) :
    balOf m.start.state.world a = balOf n.start.state.world a := by
  rcases n with ⟨r, out, run⟩
  cases run with
  | next hs rest =>
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at hn
    subst m
    refine step_balance a _ _ hs ?_
    intro hsd
    have stop := step_of_halt (l := .selfdestruct) hsd
    rw [stop] at hs
    cases he : HaltOp.step r.context r.state .selfdestruct <;> rw [he] at hs <;> cases hs
  | halt | callDoneEnd | callRanEnd => cases hn
  | callDone | callRan => cases hc

/-- For a call that completes at entry, a loss at resumption is bounded by its value. -/
theorem done_parentNext_balance {n m : Frame.Run.Node} (hd : IsDoneCall n = true)
    (hn : n.parentNext = some m) (hB : totalEther n.start.state.world.state < 2 ^ 256) (a : Address) :
    (balOf n.start.state.world a).toNat ≤ (balOf m.start.state.world a).toNat +
      ((nodeSpawn n).map fun sp => if sp.child.message.transfersValue then sp.child.message.context.value.toNat else 0).getD 0 := by
  rcases n with ⟨r, out, run⟩
  cases run with
  | @callDone r f pend pc res st out hs he hr rest =>
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at hn
    subst m
    change (balOf r.state.world a).toNat ≤ (balOf st.world a).toNat +
      (if f.message.transfersValue then f.message.context.value.toNat else 0)
    obtain ⟨result, hresult, hworld⟩ := resumeCaller_ok_world hr
    rw [hresult] at he
    cases result with
    | success out gas meter w sub trail =>
      have hk : f.message.kind = .call := by
        cases hkind : f.message.kind with
        | call => rfl
        | create =>
          have hc := (step_spawn_kindCoherent hs).1 hkind
          unfold enter enterWith at he
          dsimp only at he
          rw [hc] at he
          split at he <;> cases he
      have hcp := (checkpoint_call_world hs hk).1
      have ht := (enter_call_world hk).2 out gas meter w sub trail he
      have hbounded : totalEther f.checkpoint.world.state < 2 ^ 256 := hcp.symm ▸ hB
      have hl := transfer_loss_bound ht hbounded a
      change st.world = w at hworld
      rw [hworld]
      unfold balOf at hl ⊢
      rw [hcp] at hl
      exact hl
    | revert | halt =>
      change st.world = f.checkpoint.world at hworld
      have hcp := step_balance a _ _ hs (by
        intro hsd
        have stop := step_of_halt (l := .selfdestruct) hsd
        rw [stop] at hs
        cases he' : HaltOp.step r.context r.state .selfdestruct <;> rw [he'] at hs <;> cases hs)
      rw [hworld, hcp]
      omega
  | halt | next | callRan | callDoneEnd | callRanEnd => cases hd

/-- An interval of plain spine edges preserves every balance. -/
theorem quiet_spine_balance {r : Frame.Running} {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out))
    {i k : Nat} {n m : Frame.Run.Node} (hik : i ≤ k)
    (hi : (Frame.Run.spine t)[i]? = some n) (hk : (Frame.Run.spine t)[k]? = some m)
    (quiet : ∀ l node, i ≤ l → l < k → (Frame.Run.spine t)[l]? = some node → IsCallNode node = false)
    (a : Address) : balOf m.start.state.world a = balOf n.start.state.world a := by
  rcases eq_or_lt_of_le hik with rfl | hlt
  · rw [hi, Option.some.injEq] at hk
    rw [hk]
  have hnext : i + 1 < (Frame.Run.spine t).length :=
    Nat.lt_of_le_of_lt hlt (List.getElem?_eq_some_iff.mp hk).1
  let node := (Frame.Run.spine t)[i + 1]
  have hnode : (Frame.Run.spine t)[i + 1]? = some node := List.getElem?_eq_getElem hnext
  have hs := quiet_parentNext_balance (quiet i n (le_refl _) hlt hi) (spine_next t i n node hi hnode) a
  have hrest := quiet_spine_balance t hlt hnode hk (fun l w hil hl hw =>
    quiet l w (Nat.le_trans (Nat.le_succ _) hil) hl hw) a
  exact hrest.trans hs
termination_by k - i

end Blanc.Chain

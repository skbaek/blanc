import Blanc.Chain.FrameFacts

/-! The persistent and transient storage at a committed child return, including code deposit. -/

namespace Blanc.Chain

open Jaune

private theorem storage_after_setCode {w : State} {a b : Address} {code : ByteArray}
    (hc : ((w.setCode b code).get a).code.size ≠ 0) :
    ((w.setCode b code).get a).storage = (w.get a).storage := by
  by_cases h : b = a
  · subst b
    unfold State.setCode State.writeAccount at hc ⊢
    dsimp only at hc ⊢
    split at hc
    · rename_i he
      rw [State.get_erase_self] at hc
      exact (hc rfl).elim
    · rename_i he
      rw [ite_eq_right he, State.get_insert_self]
  · rw [State.setCode, State.get_writeAccount_ne _ _ h _]

/-- A committing settlement changes only code at a creation recipient. Even an empty-code
deposit cannot erase the storage of an account with nonempty code after the settlement. -/
theorem settled_storage {a : Address} {f : Frame} {e : Frame.Exit}
    {out : Bytes} {gas : Nat} {m : StateGasMeter} {w : World} {sub : Substate} {tr : Trail}
    (h : settle f e = .ok (.success out gas m w sub tr)) (hc : (w.state.get a).code.size ≠ 0) :
    (w.state.get a).storage = (e.state.world.state.get a).storage ∧
      w.transientStorage = e.state.world.transientStorage := by
  cases e with
  | reverted o st => simp only [settle] at h; cases h
  | halted reason st => simp only [settle] at h; cases h
  | finished o st =>
    simp only [settle] at h
    split at h
    · cases h
      exact ⟨rfl, rfl⟩
    · unfold depositCode at h
      cases hd : chargeDeposit f.message.context.block.rules o
          (Frame.State.recordTouch f.message.context.block.rules true f.message.context.recipient st) with
      | error p => rw [hd] at h; rcases p with ⟨_, _⟩; cases h
      | ok t =>
        rw [hd] at h
        cases h
        have ht := chargeDeposit_world hd
        refine ⟨(storage_after_setCode hc).trans ?_, ?_⟩
        · change (t.world.state.get a).storage = (st.world.state.get a).storage
          rw [ht]
          rfl
        · change t.world.transientStorage = st.world.transientStorage
          rw [ht]
          rfl

/-- At a committing return, the caller resumes with the child's exit storage for any account
that has code in the resumed state. This also covers a child created at that account. -/
theorem callRan_return_storage {a : Address} {n : Frame.Run.Node} {f : Frame}
    {cr : Frame.Running} {e : Frame.Exit} {pc : Nat} {s : Frame.State}
    (head : n.head = .callRan f cr (.ok e) pc s)
    (commits : Frame.settlementCommits f (.ok e) = true)
    (coded : (s.world.state.get a).code.size ≠ 0) :
    (s.world.state.get a).storage = (e.state.world.state.get a).storage ∧
      s.world.transientStorage = e.state.world.transientStorage := by
  rcases n with ⟨r, out, t⟩
  cases t <;> unfold Frame.Run.Node.head at head <;> dsimp only at head <;> cases head
  rename_i hs he run hres rest
  obtain ⟨res, hr, hw⟩ := resumeCaller_ok_world hres
  obtain ⟨out, g, m, w, sub, tr, hsettle⟩ := Frame.settlementCommits_iff.mp commits
  rw [hsettle] at hr
  cases hr
  rw [hw] at coded ⊢
  exact settled_storage hsettle coded

end Blanc.Chain

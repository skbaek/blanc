import Blanc.Chain.EtherHistoryTerminal

/-! Entering a native frame: the entered world and the balance after an immediate completion. -/

namespace Blanc.Chain

open Jaune

theorem enterWith_running_world {f : Frame} {s : Frame.State} {r : Frame.Running}
    (h : enterWith f s = .run r) : f.message.transfer f.enteredWorld = .ok r.state.world := by
  unfold enterWith at h
  rcases ht : f.message.transfer f.enteredWorld with fault | world <;> simp only [ht] at h
  · cases h
  · rcases hc : f.message.codeAddress with _ | address <;> simp only [hc] at h
    · cases h; rfl
    · split at h
      · cases h
      · cases h; rfl

theorem enterWith_done_balance {f : Frame} {s : Frame.State} {out : Bytes}
    {gas : Nat} {meter : StateGasMeter} {w : World} {sub : Substate} {trail : Trail}
    (h : enterWith f s = .done (.ok (.success out gas meter w sub trail))) (a : Address) :
    ∃ t, f.message.transfer f.enteredWorld = .ok t ∧ bal w.state a = bal t.state a := by
  unfold enterWith at h
  rcases ht : f.message.transfer f.enteredWorld with fault | world <;> simp only [ht] at h
  · cases h
  · rcases hc : f.message.codeAddress with _ | address <;> simp only [hc] at h
    · cases h
    · split at h
      · obtain ⟨_, hr, hs⟩ := Except.bind_eq_ok (Frame.Entry.done.inj h)
        exact ⟨world, rfl, (settle_success_balance hs a).trans
          (congrArg (fun ww : World => bal ww.state a) (runPrecompile_world _ hr))⟩
      · cases h

end Blanc.Chain

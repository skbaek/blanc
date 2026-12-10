import Blanc.Lift.CallKeep

/-!
# Walks that keep the calls they cross (contract-neutral)

`Reach` makes no call; `ReachAny` may, and forgets which. `ReachKeeps r Q P` is the stretch in
between: some prefix of the frame's run from `r` ends at a running frame satisfying `P`, and the
calls it made at its own level (`CallView.calls`) satisfy `Q`. It composes like a walk
(`ReachKeeps.trans`, the calls of the two stretches in order), a walk is one with no call
(`Reach.keeps`), a call whose callee ran or completed at once puts itself in front
(`ReachKeeps.ran`, `ReachKeeps.done`), and a stretch ending where a whole run keeps `Q'` gives a
whole run keeping both, in order (`ReachKeeps.run`). The `CallsAre` forms list the calls exactly.
-/

namespace Blanc.Chain

open Jaune

/-- Exactly these calls, then exactly those. -/
theorem CallView.CallsAre.append {L1 L2 : List CallView.Item}
    {Ps1 Ps2 : List (CallView.Call → List CallView.Item → Prop)}
    (h1 : CallView.CallsAre L1 Ps1) (h2 : CallView.CallsAre L2 Ps2) :
    CallView.CallsAre (L1 ++ L2) (Ps1 ++ Ps2) := by
  induction Ps1 generalizing L1 with
  | nil =>
    cases L1 with
    | nil => exact h2
    | cons i L1 => cases i <;> exact h1.elim
  | cons P Ps ih =>
    cases L1 with
    | nil => exact h1.elim
    | cons i L1 =>
      cases i with
      | step => exact h1.elim
      | call made inside after => exact ⟨h1.1, ih h1.2⟩

/-- What a call whose callee ran, then the rest, tried at its own level: the call, then the
rest's calls. -/
theorem CallView.calls_tried_callRan {r : Frame.Running} {child : Frame} {pending : Pending}
    {pc : Nat} {cr : Frame.Running} {raw : Except Fault Frame.Exit} {state : Frame.State}
    {e : Frame.Run.End}
    (spawn : step r = .ok (.spawn child pending pc)) (entered : enter child = .run cr)
    (c : Frame.Run cr (.exit raw))
    (restart : resumeCaller r.context.block.rules child pending (raw >>= settle child) = .ok state)
    (rest : Frame.Run ⟨pc, r.context, state⟩ e) :
    CallView.calls (CallView.tried (.callRan spawn entered c restart rest)) =
      .call ⟨some r.context, child.message, true, cr.state.world, raw >>= settle child⟩
        (CallView.tried c) state.world :: CallView.calls (CallView.tried rest) := by
  simp only [CallView.tried, CallView.calls]

end Blanc.Chain

namespace Blanc.Lift

open Jaune Blanc.Chain

/-- **Some prefix of the frame run from `r` ends at a running frame satisfying `P`, and the calls
it made at its own level satisfy `Q`.** -/
def ReachKeeps (r : Frame.Running) (Q : List CallView.Item → Prop)
    (P : Frame.Running → Prop) : Prop :=
  ∃ s, ∃ p : Frame.Run.Prefix r s, Q (CallView.calls (CallView.tried p)) ∧ P s

/-- Forgetting the calls. -/
theorem ReachKeeps.any {r : Frame.Running} {Q : List CallView.Item → Prop}
    {P : Frame.Running → Prop} (h : ReachKeeps r Q P) : ReachAny r P :=
  let ⟨s, p, _, hs⟩ := h
  ⟨s, ⟨p⟩, hs⟩

/-- A walk makes no call. -/
theorem Reach.keeps {r : Frame.Running} {P : Frame.Running → Prop} (h : Reach r P) :
    ReachKeeps r (CallView.CallsAre · []) P := by
  obtain ⟨s, ⟨p⟩, hs⟩ := h
  refine ⟨s, p.1, ?_, hs⟩
  rw [CallView.calls_tried_callFree p.1 p.2]
  trivial

theorem ReachKeeps.mono {r : Frame.Running} {Q Q' : List CallView.Item → Prop}
    {P P' : Frame.Running → Prop} (h : ReachKeeps r Q P) (fQ : ∀ L, Q L → Q' L)
    (fP : ∀ s, P s → P' s) : ReachKeeps r Q' P' :=
  let ⟨s, p, hp, hs⟩ := h
  ⟨s, p, fQ _ hp, fP s hs⟩

/-- Two stretches: the calls of the first, then those of the second. -/
theorem ReachKeeps.trans {r : Frame.Running} {Q Q' : List CallView.Item → Prop}
    {P P' : Frame.Running → Prop} (h : ReachKeeps r Q P)
    (k : ∀ s, P s → ReachKeeps s Q' P') :
    ReachKeeps r (fun L => ∃ L1 L2, L = L1 ++ L2 ∧ Q L1 ∧ Q' L2) P' := by
  obtain ⟨m, p, hp, hm⟩ := h
  obtain ⟨e, q, hq, he⟩ := k m hm
  refine ⟨e, Frame.Run.append p q, ⟨_, _, ?_, hp, hq⟩, he⟩
  rw [CallView.tried_append, CallView.calls_append]

/-- Two stretches listed exactly: the first's calls, then the second's. -/
theorem ReachKeeps.transAre {r : Frame.Running}
    {Ps Ps' : List (CallView.Call → List CallView.Item → Prop)}
    {P P' : Frame.Running → Prop} (h : ReachKeeps r (CallView.CallsAre · Ps) P)
    (k : ∀ s, P s → ReachKeeps s (CallView.CallsAre · Ps') P') :
    ReachKeeps r (CallView.CallsAre · (Ps ++ Ps')) P' :=
  (h.trans k).mono (fun _ ⟨_, _, hL, h1, h2⟩ => hL ▸ CallView.CallsAre.append h1 h2) fun _ h => h

/-- A stretch to a point from which the whole run keeps `Q'`: the stretch's calls, then the
run's. -/
theorem ReachKeeps.run {r : Frame.Running} {e : Except Fault Frame.Exit}
    {Q Q' : List CallView.Item → Prop} (h : ReachKeeps r Q fun s => RunKeeps s e Q') :
    RunKeeps r e (fun L => ∃ L1 L2, L = L1 ++ L2 ∧ Q L1 ∧ Q' L2) := by
  obtain ⟨m, p, hp, t, ht⟩ := h
  refine ⟨Frame.Run.append p t, _, _, ?_, hp, ht⟩
  rw [CallView.tried_append, CallView.calls_append]

/-- The exact form of `ReachKeeps.run`. -/
theorem ReachKeeps.runAre {r : Frame.Running} {e : Except Fault Frame.Exit}
    {Ps Ps' : List (CallView.Call → List CallView.Item → Prop)}
    (h : ReachKeeps r (CallView.CallsAre · Ps) fun s => RunKeeps s e (CallView.CallsAre · Ps')) :
    RunKeeps r e (CallView.CallsAre · (Ps ++ Ps')) :=
  (ReachKeeps.run h).mono fun _ ⟨_, _, hL, h1, h2⟩ => hL ▸ CallView.CallsAre.append h1 h2

/-- **A call whose callee's code ran** comes first, then the stretch after it. -/
theorem ReachKeeps.ran {r : Frame.Running} {child : Frame} {pending : Pending} {pc : Nat}
    {cr : Frame.Running} {raw : Except Fault Frame.Exit} {state : Frame.State}
    {Q : List CallView.Item → Prop} {P : Frame.Running → Prop}
    (spawn : step r = .ok (.spawn child pending pc)) (entered : enter child = .run cr)
    (c : Frame.Run cr (.exit raw))
    (restart : resumeCaller r.context.block.rules child pending (raw >>= settle child) = .ok state)
    (h : ReachKeeps ⟨pc, r.context, state⟩ Q P) :
    ReachKeeps r (fun L => ∃ L', L =
      .call ⟨some r.context, child.message, true, cr.state.world, raw >>= settle child⟩
        (CallView.tried c) state.world :: L' ∧ Q L') P := by
  obtain ⟨s, p, hp, hs⟩ := h
  exact ⟨s, .callRan spawn entered c restart p, ⟨_, by
    simp only [CallView.tried, CallView.calls], hp⟩, hs⟩

/-- **A call that completed at once** comes first, then the stretch after it. -/
theorem ReachKeeps.done {r : Frame.Running} {child : Frame} {pending : Pending} {pc : Nat}
    {result : Except Fault Frame.Result} {state : Frame.State}
    {Q : List CallView.Item → Prop} {P : Frame.Running → Prop}
    (spawn : step r = .ok (.spawn child pending pc)) (entered : enter child = .done result)
    (restart : resumeCaller r.context.block.rules child pending result = .ok state)
    (h : ReachKeeps ⟨pc, r.context, state⟩ Q P) :
    ReachKeeps r (fun L => ∃ L', L =
      .call ⟨some r.context, child.message, false, child.enteredWorld, result⟩ []
        state.world :: L' ∧ Q L') P := by
  obtain ⟨s, p, hp, hs⟩ := h
  exact ⟨s, .callDone spawn entered restart p, ⟨_, by
    simp only [CallView.tried, CallView.calls], hp⟩, hs⟩

/-- The exact form of `ReachKeeps.ran`: the call satisfies `C` given what its callee's run keeps. -/
theorem ReachKeeps.ranAre {r : Frame.Running} {child : Frame} {pending : Pending} {pc : Nat}
    {cr : Frame.Running} {raw : Except Fault Frame.Exit} {state : Frame.State}
    {Qc : List CallView.Item → Prop} {C : CallView.Call → List CallView.Item → Prop}
    {Ps : List (CallView.Call → List CallView.Item → Prop)} {P : Frame.Running → Prop}
    (spawn : step r = .ok (.spawn child pending pc)) (entered : enter child = .run cr)
    (callee : RunKeeps cr raw Qc)
    (restart : resumeCaller r.context.block.rules child pending (raw >>= settle child) = .ok state)
    (hC : ∀ c : Frame.Run cr (.exit raw), Qc (CallView.calls (CallView.tried c)) →
      C ⟨some r.context, child.message, true, cr.state.world, raw >>= settle child⟩
        (CallView.tried c))
    (h : ReachKeeps ⟨pc, r.context, state⟩ (CallView.CallsAre · Ps) P) :
    ReachKeeps r (CallView.CallsAre · (C :: Ps)) P := by
  obtain ⟨c, hc⟩ := callee
  exact (ReachKeeps.ran spawn entered c restart h).mono (fun L ⟨L', hL, hL'⟩ => by
    subst hL
    exact ⟨hC c hc, hL'⟩) fun _ h => h

/-- The exact form of `ReachKeeps.done`. -/
theorem ReachKeeps.doneAre {r : Frame.Running} {child : Frame} {pending : Pending} {pc : Nat}
    {result : Except Fault Frame.Result} {state : Frame.State}
    {C : CallView.Call → List CallView.Item → Prop}
    {Ps : List (CallView.Call → List CallView.Item → Prop)} {P : Frame.Running → Prop}
    (spawn : step r = .ok (.spawn child pending pc)) (entered : enter child = .done result)
    (restart : resumeCaller r.context.block.rules child pending result = .ok state)
    (hC : C ⟨some r.context, child.message, false, child.enteredWorld, result⟩ [])
    (h : ReachKeeps ⟨pc, r.context, state⟩ (CallView.CallsAre · Ps) P) :
    ReachKeeps r (CallView.CallsAre · (C :: Ps)) P :=
  (ReachKeeps.done spawn entered restart h).mono (fun L ⟨L', hL, hL'⟩ => by
    subst hL
    exact ⟨hC, hL'⟩) fun _ h => h

end Blanc.Lift

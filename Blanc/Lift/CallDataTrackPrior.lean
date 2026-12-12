import Blanc.Lift.CallDataTrackReport
import Blanc.Chain.HistoryFrames
import Blanc.Lift.CallRunWords
import Blanc.Lift.SpineCall

/-! # A successful packet earlier on the original spine

The Boolean guard emitted after a checked CALL reads the status of that CALL. The small state
machine follows the successful arm through the Solidity sequence
`ISZERO; DUP1; ISZERO; PUSH; JUMPI`. A taken edge establishes an earlier call witness.
-/

namespace Blanc.Lift.CallDataTrack

open Jaune Blanc.Chain

def AtIndex (F : Frame.Run.Node) (k : Nat) (x : Frame.Run.Node) : Prop :=
  (Frame.Run.spine F.run)[k]? = some x

theorem AtIndex.mem {F x : Frame.Run.Node} {k : Nat} (h : AtIndex F k x) :
    x ∈ Frame.Run.spine F.run := List.mem_of_getElem? h

theorem AtIndex.next {F x y : Frame.Run.Node} {k : Nat} (h : AtIndex F k x)
    (hn : x.parentNext = some y) : AtIndex F (k + 1) y := by
  have hdrop := spine_drop F.run k x h
  unfold AtIndex
  rw [← List.getElem?_drop, ← hdrop, spine_of_parentNext_some hn, List.getElem?_cons_succ,
    spine_getElem_zero]

/-- The prescribed successful child has already appeared at a strictly earlier spine index. -/
def Prior (P : Frame.Run.Node → Frame → Prop) (F : Frame.Run.Node) (k : Nat) : Prop :=
  ∃ i < k, ∃ x, AtIndex F i x ∧ ∃ sp, nodeSpawn x = some sp ∧
    CallView.succeeded sp.result = true ∧ P x sp.child

theorem Prior.mono {P : Frame.Run.Node → Frame → Prop} {F : Frame.Run.Node} {j k : Nat}
    (h : Prior P F j) (hk : j ≤ k) : Prior P F k := by
  obtain ⟨i, hi, hw⟩ := h
  exact ⟨i, Nat.lt_of_lt_of_le hi hk, hw⟩

inductive StatusGuard where
  | idle
  | replied
  | inverted
  | copied
  | restored
  | condition
deriving DecidableEq

/-- A condition is marked only for the packet's own status, tested by the expected opcode
sequence. Any intervening operation outside that sequence forgets the mark. -/
def StatusGuard.step (g : StatusGuard) (wanted : Report → Bool) (p : Packet) :
    NextOp → StatusGuard
  | .message .call => if p.report.any wanted then .replied else .idle
  | .plain .iszero =>
    match g with
    | .replied => .inverted
    | .copied => .restored
    | _ => .idle
  | .plain (.dup i) => if i.val = 0 ∧ g = .inverted then .copied else .idle
  | .push .. => if g = .restored then .condition else .idle
  | _ => .idle

def ZeroAt (s : Frame.State) (j : Nat) (P : Prop) : Prop :=
  s.stack[j]? = some 0 → P

def NonzeroAt (s : Frame.State) (j : Nat) (P : Prop) : Prop :=
  ∀ w, s.stack[j]? = some w → w ≠ 0 → P

def StatusGuard.Holds (P : Prop) (s : Frame.State) : StatusGuard → Prop
  | .idle => True
  | .replied | .restored => NonzeroAt s 0 P
  | .inverted | .copied => ZeroAt s 0 P
  | .condition => NonzeroAt s 1 P

private theorem flag_of_call {wanted : Report → Bool} {P : Frame.Run.Node → Frame → Prop}
    {F x y : Frame.Run.Node} {k : Nat} {p : Packet}
    (hx : AtIndex F k x) (hpn : x.parentNext = some y)
    (hop : x.start.getOp = some (.next (.message .call)))
    (hn : x.start.context.block.rules.stateGas = none)
    (hr : NextOp.Run x.start.context x.start.state (.message .call) y.start.state)
    (hm : p.Matches x.start.context.recipient x.start.state)
    (hp : p.report.any wanted = true)
    (policy : ∀ r (x : Frame.Run.Node) (child : Frame), wanted r = true → r.Matches x.start child.message.context → P x child) :
    NonzeroAt y.start.state 0 (Prior P F (k + 1)) := by
  intro u hu hne
  obtain ⟨gas, target, val, off, len, oi, ol, rest, hst⟩ := call_run_words hn hr
  obtain ⟨flag, hflag⟩ := NextOp.call_run_stack hst hr
  have heq : flag = u := by rw [hflag, List.getElem?_cons_zero, Option.some.injEq] at hu; exact hu
  subst flag
  obtain ⟨sp, hsp, _, _, _, _, _, _, g, m, sub, tr, hres⟩ :=
    callNode_success hop hpn hn hst hflag hne
  obtain ⟨pending, hspawn⟩ := message_spawn_of_nodeSpawn hop hsp
  cases hrp : p.report with
  | none => rw [hrp] at hp; cases hp
  | some r =>
    rw [hrp, Option.any_some] at hp
    exact ⟨k, Nat.lt_succ_self _, x, hx, sp, hsp, by rw [hres]; rfl,
      policy r x sp.child hp (Packet.report_sound hm hrp hn hspawn)⟩

private theorem iszero_flags {F x y : Frame.Run.Node} {P : Frame.Run.Node → Frame → Prop}
    {k : Nat} (hr : NextOp.Run x.start.context x.start.state (.plain .iszero) y.start.state) :
    (NonzeroAt x.start.state 0 (Prior P F k) → ZeroAt y.start.state 0 (Prior P F (k + 1))) ∧
    (ZeroAt x.start.state 0 (Prior P F k) → NonzeroAt y.start.state 0 (Prior P F (k + 1))) := by
  obtain ⟨_, v, rest, hst, _, _, hw⟩ := step_word_ok (op := .iszero) rfl hr
  change x.start.state.stack = v :: rest at hst
  change y.start.state.stack = v.eqCheck 0 :: rest at hw
  constructor
  · intro h hu
    change y.start.state.stack[0]? = some 0 at hu
    rw [hw, List.getElem?_cons_zero, Option.some.injEq] at hu
    have hne := U256.eqCheck_eq_zero_iff.mp hu
    exact (h _ (hst ▸ rfl) hne).mono (Nat.le_succ _)
  · intro h w hw' hne
    rw [hw, List.getElem?_cons_zero, Option.some.injEq] at hw'
    subst w
    have heq := U256.eqCheck_ne_zero_iff.mp hne
    exact (h (hst ▸ by rw [heq]; rfl)).mono (Nat.le_succ _)

theorem StatusGuard.step_sound {F x y : Frame.Run.Node} {wanted : Report → Bool}
    {P : Frame.Run.Node → Frame → Prop} {k : Nat} {g : StatusGuard} {p : Packet} {n : NextOp}
    (hx : AtIndex F k x) (hpn : x.parentNext = some y) (hop : x.start.getOp = some (.next n))
    (hn : x.start.context.block.rules.stateGas = none)
    (hr : NextOp.Run x.start.context x.start.state n y.start.state)
    (hm : p.Matches x.start.context.recipient x.start.state)
    (hg : g.Holds (Prior P F k) x.start.state)
    (policy : ∀ r (x : Frame.Run.Node) (child : Frame), wanted r = true → r.Matches x.start child.message.context → P x child) :
    (g.step wanted p n).Holds (Prior P F (k + 1)) y.start.state := by
  unfold StatusGuard.step
  split
  · split
    · rename_i hp
      exact flag_of_call hx hpn hop hn hr hm hp policy
    · trivial
  · cases g
    · trivial
    · exact (iszero_flags hr).1 hg
    · trivial
    · exact (iszero_flags hr).2 hg
    · trivial
    · trivial
  · rename_i i
    split
    · rename_i h
      obtain ⟨hi, rfl⟩ := h
      have shape := nodeRun_shape (sh := .shuffle (.dup i.val)) (by rfl)
        (fun _ he => by cases he) (.of_nextOpRun hr)
      simp only [Shape.Holds, Shuffle.apply, Option.map_eq_some_iff, hi] at shape
      obtain ⟨v, hv, hstack⟩ := shape
      intro h0
      change y.start.state.stack[0]? = some 0 at h0
      rw [← hstack, List.getElem?_cons_zero, Option.some.injEq] at h0
      subst v
      exact (hg hv).mono (Nat.le_succ _)
    · trivial
  · split
    · rename_i h
      subst g
      intro w hw hne
      rw [(step_push hr).1] at hw
      exact (hg w hw hne).mono (Nat.le_succ _)
    · trivial
  · trivial

theorem StatusGuard.taken {F x y : Frame.Run.Node} {P : Frame.Run.Node → Frame → Prop}
    {k : Nat} {g : StatusGuard} {d w : U256}
    (hg : g.Holds (Prior P F k) x.start.state)
    (h : PopBurn [d, w] x.start.state y.start.state) (hw : w ≠ 0)
    (hr : g = .condition) : Prior P F k := by
  subst g
  exact hg w (by rw [h.stack_eq]; rfl) hw


private theorem callsFrom_of_spine {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) {x : Frame.Run.Node} {sp : Spawn}
    (hx : x ∈ Frame.Run.spine t) (hsp : nodeSpawn x = some sp)
    (path : List Nat) (kept first : Bool) (enclosing : List CallContext) (counter : Nat) :
    ∃ c ∈ Frame.Run.callsFrom t path kept first enclosing counter,
      c.site.node = x ∧ c.child = sp.child ∧ c.result = sp.result := by
  suffices aux : ∀ {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e)
      (out : Except Fault Frame.Exit) (he : e = .exit out),
      x ∈ Frame.Run.spine (he ▸ t) →
      ∀ path kept first enclosing counter,
        ∃ c ∈ Frame.Run.callsFrom (he ▸ t) path kept first enclosing counter,
          c.site.node = x ∧ c.child = sp.child ∧ c.result = sp.result from
    aux t out rfl hx path kept first enclosing counter
  clear hx t path kept first enclosing counter r out
  intro r e t
  induction t with
  | stop => intro out he; cases he
  | halt hs =>
    intro out he hx
    cases he
    simp only [Frame.Run.spine, List.mem_singleton] at hx
    subst x
    cases hsp
  | next hs rest ih =>
    intro out he hx path kept first enclosing counter
    subst he
    simp only [Frame.Run.spine, List.mem_cons] at hx
    rcases hx with hx | hx
    · subst x; cases hsp
    · rw [Frame.Run.callsFrom]
      exact ih out rfl hx path kept false enclosing counter
  | callDone hs he hr rest ih =>
    intro out hout hx path kept first enclosing counter
    subst hout
    simp only [Frame.Run.spine, List.mem_cons] at hx
    rcases hx with h | h
    · subst x
      cases hsp
      refine ⟨⟨⟨_, path, kept, first, enclosing⟩, counter, _, _, none⟩, ?_, rfl, rfl, rfl⟩
      rw [Frame.Run.callsFrom]
      exact List.mem_cons_self
    · obtain ⟨c, hc, hx, hf, hv⟩ := ih out rfl h path kept false enclosing (counter + 1)
      rw [Frame.Run.callsFrom]
      exact ⟨c, List.mem_cons_of_mem _ hc, hx, hf, hv⟩
  | callRan hs he child hr rest ihChild ih =>
    intro out hout hx path kept first enclosing counter
    subst hout
    simp only [Frame.Run.spine, List.mem_cons] at hx
    rcases hx with h | h
    · subst x
      cases hsp
      refine ⟨⟨⟨_, path, kept, first, enclosing⟩, counter, _, _, some ⟨_, _, child⟩⟩,
        ?_, rfl, rfl, rfl⟩
      rw [Frame.Run.callsFrom]
      exact List.mem_cons_self
    · obtain ⟨c, hc, hx, hf, hv⟩ := ih out rfl h path kept false enclosing (counter + 1)
      refine ⟨c, ?_, hx, hf, hv⟩
      simp only [Frame.Run.callsFrom, List.mem_cons, List.mem_append, hc, or_true]
  | callDoneEnd hs he hr =>
    intro out hout hx path kept first enclosing counter
    cases hout
    simp only [Frame.Run.spine, List.mem_singleton] at hx
    subst x
    cases hsp
    refine ⟨⟨⟨_, path, kept, first, enclosing⟩, counter, _, _, none⟩, ?_, rfl, rfl, rfl⟩
    rw [Frame.Run.callsFrom]
    exact List.mem_cons_self
  | callRanEnd hs he child hr ih =>
    intro out hout hx path kept first enclosing counter
    cases hout
    simp only [Frame.Run.spine, List.mem_singleton] at hx
    subst x
    cases hsp
    refine ⟨⟨⟨_, path, kept, first, enclosing⟩, counter, _, _, some ⟨_, _, child⟩⟩,
      ?_, rfl, rfl, rfl⟩
    rw [Frame.Run.callsFrom]
    exact List.mem_cons_self

/-- The earlier child is the same recorded CALL, including its actual result. -/
theorem Prior.recorded {F : Frame.Run.Node} {P : Frame.Run.Node → Frame → Prop} {k : Nat}
    (h : Prior P F k) :
    ∃ c ∈ Frame.Run.calls F.run, (∃ i < k, AtIndex F i c.site.node) ∧
      CallView.succeeded c.result = true ∧ P c.site.node c.child := by
  obtain ⟨i, hi, x, hx, sp, hsp, hs, hp⟩ := h
  obtain ⟨c, hc, hx', hd, hr⟩ := callsFrom_of_spine F.run hx.mem hsp [] true true [] 0
  refine ⟨c, hc, ?_, hr.symm ▸ hs, ?_⟩
  · exact ⟨i, hi, hx'.symm ▸ hx⟩
  · rw [hx', hd]; exact hp

end Blanc.Lift.CallDataTrack

import Blanc.Chain.SpineBridgeFacts
import Blanc.Chain.CodeKeeps

/-!
# A frame's step to its next spine node, at the places of a history

Contract-neutral (goal `blanc-uniswap-line-v1`, unit hist-d5, row 2's world facts). Two consecutive
spine nodes of a frame whose first is not a call whose child ran code sit at consecutive places
(`spine_bridge`); the second node starts from the state the first node's step left (`parentNext`),
so:

* `spine_step_kept` (J1 at consecutive places): in a frame whose storage account is not `a`, the
  step keeps a protected `a` (storage, transient storage, code, nonce);
* `spine_step_code`: in **any** frame, the step keeps every nonempty code (`step_code`, and
  `enter_code` for a call that finished at entry).
-/

namespace Blanc.Chain

open Jaune

/-- **What the next node starts from**: the state the node's step left. -/
theorem parentNext_head {n n' : Frame.Run.Node} (hn : n.parentNext = some n') :
    (∃ pc s, n.head = .next pc s ∧ n'.start.state = s) ∨
      (∃ f res pc s, n.head = .callDone f res pc s ∧ n'.start.state = s) ∨
      (∃ f cr raw pc s, n.head = .callRan f cr raw pc s ∧ n'.start.state = s) := by
  rcases n with ⟨st, ex, run⟩
  cases run with
  | halt _ => simp only [Frame.Run.Node.parentNext, reduceCtorEq] at hn
  | next _ _ =>
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at hn
    subst hn
    exact Or.inl ⟨_, _, rfl, rfl⟩
  | callDone _ _ _ _ =>
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at hn
    subst hn
    exact Or.inr (Or.inl ⟨_, _, _, _, rfl, rfl⟩)
  | callRan _ _ _ _ _ =>
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at hn
    subst hn
    exact Or.inr (Or.inr ⟨_, _, _, _, _, rfl, rfl⟩)
  | callDoneEnd _ _ _ => simp only [Frame.Run.Node.parentNext, reduceCtorEq] at hn
  | callRanEnd _ _ _ _ => simp only [Frame.Run.Node.parentNext, reduceCtorEq] at hn

/-- The step of a node that is not a call whose child ran code, to its next node. -/
theorem parentNext_head_not_ran {n n' : Frame.Run.Node} (hn : n.parentNext = some n') (hr : IsRanCall n = false) :
    (∃ pc s, n.head = .next pc s ∧ n'.start.state = s) ∨
      (∃ f res pc s, n.head = .callDone f res pc s ∧ n'.start.state = s) := by
  rcases parentNext_head hn with h | h | ⟨f, cr, raw, pc, s, hh, -⟩
  · exact Or.inl h
  · exact Or.inr h
  · unfold IsRanCall at hr
    rw [hh] at hr
    cases hr

/-- **J1 from a spine node to the next**: in a frame whose storage account is not `a`, the step of a
node that is not a call whose child ran code keeps a protected `a`. -/
theorem spine_step_kept (a : Address) {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) {m : Nat} {n n' : Frame.Run.Node}
    (hn : (Frame.Run.spine t)[m]? = some n) (hn' : (Frame.Run.spine t)[m + 1]? = some n')
    (hr : IsRanCall n = false) (hne : r.context.recipient ≠ a) (hp : n.start.state.world.state.Protected a) :
    AccountKept a n.start.state.world n'.start.state.world := by
  have hpn := spine_next t m n n' hn hn'
  have hctx := spine_context t n (List.mem_of_getElem? hn)
  have hk := head_keeps a n (by rw [hctx]; exact hne) hp
  unfold HeadKeeps at hk
  rcases parentNext_head_not_ran hpn hr with ⟨pc, s, hh, hs⟩ | ⟨f, res, pc, s, hh, hs⟩
  · rw [hh] at hk; rw [hs]; exact hk
  · rw [hh] at hk; rw [hs]; exact hk

/-- What a node's first transition keeps of `a`'s code `C` (the node form of `step_code`). -/
def HeadCode (a : Address) (C : ByteArray) (n : Frame.Run.Node) : Prop :=
  match n.head with
  | .halt out => ∀ e, out = .ok e → (e.state.world.state.get a).code = C
  | .next _ s => (s.world.state.get a).code = C
  | .callDone _ _ _ s => (s.world.state.get a).code = C
  | .callRan _ cr _ _ _ => (cr.state.world.state.get a).code = C
  | .callDoneEnd _ _ out => ∀ e, out = .ok e → (e.state.world.state.get a).code = C
  | .callRanEnd _ cr _ _ => (cr.state.world.state.get a).code = C

/-- **A node's first transition keeps every nonempty code** (any frame, its own recipient's
included). -/
theorem head_code (a : Address) (n : Frame.Run.Node) (hc : (n.start.state.world.state.get a).code.size ≠ 0) :
    HeadCode a (n.start.state.world.state.get a).code n := by
  rcases n with ⟨r, out, t⟩
  dsimp only at hc
  cases t with
  | halt hs =>
    unfold HeadCode Frame.Run.Node.head; dsimp only
    intro e he
    subst he
    exact step_code (out := .exit e) hc hs
  | next hs rest =>
    unfold HeadCode Frame.Run.Node.head; dsimp only
    exact step_code hc hs
  | callDone hs he hres rest =>
    unfold HeadCode Frame.Run.Node.head; dsimp only
    have hck := step_code (a := a) hc hs
    obtain ⟨res, rfl, hw⟩ := resumeCaller_ok_world hres
    rw [hw]
    cases res with
    | success o g m w sub tr => exact (enter_code hs hc).2 o g m w sub tr he
    | revert => exact hck
    | halt => exact hck
  | callRan hs he run hres rest =>
    unfold HeadCode Frame.Run.Node.head; dsimp only
    exact (enter_code hs hc).1 _ he
  | callDoneEnd hs he hres =>
    unfold HeadCode Frame.Run.Node.head; dsimp only
    intro e hout
    subst hout
    have hck := step_code (a := a) hc hs
    obtain ⟨res, rfl, hw⟩ := resumeCaller_error_world hres
    rw [hw]
    cases res with
    | success o g m w sub tr => exact (enter_code hs hc).2 o g m w sub tr he
    | revert => exact hck
    | halt => exact hck
  | callRanEnd hs he run hres =>
    unfold HeadCode Frame.Run.Node.head; dsimp only
    exact (enter_code hs hc).1 _ he

/-- **Every nonempty code from a spine node to the next** (any frame). -/
theorem spine_step_code {a : Address} {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) {m : Nat} {n n' : Frame.Run.Node}
    (hn : (Frame.Run.spine t)[m]? = some n) (hn' : (Frame.Run.spine t)[m + 1]? = some n')
    (hr : IsRanCall n = false) (hc : (n.start.state.world.state.get a).code.size ≠ 0) :
    (n'.start.state.world.state.get a).code = (n.start.state.world.state.get a).code := by
  have hpn := spine_next t m n n' hn hn'
  have hk := head_code a n hc
  unfold HeadCode at hk
  rcases parentNext_head_not_ran hpn hr with ⟨pc, s, hh, hs⟩ | ⟨f, res, pc, s, hh, hs⟩
  · rw [hh] at hk; rw [hs]; exact hk
  · rw [hh] at hk; rw [hs]; exact hk

end Blanc.Chain

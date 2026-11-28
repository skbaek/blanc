import Blanc.Lift.SpineHashes
import Blanc.Lift.Store

/-! Checked spine fragments that preserve the world and record neither hashes nor calls. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift

/-- Every start state on the spine has its initial world, with no hash or spawned child. -/
def ReadOnlySpine (n : Frame.Run.Node) : Prop :=
  ∀ m ∈ Frame.Run.spine n.run, m.start.state.world = n.start.state.world ∧
    hashedAt? (bare m) = none ∧ nodeSpawn m = none

private theorem readonly_observations {n : Frame.Run.Node} {op : Op}
    (hop : n.start.context.code.getOp n.start.pc = some op)
    (hhash : op ≠ .next (.plain .keccak256)) (hmsg : ∀ x, op ≠ .next (.message x)) :
    hashedAt? (bare n) = none ∧ nodeSpawn n = none := by
  refine ⟨?_, ?_⟩
  · have hn := nodeHash_of_ne (w := n) (by rw [hop]; intro he; exact hhash (Option.some.inj he))
    unfold nodeHash at hn
    cases hh : hashedAt? (bare n) with
    | none => rfl
    | some pre => rw [hh] at hn; cases hn
  · have hcall : IsCallNode n = false := by
      cases hc : IsCallNode n
      · rfl
      · obtain ⟨x, hx⟩ := isCallNode_getOp hc
        exact (hmsg x (Option.some.inj (hop.symm.trans hx))).elim
    unfold nodeSpawn spawnOf bare
    unfold IsCallNode at hcall
    cases hh : n.head <;> first | rfl | (rw [hh] at hcall; cases hcall)

theorem ReadOnlySpine.prepend {n nx : Frame.Run.Node} {op : Op}
    (hop : n.start.context.code.getOp n.start.pc = some op)
    (hn : n.parentNext = some nx) (hworld : nx.start.state.world = n.start.state.world)
    (hhash : op ≠ .next (.plain .keccak256)) (hmsg : ∀ x, op ≠ .next (.message x))
    (htail : ReadOnlySpine nx) : ReadOnlySpine n := by
  intro m hm
  rw [spine_of_parentNext_some hn, List.mem_cons] at hm
  rcases hm with rfl | hm
  · exact ⟨rfl, readonly_observations hop hhash hmsg⟩
  · obtain ⟨hw, hh, hc⟩ := htail m hm
    exact ⟨hw.trans hworld, hh, hc⟩

private theorem readonly_last {n : Frame.Run.Node} {op : HaltOp}
    (hop : n.start.context.code.getOp n.start.pc = some (.halt op)) (hn : n.parentNext = none) :
    ReadOnlySpine n := by
  intro m hm
  rw [spine_of_parentNext_none hn, List.mem_singleton] at hm
  subst m
  exact ⟨rfl, readonly_observations hop (by intro he; cases he) (by intro _ he; cases he)⟩

/-- A straight-line instruction keeps the world and neither hashes nor calls. -/
def nextReadOnly (n : NextOp) : Bool :=
  nextOpPreservesWorld n && match n with
  | .plain .keccak256 => false
  | _ => true

private theorem nextReadOnly_facts {n : NextOp} (h : nextReadOnly n = true) :
    nextOpPreservesWorld n = true ∧ n ≠ .plain .keccak256 ∧ ∀ x, n ≠ .message x := by
  obtain ⟨hp, hn⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨hp, ?_, ?_⟩
  · rintro rfl; cases hn
  · rintro x rfl; cases hp

theorem ReadOnlySpine.prepend_next {n nx : Frame.Run.Node} {op : NextOp}
    (hop : NextOp.At n.start.context.code n.start.pc op)
    (hn : n.parentNext = some nx) (hr : NextOp.Run n.start.context n.start.state op nx.start.state)
    (hs : nextReadOnly op = true) (htail : ReadOnlySpine nx) : ReadOnlySpine n := by
  obtain ⟨hw, hh, hc⟩ := nextReadOnly_facts hs
  exact ReadOnlySpine.prepend hop hn (NextOp.Run.world_eq_of_preservesWorld hw hr)
    (fun h => hh (Op.next.inj h)) (fun x h => hc x (Op.next.inj h)) htail

/-- Check a fragment with no subroutine return or external effects. Internal jump targets are
checked against the same predicate when the caller supplies their entries. -/
def readOnlyTree (targets : Nat → Bool) : SFunc → Bool
  | .next n f => nextReadOnly n && readOnlyTree targets f
  | .dest f | .pcAt _ f => readOnlyTree targets f
  | .branch f g => readOnlyTree targets f && readOnlyTree targets g
  | .branchTo f k => readOnlyTree targets f && targets k
  | .jump k => targets k
  | .last .stop | .last .return_ | .last .revert => true
  | _ => false

/-- A completed lifted fragment accepted by the checker has a read-only native spine. -/
theorem readOnlySpine_of_tree {c : Cert} {targets : Nat → Bool} {n : Frame.Run.Node} {f : SFunc}
    (hentry : ∀ k g, targets k = true → c.prog[k]? = some g → readOnlyTree targets g = true)
    (hr : SFunc.RunSpine c n f none) (hc : readOnlyTree targets f = true) : ReadOnlySpine n := by
  generalize he : (none : Option Frame.Run.Node) = endN at hr
  induction hr with
  | zero _ hop hn hb _ ih =>
    exact ReadOnlySpine.prepend hop hn (PopBurn.world_eq hb) (by intro he; cases he) (by intro _ he; cases he)
      (ih (Bool.and_eq_true_iff.mp hc).1 he)
  | succ _ _ _ hop hn hb _ ih =>
    exact ReadOnlySpine.prepend hop hn (PopBurn.world_eq hb) (by intro he; cases he) (by intro _ he; cases he)
      (ih (Bool.and_eq_true_iff.mp hc).2 he)
  | toZero _ hop hn hb _ ih =>
    exact ReadOnlySpine.prepend hop hn (PopBurn.world_eq hb) (by intro he; cases he) (by intro _ he; cases he)
      (ih (Bool.and_eq_true_iff.mp hc).1 he)
  | toSucc _ _ _ hg hop hn hb _ ih =>
    exact ReadOnlySpine.prepend hop hn (PopBurn.world_eq hb) (by intro he; cases he) (by intro _ he; cases he)
      (ih (hentry _ _ (Bool.and_eq_true_iff.mp hc).2 hg) he)
  | last hop _ hn _ => exact readonly_last hop hn
  | next hop hRun hn _ _ ih =>
    obtain ⟨hs, ht⟩ := Bool.and_eq_true_iff.mp hc
    exact ReadOnlySpine.prepend_next hop hn hRun hs (ih ht he)
  | dest hop hn hb _ ih =>
    exact ReadOnlySpine.prepend hop hn (Burn.world_eq hb) (by intro he; cases he) (by intro _ he; cases he) (ih hc he)
  | jump _ hg hop hn hb _ ih =>
    exact ReadOnlySpine.prepend hop hn (PopBurn.world_eq hb) (by intro he; cases he) (by intro _ he; cases he)
      (ih (hentry _ _ hc hg) he)
  | ret | callHalt | callRet => cases hc
  | pcAt hop hRun hn _ _ _ ih => exact ReadOnlySpine.prepend_next hop hn hRun rfl (ih hc he)

end Blanc.V4.Proof

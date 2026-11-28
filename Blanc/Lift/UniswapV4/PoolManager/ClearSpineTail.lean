import Blanc.Lift.UniswapV4.PoolManager.ClearDispatchSpine

/-! The clear arm's subroutines have no external messages. -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

private theorem noCall_of_op {n : Frame.Run.Node} {op : Op}
    (hop : n.start.getOp = some op) (safe : ∀ x, op ≠ .next (.message x)) :
    IsCallNode n = false := by
  cases h : IsCallNode n
  · rfl
  · obtain ⟨x, hx⟩ := isCallNode_getOp h
    exact (safe x (Option.some.inj (hop.symm.trans hx))).elim

def NoMessagePoint (terminal : HaltOp) (n : Frame.Run.Node) : Prop :=
  IsCallNode n = false ∧ (IsFinishNode n = true → n.start.getOp = some (.halt terminal))

abbrev ClearSpinePoint := NoMessagePoint .stop

private theorem clearPoint_of_op {terminal : HaltOp} {n : Frame.Run.Node} {op : Op}
    (hop : n.start.getOp = some op) (safe : ∀ x, op ≠ .next (.message x))
    (noHalt : ∀ l, op ≠ .halt l) : NoMessagePoint terminal n := by
  refine ⟨noCall_of_op hop safe, fun h => ?_⟩
  obtain ⟨l, hl⟩ := isFinishNode_getOp h
  exact (noHalt l (Option.some.inj (hop.symm.trans hl))).elim

private theorem clearPoint_jump {terminal : HaltOp} {n : Frame.Run.Node} {op : JumpOp} (hop : n.start.getOp = some (.jump op)) :
    NoMessagePoint terminal n :=
  clearPoint_of_op hop (fun _ h => by cases h) (fun _ h => by cases h)

private theorem clearPoint_cons {terminal : HaltOp} {n nx : Frame.Run.Node} (next : n.parentNext = some nx)
    (head : NoMessagePoint terminal n) (tail : ∀ m ∈ Frame.Run.spine nx.run, NoMessagePoint terminal m) :
    ∀ m ∈ Frame.Run.spine n.run, NoMessagePoint terminal m := by
  intro m hm
  rw [spine_of_parentNext_some next, List.mem_cons] at hm
  rcases hm with rfl | hm
  · exact head
  · exact tail m hm

/-- This closure checks that every named return, jump and internal call follows an accepted entry. -/
def noMessageTree (terminal : HaltOp) (entries : Nat → Bool) : SFunc → Bool
  | .next (.message _) _ => false
  | .next _ f | .dest f | .pcAt _ f => noMessageTree terminal entries f
  | .branch f g => noMessageTree terminal entries f && noMessageTree terminal entries g
  | .branchTo f i | .callNext i f => noMessageTree terminal entries f && entries i
  | .jump i => entries i
  | .last op => op == terminal || op == .revert
  | .ret => true
  | .undefined => false

abbrev clearNoMessageTree := noMessageTree .stop

/-- A certified run over a message-free closure has no call on this part of the actual spine. -/
theorem noMessage_spine_ops {terminal : HaltOp} {c : Cert} {entries : Nat → Bool} {n : Frame.Run.Node}
    {f : SFunc} {endN : Option Frame.Run.Node}
    (closure : ∀ i g, entries i = true → c.prog[i]? = some g → noMessageTree terminal entries g = true)
    (hs : SFunc.RunSpine c n f endN) (check : noMessageTree terminal entries f = true)
    (cont : ∀ nx, endN = some nx → ∀ m ∈ Frame.Run.spine nx.run, NoMessagePoint terminal m) :
    ∀ m ∈ Frame.Run.spine n.run, NoMessagePoint terminal m := by
  induction hs with
  | zero _ hop next _ _ ih =>
    exact clearPoint_cons next (clearPoint_jump hop) (ih (Bool.and_eq_true_iff.mp check).1 cont)
  | succ _ _ _ hop next _ _ ih =>
    exact clearPoint_cons next (clearPoint_jump hop) (ih (Bool.and_eq_true_iff.mp check).2 cont)
  | toZero _ hop next _ _ ih =>
    exact clearPoint_cons next (clearPoint_jump hop) (ih (Bool.and_eq_true_iff.mp check).1 cont)
  | toSucc _ _ _ hg hop next _ _ ih =>
    exact clearPoint_cons next (clearPoint_jump hop) (ih (closure _ _ (Bool.and_eq_true_iff.mp check).2 hg) cont)
  | @last n l ex hop hrun next hex =>
    intro m hm
    rw [spine_of_parentNext_none next, List.mem_singleton] at hm
    subst m
    refine ⟨noCall_of_op hop (fun _ h => by cases h), fun h => ?_⟩
    rcases Bool.or_eq_true_iff.mp check with matched | reverted
    · exact (eq_of_beq matched) ▸ hop
    · cases eq_of_beq reverted
      rw [revert_not_finish hrun hex] at h
      cases h
  | @next n nx op f endN hop _ next _ _ ih =>
    cases op with
    | message => cases check
    | push | plain | dupn | swapn | exchange =>
      exact clearPoint_cons next (clearPoint_of_op hop (fun _ h => by cases h) (fun _ h => by cases h)) (ih check cont)
  | dest hop next _ _ ih =>
    exact clearPoint_cons next (clearPoint_jump hop) (ih check cont)
  | jump _ hg hop next _ _ ih =>
    exact clearPoint_cons next (clearPoint_jump hop) (ih (closure _ _ check hg) cont)
  | ret _ hop next _ =>
    exact clearPoint_cons next (clearPoint_jump hop) (cont _ rfl)
  | callHalt _ hg hop next _ _ ih =>
    exact clearPoint_cons next (clearPoint_jump hop) (ih (closure _ _ (Bool.and_eq_true_iff.mp check).2 hg) cont)
  | callRet _ _ hg hop next _ _ _ _ ih1 ih2 =>
    obtain ⟨tail, callee⟩ := Bool.and_eq_true_iff.mp check
    exact clearPoint_cons next (clearPoint_jump hop) (ih1 (closure _ _ callee hg) fun _ he => by
      cases he
      exact ih2 tail cont)
  | pcAt hop _ next _ _ _ ih =>
    exact clearPoint_cons next (clearPoint_of_op hop (fun _ h => by cases h) (fun _ h => by cases h)) (ih check cont)

theorem clear_spine_ops {c : Cert} {entries : Nat → Bool} {n : Frame.Run.Node}
    {f : SFunc} {endN : Option Frame.Run.Node}
    (closure : ∀ i g, entries i = true → c.prog[i]? = some g → clearNoMessageTree entries g = true)
    (hs : SFunc.RunSpine c n f endN) (check : clearNoMessageTree entries f = true)
    (cont : ∀ nx, endN = some nx → ∀ m ∈ Frame.Run.spine nx.run, ClearSpinePoint m) :
    ∀ m ∈ Frame.Run.spine n.run, ClearSpinePoint m :=
  noMessage_spine_ops closure hs check cont

def clearHelper (i : Nat) : Bool := decide (i = 128 ∨ i = 129 ∨ i = 173 ∨ i = 193)

theorem clearHelper_closed : ∀ i g, clearHelper i = true → cert.prog[i]? = some g →
    clearNoMessageTree clearHelper g = true := by
  intro i g hm hg
  rw [clearHelper, decide_eq_true_iff] at hm
  have check {k : Nat} {f : SFunc} (found : cert.prog[k]? = some f)
      (good : clearNoMessageTree clearHelper f = true) (same : cert.prog[k]? = some g) := by
    obtain ⟨rfl⟩ := Option.some.inj (same.symm.trans found)
    exact good
  rcases hm with rfl | rfl | rfl | rfl
  · exact check (f := t_30aa_c128) rfl (by decide +kernel) hg
  · exact check (f := t_30f0_c129) rfl (by decide +kernel) hg
  · exact check (f := t_3b29_c173) rfl (by decide +kernel) hg
  · exact check (f := t_3126_c193) rfl (by decide +kernel) hg

/-- The required clear preimage has already been hashed at every finishing node,
and there are no call nodes. -/
def clearNodeOb (pre : Bytes) : NodeOb where
  call := fun _ _ => False
  finish := fun H n => pre ∈ H ∧ n.start.getOp = some (.halt .stop)

theorem clear_spineHist_of_seen {pre : Bytes} {H : List Bytes} {n : Frame.Run.Node}
    (member : pre ∈ H) (noMessage : ∀ m ∈ Frame.Run.spine n.run, ClearSpinePoint m) :
    SpineHist (clearNodeOb pre) H n := by
  unfold SpineHist
  generalize Frame.Run.spine n.run = L at noMessage ⊢
  induction L generalizing H with
  | nil => trivial
  | cons m rest ih =>
    refine ⟨⟨fun _ => trivial, fun _ => trivial, fun h => ?_, fun hs => ⟨member, (noMessage _ List.mem_cons_self).2 hs⟩⟩,
      ih (List.mem_append_left _ member) (fun x hx => noMessage x (List.mem_cons_of_mem _ hx))⟩
    rw [(noMessage _ List.mem_cons_self).1] at h
    cases h

end Blanc.Lift.UniswapV4.PoolManager

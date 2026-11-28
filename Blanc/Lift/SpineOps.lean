import Blanc.Lift.Store

/-!
# The operations a lifted frame executes on its spine

A certificate's trees name, at every node, the operation the bytes hold at that node's program
counter (`Cert.check`), and the spine-indexed run `SFunc.RunSpine` (`lift_sound_spine`) pins
each node of a stopping frame's spine to a tree node. So a property of every message operation
and every halting operation **named in the certificate** holds of every message and halting
operation **the frame executes itself** (its spine; children's steps are their own frames').

* `treeHalts`: the halting operations of a tree's nodes, the companion of `treeMessages`
  (`Blanc/Lift/Check.lean`).
* `NodeOpsP pm pl w`: the operation at node `w`, if a message operation, satisfies `pm`, and if a
  halting operation, satisfies `pl`; `SpineOpsP` is this for every node of a spine.
* `SFunc.RunSpine.spineOps_of_tree`, `SProg.RunSpine.spineOps`, `lift_spine_ops`: a certificate
  whose trees all satisfy `pm` / `pl` (decided by kernel evaluation, `progOpsP_of_all`) bounds
  every operation on the spine of every stopping frame of its bytes from pc `0`.
* `NoDelegateOrDestruct w`: node `w` is not `SELFDESTRUCT`, `DELEGATECALL` or `CALLCODE`, the
  operations that would run foreign code in, or destroy, the frame's account;
  `noDelegateOrDestruct_of_nodeOps` gives it from the `CALL`/`STATICCALL`-only and
  no-`SELFDESTRUCT` form.

Contract-neutral.
-/

namespace Blanc.Lift

open Jaune

/-- The halting operations of a tree's nodes, with repetitions. -/
def treeHalts : SFunc → List HaltOp
  | .branch f g => treeHalts f ++ treeHalts g
  | .branchTo f _ => treeHalts f
  | .last l => [l]
  | .next _ f => treeHalts f
  | .dest f => treeHalts f
  | .jump _ => []
  | .callNext _ f => treeHalts f
  | .ret => []
  | .pcAt _ f => treeHalts f
  | .undefined => []

/-- The operation at node `w`: a message operation satisfies `pm`, a halting operation `pl`. -/
def NodeOpsP (pm : MessageOp → Prop) (pl : HaltOp → Prop) (w : Frame.Run.Node) : Prop :=
  (∀ x, w.start.context.code.getOp w.start.pc = some (.next (.message x)) → pm x) ∧
    ∀ l, w.start.context.code.getOp w.start.pc = some (.halt l) → pl l

/-- Every node of `nd`'s spine satisfies `NodeOpsP pm pl`. -/
def SpineOpsP (pm : MessageOp → Prop) (pl : HaltOp → Prop) (nd : Frame.Run.Node) : Prop :=
  ∀ w ∈ Frame.Run.spine nd.run, NodeOpsP pm pl w

/-- Every message operation of the tree satisfies `pm` and every halting operation `pl`. -/
def TreeOpsP (pm : MessageOp → Prop) (pl : HaltOp → Prop) (f : SFunc) : Prop :=
  (∀ x ∈ treeMessages f, pm x) ∧ ∀ l ∈ treeHalts f, pl l

/-- Every tree of the program satisfies `TreeOpsP pm pl`. -/
def ProgOpsP (pm : MessageOp → Prop) (pl : HaltOp → Prop) (fs : List SFunc) : Prop :=
  ∀ (j : Nat) (g : SFunc), fs[j]? = some g → TreeOpsP pm pl g

/-- `ProgOpsP` from two kernel-decidable checks over the program's message and halting
operations. -/
theorem progOpsP_of_all {pm : MessageOp → Prop} {pl : HaltOp → Prop} [DecidablePred pm]
    [DecidablePred pl] {fs : List SFunc}
    (hm : (fs.flatMap treeMessages).all (fun x => decide (pm x)) = true)
    (hl : (fs.flatMap treeHalts).all (fun l => decide (pl l)) = true) :
    ProgOpsP pm pl fs := by
  intro j g hg
  have hg' : g ∈ fs := List.mem_of_getElem? hg
  refine ⟨fun x hx => ?_, fun l hx => ?_⟩
  · exact of_decide_eq_true (List.all_eq_true.mp hm x (List.mem_flatMap.mpr ⟨g, hg', hx⟩))
  · exact of_decide_eq_true (List.all_eq_true.mp hl l (List.mem_flatMap.mpr ⟨g, hg', hx⟩))

theorem TreeOpsP.mono {pm : MessageOp → Prop} {pl : HaltOp → Prop} {f g : SFunc}
    (h : TreeOpsP pm pl g) (hm : ∀ x ∈ treeMessages f, x ∈ treeMessages g)
    (hl : ∀ l ∈ treeHalts f, l ∈ treeHalts g) : TreeOpsP pm pl f :=
  ⟨fun x hx => h.1 x (hm x hx), fun l hx => h.2 l (hl l hx)⟩

/-- A jump-family node satisfies every `NodeOpsP`. -/
theorem nodeOps_of_jump {pm : MessageOp → Prop} {pl : HaltOp → Prop} {w : Frame.Run.Node}
    {j : JumpOp} (h : w.start.context.code.getOp w.start.pc = some (.jump j)) :
    NodeOpsP pm pl w := by
  refine ⟨fun x hx => ?_, fun l hx => ?_⟩
  · rw [h] at hx; cases hx
  · rw [h] at hx; cases hx

private theorem spineOps_cons {pm : MessageOp → Prop} {pl : HaltOp → Prop}
    {nd nx : Frame.Run.Node} (hpn : nd.parentNext = some nx) (h0 : NodeOpsP pm pl nd)
    (h : SpineOpsP pm pl nx) : SpineOpsP pm pl nd := by
  intro w hw
  rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
  rcases hw with rfl | hw
  · exact h0
  · exact h w hw

/-- **The operations on a spine-indexed run of a tree**: if every tree of the program and the
tree `f` itself name only message operations satisfying `pm` and halting operations satisfying
`pl`, and the spine from the run's end does too, every node of `nd`'s spine does. -/
theorem SFunc.RunSpine.spineOps_of_tree {c : Cert} {pm : MessageOp → Prop} {pl : HaltOp → Prop}
    (hprog : ProgOpsP pm pl c.prog) {nd : Frame.Run.Node} {f : SFunc}
    {endN : Option Frame.Run.Node}
    (hs : SFunc.RunSpine c nd f endN) (hf : TreeOpsP pm pl f)
    (hend : ∀ mid, endN = some mid → SpineOpsP pm pl mid) :
    SpineOpsP pm pl nd := by
  induction hs with
  | zero _ hop hpn _ _ ih =>
    exact spineOps_cons hpn (nodeOps_of_jump hop)
      (ih (hf.mono (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_left _ h))
        hend)
  | succ _ _ _ hop hpn _ _ ih =>
    exact spineOps_cons hpn (nodeOps_of_jump hop)
      (ih (hf.mono (fun _ h => List.mem_append_right _ h) (fun _ h => List.mem_append_right _ h))
        hend)
  | toZero _ hop hpn _ _ ih =>
    exact spineOps_cons hpn (nodeOps_of_jump hop) (ih hf hend)
  | toSucc _ _ _ hg hop hpn _ _ ih =>
    exact spineOps_cons hpn (nodeOps_of_jump hop) (ih (hprog _ _ hg) hend)
  | @last nd l _ hop _ hpn _ =>
    intro w hw
    rw [spine_of_parentNext_none hpn, List.mem_singleton] at hw
    subst hw
    have hc : w.start.context.code.getOp w.start.pc = some (.halt l) := hop
    refine ⟨fun x hx => ?_, fun l' hx => ?_⟩
    · rw [hc] at hx; cases hx
    · rw [hc] at hx
      cases hx
      exact hf.2 l (List.mem_singleton_self l)
  | @next nd nx n f endN hAt _ hpn _ _ ih =>
    have hc : nd.start.context.code.getOp nd.start.pc = some (.next n) := hAt
    refine spineOps_cons hpn ⟨fun x hx => ?_, fun l hx => ?_⟩
      (ih (hf.mono (fun _ h => List.mem_append_right _ h) (fun _ h => h)) hend)
    · rw [hc] at hx
      cases hx
      exact hf.1 x (List.mem_append_left _ (List.mem_singleton_self x))
    · rw [hc] at hx; cases hx
  | dest hop hpn _ _ ih =>
    exact spineOps_cons hpn (nodeOps_of_jump hop) (ih hf hend)
  | jump _ hg hop hpn _ _ ih =>
    exact spineOps_cons hpn (nodeOps_of_jump hop) (ih (hprog _ _ hg) hend)
  | ret _ hop hpn _ =>
    exact spineOps_cons hpn (nodeOps_of_jump hop) (hend _ rfl)
  | callHalt _ hg hop hpn _ _ ih =>
    exact spineOps_cons hpn (nodeOps_of_jump hop) (ih (hprog _ _ hg) (fun _ h => by cases h))
  | callRet _ _ hg hop hpn _ _ _ _ ih1 ih2 =>
    exact spineOps_cons hpn (nodeOps_of_jump hop)
      (ih1 (hprog _ _ hg) (fun _ h => by cases h; exact ih2 hf hend))
  | pcAt hAt _ hpn _ _ _ ih =>
    have hc := hAt
    refine spineOps_cons hpn ⟨fun x hx => ?_, fun l hx => ?_⟩ (ih hf hend)
    · rw [NextOp.At] at hc; rw [hc] at hx; cases hx
    · rw [NextOp.At] at hc; rw [hc] at hx; cases hx

/-- The whole-frame spine run of a program whose trees satisfy `TreeOpsP pm pl`. -/
theorem SProg.RunSpine.spineOps {c : Cert} {pm : MessageOp → Prop} {pl : HaltOp → Prop}
    (hprog : ProgOpsP pm pl c.prog) {nd : Frame.Run.Node} (h : SProg.RunSpine c nd) :
    SpineOpsP pm pl nd := by
  obtain ⟨f, hf, hs⟩ := h
  exact hs.spineOps_of_tree hprog (hprog 0 f hf) (fun _ h => by cases h)

/-- **Every operation a stopping frame of certified bytes executes itself** (its spine, from pc
`0`) satisfies `pm` if a message operation and `pl` if a halting operation, when every tree of
the certificate names only such operations. -/
theorem lift_spine_ops {code : ByteArray} {c : Cert} (hc : Cert.check code c = true)
    {pm : MessageOp → Prop} {pl : HaltOp → Prop} (hprog : ProgOpsP pm pl c.prog)
    {r : Frame.Running} (hlaw : ProgMessageLaw r.context.block.rules c.prog)
    {ex : Frame.Exit} (hcode : r.context.code = code) (hpc : r.pc = 0)
    (hstops : Stops ex) (t : Frame.Run r (.exit (.ok ex))) :
    ∀ w ∈ Frame.Run.spine t, NodeOpsP pm pl w :=
  (lift_sound_spine hc hlaw hcode hpc hstops t).spineOps hprog

/-- Node `w` is not `SELFDESTRUCT`, `DELEGATECALL` or `CALLCODE`. -/
def NoDelegateOrDestruct (w : Frame.Run.Node) : Prop :=
  w.start.context.code.getOp w.start.pc ≠ some (.halt .selfdestruct) ∧
    w.start.context.code.getOp w.start.pc ≠ some (.next (.message .delegatecall)) ∧
    w.start.context.code.getOp w.start.pc ≠ some (.next (.message .callcode))

/-- A node whose message operations are `CALL` or `STATICCALL` and whose halting operations are
not `SELFDESTRUCT` is none of the three. -/
theorem noDelegateOrDestruct_of_nodeOps {w : Frame.Run.Node}
    (h : NodeOpsP (· ∈ [MessageOp.call, .staticcall]) (· ≠ HaltOp.selfdestruct) w) :
    NoDelegateOrDestruct w := by
  refine ⟨fun hx => h.2 _ hx rfl, fun hx => ?_, fun hx => ?_⟩
  · have := h.1 _ hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at this
  · have := h.1 _ hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at this

end Blanc.Lift

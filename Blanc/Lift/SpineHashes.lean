import Blanc.Lift.StepFacts
import Blanc.Lift.Store
import Blanc.Lift.NodeKinds
import Blanc.Chain.HashPremise
import Blanc.Chain.SpineNodes

/-!
# Value identity on a spine: what each node hashes, and where calls and finishes occur

The node-indexed CPS walks over a certified tree (`SFunc.RunSpine`) constrain, in the `SpineSeg`
style, only the `SSTORE` nodes of a spine. This module generalises that style so that a walk
records, with concrete bytes, **what each spine node hashes** (`Blanc.Chain.hashedAt?` of the
node, `nodeHash`) and constrains **every call node and every finish node** as well as the stores,
against the byte strings the spine hashed **before** that node.

* `NodeOb`: the per-node obligations, at `SSTORE`, `TSTORE`, call (`Blanc.Chain.IsCallNode`) and
  finish (`Blanc.Chain.IsFinishNode`) nodes, each a predicate of the hashed prefix `H` and the
  node; `NodeOb.At O H w` is the conjunction that applies at `w`.
* `HistOk O H l`, `SpineHist O H nd`: every node of a list (of `nd`'s spine) meets `O` against
  `H` followed by what the earlier nodes of the list hash. `HistOk.getElem`: the `j`-th node meets
  `O` against `H ++` the hashes of the first `j` nodes, as `filterMap (hashedAt? ∘ bare)`.
* `SpineSegH O Q H nd endN`: the CPS segment form (as `SpineSeg`): some hashed prefix `Hm` at the
  run's end, with `Q Hm mid` there, such that the obligations from the end on give them from `nd`.
* Step lemmas `cpsH_*`, one per operation family, mirroring the `SpineSeg` combinators
  (`cps_*` of `PoolManager/ModifyLiquidityHelpers.lean`) with the same hypotheses; the
  `KECCAK256` step (`cpsH_keccak256`) appends the concrete bytes `(mem.read i sz).1` to `H`.
* `SFunc.quietH`, `entriesQuietH`, `SFunc.RunSpine.hist_of_quiet`: a kernel-checkable tree class
  (no store, no call, no hash, halting only by `REVERT`) whose runs meet every `NodeOb` without
  moving `H`, the analogue of `noSStore_of_tree`; `cpsH_callNext` composes a quiet callee.
* `cpsH_sstore`, `cpsH_log`, `cpsH_gas`, `cpsH_last` (a halt leaf, with `O.finish`): the
  remaining straight-line and halting steps.
* `cpsHw_*`: the same steps with the frame's world carried (`nd.start.state.world = w0` at the
  step and in the continuation); `cpsHw_sload` reads from `w0`, `cpsHw_callNext_keep` crosses a
  quiet callee checked by `entriesNoWorldWrite`.
* `revert_not_finish`: a `REVERT` node is not a finish node.

Contract-neutral.
-/

namespace Blanc.Lift

open Jaune Blanc.Chain

/-! ## Nodes, hashes, obligations -/

/-- The byte strings node `w` hashes: its `KECCAK256` preimage when its step is one. -/
def nodeHash (w : Frame.Run.Node) : List Bytes := (hashedAt? (bare w)).toList

/-- A node whose operation is `TSTORE`. -/
def IsTStoreNode (w : Frame.Run.Node) : Prop :=
  w.start.context.code.getOp w.start.pc = some (.next (.plain .tstore))

/-- **The obligations of a hashed-prefix walk**, each over the byte strings hashed before the
node (`H`) and the node: at `SSTORE`, `TSTORE`, call and finish nodes. -/
structure NodeOb where
  sstore : List Bytes → Frame.Run.Node → Prop := fun _ _ => True
  tstore : List Bytes → Frame.Run.Node → Prop := fun _ _ => True
  call : List Bytes → Frame.Run.Node → Prop := fun _ _ => True
  finish : List Bytes → Frame.Run.Node → Prop := fun _ _ => True

/-- The obligations of `O` that apply at node `w`, against the hashed prefix `H`. -/
def NodeOb.At (O : NodeOb) (H : List Bytes) (w : Frame.Run.Node) : Prop :=
  (IsSStoreNode w → O.sstore H w) ∧ (IsTStoreNode w → O.tstore H w) ∧
    (IsCallNode w = true → O.call H w) ∧ (IsFinishNode w = true → O.finish H w)

/-- Every node of the list meets `O` against `H` followed by what the earlier nodes hash. -/
def HistOk (O : NodeOb) : List Bytes → List Frame.Run.Node → Prop
  | _, [] => True
  | H, w :: ws => O.At H w ∧ HistOk O (H ++ nodeHash w) ws

/-- **Every node of `nd`'s spine meets `O`** against `H` followed by what the spine hashed before
it. -/
def SpineHist (O : NodeOb) (H : List Bytes) (nd : Frame.Run.Node) : Prop :=
  HistOk O H (Frame.Run.spine nd.run)

/-- **The CPS segment form**: some hashed prefix `Hm` at the run's end node, where `Q Hm` holds,
such that the obligations from the end on give them from `nd` (against `H`). -/
def SpineSegH (O : NodeOb) (Q : List Bytes → Frame.Run.Node → Prop) (H : List Bytes)
    (nd : Frame.Run.Node) (endN : Option Frame.Run.Node) : Prop :=
  ∃ Hm : List Bytes, ((∀ mid, endN = some mid → SpineHist O Hm mid) → SpineHist O H nd) ∧
    ∀ mid, endN = some mid → Q Hm mid

/-! ## Operations that carry no obligation -/

/-- The operation is not a message, a halt, `SSTORE` or `TSTORE`: it carries no obligation. -/
def OpFree : Option Op → Bool
  | some (.next (.message _)) => false
  | some (.halt _) => false
  | some (.next (.plain .sstore)) => false
  | some (.next (.plain .tstore)) => false
  | _ => true

/-- `OpFree`, and not `KECCAK256`: the node neither carries an obligation nor hashes. -/
def OpQuietH : Option Op → Bool
  | some (.next (.message _)) => false
  | some (.halt _) => false
  | some (.next (.plain .sstore)) => false
  | some (.next (.plain .tstore)) => false
  | some (.next (.plain .keccak256)) => false
  | _ => true

theorem NodeOb.at_of_free (O : NodeOb) (H : List Bytes) {w : Frame.Run.Node}
    (h : OpFree (w.start.context.code.getOp w.start.pc) = true) : O.At H w := by
  refine ⟨fun hs => ?_, fun ht => ?_, fun hc => ?_, fun hf => ?_⟩
  · rw [hs.1] at h; simp only [OpFree, Bool.false_eq_true] at h
  · rw [show w.start.context.code.getOp w.start.pc = _ from ht] at h
    simp only [OpFree, Bool.false_eq_true] at h
  · obtain ⟨x, hx⟩ := isCallNode_getOp hc
    rw [hx] at h; simp only [OpFree, Bool.false_eq_true] at h
  · obtain ⟨l, hl⟩ := isFinishNode_getOp hf
    rw [hl] at h; simp only [OpFree, Bool.false_eq_true] at h

theorem nodeHash_of_ne {w : Frame.Run.Node}
    (h : w.start.context.code.getOp w.start.pc ≠ some (.next (.plain .keccak256))) :
    nodeHash w = [] := by
  unfold nodeHash hashedAt?
  split
  · next hop _ => exact absurd hop h
  · rfl

theorem free_of_quietH {o : Option Op} (h : OpQuietH o = true) : OpFree o = true := by
  cases o <;> try rfl
  rename_i op
  cases op <;> try rfl
  all_goals try exact h
  rename_i n
  cases n <;> try exact h
  rename_i op
  cases op <;> first | rfl | exact h

theorem ne_keccak_of_quietH {o : Option Op} (h : OpQuietH o = true) :
    o ≠ some (.next (.plain .keccak256)) := by
  intro he
  subst he
  cases h

theorem nodeHash_of_quietH {w : Frame.Run.Node}
    (h : OpQuietH (w.start.context.code.getOp w.start.pc) = true) : nodeHash w = [] :=
  nodeHash_of_ne (ne_keccak_of_quietH h)

/-- **What a `KECCAK256` node hashes**: the bytes its two top stack words name in its memory. -/
theorem nodeHash_keccak {w : Frame.Run.Node} {i sz : U256} {rest : List U256}
    (hop : w.start.context.code.getOp w.start.pc = some (.next (.plain .keccak256)))
    (hst : w.start.state.stack = i :: sz :: rest) :
    nodeHash w = [(w.start.state.memory.read i.toNat sz.toNat).1] := by
  have hop' : (bare w).node.start.getOp = some (.next (.plain .keccak256)) := hop
  have hst' : (bare w).node.start.state.machine.stack = i :: sz :: rest := hst
  unfold nodeHash hashedAt?
  rw [hop', hst']
  rfl

/-- A jump-family node is quiet. -/
theorem quietH_jump {w : Frame.Run.Node} {j : JumpOp}
    (h : w.start.context.code.getOp w.start.pc = some (.jump j)) :
    OpQuietH (w.start.context.code.getOp w.start.pc) = true := by
  rw [h]; rfl

/-! ## Spine lemmas -/

theorem spineHist_cons {O : NodeOb} {H : List Bytes} {nd nx : Frame.Run.Node}
    (hpn : nd.parentNext = some nx) (h0 : O.At H nd) (h : SpineHist O (H ++ nodeHash nd) nx) :
    SpineHist O H nd := by
  unfold SpineHist
  rw [spine_of_parentNext_some hpn]
  exact ⟨h0, h⟩

theorem spineHist_cons_quiet {O : NodeOb} {H : List Bytes} {nd nx : Frame.Run.Node}
    (hpn : nd.parentNext = some nx)
    (hq : OpQuietH (nd.start.context.code.getOp nd.start.pc) = true) (h : SpineHist O H nx) :
    SpineHist O H nd :=
  spineHist_cons hpn (O.at_of_free H (free_of_quietH hq))
    (by rw [nodeHash_of_quietH hq, List.append_nil]; exact h)

/-- Obligations that hold against every extension of `H` hold along any spine. -/
theorem HistOk.of_forall {O : NodeOb} :
    ∀ {H : List Bytes} {l : List Frame.Run.Node}, (∀ H' w, O.At (H ++ H') w) → HistOk O H l
  | _, [], _ => trivial
  | H, w :: ws, h =>
    ⟨by simpa only [List.append_nil] using h [] w,
      HistOk.of_forall fun H' x => by rw [List.append_assoc]; exact h _ x⟩

theorem SpineHist.of_forall {O : NodeOb} {H : List Bytes} {nd : Frame.Run.Node}
    (h : ∀ H' w, O.At (H ++ H') w) : SpineHist O H nd :=
  HistOk.of_forall h

/-- **The `j`-th node meets `O`** against `H` followed by the hashes of the first `j` nodes. -/
theorem HistOk.getElem {O : NodeOb} :
    ∀ {H : List Bytes} {l : List Frame.Run.Node} {j : Nat} {w : Frame.Run.Node},
      HistOk O H l → l[j]? = some w →
        O.At (H ++ (l.take j).filterMap fun x => hashedAt? (bare x)) w
  | _, [], _, _, _, hj => by simp only [List.getElem?_nil, reduceCtorEq] at hj
  | H, x :: xs, 0, w, h, hj => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
    subst hj
    simpa only [List.take_zero, List.filterMap_nil, List.append_nil] using h.1
  | H, x :: xs, j + 1, w, h, hj => by
    simp only [List.getElem?_cons_succ] at hj
    have ih := HistOk.getElem h.2 hj
    have hx : nodeHash x = (hashedAt? (bare x)).toList := rfl
    rw [List.take_succ_cons, List.filterMap_cons]
    rcases hh : hashedAt? (bare x) with _ | b
    · rw [hx, hh, Option.toList_none, List.append_nil] at ih
      exact ih
    · rw [hx, hh, Option.toList_some, List.append_assoc, List.singleton_append] at ih
      exact ih

/-- **A node of the spine meets `O`** against `H` followed by what the spine hashed before it,
at its index. -/
theorem SpineHist.mem {O : NodeOb} {H : List Bytes} {nd m : Frame.Run.Node}
    (h : SpineHist O H nd) (hm : m ∈ Frame.Run.spine nd.run) :
    ∃ j, (Frame.Run.spine nd.run)[j]? = some m ∧
      O.At (H ++ ((Frame.Run.spine nd.run).take j).filterMap fun x => hashedAt? (bare x)) m := by
  obtain ⟨j, hj, hjm⟩ := List.getElem_of_mem hm
  have hj' : (Frame.Run.spine nd.run)[j]? = some m := by rw [List.getElem?_eq_getElem hj, hjm]
  exact ⟨j, hj', HistOk.getElem h hj'⟩

/-! ## The CPS segment form -/

theorem SpineSegH.cons {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes}
    {nd nx : Frame.Run.Node} {endN : Option Frame.Run.Node}
    (hpn : nd.parentNext = some nx) (h0 : O.At H nd)
    (hnext : SpineSegH O Q (H ++ nodeHash nd) nx endN) : SpineSegH O Q H nd endN := by
  obtain ⟨Hm, h1, h2⟩ := hnext
  exact ⟨Hm, fun hend => spineHist_cons hpn h0 (h1 hend), h2⟩

theorem SpineSegH.step_quiet {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop}
    {H : List Bytes} {nd nx : Frame.Run.Node} {endN : Option Frame.Run.Node}
    (hq : OpQuietH (nd.start.context.code.getOp nd.start.pc) = true)
    (hpn : nd.parentNext = some nx) (hnext : SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  obtain ⟨Hm, h1, h2⟩ := hnext
  exact ⟨Hm, fun hend => spineHist_cons_quiet hpn hq (h1 hend), h2⟩

/-- A whole spine (`endN = none`). -/
theorem SpineSegH.spineHist {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop}
    {H : List Bytes} {nd : Frame.Run.Node} (h : SpineSegH O Q H nd none) : SpineHist O H nd :=
  h.choose_spec.1 fun _ hm => by cases hm

/-- Obligations met against every extension of `H` give any segment ending nowhere. -/
theorem SpineSegH.of_forall {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop}
    {H : List Bytes} {nd : Frame.Run.Node} (h : ∀ H' w, O.At (H ++ H') w) :
    SpineSegH O Q H nd none :=
  ⟨[], fun _ => SpineHist.of_forall h, fun _ hm => by cases hm⟩

/-! ## The obligation "`p` was hashed before every call and every finish" -/

/-- **Every call node and every finish node comes after a hash of `p`.** -/
def NodeOb.hashedBefore (p : Bytes) : NodeOb where
  call := fun H _ => p ∈ H
  finish := fun H _ => p ∈ H

/-- Once `p` is hashed, the rest of any spine meets `hashedBefore p`. -/
theorem SpineSegH.hashedBefore_of_mem {p : Bytes} {Q : List Bytes → Frame.Run.Node → Prop}
    {H : List Bytes} {nd : Frame.Run.Node} (hp : p ∈ H) :
    SpineSegH (NodeOb.hashedBefore p) Q H nd none :=
  SpineSegH.of_forall fun _ _ =>
    ⟨fun _ => trivial, fun _ => trivial, fun _ => List.mem_append_left _ hp,
      fun _ => List.mem_append_left _ hp⟩

/-- **Value identity at a call or finish node**: on a spine meeting `hashedBefore p` from `[]`,
`p` is among the byte strings the spine hashed strictly before any call or finish node `m`. -/
theorem SpineHist.hashed_before_callOrFinish {p : Bytes} {nd m : Frame.Run.Node}
    (h : SpineHist (NodeOb.hashedBefore p) [] nd) (hm : m ∈ Frame.Run.spine nd.run)
    (hcf : (IsCallNode m || IsFinishNode m) = true) :
    ∃ j, (Frame.Run.spine nd.run)[j]? = some m ∧
      p ∈ ((Frame.Run.spine nd.run).take j).filterMap fun x => hashedAt? (bare x) := by
  obtain ⟨j, hj, hat⟩ := h.mem hm
  refine ⟨j, hj, ?_⟩
  rw [List.nil_append] at hat
  rcases Bool.or_eq_true _ _ ▸ hcf with hc | hf
  · exact hat.2.2.1 hc
  · exact hat.2.2.2 hf

/-! ## A `REVERT` node is not a finish node -/

theorem isFinishNode_exit {w : Frame.Run.Node} (h : IsFinishNode w = true) :
    ∃ o s, w.exit = .ok (.finished o s) := by
  rcases w with ⟨r, out, t⟩
  cases t with
  | halt hs =>
    simp only [IsFinishNode, Frame.Run.Node.head] at h
    split at h
    · next o s heq => exact ⟨o, s, Frame.Run.Head.halt.inj heq⟩
    · cases h
  | _ => simp only [IsFinishNode, Frame.Run.Node.head, Bool.false_eq_true] at h

theorem haltRun_revert_ne_finished {ctx : CallContext} {s s' : Frame.State} {o : Bytes} :
    HaltOp.step ctx s .revert ≠ .ok (.finished o s') := by
  intro h
  unfold HaltOp.step at h
  rcases h1 : s.popToNat with ⟨e1, t1⟩ | ⟨a, s1⟩
  · simp only [h1, bind, Except.bind, Frame.Exit.catchHalt, reduceCtorEq, Except.ok.injEq] at h
  rcases h2 : s1.popToNat with ⟨e2, t2⟩ | ⟨b, s2⟩
  · simp only [h1, h2, bind, Except.bind, Frame.Exit.catchHalt, reduceCtorEq,
      Except.ok.injEq] at h
  rcases h3 : s2.chargeGas (s2.memoryExpansionCost [(a, b)]) with ⟨e3, t3⟩ | s3
  · simp only [h1, h2, h3, bind, Except.bind, Frame.Exit.catchHalt, reduceCtorEq,
      Except.ok.injEq] at h
  · simp only [h1, h2, h3, bind, Except.bind, Frame.Exit.catchHalt, pure, Except.pure,
      reduceCtorEq, Except.ok.injEq] at h

/-- **A `REVERT` node does not finish its frame.** -/
theorem revert_not_finish {w : Frame.Run.Node} {ex : Frame.Exit}
    (hrun : HaltOp.step w.start.context w.start.state .revert = .ok ex) (hex : w.exit = .ok ex) :
    IsFinishNode w = false := by
  cases hf : IsFinishNode w
  · rfl
  · obtain ⟨o, s, he⟩ := isFinishNode_exit hf
    rw [hex] at he
    obtain ⟨rfl⟩ := Except.ok.inj he
    exact absurd hrun haltRun_revert_ne_finished

/-! ## Internal execution before a segment boundary -/

/-- Classify helpers that may return internally or revert. The external-call setting
determines whether a message instruction may occur before the return. -/
def SFunc.returnTree (allowMessages : Bool) (entry : Nat → Bool) : SFunc → Bool
  | .next (.message _) f => allowMessages && f.returnTree allowMessages entry
  | .next _ f | .dest f | .pcAt _ f => f.returnTree allowMessages entry
  | .branch f g => f.returnTree allowMessages entry && g.returnTree allowMessages entry
  | .branchTo f i | .callNext i f => f.returnTree allowMessages entry && entry i
  | .jump i => entry i
  | .last .revert | .ret => true
  | .last _ | .undefined => false

/-- An internal-only tree has no call or successful frame halt. -/
abbrev SFunc.internalOnly (entry : Nat → Bool) (f : SFunc) : Bool := f.returnTree false entry

/-- A tree may call external children but its only frame halt is REVERT. -/
abbrev SFunc.returnsOrReverts (entry : Nat → Bool) (f : SFunc) : Bool := f.returnTree true entry

/-- A finite pass over the program establishes closure of a selected set of helpers. -/
theorem SFunc.returnTree_closed {c : Cert} {messages : Bool} {entry : Nat → Bool}
    (check : (List.range c.prog.length).all (fun j => !entry j ||
      c.prog[j]?.elim false (SFunc.returnTree messages entry)) = true)
    (i : Nat) (g : SFunc) (active : entry i = true) (found : c.prog[i]? = some g) :
    g.returnTree messages entry = true := by
  have pass := List.all_eq_true.mp check i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp found).1)
  simpa only [active, Bool.not_true, Bool.false_or, found, Option.elim_some] using pass

/-- A helper whose only frame halt is REVERT must reach an internal return on every
execution whose enclosing frame finished successfully. -/
theorem SFunc.RunSpine.return_of_finished {c : Cert} {entry : Nat → Bool}
    {n : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    (closure : ∀ i g, entry i = true → c.prog[i]? = some g → g.returnsOrReverts entry = true)
    (hs : SFunc.RunSpine c n f endN) (good : f.returnsOrReverts entry = true)
    (finished : Frame.rawFinished n.exit = true) : ∃ mid, endN = some mid := by
  have advance {a b : Frame.Run.Node} (hn : a.parentNext = some b) (fin : Frame.rawFinished a.exit = true) :
      Frame.rawFinished b.exit = true := by rw [(parentNext_context hn).2, fin]
  induction hs with
  | zero _ _ hn _ _ ih | toZero _ _ hn _ _ ih =>
    exact ih (Bool.and_eq_true_iff.mp good).1 (advance hn finished)
  | succ _ _ _ _ hn _ _ ih =>
    exact ih (Bool.and_eq_true_iff.mp good).2 (advance hn finished)
  | toSucc _ _ _ hg _ hn _ _ ih =>
    exact ih (closure _ _ (Bool.and_eq_true_iff.mp good).2 hg) (advance hn finished)
  | @last _ op ex _ run _ hex =>
    cases op <;> try cases good
    rw [hex] at finished
    cases ex <;> try cases finished
    exact (haltRun_revert_ne_finished run).elim
  | @next _ _ op _ _ _ _ hn _ _ ih =>
    cases op <;> exact ih good (advance hn finished)
  | dest _ hn _ _ ih | pcAt _ _ hn _ _ _ ih =>
    exact ih good (advance hn finished)
  | jump _ hg _ hn _ _ ih => exact ih (closure _ _ good hg) (advance hn finished)
  | ret => exact ⟨_, rfl⟩
  | callHalt _ hg _ hn _ _ ih =>
    obtain ⟨_, impossible⟩ := ih (closure _ _ (Bool.and_eq_true_iff.mp good).2 hg) (advance hn finished)
    cases impossible
  | callRet _ _ _ _ hn _ subrun _ _ _ ih =>
    exact ih (Bool.and_eq_true_iff.mp good).1 (subrun.end_context.2 ▸ advance hn finished)

private theorem boundary_tail {n nx m : Frame.Run.Node} {op : Op}
    (hop : n.start.getOp = some op) (nm : ∀ x, op ≠ .next (.message x))
    (nh : ∀ l, op ≠ .halt l) (next : n.parentNext = some nx)
    (hm : m ∈ Frame.Run.spine n.run) (bound : (IsCallNode m || IsFinishNode m) = true) :
    m ∈ Frame.Run.spine nx.run := by
  rw [spine_of_parentNext_some next, List.mem_cons] at hm
  rcases hm with rfl | h
  · rcases Bool.or_eq_true_iff.mp bound with call | finish
    · obtain ⟨x, hx⟩ := isCallNode_getOp call
      exact (nm x (Option.some.inj (hop.symm.trans hx))).elim
    · obtain ⟨l, hl⟩ := isFinishNode_getOp finish
      exact (nh l (Option.some.inj (hop.symm.trans hl))).elim
  · exact h

/-- If a call or finish node lies ahead of an internal-only tree, the tree returns and that
same boundary remains on its caller's spine. -/
theorem SFunc.RunSpine.return_before_boundary {c : Cert} {entry : Nat → Bool}
    {n m : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    (closure : ∀ i g, entry i = true → c.prog[i]? = some g → g.internalOnly entry = true)
    (hs : SFunc.RunSpine c n f endN) (good : f.internalOnly entry = true)
    (hm : m ∈ Frame.Run.spine n.run) (bound : (IsCallNode m || IsFinishNode m) = true) :
    ∃ mid, endN = some mid ∧ m ∈ Frame.Run.spine mid.run := by
  have jump {n nx : Frame.Run.Node} {op : JumpOp} (hop : n.start.getOp = some (.jump op))
      (hn : n.parentNext = some nx) (hh : m ∈ Frame.Run.spine n.run) :
      m ∈ Frame.Run.spine nx.run :=
    boundary_tail hop (fun _ h => by cases h) (fun _ h => by cases h) hn hh bound
  induction hs with
  | zero _ hop hn _ _ ih | toZero _ hop hn _ _ ih =>
    exact ih (Bool.and_eq_true_iff.mp good).1 (jump hop hn hm)
  | succ _ _ _ hop hn _ _ ih =>
    exact ih (Bool.and_eq_true_iff.mp good).2 (jump hop hn hm)
  | toSucc _ _ _ hg hop hn _ _ ih =>
    exact ih (closure _ _ (Bool.and_eq_true_iff.mp good).2 hg) (jump hop hn hm)
  | @last n l ex hop run hn hex =>
    rw [spine_of_parentNext_none hn, List.mem_singleton] at hm
    subst m
    cases l <;> try cases good
    rw [revert_not_finish run hex, Bool.or_false] at bound
    obtain ⟨x, hx⟩ := isCallNode_getOp bound
    have he : some (.halt .revert) = some (Op.next (.message x)) := hop.symm.trans hx
    cases he
  | @next n nx op f endN hop _ hn _ _ ih =>
    cases op with
    | message => cases good
    | push | plain | dupn | swapn | exchange =>
      exact ih good (boundary_tail hop (fun _ h => by cases h) (fun _ h => by cases h) hn hm bound)
  | dest hop hn _ _ ih => exact ih good (jump hop hn hm)
  | jump _ hg hop hn _ _ ih => exact ih (closure _ _ good hg) (jump hop hn hm)
  | ret _ hop hn _ => exact ⟨_, rfl, jump hop hn hm⟩
  | callHalt _ hg hop hn _ _ ih =>
    obtain ⟨_, impossible, _⟩ := ih (closure _ _ (Bool.and_eq_true_iff.mp good).2 hg) (jump hop hn hm)
    cases impossible
  | callRet _ _ hg hop hn _ _ _ _ ih1 ih2 =>
    obtain ⟨mid, he, hmid⟩ := ih1 (closure _ _ (Bool.and_eq_true_iff.mp good).2 hg) (jump hop hn hm)
    cases Option.some.inj he
    exact ih2 (Bool.and_eq_true_iff.mp good).1 hmid
  | pcAt hop _ hn _ _ _ ih =>
    exact ih good (boundary_tail hop (fun _ h => by cases h) (fun _ h => by cases h) hn hm bound)


/-- At an internal call site, a later call or finish determines an actual callee return
and the continuation that resumes there. Both refer to the same boundary node. -/
theorem SFunc.RunSpine.internalCall_before_boundary {c : Cert} {entry : Nat → Bool}
    {n m : Frame.Run.Node} {i : Nat} {f g : SFunc} {endN : Option Frame.Run.Node}
    (closure : ∀ j t, entry j = true → c.prog[j]? = some t → t.internalOnly entry = true)
    (found : c.prog[i]? = some g) (good : g.internalOnly entry = true)
    (hs : SFunc.RunSpine c n (.callNext i f) endN)
    (hm : m ∈ Frame.Run.spine n.run) (bound : (IsCallNode m || IsFinishNode m) = true) :
    ∃ nx mid d, n.parentNext = some nx ∧ PopBurn [d] n.start.state nx.start.state ∧
      SFunc.RunSpine c nx g (some mid) ∧ m ∈ Frame.Run.spine nx.run ∧ m ∈ Frame.Run.spine mid.run ∧
      SFunc.RunSpine c mid f endN := by
  cases hs with
  | callHalt d hg hop hn pb run =>
    cases Option.some.inj (hg.symm.trans found)
    have ahead := boundary_tail hop (fun _ h => by cases h) (fun _ h => by cases h) hn hm bound
    obtain ⟨_, h, _⟩ := run.return_before_boundary closure good ahead bound
    cases h
  | callRet d he hg hop hn pb run stack cont =>
    cases Option.some.inj (hg.symm.trans found)
    have ahead := boundary_tail hop (fun _ h => by cases h) (fun _ h => by cases h) hn hm bound
    obtain ⟨mid, eq, afterMid⟩ := run.return_before_boundary closure good ahead bound
    cases Option.some.inj eq
    exact ⟨_, _, d, hn, pb, run, ahead, afterMid, cont⟩

/-! ## Quiet trees -/

/-- Decides conservatively that every path of `f` stores nothing, calls nothing, hashes nothing,
and halts only by `REVERT`, through entries the mask marks. -/
def SFunc.quietH (mask : List Bool) : SFunc → Bool
  | .next n f => OpQuietH (some (.next n)) && f.quietH mask
  | .pcAt _ f => f.quietH mask
  | .dest f => f.quietH mask
  | .branch f g => f.quietH mask && g.quietH mask
  | .branchTo f k => f.quietH mask && mask.getD k false
  | .jump k => mask.getD k false
  | .callNext k f => mask.getD k false && f.quietH mask
  | .last l => l == .revert
  | .ret => true
  | .undefined => true

/-- `mask` marks entries, closed under calls and jumps, that are `quietH`. -/
def entriesQuietH (fs : List SFunc) (mask : List Bool) : Bool :=
  mask.length == fs.length &&
    (List.range fs.length).all fun k => !mask.getD k false || (fs[k]?.elim false (SFunc.quietH mask))

theorem entry_quietH_of_mask {fs : List SFunc} {mask : List Bool} {k : Nat} {g : SFunc}
    (hent : entriesQuietH fs mask = true) (hmk : mask.getD k false = true)
    (hg : fs[k]? = some g) : g.quietH mask = true := by
  unfold entriesQuietH at hent
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at hent
  have hk : k < fs.length := (List.getElem?_eq_some_iff.mp hg).1
  rcases hent.2 k hk with hfalse | hok
  · rw [hmk] at hfalse; cases hfalse
  · simp only [hg, Option.elim_some] at hok
    exact hok

/-- **A quiet run meets every `NodeOb` and hashes nothing**: from the end's obligations against
`H`, the start's against the same `H`. -/
theorem SFunc.RunSpine.hist_of_quiet {c : Cert} {mask : List Bool} {O : NodeOb} {H : List Bytes}
    {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    (hent : entriesQuietH c.prog mask = true)
    (hs : SFunc.RunSpine c nd f endN) (hf : f.quietH mask = true)
    (hend : ∀ mid, endN = some mid → SpineHist O H mid) :
    SpineHist O H nd := by
  induction hs with
  | zero _ hop hpn _ _ ih =>
    simp only [SFunc.quietH, Bool.and_eq_true] at hf
    exact spineHist_cons_quiet hpn (quietH_jump hop) (ih hf.1 hend)
  | succ _ _ _ hop hpn _ _ ih =>
    simp only [SFunc.quietH, Bool.and_eq_true] at hf
    exact spineHist_cons_quiet hpn (quietH_jump hop) (ih hf.2 hend)
  | toZero _ hop hpn _ _ ih =>
    simp only [SFunc.quietH, Bool.and_eq_true] at hf
    exact spineHist_cons_quiet hpn (quietH_jump hop) (ih hf.1 hend)
  | toSucc _ _ _ hg hop hpn _ _ ih =>
    simp only [SFunc.quietH, Bool.and_eq_true] at hf
    exact spineHist_cons_quiet hpn (quietH_jump hop)
      (ih (entry_quietH_of_mask hent hf.2 hg) hend)
  | @last nd l ex hop hrun hpn hex =>
    simp only [SFunc.quietH, beq_iff_eq] at hf
    subst hf
    unfold SpineHist
    rw [spine_of_parentNext_none hpn]
    have hc : nd.start.context.code.getOp nd.start.pc = some (.halt .revert) := hop
    refine ⟨⟨fun hs => ?_, fun ht => ?_, fun hcl => ?_, fun hfin => ?_⟩, trivial⟩
    · rw [hs.1] at hc; cases hc
    · rw [show nd.start.context.code.getOp nd.start.pc = _ from ht] at hc; cases hc
    · obtain ⟨x, hx⟩ := isCallNode_getOp hcl
      rw [hx] at hc; cases hc
    · rw [revert_not_finish hrun hex] at hfin; cases hfin
  | @next nd nx n f endN hAt _ hpn _ _ ih =>
    simp only [SFunc.quietH, Bool.and_eq_true] at hf
    have hc : nd.start.context.code.getOp nd.start.pc = some (.next n) := hAt
    exact spineHist_cons_quiet hpn (by rw [hc]; exact hf.1) (ih hf.2 hend)
  | dest hop hpn _ _ ih =>
    exact spineHist_cons_quiet hpn (quietH_jump hop) (ih hf hend)
  | jump _ hg hop hpn _ _ ih =>
    simp only [SFunc.quietH] at hf
    exact spineHist_cons_quiet hpn (quietH_jump hop) (ih (entry_quietH_of_mask hent hf hg) hend)
  | ret _ hop hpn _ =>
    exact spineHist_cons_quiet hpn (quietH_jump hop) (hend _ rfl)
  | callHalt _ hg hop hpn _ _ ih =>
    simp only [SFunc.quietH, Bool.and_eq_true] at hf
    exact spineHist_cons_quiet hpn (quietH_jump hop)
      (ih (entry_quietH_of_mask hent hf.1 hg) (fun _ hc => by cases hc))
  | callRet _ _ hg hop hpn _ _ _ _ ih1 ih2 =>
    simp only [SFunc.quietH, Bool.and_eq_true] at hf
    exact spineHist_cons_quiet hpn (quietH_jump hop)
      (ih1 (entry_quietH_of_mask hent hf.1 hg) (fun _ hc => by cases hc; exact ih2 hf.2 hend))
  | pcAt hAt _ hpn _ _ _ ih =>
    have hc : _ = some (Op.next (.plain .pc)) := hAt
    exact spineHist_cons_quiet hpn (by rw [hc]; rfl) (ih hf hend)

/-- A quiet run is a segment with no new hashes. -/
theorem cpsH_quiet {c : Cert} {mask : List Bool} {O : NodeOb}
    {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes} {nd : Frame.Run.Node} {f : SFunc}
    {endN : Option Frame.Run.Node} (hent : entriesQuietH c.prog mask = true)
    (hf : f.quietH mask = true) (hs : SFunc.RunSpine c nd f endN)
    (hq : ∀ mid, endN = some mid → Q H mid) : SpineSegH O Q H nd endN :=
  ⟨H, fun hend => hs.hist_of_quiet hent hf hend, hq⟩

/-- A quiet entry's run. -/
theorem cpsH_quiet_entry {c : Cert} {mask : List Bool} {O : NodeOb}
    {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes} {nd : Frame.Run.Node} {k : Nat}
    {g : SFunc} {endN : Option Frame.Run.Node} (hent : entriesQuietH c.prog mask = true)
    (hmk : mask.getD k false = true) (hg : c.prog[k]? = some g) (hs : SFunc.RunSpine c nd g endN)
    (hq : ∀ mid, endN = some mid → Q H mid) : SpineSegH O Q H nd endN :=
  cpsH_quiet hent (entry_quietH_of_mask hent hmk hg) hs hq

/-! ## Step lemmas -/

section Steps

variable {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
  {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes} {ctx : CallContext}
  {mem : Memory}

/-- Rewrite the left memory of a `ByteEq` along an equality. -/
theorem byteEq_of_eq {m₁ m₂ m₃ : Memory} (h : m₁ = m₂) (h' : m₂.ByteEq m₃) :
    m₁.ByteEq m₃ := fun j => (congrArg (fun m => m.byteAt j) h).trans (h' j)

theorem byteEq_write {m₁ m₂ : Memory} (h : m₁.ByteEq m₂) (i : Nat) (bs : Bytes) :
    (m₁.write i bs).ByteEq (m₂.write i bs) := fun j => by
  rw [Memory.byteAt_write, Memory.byteAt_write]
  split
  · rfl
  · exact h j

private theorem wordAt_byteEq {m₁ m₂ : Memory} (h : m₁.ByteEq m₂) (i : Nat) :
    m₁.wordAt i = m₂.wordAt i :=
  Memory.wordAt_eq_of_agreeOn (h.agreeOn i (i + 32))

private theorem quiet_next {n : NextOp}
    (hop : NextOp.At nd.start.context.code nd.start.pc n) (hq : OpQuietH (some (.next n)) = true) :
    OpQuietH (nd.start.context.code.getOp nd.start.pc) = true := by
  rw [show nd.start.context.code.getOp nd.start.pc = _ from hop]; exact hq

theorem cpsH_push {bs : Bytes} {hb : bs.length ≤ 32} {st : List U256}
    (hs : SFunc.RunSpine c nd (.next (.push bs hb) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = bs.toU256 :: st → nx.start.state.memory.ByteEq mem →
      SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_push hrun
    have hc' := (parentNext_context hpn).1.trans hctx
    rw [hst] at hst'
    exact SpineSegH.step_quiet (quiet_next hop rfl) hpn (k _ hs' hc' hst' (byteEq_of_eq hmem' hmem))

theorem cpsH_dup {i : Fin 16} {st : List U256} {v : U256}
    (hs : SFunc.RunSpine c nd (.next (.plain (.dup i)) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hv : st[i.val]? = some v)
    (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = v :: st → nx.start.state.memory.ByteEq mem →
      SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    have hv' : nd.start.state.stack[i.val]? = some v := by rw [hst]; exact hv
    obtain ⟨hst', hmem', _⟩ := step_dup hv' hrun
    have hc' := (parentNext_context hpn).1.trans hctx
    rw [hst] at hst'
    exact SpineSegH.step_quiet (quiet_next hop rfl) hpn (k _ hs' hc' hst' (byteEq_of_eq hmem' hmem))

theorem cpsH_swap {i : Fin 16} {x y : U256} {xs : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain (.swap i)) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: xs) (hy : xs[i.val]? = some y)
    (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = y :: xs.set i.val x → nx.start.state.memory.ByteEq mem →
      SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_swap hst hy hrun
    have hc' := (parentNext_context hpn).1.trans hctx
    exact SpineSegH.step_quiet (quiet_next hop rfl) hpn (k _ hs' hc' hst' (byteEq_of_eq hmem' hmem))

theorem cpsH_pop {x : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain .pop) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_pop hst hrun
    have hc' := (parentNext_context hpn).1.trans hctx
    exact SpineSegH.step_quiet (quiet_next hop rfl) hpn (k _ hs' hc' hst' (byteEq_of_eq hmem' hmem))

theorem cpsH_unary {op : PlainOp} {fn : U256 → U256} {cost : Nat} {x : U256} {rest : List U256}
    (hq : OpQuietH (some (.next (.plain op))) = true)
    (hf : PlainOp.family op = .word (.unary fn cost))
    (hs : SFunc.RunSpine c nd (.next (.plain op) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = fn x :: rest → nx.start.state.memory.ByteEq mem →
      SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_unary hf hst hrun
    have hc' := (parentNext_context hpn).1.trans hctx
    exact SpineSegH.step_quiet (quiet_next hop hq) hpn (k _ hs' hc' hst' (byteEq_of_eq hmem' hmem))

theorem cpsH_binary {op : PlainOp} {fn : U256 → U256 → U256} {cost : Nat} {x y : U256}
    {rest : List U256} (hq : OpQuietH (some (.next (.plain op))) = true)
    (hf : PlainOp.family op = .word (.binary fn cost))
    (hs : SFunc.RunSpine c nd (.next (.plain op) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: y :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = fn x y :: rest → nx.start.state.memory.ByteEq mem →
      SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_binary hf hst hrun
    have hc' := (parentNext_context hpn).1.trans hctx
    exact SpineSegH.step_quiet (quiet_next hop hq) hpn (k _ hs' hc' hst' (byteEq_of_eq hmem' hmem))

theorem cpsH_binary_shift {op : PlainOp} {fn : U256 → U256 → U256} {cost : Nat} {x y : U256}
    {rest : List U256} (hq : OpQuietH (some (.next (.plain op))) = true)
    (hf : PlainOp.family op = .word { WordRow.binary fn cost with available := OpcodeRules.shifts })
    (hs : SFunc.RunSpine c nd (.next (.plain op) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: y :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = fn x y :: rest → nx.start.state.memory.ByteEq mem →
      SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_binary_shift hf hst hrun
    have hc' := (parentNext_context hpn).1.trans hctx
    exact SpineSegH.step_quiet (quiet_next hop hq) hpn (k _ hs' hc' hst' (byteEq_of_eq hmem' hmem))

theorem cpsH_mload {i : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain .mload) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = i :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = mem.wordAt i.toNat :: rest → nx.start.state.memory.ByteEq mem →
      SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_mload hst hrun
    have hc' := (parentNext_context hpn).1.trans hctx
    rw [wordAt_byteEq hmem i.toNat] at hst'
    exact SpineSegH.step_quiet (quiet_next hop rfl) hpn (k _ hs' hc' hst' (hmem'.trans hmem))

theorem cpsH_mstore {i x : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain .mstore) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = i :: x :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest →
      nx.start.state.memory.ByteEq (mem.write i.toNat x.toBytes) →
      SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_mstore hst hrun
    have hc' := (parentNext_context hpn).1.trans hctx
    exact SpineSegH.step_quiet (quiet_next hop rfl) hpn
      (k _ hs' hc' hst' (byteEq_of_eq hmem' (byteEq_write hmem i.toNat x.toBytes)))

theorem cpsH_mstore_opaque {i x : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain .mstore) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = i :: x :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx (mem' : Memory), SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem' →
      mem'.ByteEq (mem.write i.toNat x.toBytes) → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN :=
  cpsH_mstore hs hctx hst hmem fun nx hs' hc' hst' hm' =>
    k nx (mem.write i.toNat x.toBytes) hs' hc' hst' hm' (fun _ => rfl)

/-- **The `KECCAK256` step records its preimage**: the bytes `(mem.read i sz).1` are appended to
the hashed prefix. -/
theorem cpsH_keccak256 {i sz : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain .keccak256) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = i :: sz :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = keccakBytes (mem.read i.toNat sz.toNat).1 :: rest →
      nx.start.state.memory.ByteEq mem →
      SpineSegH O Q (H ++ [(mem.read i.toNat sz.toNat).1]) nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_keccak256 hst hrun
    have hc' := (parentNext_context hpn).1.trans hctx
    have hrd : (nd.start.state.memory.read i.toNat sz.toNat).1 = (mem.read i.toNat sz.toNat).1 :=
      Memory.read_eq_of_agreeOn (hmem.agreeOn _ _)
    rw [hrd] at hst'
    have hop' : nd.start.context.code.getOp nd.start.pc = some (.next (.plain .keccak256)) := hop
    refine SpineSegH.cons hpn (O.at_of_free H (by rw [hop']; rfl)) ?_
    rw [nodeHash_keccak hop' hst, hrd]
    exact k _ hs' hc' hst' (hmem'.trans hmem)

theorem cpsH_calldataload {x : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain .calldataload) f) endN)
    (hctx : nd.start.context = ctx) (hst : nd.start.state.stack = x :: rest)
    (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = Bytes.toU256 (ctx.calldata.sliceD x.toNat 32 0) :: rest →
      nx.start.state.memory.ByteEq mem → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_calldataload hst hrun
    have hc' := (parentNext_context hpn).1.trans hctx
    rw [hctx] at hst'
    exact SpineSegH.step_quiet (quiet_next hop rfl) hpn (k _ hs' hc' hst' (byteEq_of_eq hmem' hmem))

theorem cpsH_calldatasize {st : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain .calldatasize) f) endN)
    (hctx : nd.start.context = ctx) (hst : nd.start.state.stack = st)
    (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = ctx.calldata.length.toU256 :: st →
      nx.start.state.memory.ByteEq mem → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_calldatasize hrun
    have hc' := (parentNext_context hpn).1.trans hctx
    rw [hst, hctx] at hst'
    exact SpineSegH.step_quiet (quiet_next hop rfl) hpn (k _ hs' hc' hst' (byteEq_of_eq hmem' hmem))

theorem cpsH_callvalue {st : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain .callvalue) f) endN)
    (hctx : nd.start.context = ctx) (hst : nd.start.state.stack = st)
    (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = ctx.value :: st → nx.start.state.memory.ByteEq mem →
      SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_callvalue hrun
    have hc' := (parentNext_context hpn).1.trans hctx
    rw [hst, hctx] at hst'
    exact SpineSegH.step_quiet (quiet_next hop rfl) hpn (k _ hs' hc' hst' (byteEq_of_eq hmem' hmem))

theorem cpsH_caller {st : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain .caller) f) endN)
    (hctx : nd.start.context = ctx) (hst : nd.start.state.stack = st)
    (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = ctx.caller.toU256 :: st → nx.start.state.memory.ByteEq mem →
      SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_caller hrun
    have hc' := (parentNext_context hpn).1.trans hctx
    rw [hst, hctx] at hst'
    exact SpineSegH.step_quiet (quiet_next hop rfl) hpn (k _ hs' hc' hst' (byteEq_of_eq hmem' hmem))

theorem cpsH_calldatacopy {d o sz : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain .calldatacopy) f) endN)
    (hctx : nd.start.context = ctx) (hst : nd.start.state.stack = d :: o :: sz :: rest)
    (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest →
      nx.start.state.memory.ByteEq (mem.write d.toNat (ctx.calldata.sliceD o.toNat sz.toNat 0)) →
      SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_calldatacopy hst hrun
    have hc' := (parentNext_context hpn).1.trans hctx
    rw [hctx] at hmem'
    exact SpineSegH.step_quiet (quiet_next hop rfl) hpn
      (k _ hs' hc' hst' (byteEq_of_eq hmem' (byteEq_write hmem _ _)))

theorem cpsH_sload {skey : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain .sload) f) endN)
    (hctx : nd.start.context = ctx) (hst : nd.start.state.stack = skey :: rest)
    (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx sval, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = sval :: rest → nx.start.state.memory.ByteEq mem →
      SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_sload hst hrun
    have hc' := (parentNext_context hpn).1.trans hctx
    exact SpineSegH.step_quiet (quiet_next hop rfl) hpn (k _ _ hs' hc' hst' (byteEq_of_eq hmem' hmem))

theorem cpsH_tload {tkey : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain .tload) f) endN)
    (hctx : nd.start.context = ctx) (hst : nd.start.state.stack = tkey :: rest)
    (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx tval, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = tval :: rest → nx.start.state.memory.ByteEq mem →
      SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_tload hst hrun
    have hc' := (parentNext_context hpn).1.trans hctx
    exact SpineSegH.step_quiet (quiet_next hop rfl) hpn (k _ _ hs' hc' hst' (byteEq_of_eq hmem' hmem))

theorem cpsH_dest {st : List U256}
    (hs : SFunc.RunSpine c nd (.dest f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = st → nx.start.state.memory.ByteEq mem → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | dest hop hpn hb hs' =>
    have hc' := (parentNext_context hpn).1.trans hctx
    exact SpineSegH.step_quiet (quietH_jump hop) hpn
      (k _ hs' hc' ((Burn.stack_eq hb).trans hst) (byteEq_of_eq (Burn.memory_eq hb) hmem))

theorem cpsH_jump {jIdx : Nat} {d : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.jump jIdx) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx g, c.prog[jIdx]? = some g → SFunc.RunSpine c nx g endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | jump d' hg hop hpn pb hs' =>
    have hc' := (parentNext_context hpn).1.trans hctx
    have hpb := pb.stack_eq
    rw [hst, List.singleton_append] at hpb
    exact SpineSegH.step_quiet (quietH_jump hop) hpn
      (k _ _ hg hs' hc' (List.cons.inj hpb).2.symm (byteEq_of_eq (PopBurn.memory_eq pb) hmem))

theorem cpsH_branch {g : SFunc} {d w : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.branch f g) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: w :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (kz : ∀ nx, w = 0 → SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem → SpineSegH O Q H nx endN)
    (knz : ∀ nx, w ≠ 0 → SFunc.RunSpine c nx g endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | zero d' hop hpn pb hs' =>
    have hc' := (parentNext_context hpn).1.trans hctx
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb
    obtain ⟨hw0, hst'⟩ := List.cons.inj hwr
    exact SpineSegH.step_quiet (quietH_jump hop) hpn
      (kz _ hw0 hs' hc' hst'.symm (byteEq_of_eq (PopBurn.memory_eq pb) hmem))
  | succ d' w' hwnz hop hpn pb hs' =>
    have hc' := (parentNext_context hpn).1.trans hctx
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb
    obtain ⟨hweq, hst'⟩ := List.cons.inj hwr
    exact SpineSegH.step_quiet (quietH_jump hop) hpn
      (knz _ (by rw [hweq]; exact hwnz) hs' hc' hst'.symm (byteEq_of_eq (PopBurn.memory_eq pb) hmem))

theorem cpsH_branchTo {kIdx : Nat} {d w : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.branchTo f kIdx) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: w :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (kz : ∀ nx, w = 0 → SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem → SpineSegH O Q H nx endN)
    (knz : ∀ nx g, w ≠ 0 → c.prog[kIdx]? = some g → SFunc.RunSpine c nx g endN →
      nx.start.context = ctx → nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | toZero d' hop hpn pb hs' =>
    have hc' := (parentNext_context hpn).1.trans hctx
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb
    obtain ⟨hw0, hst'⟩ := List.cons.inj hwr
    exact SpineSegH.step_quiet (quietH_jump hop) hpn
      (kz _ hw0 hs' hc' hst'.symm (byteEq_of_eq (PopBurn.memory_eq pb) hmem))
  | toSucc d' w' hwnz hg hop hpn pb hs' =>
    have hc' := (parentNext_context hpn).1.trans hctx
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb
    obtain ⟨hweq, hst'⟩ := List.cons.inj hwr
    exact SpineSegH.step_quiet (quietH_jump hop) hpn
      (knz _ _ (by rw [hweq]; exact hwnz) hg hs' hc' hst'.symm
        (byteEq_of_eq (PopBurn.memory_eq pb) hmem))

theorem cpsH_ret {d : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd .ret endN) (hst : nd.start.state.stack = d :: rest)
    (hmem : nd.start.state.memory.ByteEq mem)
    (hq : ∀ nx, endN = some nx → nx.start.context = nd.start.context →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem → Q H nx) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | ret d' hop hpn pb =>
    have hctx := (parentNext_context hpn).1
    have hpb := pb.stack_eq
    rw [hst, List.singleton_append] at hpb
    refine ⟨H, fun hend => spineHist_cons_quiet hpn (quietH_jump hop) (hend _ rfl),
      fun mid hm => ?_⟩
    obtain ⟨rfl⟩ := Option.some.inj hm
    exact hq _ rfl hctx (List.cons.inj hpb).2.symm (byteEq_of_eq (PopBurn.memory_eq pb) hmem)

theorem cpsH_gas {st : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain .gas) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx (g : U256), SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = g :: st → nx.start.state.memory.ByteEq mem →
      SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_gas hrun
    exact SpineSegH.step_quiet (quiet_next hop rfl) hpn
      (k _ _ hs' ((parentNext_context hpn).1.trans hctx) (hst ▸ hst') (byteEq_of_eq hmem' hmem))

/-- `SSTORE`: the store node must meet `O.sstore` against `H`; it hashes nothing. -/
theorem cpsH_sstore {key val : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain .sstore) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = key :: val :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (ho : O.sstore H nd)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem'⟩ := step_sstore hst hrun
    have hc' := (parentNext_context hpn).1.trans hctx
    have hop' : nd.start.context.code.getOp nd.start.pc = some (.next (.plain .sstore)) := hop
    have hnh : nodeHash nd = [] := nodeHash_of_ne (by rw [hop']; intro h; cases h)
    have hat : O.At H nd := by
      refine ⟨fun _ => ho, fun ht => ?_, fun hcl => ?_, fun hfn => ?_⟩
      · rw [show nd.start.context.code.getOp nd.start.pc = _ from ht] at hop'; cases hop'
      · obtain ⟨x, hx⟩ := isCallNode_getOp hcl; rw [hx] at hop'; cases hop'
      · obtain ⟨l, hl⟩ := isFinishNode_getOp hfn; rw [hl] at hop'; cases hop'
    exact SpineSegH.cons hpn hat
      (by rw [hnh, List.append_nil]; exact k _ hs' hc' hst' (byteEq_of_eq hmem' hmem))

theorem cpsH_log {n : Fin 5} {off sz : U256} {topics rest : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain (.log n)) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = off :: sz :: topics ++ rest) (hlen : topics.length = n.val)
    (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_log hst hlen hrun
    exact SpineSegH.step_quiet (quiet_next hop rfl) hpn
      (k _ hs' ((parentNext_context hpn).1.trans hctx) hst' (hmem'.trans hmem))

/-- A halting leaf ends the segment; the halt node must meet `O.finish` against `H`. -/
theorem cpsH_last {l : HaltOp} (hs : SFunc.RunSpine c nd (.last l) endN) (ho : O.finish H nd) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | last hop _ hpn _ =>
    refine ⟨[], fun _ => ?_, fun _ hm => by cases hm⟩
    unfold SpineHist
    rw [spine_of_parentNext_none hpn]
    have hc : nd.start.context.code.getOp nd.start.pc = some (.halt l) := hop
    refine ⟨⟨fun hs => ?_, fun ht => ?_, fun hcl => ?_, fun _ => ho⟩, trivial⟩
    · rw [hs.1] at hc; cases hc
    · rw [show nd.start.context.code.getOp nd.start.pc = _ from ht] at hc; cases hc
    · obtain ⟨x, hx⟩ := isCallNode_getOp hcl; rw [hx] at hc; cases hc

/-- A `REVERT` ends the segment with no obligation. -/
theorem cpsH_last_revert (hs : SFunc.RunSpine c nd (.last .revert) endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | last hop hrun hpn hex =>
    refine ⟨[], fun _ => ?_, fun _ hm => by cases hm⟩
    unfold SpineHist
    rw [spine_of_parentNext_none hpn]
    have hc : nd.start.context.code.getOp nd.start.pc = some (.halt .revert) := hop
    refine ⟨⟨fun hs => ?_, fun ht => ?_, fun hcl => ?_, fun hfin => ?_⟩, trivial⟩
    · rw [hs.1] at hc; cases hc
    · rw [show nd.start.context.code.getOp nd.start.pc = _ from ht] at hc; cases hc
    · obtain ⟨x, hx⟩ := isCallNode_getOp hcl
      rw [hx] at hc; cases hc
    · rw [revert_not_finish hrun hex] at hfin; cases hfin

/-- **An internal call of a quiet entry**: the callee's run moves no hash and meets every
obligation; its return facts `Qk` come from any `SpineSeg`-style callee specification. -/
theorem cpsH_callNext {mask : List Bool} {kIdx : Nat}
    {Qk : Frame.Run.Node → Frame.Run.Node → Prop} {d : U256} {rest : List U256}
    (hent : entriesQuietH c.prog mask = true) (hmk : mask.getD kIdx false = true)
    (hs : SFunc.RunSpine c nd (.callNext kIdx f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hcallee : ∀ nx g mid, c.prog[kIdx]? = some g → SFunc.RunSpine c nx g (some mid) →
      nx.start.context = ctx → nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      Qk nx mid)
    (hcont : ∀ nx mid e, c.entries[kIdx]? = some e →
      nx.start.context = ctx → nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      (∃ S1, S1.length = e.rets ∧ mid.start.state.stack = S1 ++ rest.drop e.frame.length) →
      mid.start.context = ctx → Qk nx mid →
      SFunc.RunSpine c mid f endN → SpineSegH O Q H mid endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | callHalt d' hg hop hpn pb hs' =>
    refine ⟨H, fun _ => spineHist_cons_quiet hpn (quietH_jump hop)
      (hs'.hist_of_quiet hent (entry_quietH_of_mask hent hmk hg) fun _ hm => by cases hm),
      fun _ hm => by cases hm⟩
  | @callRet _ _ mid _ e _ _ _ d' he hg hop hpn pb hs1 hstk hs2 =>
    have hc' := (parentNext_context hpn).1.trans hctx
    have hpb := pb.stack_eq
    rw [hst, List.singleton_append] at hpb
    have hst1 : _ := (List.cons.inj hpb).2.symm
    have hm1 := byteEq_of_eq (PopBurn.memory_eq pb) hmem
    have hstk' : ∃ S1, S1.length = e.rets ∧ mid.start.state.stack = S1 ++ rest.drop e.frame.length := by
      rw [hst1] at hstk
      exact hstk
    have hmctx := hs1.end_context.1.trans hc'
    obtain ⟨Hm, h1, h2⟩ :=
      hcont _ mid e he hc' hst1 hm1 hstk' hmctx (hcallee _ _ _ hg hs1 hc' hst1 hm1) hs2
    exact ⟨Hm, fun hend => spineHist_cons_quiet hpn (quietH_jump hop)
      (hs1.hist_of_quiet hent (entry_quietH_of_mask hent hmk hg) fun m hm => by
        cases hm; exact h1 hend), h2⟩

/-! ## World-carrying step lemmas

`cpsHw_*` are the `cpsH_*` steps that also carry the frame's world: a hypothesis
`hw : nd.start.state.world = w0` at the step and `nx.start.state.world = w0` in the continuation.
None of these operations writes the world; `cpsHw_sload` reads the stored word from `w0`, and
`cpsHw_callNext` crosses a quiet callee whose entry is also checked not to write the world. -/

theorem cpsHw_dest {w0 : World} {st : List U256}
    (hs : SFunc.RunSpine c nd (.dest f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w0 → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | dest hop hpn hb hs' =>
    exact SpineSegH.step_quiet (quietH_jump hop) hpn
      (k _ hs' ((parentNext_context hpn).1.trans hctx) ((Burn.stack_eq hb).trans hst)
        (byteEq_of_eq (Burn.memory_eq hb) hmem) ((Burn.world_eq hb).trans hw))

theorem cpsHw_push {w0 : World} {bs : Bytes} {hb : bs.length ≤ 32} {st : List U256}
    (hs : SFunc.RunSpine c nd (.next (.push bs hb) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = bs.toU256 :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w0 → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_push hrun
    rw [hst] at hst'
    exact SpineSegH.step_quiet (quiet_next hop rfl) hpn
      (k _ hs' ((parentNext_context hpn).1.trans hctx) hst' (byteEq_of_eq hm' hmem) (hw'.trans hw))

theorem cpsHw_pop {w0 : World} {x : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain .pop) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w0 → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_pop hst hrun
    exact SpineSegH.step_quiet (quiet_next hop rfl) hpn
      (k _ hs' ((parentNext_context hpn).1.trans hctx) hst' (byteEq_of_eq hm' hmem) (hw'.trans hw))

theorem cpsHw_dup {w0 : World} {i : Fin 16} {st : List U256} {v : U256}
    (hs : SFunc.RunSpine c nd (.next (.plain (.dup i)) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hv : st[i.val]? = some v)
    (hmem : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w0)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = v :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w0 → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    have hv' : nd.start.state.stack[i.val]? = some v := by rw [hst]; exact hv
    obtain ⟨hst', hm', hw'⟩ := step_dup hv' hrun
    rw [hst] at hst'
    exact SpineSegH.step_quiet (quiet_next hop rfl) hpn
      (k _ hs' ((parentNext_context hpn).1.trans hctx) hst' (byteEq_of_eq hm' hmem) (hw'.trans hw))

theorem cpsHw_swap {w0 : World} {i : Fin 16} {x y : U256} {xs : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain (.swap i)) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: xs) (hy : xs[i.val]? = some y)
    (hmem : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w0)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = y :: xs.set i.val x → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w0 → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_swap hst hy hrun
    exact SpineSegH.step_quiet (quiet_next hop rfl) hpn
      (k _ hs' ((parentNext_context hpn).1.trans hctx) hst' (byteEq_of_eq hm' hmem) (hw'.trans hw))

theorem cpsHw_unary {w0 : World} {op : PlainOp} {fn : U256 → U256} {cost : Nat} {x : U256}
    {rest : List U256} (hq : OpQuietH (some (.next (.plain op))) = true)
    (hf : PlainOp.family op = .word (.unary fn cost))
    (hs : SFunc.RunSpine c nd (.next (.plain op) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = fn x :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w0 → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_unary hf hst hrun
    exact SpineSegH.step_quiet (quiet_next hop hq) hpn
      (k _ hs' ((parentNext_context hpn).1.trans hctx) hst' (byteEq_of_eq hm' hmem) (hw'.trans hw))

theorem cpsHw_binary {w0 : World} {op : PlainOp} {fn : U256 → U256 → U256} {cost : Nat}
    {x y : U256} {rest : List U256} (hq : OpQuietH (some (.next (.plain op))) = true)
    (hf : PlainOp.family op = .word (.binary fn cost))
    (hs : SFunc.RunSpine c nd (.next (.plain op) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: y :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = fn x y :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w0 → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_binary hf hst hrun
    exact SpineSegH.step_quiet (quiet_next hop hq) hpn
      (k _ hs' ((parentNext_context hpn).1.trans hctx) hst' (byteEq_of_eq hm' hmem) (hw'.trans hw))

theorem cpsHw_binary_shift {w0 : World} {op : PlainOp} {fn : U256 → U256 → U256} {cost : Nat}
    {x y : U256} {rest : List U256} (hq : OpQuietH (some (.next (.plain op))) = true)
    (hf : PlainOp.family op = .word { WordRow.binary fn cost with available := OpcodeRules.shifts })
    (hs : SFunc.RunSpine c nd (.next (.plain op) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: y :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = fn x y :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w0 → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_binary_shift hf hst hrun
    exact SpineSegH.step_quiet (quiet_next hop hq) hpn
      (k _ hs' ((parentNext_context hpn).1.trans hctx) hst' (byteEq_of_eq hm' hmem) (hw'.trans hw))

theorem cpsHw_mstore {w0 : World} {i x : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain .mstore) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = i :: x :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq (mem.write i.toNat x.toBytes) →
      nx.start.state.world = w0 → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_mstore hst hrun
    exact SpineSegH.step_quiet (quiet_next hop rfl) hpn
      (k _ hs' ((parentNext_context hpn).1.trans hctx) hst'
        (byteEq_of_eq hm' (byteEq_write hmem i.toNat x.toBytes)) (hw'.trans hw))

theorem cpsHw_calldataload {w0 : World} {x : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain .calldataload) f) endN)
    (hctx : nd.start.context = ctx) (hst : nd.start.state.stack = x :: rest)
    (hmem : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w0)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = Bytes.toU256 (ctx.calldata.sliceD x.toNat 32 0) :: rest →
      nx.start.state.memory.ByteEq mem → nx.start.state.world = w0 → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_calldataload hst hrun
    rw [hctx] at hst'
    exact SpineSegH.step_quiet (quiet_next hop rfl) hpn
      (k _ hs' ((parentNext_context hpn).1.trans hctx) hst' (byteEq_of_eq hm' hmem) (hw'.trans hw))

theorem cpsHw_calldatasize {w0 : World} {st : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain .calldatasize) f) endN)
    (hctx : nd.start.context = ctx) (hst : nd.start.state.stack = st)
    (hmem : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w0)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = ctx.calldata.length.toU256 :: st →
      nx.start.state.memory.ByteEq mem → nx.start.state.world = w0 → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_calldatasize hrun
    rw [hst, hctx] at hst'
    exact SpineSegH.step_quiet (quiet_next hop rfl) hpn
      (k _ hs' ((parentNext_context hpn).1.trans hctx) hst' (byteEq_of_eq hm' hmem) (hw'.trans hw))

theorem cpsHw_callvalue {w0 : World} {st : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain .callvalue) f) endN)
    (hctx : nd.start.context = ctx) (hst : nd.start.state.stack = st)
    (hmem : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w0)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = ctx.value :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w0 → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_callvalue hrun
    rw [hst, hctx] at hst'
    exact SpineSegH.step_quiet (quiet_next hop rfl) hpn
      (k _ hs' ((parentNext_context hpn).1.trans hctx) hst' (byteEq_of_eq hm' hmem) (hw'.trans hw))

theorem cpsHw_caller {w0 : World} {st : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain .caller) f) endN)
    (hctx : nd.start.context = ctx) (hst : nd.start.state.stack = st)
    (hmem : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w0)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = ctx.caller.toU256 :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w0 → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_caller hrun
    rw [hst, hctx] at hst'
    exact SpineSegH.step_quiet (quiet_next hop rfl) hpn
      (k _ hs' ((parentNext_context hpn).1.trans hctx) hst' (byteEq_of_eq hm' hmem) (hw'.trans hw))

theorem cpsHw_keccak256 {w0 : World} {i sz : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain .keccak256) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = i :: sz :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = keccakBytes (mem.read i.toNat sz.toNat).1 :: rest →
      nx.start.state.memory.ByteEq mem → nx.start.state.world = w0 →
      SpineSegH O Q (H ++ [(mem.read i.toNat sz.toNat).1]) nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_keccak256 hst hrun
    have hrd : (nd.start.state.memory.read i.toNat sz.toNat).1 = (mem.read i.toNat sz.toNat).1 :=
      Memory.read_eq_of_agreeOn (hmem.agreeOn _ _)
    rw [hrd] at hst'
    have hop' : nd.start.context.code.getOp nd.start.pc = some (.next (.plain .keccak256)) := hop
    refine SpineSegH.cons hpn (O.at_of_free H (by rw [hop']; rfl)) ?_
    rw [nodeHash_keccak hop' hst, hrd]
    exact k _ hs' ((parentNext_context hpn).1.trans hctx) hst' (hm'.trans hmem) (hw'.trans hw)

/-- `SLOAD` with the world carried: the loaded word is the recipient's stored word in `w0`. -/
theorem cpsHw_sload {w0 : World} {skey : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain .sload) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = skey :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = (w0.state.get ctx.recipient).storage.get skey :: rest →
      nx.start.state.memory.ByteEq mem → nx.start.state.world = w0 → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_sload hst hrun
    rw [hctx, hw] at hst'
    exact SpineSegH.step_quiet (quiet_next hop rfl) hpn
      (k _ hs' ((parentNext_context hpn).1.trans hctx) hst' (byteEq_of_eq hm' hmem) (hw'.trans hw))

theorem cpsHw_jump {w0 : World} {jIdx : Nat} {d : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.jump jIdx) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0)
    (k : ∀ nx g, c.prog[jIdx]? = some g → SFunc.RunSpine c nx g endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w0 → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | jump d' hg hop hpn pb hs' =>
    have hpb := pb.stack_eq
    rw [hst, List.singleton_append] at hpb
    exact SpineSegH.step_quiet (quietH_jump hop) hpn
      (k _ _ hg hs' ((parentNext_context hpn).1.trans hctx) (List.cons.inj hpb).2.symm
        (byteEq_of_eq (PopBurn.memory_eq pb) hmem) ((PopBurn.world_eq pb).trans hw))

theorem cpsHw_branch {w0 : World} {g : SFunc} {d w : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.branch f g) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: w :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0)
    (kz : ∀ nx, w = 0 → SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w0 → SpineSegH O Q H nx endN)
    (knz : ∀ nx, w ≠ 0 → SFunc.RunSpine c nx g endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w0 → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | zero d' hop hpn pb hs' =>
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb
    obtain ⟨hwz, hst'⟩ := List.cons.inj hwr
    exact SpineSegH.step_quiet (quietH_jump hop) hpn
      (kz _ hwz hs' ((parentNext_context hpn).1.trans hctx) hst'.symm
        (byteEq_of_eq (PopBurn.memory_eq pb) hmem) ((PopBurn.world_eq pb).trans hw))
  | succ d' w' hwnz hop hpn pb hs' =>
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb
    obtain ⟨hweq, hst'⟩ := List.cons.inj hwr
    exact SpineSegH.step_quiet (quietH_jump hop) hpn
      (knz _ (by rw [hweq]; exact hwnz) hs' ((parentNext_context hpn).1.trans hctx) hst'.symm
        (byteEq_of_eq (PopBurn.memory_eq pb) hmem) ((PopBurn.world_eq pb).trans hw))

theorem cpsHw_branchTo {w0 : World} {kIdx : Nat} {d w : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.branchTo f kIdx) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: w :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0)
    (kz : ∀ nx, w = 0 → SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w0 → SpineSegH O Q H nx endN)
    (knz : ∀ nx g, w ≠ 0 → c.prog[kIdx]? = some g → SFunc.RunSpine c nx g endN →
      nx.start.context = ctx → nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w0 → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | toZero d' hop hpn pb hs' =>
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb
    obtain ⟨hwz, hst'⟩ := List.cons.inj hwr
    exact SpineSegH.step_quiet (quietH_jump hop) hpn
      (kz _ hwz hs' ((parentNext_context hpn).1.trans hctx) hst'.symm
        (byteEq_of_eq (PopBurn.memory_eq pb) hmem) ((PopBurn.world_eq pb).trans hw))
  | toSucc d' w' hwnz hg hop hpn pb hs' =>
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb
    obtain ⟨hweq, hst'⟩ := List.cons.inj hwr
    exact SpineSegH.step_quiet (quietH_jump hop) hpn
      (knz _ _ (by rw [hweq]; exact hwnz) hg hs' ((parentNext_context hpn).1.trans hctx) hst'.symm
        (byteEq_of_eq (PopBurn.memory_eq pb) hmem) ((PopBurn.world_eq pb).trans hw))

/-- **An internal call of a quiet entry, world carried to the call**: as `cpsH_callNext`, with the
caller's world `w0` also given to the continuation at the callee's start. -/
theorem cpsHw_callNext {w0 : World} {mask : List Bool} {kIdx : Nat}
    {Qk : Frame.Run.Node → Frame.Run.Node → Prop} {d : U256} {rest : List U256}
    (hent : entriesQuietH c.prog mask = true) (hmk : mask.getD kIdx false = true)
    (hs : SFunc.RunSpine c nd (.callNext kIdx f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0)
    (hcallee : ∀ nx g mid, c.prog[kIdx]? = some g → SFunc.RunSpine c nx g (some mid) →
      nx.start.context = ctx → nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      Qk nx mid)
    (hcont : ∀ nx mid e, c.entries[kIdx]? = some e →
      nx.start.context = ctx → nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w0 →
      (∃ S1, S1.length = e.rets ∧ mid.start.state.stack = S1 ++ rest.drop e.frame.length) →
      mid.start.context = ctx → Qk nx mid →
      SFunc.RunSpine c mid f endN → SpineSegH O Q H mid endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | callHalt d' hg hop hpn pb hs' =>
    refine ⟨H, fun _ => spineHist_cons_quiet hpn (quietH_jump hop)
      (hs'.hist_of_quiet hent (entry_quietH_of_mask hent hmk hg) fun _ hm => by cases hm),
      fun _ hm => by cases hm⟩
  | @callRet _ _ mid _ e _ _ _ d' he hg hop hpn pb hs1 hstk hs2 =>
    have hc' := (parentNext_context hpn).1.trans hctx
    have hpb := pb.stack_eq
    rw [hst, List.singleton_append] at hpb
    have hst1 : _ := (List.cons.inj hpb).2.symm
    have hm1 := byteEq_of_eq (PopBurn.memory_eq pb) hmem
    have hw1 := (PopBurn.world_eq pb).trans hw
    have hstk' : ∃ S1, S1.length = e.rets ∧ mid.start.state.stack = S1 ++ rest.drop e.frame.length := by
      rw [hst1] at hstk
      exact hstk
    have hmctx := hs1.end_context.1.trans hc'
    obtain ⟨Hm, h1, h2⟩ :=
      hcont _ mid e he hc' hst1 hm1 hw1 hstk' hmctx (hcallee _ _ _ hg hs1 hc' hst1 hm1) hs2
    exact ⟨Hm, fun hend => spineHist_cons_quiet hpn (quietH_jump hop)
      (hs1.hist_of_quiet hent (entry_quietH_of_mask hent hmk hg) fun m hm => by
        cases hm; exact h1 hend), h2⟩

/-- `cpsHw_callNext` for a callee entry also checked not to write the world
(`entriesNoWorldWrite`): the world `w0` reaches the continuation at the return node. -/
theorem cpsHw_callNext_keep {w0 : World} {mask : List Bool} {kIdx : Nat}
    {Qk : Frame.Run.Node → Frame.Run.Node → Prop} {d : U256} {rest : List U256}
    (hent : entriesQuietH c.prog mask = true) (hnow : entriesNoWorldWrite c.prog mask = true)
    (hmk : mask.getD kIdx false = true)
    (hs : SFunc.RunSpine c nd (.callNext kIdx f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0)
    (hcallee : ∀ nx g mid, c.prog[kIdx]? = some g → SFunc.RunSpine c nx g (some mid) →
      nx.start.context = ctx → nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      Qk nx mid)
    (hcont : ∀ nx mid e, c.entries[kIdx]? = some e →
      nx.start.context = ctx → nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      (∃ S1, S1.length = e.rets ∧ mid.start.state.stack = S1 ++ rest.drop e.frame.length) →
      mid.start.context = ctx → mid.start.state.world = w0 → Qk nx mid →
      SFunc.RunSpine c mid f endN → SpineSegH O Q H mid endN) :
    SpineSegH O Q H nd endN :=
  cpsHw_callNext hent hmk hs hctx hst hmem hw
    (Qk := fun nx mid => Qk nx mid ∧ mid.start.state.world = nx.start.state.world)
    (fun nx g mid hg hs1 hc hst1 hm1 =>
      ⟨hcallee nx g mid hg hs1 hc hst1 hm1, hs1.world_eq_of_entry hnow hmk hg⟩)
    fun nx mid e he hc hst1 hm1 hw1 hstk hmctx hq hs2 =>
      hcont nx mid e he hc hst1 hm1 hstk hmctx (hq.2.trans hw1) hq.1 hs2

end Steps

end Blanc.Lift

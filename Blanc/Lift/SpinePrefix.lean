import Blanc.Lift.CodeStarts
import Blanc.Lift.StoresFirst

/-!
# Prefix soundness: where every node of any frame run lies in the certificate

Contract-neutral. `lift_sound` and `node_sound_spine` (`Blanc/Lift/Sound.lean`) describe runs
that **stop** (`Stops`: finished or reverted): those theorems furnish `SFunc.RunSpine` for the whole run. A local return
can have its own `SFunc.RunSpine` even when the enclosing frame later fails.
This module states a fact about **every** run of
a certified frame, finished, reverted, exceptionally halted, faulted, or ended by a child's
failed resumption: each node of its spine lies at a tree position the certificate's closure from
its start names (a program counter and an abstract frame), and the frame matches its stack.

## The statement

* `treeScan es pc a f` walks a tree position exactly as `checkNode` does (same program counter
  arithmetic, same abstract frames, the branch and continuation targets read from the abstract
  frame's constants, a `JUMPI` on a constant condition followed on its taken side only) and
  returns the tree positions (program counter, abstract frame) of its nodes together with the
  entries it enters (goto targets and callees). Starting from a frame with more constants than the certificate's (a word the caller
  has determined, e.g. a selector) makes the scan path-sensitive: `checkNode` skips dead sides, so
  the refined position still checks.
* `ScanIn Q K s`: every position `(pc, a)` of the scan `s` satisfies `Q pc a` and every entry it
  enters lies in `K`. `ScanClosed c Q K`: every entry of `K` has a scan in `Q`/`K`. Both are decided by
  kernel evaluation (`scanInB`, `scanClosedB`) for a concrete certificate.
* **`prefix_scan`** (the generic prefix lemma): for a checked certificate and a closed `(Q, K)`,
  a node of any run, at a checked tree position whose abstract frame matches its stack (the
  invariant of `node_sound_spine`, word for word), whose scan is in `Q`/`K`: either every node of
  its spine is `NodeIn Q` (it runs at a `pc`, with a frame `a` matching its stack, and `Q pc a`),
  or the abstract frame holds `.ret` and the current function returns at a node `mid` of the spine
  (at the return address `ρ`, leaving `m` words over the base) with every node before `mid` in
  `Q`. `NodeIn.pc` reads a pc-only `Q` back.
* `frame_spine_scan`: a frame entered at pc `0` with `0 ∈ K` has every spine node in `Q`;
  `entry_spine_scan`: the same from any entry whose frame holds no `.ret`.
* `walk_next`, `walk_jump`: carry `Q` through one node at a time where the abstract frame does not
  determine what is needed (a word read from the calldata), for any run: the node is the frame's
  last, or its continuation is its operation's step.
* `spine_reverse_find?`: the last node of a spine satisfying `p` is a node after which none does.

## What it generalises, and why it is a new module

The recursion is `node_sound_spine`'s, with three changes: it is on the spine length of a node
(`Frame.Run.spine`), so it needs no `Stops` and covers every exit; it builds no `SFunc.RunSpine`
(a run that halts mid-tree has none) but keeps the location (the program counter of each node and
the tree position it was checked at); and it needs no `TreeLaw` (`messageStackLaw_all` holds on
every fork). The step facts are Node-level (`parentNext_nextOp`, `parentNext_jumpOp`): the
continuation of a node is what Jaune's `step` produced, whatever the frame does afterwards.
It reuses `absNext_sound`, `jump_run`, `jumpi_run`, `jumpdest_run`, `frameMatches_gotoCompat`,
`frameMatches_callCompat` and `pc_step_stack` unchanged. Editing `Sound.lean` or `SFunc.RunSpine`
(hundreds of downstream `cases`) is avoided: this module only adds.

## Uses

* A **program-point anchor**: with `Q pc _ := pc ≠ p` and a closure that never reaches `p`, no node
  after a given one runs at `p` (the last visit of a program point is a known node).
* An **opcode exclusion on every run**, halting runs included: with `Q pc _` reading the decoded
  operation at `pc`, a closure free of `op` (e.g. `SSTORE`, or any message operation) excludes it
  from the whole spine.
* A **site census**: with `Q pc a` constraining the frame at message operations, every call a
  frame makes, halting runs included, is at a listed site whose stack words the frame fixes.

Cost: one strong recursion (about the size of `node_sound_spine`) and a decidable scan whose kernel
evaluation is linear in the trees of the closure.
-/

namespace Blanc.Lift

open Jaune Blanc.Chain

/-! ### The scan of a tree position -/

/-- A scan: the tree positions of its nodes (program counter and abstract frame) and the entries
it enters. -/
abbrev Scan : Type := List (Nat × List AVal) × List Nat

/-- A node at `pc` with frame `a`, then the scan `s`. -/
def scanCons (pc : Nat) (a : List AVal) (s : Scan) : Scan := ((pc, a) :: s.1, s.2)

/-- A node at `pc` with frame `a` that enters entry `k`, then the scan `s`. -/
def scanEnter (pc : Nat) (a : List AVal) (k : Nat) (s : Scan) : Scan := ((pc, a) :: s.1, k :: s.2)

/-- A node at `pc` with frame `a` and two continuations `s` and `t`. -/
def scanJoin (pc : Nat) (a : List AVal) (s t : Scan) : Scan :=
  ((pc, a) :: (s.1 ++ t.1), s.2 ++ t.2)

/-- A node at `pc` with frame `a`, then each of the scans `ss`. A single scan is passed on as it
is: appending to it would copy the rest of the program at every node of a whole-program scan. -/
def scanEach (pc : Nat) (a : List AVal) : List Scan → Scan
  | [s] => scanCons pc a s
  | ss => ((pc, a) :: ss.flatMap Prod.fst, ss.flatMap Prod.snd)

/-- A `JUMPI` at `pc` on the condition `v`: a decided condition (a constant, or a word known to
be nonzero) decides the side, as `checkNode` does (the dead side is not walked); otherwise both
sides. -/
def scanBranch (pc : Nat) (a : List AVal) (v : AVal) (s t : Scan) : Scan :=
  match v with
  | .const w => if w = 0 then scanCons pc a s else scanCons pc a t
  | .nonzero => scanCons pc a t
  | _ => scanJoin pc a s t

/-- A `JUMPI` at `pc` to entry `k` on the condition `v`, falling through to `s`. -/
def scanBranchTo (pc : Nat) (a : List AVal) (k : Nat) (v : AVal) (s : Scan) : Scan :=
  match v with
  | .const w => if w = 0 then scanCons pc a s else ([(pc, a)], [k])
  | .nonzero => ([(pc, a)], [k])
  | _ => scanEnter pc a k s

/-- The tree positions of the nodes of a tree position and the entries it enters, walked as
`checkNode` walks them. -/
def treeScan (es : List Entry) : Nat → List AVal → SFunc → Scan
  | pc, a, .next n f =>
    match absNext n a with
    | some a' => scanEach pc a ((nextFrames n f a').map fun b => treeScan es (pc + n.size) b f)
    | none => ([(pc, a)], [])
  | pc, a, .last _ => ([(pc, a)], [])
  | pc, a, .dest f => scanCons pc a (treeScan es (pc + 1) a f)
  | pc, a, .branch f g =>
    match a with
    | .const t :: v :: a' =>
      scanBranch pc a v (treeScan es (pc + 1) a' f) (treeScan es t.toNat a' g)
    | _ => ([(pc, a)], [])
  | pc, a, .branchTo f k =>
    match a with
    | _ :: v :: a' => scanBranchTo pc a k v (treeScan es (pc + 1) a' f)
    | _ => ([(pc, a)], [k])
  | pc, a, .jump k => ([(pc, a)], [k])
  | pc, a, .callNext k f =>
    match a, es[k]? with
    | _ :: a', some e =>
      match e.frame.findIdx? (· == .ret) with
      | some i =>
        match a'[i]? with
        | some (.const r) =>
          scanEnter pc a k
            (treeScan es r.toNat (List.replicate e.rets .unk ++ a'.drop e.frame.length) f)
        | _ => ([(pc, a)], [k])
      | none => ([(pc, a)], [k])
    | _, _ => ([(pc, a)], [k])
  | pc, a, .ret => ([(pc, a)], [])
  | pc, a, .pcAt _ f => scanCons pc a (treeScan es (pc + 1) (.const pc.toU256 :: a) f)
  | pc, a, .undefined => ([(pc, a)], [])

theorem treeScan_head (es : List Entry) (pc : Nat) (a : List AVal) (f : SFunc) :
    (pc, a) ∈ (treeScan es pc a f).1 := by
  cases f <;> simp only [treeScan] <;> (repeat' split) <;>
    simp only [scanCons, scanEach, scanEnter, scanJoin, scanBranch, scanBranchTo, List.mem_cons, true_or] <;>
    (repeat' split) <;> simp only [List.mem_cons, true_or]

/-- Every tree position of the scan satisfies `Q`, and every entry it enters is in `K`. -/
def ScanIn (Q : Nat → List AVal → Prop) (K : List Nat) (s : Scan) : Prop :=
  (∀ pa ∈ s.1, Q pa.1 pa.2) ∧ ∀ k ∈ s.2, k ∈ K

theorem ScanIn.head {Q : Nat → List AVal → Prop} {K : List Nat} {es : List Entry} {pc : Nat}
    {a : List AVal} {f : SFunc} (h : ScanIn Q K (treeScan es pc a f)) : Q pc a :=
  h.1 _ (treeScan_head es pc a f)

theorem ScanIn.cons {Q : Nat → List AVal → Prop} {K : List Nat} {pc : Nat} {a : List AVal}
    {s : Scan} (h : ScanIn Q K (scanCons pc a s)) : ScanIn Q K s :=
  ⟨fun p hp => h.1 p (List.mem_cons_of_mem _ hp), h.2⟩

theorem ScanIn.each {Q : Nat → List AVal → Prop} {K : List Nat} {pc : Nat} {a : List AVal}
    {ss : List Scan} (h : ScanIn Q K (scanEach pc a ss)) {s : Scan} (hs : s ∈ ss) : ScanIn Q K s := by
  unfold scanEach at h
  split at h
  · rw [List.mem_singleton.mp hs]
    exact h.cons
  · exact ⟨fun p hp => h.1 p (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨s, hs, hp⟩)),
      fun k hk => h.2 k (List.mem_flatMap.mpr ⟨s, hs, hk⟩)⟩

theorem ScanIn.enter {Q : Nat → List AVal → Prop} {K : List Nat} {pc k : Nat} {a : List AVal}
    {s : Scan} (h : ScanIn Q K (scanEnter pc a k s)) : k ∈ K ∧ ScanIn Q K s :=
  ⟨h.2 k List.mem_cons_self,
    ⟨fun p hp => h.1 p (List.mem_cons_of_mem _ hp), fun j hj => h.2 j (List.mem_cons_of_mem _ hj)⟩⟩

theorem ScanIn.join {Q : Nat → List AVal → Prop} {K : List Nat} {pc : Nat} {a : List AVal}
    {s t : Scan} (h : ScanIn Q K (scanJoin pc a s t)) : ScanIn Q K s ∧ ScanIn Q K t :=
  ⟨⟨fun p hp => h.1 p (List.mem_cons_of_mem _ (List.mem_append_left _ hp)),
      fun j hj => h.2 j (List.mem_append_left _ hj)⟩,
    ⟨fun p hp => h.1 p (List.mem_cons_of_mem _ (List.mem_append_right _ hp)),
      fun j hj => h.2 j (List.mem_append_right _ hj)⟩⟩

theorem ScanIn.branch_zero {Q : Nat → List AVal → Prop} {K : List Nat} {ρ : U256} {pc : Nat}
    {a : List AVal} {v : AVal} {s t : Scan} (hw : AVal.Matches ρ v 0)
    (h : ScanIn Q K (scanBranch pc a v s t)) : ScanIn Q K s := by
  cases v with
  | const w =>
    simp only [AVal.Matches] at hw
    subst hw
    simp only [scanBranch, ↓reduceIte] at h
    exact h.cons
  | ret => exact h.join.1
  | unk => exact h.join.1
  | nonzero => exact absurd rfl hw

theorem ScanIn.branch_succ {Q : Nat → List AVal → Prop} {K : List Nat} {ρ w : U256} {pc : Nat}
    {a : List AVal} {v : AVal} {s t : Scan} (hw : AVal.Matches ρ v w) (hnz : w ≠ 0)
    (h : ScanIn Q K (scanBranch pc a v s t)) : ScanIn Q K t := by
  cases v with
  | const w' =>
    simp only [AVal.Matches] at hw
    subst hw
    simp only [scanBranch, hnz, ↓reduceIte] at h
    exact h.cons
  | ret => exact h.join.2
  | unk => exact h.join.2
  | nonzero => exact h.cons

theorem ScanIn.branchTo_zero {Q : Nat → List AVal → Prop} {K : List Nat} {ρ : U256} {pc k : Nat}
    {a : List AVal} {v : AVal} {s : Scan} (hw : AVal.Matches ρ v 0)
    (h : ScanIn Q K (scanBranchTo pc a k v s)) : ScanIn Q K s := by
  cases v with
  | const w =>
    simp only [AVal.Matches] at hw
    subst hw
    simp only [scanBranchTo, ↓reduceIte] at h
    exact h.cons
  | ret => exact h.enter.2
  | unk => exact h.enter.2
  | nonzero => exact absurd rfl hw

theorem ScanIn.branchTo_succ {Q : Nat → List AVal → Prop} {K : List Nat} {ρ w : U256}
    {pc k : Nat} {a : List AVal} {v : AVal} {s : Scan} (hw : AVal.Matches ρ v w) (hnz : w ≠ 0)
    (h : ScanIn Q K (scanBranchTo pc a k v s)) : k ∈ K := by
  cases v with
  | const w' =>
    simp only [AVal.Matches] at hw
    subst hw
    simp only [scanBranchTo, hnz, ↓reduceIte] at h
    exact h.2 k List.mem_cons_self
  | ret => exact h.enter.1
  | unk => exact h.enter.1
  | nonzero => exact h.2 k List.mem_cons_self

/-- Every entry of `K` has a scan in `Q`/`K`: the closure the entries of `K` reach is `K`. -/
def ScanClosed (c : Cert) (Q : Nat → List AVal → Prop) (K : List Nat) : Prop :=
  ∀ k ∈ K, ∀ (e : Entry) (g : SFunc), c.entries[k]? = some e → c.prog[k]? = some g →
    ScanIn Q K (treeScan c.entries e.pc e.frame g)

/-- `ScanIn` for a decidable `Q`, by evaluation. -/
def scanInB (q : Nat → List AVal → Bool) (K : List Nat) (s : Scan) : Bool :=
  s.1.all (fun pa => q pa.1 pa.2) && s.2.all fun k => decide (k ∈ K)

theorem scanIn_of_scanInB {q : Nat → List AVal → Bool} {K : List Nat} {s : Scan}
    (h : scanInB q K s = true) : ScanIn (fun p a => q p a = true) K s := by
  simp only [scanInB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, h.2⟩

/-- `ScanClosed` for a decidable `Q`, by evaluation. -/
def scanClosedB (c : Cert) (q : Nat → List AVal → Bool) (K : List Nat) : Bool :=
  K.all fun k =>
    match c.entries[k]?, c.prog[k]? with
    | some e, some g => scanInB q K (treeScan c.entries e.pc e.frame g)
    | _, _ => true

theorem scanClosed_of_scanClosedB {c : Cert} {q : Nat → List AVal → Bool} {K : List Nat}
    (h : scanClosedB c q K = true) : ScanClosed c (fun p a => q p a = true) K := by
  intro k hk e g he hg
  have hk' := List.all_eq_true.mp h k hk
  simp only [he, hg] at hk'
  exact scanIn_of_scanInB hk'

/-- **A node in `Q`**: its program counter and a frame matching its stack (over some base, with
some return address) satisfy `Q`. -/
def NodeIn (Q : Nat → List AVal → Prop) (x : Frame.Run.Node) : Prop :=
  ∃ (a : List AVal) (ρ : U256) (S base : List U256),
    Q x.start.pc a ∧ x.start.state.stack = S ++ base ∧ FrameMatches ρ a S

/-- A node in a pc-only `Q`. -/
theorem NodeIn.pc {Q : Nat → Prop} {x : Frame.Run.Node} (h : NodeIn (fun p _ => Q p) x) :
    Q x.start.pc := by
  obtain ⟨_, _, _, _, hq, _⟩ := h
  exact hq

/-! ### Node-level steps -/

/-- The continuation of a node at a non-jump operation is that operation's step. -/
theorem parentNext_nextOp {nd nx : Frame.Run.Node} {n : NextOp}
    (hop : nd.start.context.code.getOp nd.start.pc = some (.next n))
    (hpn : nd.parentNext = some nx) :
    NodeRun nd.start.context nd.start.state n nx.start.state ∧
      nx.start.pc = nd.start.pc + n.size ∧
      (NextOp.step nd.start n = .next nx.start.pc nx.start.state ∨
        ∃ c p, NextOp.step nd.start n = .spawn c p nx.start.pc) := by
  have hs : step nd.start = .ok (NextOp.step nd.start n) := step_of_next hop
  rcases nd with ⟨⟨pc0, ctx, st⟩, out, t⟩
  cases t with
  | halt h => simp only [Frame.Run.Node.parentNext, reduceCtorEq] at hpn
  | next h rest =>
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at hpn
    subst hpn
    rw [hs] at h
    have h' := Except.ok.inj h
    have hpc := (NextOp.step_pc h').1 _ _ rfl
    subst hpc
    exact ⟨.next pc0 h', rfl, .inl h'⟩
  | callDone h he hr rest =>
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at hpn
    subst hpn
    rw [hs] at h
    have h' := Except.ok.inj h
    have hpc := (NextOp.step_pc h').2 _ _ _ rfl
    subst hpc
    exact ⟨.callDone pc0 h' he hr, rfl, .inr ⟨_, _, h'⟩⟩
  | callRan h he child hr rest =>
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at hpn
    subst hpn
    rw [hs] at h
    have h' := Except.ok.inj h
    have hpc := (NextOp.step_pc h').2 _ _ _ rfl
    subst hpc
    exact ⟨.callRan pc0 h' he ⟨child⟩ hr, rfl, .inr ⟨_, _, h'⟩⟩
  | callDoneEnd => simp only [Frame.Run.Node.parentNext, reduceCtorEq] at hpn
  | callRanEnd => simp only [Frame.Run.Node.parentNext, reduceCtorEq] at hpn

/-- The continuation of a node at a jump operation is where the jump went. -/
theorem parentNext_jumpOp {nd nx : Frame.Run.Node} {j : JumpOp}
    (hop : nd.start.context.code.getOp nd.start.pc = some (.jump j))
    (hpn : nd.parentNext = some nx) :
    ∃ r', JumpOp.step nd.start j = .ok r' ∧ r'.pc = nx.start.pc ∧ r'.state = nx.start.state := by
  have hs := step_of_jumpOp hop
  rcases nd with ⟨r, out, t⟩
  cases t with
  | halt h => simp only [Frame.Run.Node.parentNext, reduceCtorEq] at hpn
  | next h rest =>
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at hpn
    subst hpn
    rw [hs] at h
    simp only [Except.ok.injEq] at h
    unfold Step.ofJump at h
    split at h
    · cases h
    · rename_i r' hj
      cases h
      exact ⟨r', hj, rfl, rfl⟩
  | callDone h =>
    rw [hs] at h; simp only [Except.ok.injEq] at h; unfold Step.ofJump at h; split at h <;> cases h
  | callRan h =>
    rw [hs] at h; simp only [Except.ok.injEq] at h; unfold Step.ofJump at h; split at h <;> cases h
  | callDoneEnd => simp only [Frame.Run.Node.parentNext, reduceCtorEq] at hpn
  | callRanEnd => simp only [Frame.Run.Node.parentNext, reduceCtorEq] at hpn

/-- A node at a halting operation is the last of its frame. -/
theorem parentNext_halt {nd : Frame.Run.Node} {l : HaltOp}
    (hop : nd.start.context.code.getOp nd.start.pc = some (.halt l)) : nd.parentNext = none := by
  rcases hpn : nd.parentNext with _ | nx
  · rfl
  · have hs := step_of_halt (r := nd.start) hop
    rcases parentNext_step hpn with h | ⟨c, p, h⟩ <;> rw [hs] at h <;>
      cases hh : HaltOp.step nd.start.context nd.start.state l <;> rw [hh] at h <;> cases h

/-- A node at an undecodable byte is the last of its frame. -/
theorem parentNext_undefined {nd : Frame.Run.Node}
    (hop : nd.start.context.code.getOp nd.start.pc = none) : nd.parentNext = none := by
  rcases hpn : nd.parentNext with _ | nx
  · rfl
  · have hs := step_of_getOp_none (r := nd.start) hop
    rcases parentNext_step hpn with h | ⟨c, p, h⟩ <;> rw [hs] at h <;> cases h

/-! ### Spines -/

theorem spine_length_le_of_mem {x y : Frame.Run.Node} (h : x ∈ Frame.Run.spine y.run) :
    (Frame.Run.spine x.run).length ≤ (Frame.Run.spine y.run).length := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp h
  rw [Blanc.Chain.spine_drop y.run j x hj, List.length_drop]
  exact Nat.sub_le _ _

theorem spine_context_of_mem {x y : Frame.Run.Node} (h : x ∈ Frame.Run.spine y.run) :
    x.start.context = y.start.context :=
  spine_context y.run x h

/-! ### The prefix lemma -/

/-- A node in `Q` whose return address satisfies `R` when its frame holds one: its program counter
and a frame matching its stack (over some base, with return address `ρ`) satisfy `Q`, and `R ρ`
holds if the frame holds `.ret`. -/
def NodeInR (Q : Nat → List AVal → Prop) (R : U256 → Prop) (x : Frame.Run.Node) : Prop :=
  ∃ (a : List AVal) (ρ : U256) (S base : List U256),
    Q x.start.pc a ∧ x.start.state.stack = S ++ base ∧ FrameMatches ρ a S ∧ (AVal.ret ∈ a → R ρ)

theorem NodeInR.nodeIn {Q : Nat → List AVal → Prop} {R : U256 → Prop} {x : Frame.Run.Node}
    (h : NodeInR Q R x) : NodeIn Q x := by
  obtain ⟨a, ρ, S, base, hq, hs, hm, -⟩ := h
  exact ⟨a, ρ, S, base, hq, hs, hm⟩

/-- **Return constants in `R`**: at every position in `Q` whose frame's top is a constant, every
constant below the top satisfies `R`. A call (`callNext`) enters its callee with a return address
read from that part of its frame, so every function a run enters returns to an address in `R`. -/
def RetsIn (Q : Nat → List AVal → Prop) (R : U256 → Prop) : Prop :=
  ∀ (pc : Nat) (tv : U256) (a' : List AVal) (i : Nat) (rr : U256), Q pc (.const tv :: a') →
    a'[i]? = some (AVal.const rr) → R rr

/-- The claim `prefix_scan_ret` proves of a node: from a checked tree position matching the node's
stack (with its return address in `R` if the frame holds one), with its scan in `Q`/`K`, every
spine node is `NodeInR Q R`, or the current function returns at a spine node `mid` (at `ρ`,
leaving `m` words over `base`) and every node before it is `NodeInR Q R`. -/
def PrefixScanClaimR (code : ByteArray) (c : Cert) (Q : Nat → List AVal → Prop) (R : U256 → Prop)
    (K : List Nat) (nd : Frame.Run.Node) : Prop :=
  nd.start.context.code = code →
  ∀ (m : Nat) (a : List AVal) (f : SFunc) (ρ : U256) (S base : List U256),
    checkNode code c.entries m nd.start.pc a f = true →
    nd.start.state.stack = S ++ base → FrameMatches ρ a S → (AVal.ret ∈ a → R ρ) →
    ScanIn Q K (treeScan c.entries nd.start.pc a f) →
    (∀ x ∈ Frame.Run.spine nd.run, NodeInR Q R x) ∨
    (AVal.ret ∈ a ∧ ∃ mid ∈ Frame.Run.spine nd.run, mid.start.pc = ρ.toNat ∧
      (∃ S', mid.start.state.stack = S' ++ base ∧ S'.length = m) ∧
      ∀ x ∈ Frame.Run.spine nd.run, NodeInR Q R x ∨ x ∈ Frame.Run.spine mid.run)

/-- The claim `prefix_scan` proves of a node: from a checked tree position matching the node's
stack, with its scan in `Q`/`K`, every spine node is in `Q`, or the current function returns at a
spine node `mid` (at `ρ`, leaving `m` words over `base`) and every node before it is in `Q`. -/
def PrefixScanClaim (code : ByteArray) (c : Cert) (Q : Nat → List AVal → Prop) (K : List Nat)
    (nd : Frame.Run.Node) : Prop :=
  nd.start.context.code = code →
  ∀ (m : Nat) (a : List AVal) (f : SFunc) (ρ : U256) (S base : List U256),
    checkNode code c.entries m nd.start.pc a f = true →
    nd.start.state.stack = S ++ base → FrameMatches ρ a S →
    ScanIn Q K (treeScan c.entries nd.start.pc a f) →
    (∀ x ∈ Frame.Run.spine nd.run, NodeIn Q x) ∨
    (AVal.ret ∈ a ∧ ∃ mid ∈ Frame.Run.spine nd.run, mid.start.pc = ρ.toNat ∧
      (∃ S', mid.start.state.stack = S' ++ base ∧ S'.length = m) ∧
      ∀ x ∈ Frame.Run.spine nd.run, NodeIn Q x ∨ x ∈ Frame.Run.spine mid.run)

/-- One node in front of a claim's conclusion. -/
private theorem claim_cons {P : Frame.Run.Node → Prop} {ρ : U256} {base : List U256} {m : Nat}
    {c : Cert} {f g : SFunc} {nd nx : Frame.Run.Node} {a a' : List AVal}
    (hsp : Frame.Run.spine nd.run = nd :: Frame.Run.spine nx.run) (hQ : P nd)
    (hret : AVal.ret ∈ a' → AVal.ret ∈ a)
    (prepend : ∀ {mid}, SFunc.RunSpine c nx g (some mid) → SFunc.RunSpine c nd f (some mid))
    (h : (∀ x ∈ Frame.Run.spine nx.run, P x) ∨
      (AVal.ret ∈ a' ∧ ∃ mid ∈ Frame.Run.spine nx.run, mid.start.pc = ρ.toNat ∧
        (∃ S', mid.start.state.stack = S' ++ base ∧ S'.length = m) ∧
      SFunc.RunSpine c nx g (some mid) ∧
        ∀ x ∈ Frame.Run.spine nx.run, P x ∨ x ∈ Frame.Run.spine mid.run)) :
    (∀ x ∈ Frame.Run.spine nd.run, P x) ∨
      (AVal.ret ∈ a ∧ ∃ mid ∈ Frame.Run.spine nd.run, mid.start.pc = ρ.toNat ∧
        (∃ S', mid.start.state.stack = S' ++ base ∧ S'.length = m) ∧
      SFunc.RunSpine c nd f (some mid) ∧
        ∀ x ∈ Frame.Run.spine nd.run, P x ∨ x ∈ Frame.Run.spine mid.run) := by
  rw [hsp]
  rcases h with h | ⟨hr, mid, hmid, hP, hS, hrun, hcov⟩
  · left
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hQ
    · exact h x hx
  · right
    refine ⟨hret hr, mid, List.mem_cons_of_mem _ hmid, hP, hS, prepend hrun, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inl hQ
    · exact hcov x hx

private theorem stack_of_popBurn {xs : List U256} {s s' : Frame.State} (h : PopBurn xs s s') :
    s.stack = xs ++ s'.stack := h.machine.stack

theorem tail_stack {d : U256} {S0 base : List U256} {s s' : Frame.State}
    (hs : s.stack = d :: S0 ++ base) (pb : PopBurn [d] s s') : s'.stack = S0 ++ base := by
  have := stack_of_popBurn pb
  rw [hs] at this
  simpa only [List.cons_append, List.nil_append, List.cons.injEq, true_and] using this.symm

theorem tail2_stack {d w : U256} {S0 base : List U256} {s s' : Frame.State}
    (hs : s.stack = d :: w :: S0 ++ base) (pb : PopBurn [d, w] s s') : s'.stack = S0 ++ base := by
  have := stack_of_popBurn pb
  rw [hs] at this
  simpa only [List.cons_append, List.nil_append, List.cons.injEq, true_and] using this.symm

/-- The dead side of a decided `JUMPI` need not check: the side taken does. -/
theorem taken_zero {ρ : U256} {v : AVal} {b : Bool} (hw : AVal.Matches ρ v 0)
    (h : v.jumps? = some true ∨ b = true) : b = true := by
  rcases h with h | h
  · cases v with
    | const w =>
      simp only [AVal.Matches] at hw
      subst hw
      simp only [AVal.jumps?, bne_self_eq_false, Option.some.injEq, Bool.false_eq_true] at h
    | ret => simp only [AVal.jumps?, reduceCtorEq] at h
    | unk => simp only [AVal.jumps?, reduceCtorEq] at h
    | nonzero => exact absurd rfl hw
  · exact h

theorem taken_succ {ρ w : U256} {v : AVal} {b : Bool} (hw : AVal.Matches ρ v w) (hnz : w ≠ 0)
    (h : v.jumps? = some false ∨ b = true) : b = true := by
  rcases h with h | h
  · cases v with
    | const w' =>
      simp only [AVal.Matches] at hw
      subst hw
      simp only [AVal.jumps?, Option.some.injEq, bne_eq_false_iff_eq] at h
      exact absurd h hnz
    | ret => simp only [AVal.jumps?, reduceCtorEq] at h
    | unk => simp only [AVal.jumps?, reduceCtorEq] at h
    | nonzero => simp only [AVal.jumps?, Option.some.injEq, Bool.true_eq_false] at h
  · exact h

/-- A return constant read below a call's target is in the caller's frame. -/
theorem ret_mem_of_return {n k : Nat} {a' : List AVal} {tv : U256}
    (h : AVal.ret ∈ List.replicate n AVal.unk ++ a'.drop k) : AVal.ret ∈ AVal.const tv :: a' := by
  rcases List.mem_append.mp h with h | h
  · simp only [List.mem_replicate, ne_eq, reduceCtorEq, and_false] at h
  · exact List.mem_cons_of_mem _ (List.mem_of_mem_drop h)

/-- A node in mode-indexed `Q`: `NodeInR`, with `Q` read in the mode `μ ρ` of the node's return
address `ρ`. -/
def NodeInM {M : Type} (Q : M → Nat → List AVal → Prop) (μ : U256 → M) (R : U256 → Prop)
    (x : Frame.Run.Node) : Prop :=
  ∃ (a : List AVal) (ρ : U256) (S base : List U256),
    Q (μ ρ) x.start.pc a ∧ x.start.state.stack = S ++ base ∧ FrameMatches ρ a S ∧ (AVal.ret ∈ a → R ρ)

theorem NodeInM.nodeIn {M : Type} {Q : M → Nat → List AVal → Prop} {μ : U256 → M}
    {R : U256 → Prop} {P : Nat → List AVal → Prop} (hP : ∀ m p a, Q m p a → P p a)
    {x : Frame.Run.Node} (h : NodeInM Q μ R x) : NodeIn P x := by
  obtain ⟨a, ρ, S, base, hq, hs, hm, -⟩ := h
  exact ⟨a, ρ, S, base, hP _ _ _ hq, hs, hm⟩

/-- At a checked call, the callee belongs to the mode of the constant at its return slot.
The checker computes the slot from the callee's frame. Gotos keep the caller's mode. -/
def CallsIn {M : Type} (code : ByteArray) (c : Cert) (Q : M → Nat → List AVal → Prop)
    (K : M → List Nat) (μ : U256 → M) : Prop :=
  ∀ (m : M) (pc : Nat) (tv : U256) (a' : List AVal) (i : Nat) (rr : U256) (k : Nat) (e : Entry),
    code.getOp pc = some (.jump .jump) → Q m pc (.const tv :: a') → a'[i]? = some (AVal.const rr) → c.entries[k]? = some e →
    e.pc = tv.toNat → e.frame.findIdx? (· == .ret) = some i → k ∈ K m → k ∈ K (μ rr)

/-- The claim `prefix_scan_mode` proves of a node: `PrefixScanClaimR` with `Q` and `K` read in the
mode `μ ρ` of the node's return address. -/
def PrefixScanClaimM {M : Type} (code : ByteArray) (c : Cert) (Q : M → Nat → List AVal → Prop)
    (μ : U256 → M) (R : U256 → Prop) (K : M → List Nat) (nd : Frame.Run.Node) : Prop :=
  nd.start.context.code = code →
  ∀ (m : Nat) (a : List AVal) (f : SFunc) (ρ : U256) (S base : List U256),
    checkNode code c.entries m nd.start.pc a f = true →
    nd.start.state.stack = S ++ base → FrameMatches ρ a S → (AVal.ret ∈ a → R ρ) →
    ScanIn (Q (μ ρ)) (K (μ ρ)) (treeScan c.entries nd.start.pc a f) →
    (∀ x ∈ Frame.Run.spine nd.run, NodeInM Q μ R x) ∨
    (AVal.ret ∈ a ∧ ∃ mid ∈ Frame.Run.spine nd.run, mid.start.pc = ρ.toNat ∧
      (∃ S', mid.start.state.stack = S' ++ base ∧ S'.length = m) ∧
      ∀ x ∈ Frame.Run.spine nd.run, NodeInM Q μ R x ∨ x ∈ Frame.Run.spine mid.run)

/-- Mode-indexed prefix coverage with a certified run to each observed local return. -/
def PrefixScanClaimWithReturn {M : Type} (code : ByteArray) (c : Cert) (Q : M → Nat → List AVal → Prop)
    (μ : U256 → M) (R : U256 → Prop) (K : M → List Nat) (nd : Frame.Run.Node) : Prop :=
  nd.start.context.code = code →
  ∀ (m : Nat) (a : List AVal) (f : SFunc) (ρ : U256) (S base : List U256),
    checkNode code c.entries m nd.start.pc a f = true →
    nd.start.state.stack = S ++ base → FrameMatches ρ a S → (AVal.ret ∈ a → R ρ) →
    ScanIn (Q (μ ρ)) (K (μ ρ)) (treeScan c.entries nd.start.pc a f) →
    (∀ x ∈ Frame.Run.spine nd.run, NodeInM Q μ R x) ∨
    (AVal.ret ∈ a ∧ ∃ mid ∈ Frame.Run.spine nd.run, mid.start.pc = ρ.toNat ∧
      (∃ S', mid.start.state.stack = S' ++ base ∧ S'.length = m) ∧
      SFunc.RunSpine c nd f (some mid) ∧
      ∀ x ∈ Frame.Run.spine nd.run, NodeInM Q μ R x ∨ x ∈ Frame.Run.spine mid.run)

/-- A frame without a return address matches whatever the return address. -/
theorem frameMatches_of_ret_not_mem {r ρ : U256} :
    ∀ {a : List AVal} {s : List U256}, FrameMatches r a s → AVal.ret ∉ a → FrameMatches ρ a s
  | [], [], .nil, _ => .nil
  | v :: a, w :: s, .cons hv hm, hn => by
    refine .cons ?_ (frameMatches_of_ret_not_mem hm fun h => hn (List.mem_cons_of_mem _ h))
    cases v with
    | const _ => exact hv
    | unk => exact hv
    | nonzero => exact hv
    | ret => exact absurd List.mem_cons_self hn

/-- **The prefix lemma, mode-indexed.** For a checked certificate, closed `(Q m, K m)` in every
mode `m`, return constants in `R` (`RetsIn (Q m) R`) and calls entering their callee's mode
(`CallsIn`), every node of any run (finished, reverted, halted or faulted) that starts at a checked
tree position matching its stack, with its return address in `R` if its frame holds one and its
scan in the mode of its return address, satisfies `PrefixScanClaimWithReturn`. -/
theorem prefix_scan_mode_withReturn {M : Type} {code : ByteArray} {c : Cert} {Q : M → Nat → List AVal → Prop}
    {μ : U256 → M} {R : U256 → Prop} {K : M → List Nat} (hc : Cert.Checked code c)
    (hK : ∀ m, ScanClosed c (Q m) (K m)) (hR : ∀ m, RetsIn (Q m) R) (hC : CallsIn code c Q K μ) :
    ∀ (N : Nat) (nd : Frame.Run.Node), (Frame.Run.spine nd.run).length < N →
      PrefixScanClaimWithReturn code c Q μ R K nd
  | 0, _, hN => absurd hN (Nat.not_lt_zero _)
  | N + 1, nd, hN => by
    intro hcode m a f ρ S base hcheck hs hm hρ hscan
    have hQ : NodeInM Q μ R nd := ⟨a, ρ, S, base, hscan.head, hs, hm, hρ⟩
    rcases hpn : nd.parentNext with _ | nx
    · left
      rw [spine_of_parentNext_none hpn]
      intro x hx
      rw [List.mem_singleton] at hx
      subst hx
      exact hQ
    have hsp := spine_of_parentNext_some hpn
    have hlen : (Frame.Run.spine nx.run).length < N := by
      rw [hsp, List.length_cons] at hN
      omega
    have IH := prefix_scan_mode_withReturn hc hK hR hC N nx hlen
    have hcode' : nx.start.context.code = code := by
      rw [(parentNext_context hpn).1]; exact hcode
    cases f with
    | next n f =>
      simp only [checkNode, Bool.and_eq_true] at hcheck
      obtain ⟨⟨hat, -⟩, hrest⟩ := hcheck
      have hop : nd.start.context.code.getOp nd.start.pc = some (.next n) := by
        rw [hcode]; exact getOp_of_nextAt hat
      cases ha : absNext n a with
      | none => rw [ha] at hrest; cases hrest
      | some a' =>
        rw [ha] at hrest
        obtain ⟨hrun, hpc, -⟩ := parentNext_nextOp hop hpn
        obtain ⟨b, hb, hbr, S', hs', hm'⟩ :=
          nextFrames_sound (fun x _ => messageStackLaw_all _ x) ha hm hs hrun f
        have hsub : ScanIn (Q (μ ρ)) (K (μ ρ)) (treeScan c.entries nx.start.pc b f) := by
          simp only [treeScan, ha] at hscan
          rw [hpc]
          exact hscan.each (List.mem_map_of_mem hb)
        rw [← hpc] at hrest
        exact claim_cons hsp hQ hbr
          (fun h => .next hop hrun.toNextOpRun hpn (step_of_next hop) h)
          (IH hcode' m b f ρ S' base (List.all_eq_true.mp hrest b hb) hs' hm'
            (fun h => hρ (hbr h)) hsub)
    | last l =>
      simp only [checkNode] at hcheck
      have hop : nd.start.context.code.getOp nd.start.pc = some (.halt l) := by
        rw [hcode]; exact getOp_of_haltAt hcheck
      rw [parentNext_halt hop] at hpn
      cases hpn
    | dest f =>
      simp only [checkNode, Bool.and_eq_true] at hcheck
      obtain ⟨hat, hrest⟩ := hcheck
      have hop : nd.start.context.code.getOp nd.start.pc = some (.jump .jumpdest) := by
        rw [hcode]; exact getOp_of_jumpAt hat
      obtain ⟨r', hj, hpc', hst'⟩ := parentNext_jumpOp hop hpn
      obtain ⟨hpc, -, hb⟩ := jumpdest_run hj
      have hs' : nx.start.state.stack = S ++ base := by
        rw [← hst']; exact hb.machine.stack.symm.trans hs
      have hpc0 : nx.start.pc = nd.start.pc + 1 := by rw [← hpc', hpc]
      have hsub : ScanIn (Q (μ ρ)) (K (μ ρ)) (treeScan c.entries nx.start.pc a f) := by
        have he : treeScan c.entries nd.start.pc a (.dest f) =
            scanCons nd.start.pc a (treeScan c.entries (nd.start.pc + 1) a f) := by
          simp only [treeScan]
        rw [he] at hscan
        rw [hpc0]
        exact hscan.cons
      rw [← hpc0] at hrest
      exact claim_cons hsp hQ id
        (fun h => .dest hop hpn (by rw [← hst']; exact hb) h)
        (IH hcode' m a f ρ S base hrest hs' hm hρ hsub)
    | branch f g =>
      simp only [checkNode] at hcheck
      match a, hm, hcheck, hscan with
      | .const tv :: v :: a', hm, hcheck, hscan =>
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcheck
        obtain ⟨⟨hat, hf⟩, hg⟩ := hcheck
        have hscan' := hscan
        simp only [treeScan] at hscan'
        cases hm with
        | @cons _ w1 _ S1 hw1 hm1 =>
          cases hm1 with
          | @cons _ w2 _ S0 hw2 hm0 =>
            simp only [AVal.Matches] at hw1
            subst w1
            have hop : nd.start.context.code.getOp nd.start.pc = some (.jump .jumpi) := by
              rw [hcode]; exact getOp_of_jumpAt hat
            obtain ⟨r', hj, hpc', hst'⟩ := parentNext_jumpOp hop hpn
            obtain ⟨hpc, -, pb⟩ := jumpi_run (by rw [hs]; rfl) hj
            have hs' : nx.start.state.stack = S0 ++ base := by
              rw [← hst']; exact tail2_stack hs pb
            have hret : AVal.ret ∈ a' → AVal.ret ∈ AVal.const tv :: v :: a' :=
              fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
            by_cases hw : w2 = 0
            · subst hw
              have hf' := taken_zero hw2 hf
              have hsf := hscan'.branch_zero hw2
              have hpc0 : nx.start.pc = nd.start.pc + 1 := by
                rw [← hpc', hpc]; simp only [↓reduceIte]
              rw [← hpc0] at hf' hsf
              exact claim_cons hsp hQ hret
                (fun h => .zero tv hop hpn (by rw [← hst']; exact pb) h)
                (IH hcode' m a' f ρ S0 base hf' hs' hm0
                  (fun h => hρ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))) hsf)
            · have hg' := taken_succ hw2 hw hg
              have hsg := hscan'.branch_succ hw2 hw
              have hpc0 : nx.start.pc = tv.toNat := by
                rw [← hpc', hpc]; simp only [hw, ↓reduceIte]
              rw [← hpc0] at hg' hsg
              exact claim_cons hsp hQ hret
                (fun h => .succ tv w2 hw hop hpn (by rw [← hst']; exact pb) h)
                (IH hcode' m a' g ρ S0 base hg' hs' hm0
                (fun h => hρ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))) hsg)
      | [], _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
      | [_], _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
      | .ret :: _ :: _, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
      | .unk :: _ :: _, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
      | .nonzero :: _ :: _, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
    | branchTo f k =>
      simp only [checkNode] at hcheck
      cases hes : c.entries[k]? with
      | none =>
        rw [hes] at hcheck
        rcases a with _ | ⟨_ | _ | _ | _, _ | ⟨_, _⟩⟩ <;> simp only [Bool.false_eq_true] at hcheck
      | some e =>
        rw [hes] at hcheck
        match a, hm, hcheck, hscan with
        | .const tv :: v :: a', hm, hcheck, hscan =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcheck
          obtain ⟨⟨⟨⟨hat, hepc⟩, herets⟩, hgoto⟩, hf⟩ := hcheck
          have hscan' := hscan
          simp only [treeScan] at hscan'
          cases hm with
          | @cons _ w1 _ S1 hw1 hm1 =>
            cases hm1 with
            | @cons _ w2 _ S0 hw2 hm0 =>
              simp only [AVal.Matches] at hw1
              subst w1
              have hop : nd.start.context.code.getOp nd.start.pc = some (.jump .jumpi) := by
                rw [hcode]; exact getOp_of_jumpAt hat
              obtain ⟨r', hj, hpc', hst'⟩ := parentNext_jumpOp hop hpn
              obtain ⟨hpc, -, pb⟩ := jumpi_run (by rw [hs]; rfl) hj
              have hs' : nx.start.state.stack = S0 ++ base := by
                rw [← hst']; exact tail2_stack hs pb
              by_cases hw : w2 = 0
              · subst hw
                have hf' := taken_zero hw2 hf
                have hsf := hscan'.branchTo_zero hw2
                have hpc0 : nx.start.pc = nd.start.pc + 1 := by
                  rw [← hpc', hpc]; simp only [↓reduceIte]
                rw [← hpc0] at hf' hsf
                exact claim_cons hsp hQ (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
                  (fun h => .toZero tv hop hpn (by rw [← hst']; exact pb) h)
                  (IH hcode' m a' f ρ S0 base hf' hs' hm0
                  (fun h => hρ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))) hsf)
              · have hkK := hscan'.branchTo_succ hw2 hw
                have hpc0 : nx.start.pc = e.pc := by
                  rw [← hpc', hpc, hepc]; simp only [hw, ↓reduceIte]
                obtain ⟨g, hg⟩ := cert_prog_of_entry c k e hes
                have hcg := hc k e g hes hg
                have hsg := hK (μ ρ) k hkK e g hes hg
                rw [herets, ← hpc0] at hcg
                rw [← hpc0] at hsg
                exact claim_cons hsp hQ
                  (fun h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ret_mem_of_gotoCompat hgoto h)))
                  (fun h => .toSucc tv w2 hw hg hop hpn (by rw [← hst']; exact pb) h)
                  (IH hcode' m e.frame g ρ S0 base hcg hs' (frameMatches_gotoCompat hgoto hm0)
                    (fun h => hρ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ret_mem_of_gotoCompat hgoto h))))
                    hsg)
        | [], _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
        | [_], _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
        | .ret :: _ :: _, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
        | .unk :: _ :: _, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
        | .nonzero :: _ :: _, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
    | jump k =>
      simp only [checkNode] at hcheck
      cases hes : c.entries[k]? with
      | none =>
        rw [hes] at hcheck
        rcases a with _ | ⟨_ | _ | _ | _, _⟩ <;> simp only [Bool.false_eq_true] at hcheck
      | some e =>
        rw [hes] at hcheck
        have hkK : k ∈ K (μ ρ) := hscan.2 k (by simp only [treeScan, List.mem_singleton])
        match a, hm, hcheck with
        | .const tv :: a', hm, hcheck =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hcheck
          obtain ⟨⟨⟨hat, hepc⟩, herets⟩, hgoto⟩ := hcheck
          cases hm with
          | @cons _ w1 _ S0 hw1 hm0 =>
            simp only [AVal.Matches] at hw1
            subst w1
            have hop : nd.start.context.code.getOp nd.start.pc = some (.jump .jump) := by
              rw [hcode]; exact getOp_of_jumpAt hat
            obtain ⟨r', hj, hpc', hst'⟩ := parentNext_jumpOp hop hpn
            obtain ⟨hpc, -, pb⟩ := jump_run (by rw [hs]; rfl) hj
            have hs' : nx.start.state.stack = S0 ++ base := by
              rw [← hst']; exact tail_stack hs pb
            have hpc0 : nx.start.pc = e.pc := by rw [← hpc', hpc, hepc]
            obtain ⟨g, hg⟩ := cert_prog_of_entry c k e hes
            have hcg := hc k e g hes hg
            have hsg := hK (μ ρ) k hkK e g hes hg
            rw [herets, ← hpc0] at hcg
            rw [← hpc0] at hsg
            exact claim_cons hsp hQ
              (fun h => List.mem_cons_of_mem _ (ret_mem_of_gotoCompat hgoto h))
              (fun h => .jump tv hg hop hpn (by rw [← hst']; exact pb) h)
              (IH hcode' m e.frame g ρ S0 base hcg hs' (frameMatches_gotoCompat hgoto hm0)
                (fun h => hρ (List.mem_cons_of_mem _ (ret_mem_of_gotoCompat hgoto h))) hsg)
        | [], _, hcheck => simp only [Bool.false_eq_true] at hcheck
        | .ret :: _, _, hcheck => simp only [Bool.false_eq_true] at hcheck
        | .unk :: _, _, hcheck => simp only [Bool.false_eq_true] at hcheck
        | .nonzero :: _, _, hcheck => simp only [Bool.false_eq_true] at hcheck
    | callNext k f =>
      simp only [checkNode] at hcheck
      cases hes : c.entries[k]? with
      | none =>
        rw [hes] at hcheck
        rcases a with _ | ⟨_ | _ | _ | _, _⟩ <;> cases f <;> simp only [Bool.false_eq_true] at hcheck
      | some e =>
        rw [hes] at hcheck
        match a, f, hm, hcheck, hscan with
        | .const tv :: a', .dest f0, hm, hcheck, hscan =>
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcheck
          obtain ⟨⟨⟨hat, hepc⟩, -⟩, hcall⟩ := hcheck
          cases hm with
          | @cons _ w1 _ S0 hw1 hm0 =>
            simp only [AVal.Matches] at hw1
            subst w1
            have hop : nd.start.context.code.getOp nd.start.pc = some (.jump .jump) := by
              rw [hcode]; exact getOp_of_jumpAt hat
            obtain ⟨r', hj, hpc', hst'⟩ := parentNext_jumpOp hop hpn
            obtain ⟨hpc, -, pb⟩ := jump_run (by rw [hs]; rfl) hj
            have hs' : nx.start.state.stack = S0 ++ base := by
              rw [← hst']; exact tail_stack hs pb
            have hpc0 : nx.start.pc = e.pc := by rw [← hpc', hpc, hepc]
            obtain ⟨g, hg⟩ := cert_prog_of_entry c k e hes
            have hcg := hc k e g hes hg
            rw [← hpc0] at hcg
            cases hidx : e.frame.findIdx? (· == .ret) with
            | none =>
              rw [hidx] at hcall
              have hkK : k ∈ K (μ ρ) := hscan.2 k (by simp only [treeScan, hes, hidx, List.mem_singleton])
              have hsg := hK (μ ρ) k hkK e g hes hg
              rw [← hpc0] at hsg
              obtain ⟨sf, sr, rfl, hmf, -⟩ := frameMatches_callCompat hcall hm0
              rcases IH hcode' e.rets e.frame g ρ sf (sr ++ base) hcg
                  (by rw [hs']; simp only [List.append_assoc])
                  (frameMatches_of_ret_not_mem hmf (ret_not_mem_of_findIdx_none hidx))
                  (fun h => absurd h (ret_not_mem_of_findIdx_none hidx)) hsg with h | ⟨hret, -⟩
              · left
                rw [hsp]
                intro x hx
                rcases List.mem_cons.mp hx with rfl | hx
                · exact hQ
                · exact h x hx
              · exact absurd hret (ret_not_mem_of_findIdx_none hidx)
            | some i =>
              rw [hidx] at hcall
              cases hai : a'[i]? with
              | none => simp only [hai, Bool.false_eq_true] at hcall
              | some v =>
                cases v with
                | ret => simp only [hai, Bool.false_eq_true] at hcall
                | unk => simp only [hai, Bool.false_eq_true] at hcall
                | nonzero => simp only [hai, Bool.false_eq_true] at hcall
                | const rr =>
                  simp only [hai, Bool.and_eq_true] at hcall
                  obtain ⟨hcc, hcont⟩ := hcall
                  have hscan' := hscan
                  simp only [treeScan, hes, hidx, hai] at hscan'
                  obtain ⟨hkK, hscont⟩ := hscan'.enter
                  have hkMode := hC _ _ _ _ _ _ _ _ (by rw [← hcode]; exact hop)
                    hscan.head hai hes hepc hidx hkK
                  have hsg := hK (μ rr) k hkMode e g hes hg
                  rw [← hpc0] at hsg
                  obtain ⟨sf, sr, hsfsr, hmf, hmr⟩ := frameMatches_callCompat hcc hm0
                  rcases IH hcode' e.rets e.frame g rr sf (sr ++ base) hcg
                      (by rw [hs', hsfsr]; simp only [List.append_assoc]) hmf
                      (fun _ => hR (μ ρ) _ _ _ _ _ hscan.head hai) hsg with
                    h | ⟨-, mid, hmid, hmidpc, ⟨S1, hS1, hlen1⟩, localRun, hcov⟩
                  · left
                    rw [hsp]
                    intro x hx
                    rcases List.mem_cons.mp hx with rfl | hx
                    · exact hQ
                    · exact h x hx
                  · have hmidN : mid ∈ Frame.Run.spine nd.run := by
                      rw [hsp]; exact List.mem_cons_of_mem _ hmid
                    have hlen2 : (Frame.Run.spine mid.run).length < N :=
                      Nat.lt_of_le_of_lt (spine_length_le_of_mem hmid) hlen
                    have hcodem : mid.start.context.code = code := by
                      rw [spine_context_of_mem hmidN]; exact hcode
                    have hm2 : FrameMatches ρ
                        (List.replicate e.rets .unk ++ a'.drop e.frame.length) (S1 ++ sr) := by
                      rw [← hlen1]
                      exact List.rel_append (frameMatches_unk_length S1) hmr
                    rw [← hmidpc] at hcont hscont
                    rcases prefix_scan_mode_withReturn hc hK hR hC N mid hlen2 hcodem m _ (.dest f0) ρ (S1 ++ sr) base
                        hcont (by rw [hS1]; simp only [List.append_assoc]) hm2
                        (fun h => hρ (ret_mem_of_return h)) hscont with
                      h2 | ⟨hret2, mid2, hmid2, hP2, hS2, continuation, hcov2⟩
                    · left
                      rw [hsp]
                      intro x hx
                      rcases List.mem_cons.mp hx with rfl | hx
                      · exact hQ
                      · rcases hcov x hx with h | h
                        · exact h
                        · exact h2 x h
                    · right
                      refine ⟨ret_mem_of_return hret2, mid2, spine_mem_spine_trans hmidN hmid2,
                        hP2, hS2, ?_, fun x hx => ?_⟩
                      · refine .callRet tv hes hg hop hpn (by rw [← hst']; exact pb) localRun
                          ⟨S1, hlen1, ?_⟩ continuation
                        have hlenf : sf.length = e.frame.length := (FrameMatches.length hmf).symm
                        rw [hs', hsfsr, List.append_assoc, ← hlenf, List.drop_left]
                        exact hS1
                      · rw [hsp] at hx
                        rcases List.mem_cons.mp hx with rfl | hx
                        · exact .inl hQ
                        · rcases hcov x hx with h | h
                          · exact .inl h
                          · exact hcov2 x h
        | [], _, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
        | .ret :: _, _, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
        | .unk :: _, _, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
        | .nonzero :: _, _, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
        | .const _ :: _, .branch _ _, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
        | .const _ :: _, .branchTo _ _, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
        | .const _ :: _, .last _, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
        | .const _ :: _, .next _ _, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
        | .const _ :: _, .jump _, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
        | .const _ :: _, .callNext _ _, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
        | .const _ :: _, .ret, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
        | .const _ :: _, .pcAt _ _, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
        | .const _ :: _, .undefined, _, hcheck, _ => simp only [Bool.false_eq_true] at hcheck
    | ret =>
      simp only [checkNode] at hcheck
      match a, hm, hcheck with
      | .ret :: a', hm, hcheck =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hcheck
        obtain ⟨hat, hlenm⟩ := hcheck
        cases hm with
        | @cons _ w _ S0 hw hm0 =>
          simp only [AVal.Matches] at hw
          subst w
          have hop : nd.start.context.code.getOp nd.start.pc = some (.jump .jump) := by
            rw [hcode]; exact getOp_of_jumpAt hat
          obtain ⟨r', hj, hpc', hst'⟩ := parentNext_jumpOp hop hpn
          obtain ⟨hpc, -, pb⟩ := jump_run (by rw [hs]; rfl) hj
          have hs' : nx.start.state.stack = S0 ++ base := by
            rw [← hst']; exact tail_stack hs pb
          right
          refine ⟨List.mem_cons_self, nx, ?_, by rw [← hpc', hpc],
            ⟨S0, hs', by rw [← hlenm]; exact (FrameMatches.length hm0).symm⟩,
            .ret ρ hop hpn (by rw [← hst']; exact pb), fun x hx => ?_⟩
          · rw [hsp]; exact List.mem_cons_of_mem _ (spine_self_mem nx)
          · rw [hsp] at hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact .inl hQ
            · exact .inr hx
      | [], _, hcheck => simp only [Bool.false_eq_true] at hcheck
      | .const _ :: _, _, hcheck => simp only [Bool.false_eq_true] at hcheck
      | .unk :: _, _, hcheck => simp only [Bool.false_eq_true] at hcheck
      | .nonzero :: _, _, hcheck => simp only [Bool.false_eq_true] at hcheck
    | pcAt p f =>
      simp only [checkNode, Bool.and_eq_true, beq_iff_eq] at hcheck
      obtain ⟨⟨hat, rfl⟩, hrest⟩ := hcheck
      have hop : nd.start.context.code.getOp nd.start.pc = some (.next (.plain .pc)) := by
        rw [hcode]; exact getOp_of_nextAt hat
      obtain ⟨hrun, hpc, hstep⟩ := parentNext_nextOp hop hpn
      have hstep' : NextOp.step ⟨nd.start.pc, nd.start.context, nd.start.state⟩ (.plain .pc) =
          .next nx.start.pc nx.start.state := by
        rcases hstep with h | ⟨c', p', h⟩
        · exact h
        · exact absurd h ofHalt_ne_spawn
      have hs' : nx.start.state.stack = nd.start.pc.toU256 :: S ++ base := by
        rw [pc_step_stack hstep', hs]; rfl
      have hpc0 : nx.start.pc = nd.start.pc + 1 := hpc
      have hsub : ScanIn (Q (μ ρ)) (K (μ ρ)) (treeScan c.entries nx.start.pc (.const nd.start.pc.toU256 :: a) f) := by
        have he : treeScan c.entries nd.start.pc a (.pcAt nd.start.pc f) =
            scanCons nd.start.pc a
              (treeScan c.entries (nd.start.pc + 1) (.const nd.start.pc.toU256 :: a) f) := by
          simp only [treeScan]
        rw [he] at hscan
        rw [hpc0]
        exact hscan.cons
      rw [← hpc0] at hrest
      exact claim_cons hsp hQ (fun h => by simpa only [List.mem_cons, reduceCtorEq, false_or] using h)
        (fun h => .pcAt hop hrun.toNextOpRun hpn (step_of_next hop) (by rw [← hpc0]; exact hstep') h)
        (IH hcode' m _ f ρ (nd.start.pc.toU256 :: S) base hrest hs' (List.Forall₂.cons rfl hm)
          (fun h => hρ (by simpa only [List.mem_cons, reduceCtorEq, false_or] using h)) hsub)
    | undefined =>
      simp only [checkNode, Option.isNone_iff_eq_none] at hcheck
      have hop : nd.start.context.code.getOp nd.start.pc = none := by rw [hcode]; exact hcheck
      rw [parentNext_undefined hop] at hpn
      cases hpn

/-- Mode-indexed prefix coverage with the address and stack at each local return. -/
theorem prefix_scan_mode {M : Type} {code : ByteArray} {c : Cert} {Q : M → Nat → List AVal → Prop}
    {μ : U256 → M} {R : U256 → Prop} {K : M → List Nat} (hc : Cert.Checked code c)
    (hK : ∀ m, ScanClosed c (Q m) (K m)) (hR : ∀ m, RetsIn (Q m) R) (hC : CallsIn code c Q K μ)
    (N : Nat) (nd : Frame.Run.Node) (hN : (Frame.Run.spine nd.run).length < N) :
    PrefixScanClaimM code c Q μ R K nd := by
  intro hcode m a f ρ S base hcheck hs hm hρ hscan
  rcases prefix_scan_mode_withReturn hc hK hR hC N nd hN hcode m a f ρ S base
      hcheck hs hm hρ hscan with covered | ⟨ret, mid, mem, pc, stack, _, covered⟩
  · exact .inl covered
  · exact .inr ⟨ret, mid, mem, pc, stack, covered⟩

/-- **The prefix lemma, with return addresses.** For a checked certificate, a closed `(Q, K)` and
return constants in `R` (`RetsIn Q R`), every node of any run (finished, reverted, halted or
faulted) that starts at a checked tree position matching its stack, with its return address in
`R` if its frame holds one and its scan in `Q`/`K`, satisfies `PrefixScanClaimR`
(`prefix_scan_mode` in a single mode). -/
theorem prefix_scan_ret {code : ByteArray} {c : Cert} {Q : Nat → List AVal → Prop}
    {R : U256 → Prop} {K : List Nat} (hc : Cert.Checked code c) (hK : ScanClosed c Q K)
    (hR : RetsIn Q R) :
    ∀ (N : Nat) (nd : Frame.Run.Node), (Frame.Run.spine nd.run).length < N →
      PrefixScanClaimR code c Q R K nd :=
  prefix_scan_mode (M := Unit) (Q := fun _ => Q) (μ := fun _ => ()) (K := fun _ => K) hc
    (fun _ => hK) (fun _ => hR) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk => hk)

/-- **The prefix lemma.** For a checked certificate and a closed `(Q, K)`, every node of any run
(finished, reverted, halted or faulted) that starts at a checked tree position matching its stack,
with its scan in `Q`/`K`, satisfies `PrefixScanClaim` (`prefix_scan_ret` with every return address
allowed). -/
theorem prefix_scan {code : ByteArray} {c : Cert} {Q : Nat → List AVal → Prop} {K : List Nat}
    (hc : Cert.Checked code c) (hK : ScanClosed c Q K) :
    ∀ (N : Nat) (nd : Frame.Run.Node), (Frame.Run.spine nd.run).length < N →
      PrefixScanClaim code c Q K nd := by
  intro N nd hN hcode m a f ρ S base hcheck hs hm hscan
  rcases prefix_scan_ret (R := fun _ => True) hc hK (fun _ _ _ _ _ _ _ => trivial : RetsIn Q fun _ => True) N nd hN hcode
      m a f ρ S base hcheck hs hm (fun _ => trivial) hscan with h | ⟨hr, mid, hmid, hP, hS, hcov⟩
  · exact .inl fun x hx => (h x hx).nodeIn
  · exact .inr ⟨hr, mid, hmid, hP, hS, fun x hx => (hcov x hx).imp_left NodeInR.nodeIn⟩

/-! ### Walking a prefix node by node

For a stretch the abstract frames do not determine (a word read from the calldata, say), a run
is followed one node at a time: each node is either the frame's last, or its continuation is the
step the operation makes. These carry a pc property `Q` over the stretch. -/

/-- Through a non-jump node: `Q` at the node and on the continuation's spine. -/
theorem walk_next {Q : Nat → Prop} {ctx : CallContext} {nd : Frame.Run.Node} {pc : Nat}
    {n : NextOp} (hctx : nd.start.context = ctx) (hpc : nd.start.pc = pc)
    (hop : ctx.code.getOp pc = some (.next n)) (hQ : Q pc)
    (k : ∀ nx : Frame.Run.Node, nx.start.context = ctx → nx.start.pc = pc + n.size →
      NextOp.Run ctx nd.start.state n nx.start.state → ∀ x ∈ Frame.Run.spine nx.run, Q x.start.pc) :
    ∀ x ∈ Frame.Run.spine nd.run, Q x.start.pc := by
  subst hctx hpc
  rcases hpn : nd.parentNext with _ | nx
  · rw [spine_of_parentNext_none hpn]
    intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    exact hQ
  · obtain ⟨hrun, hpc, -⟩ := parentNext_nextOp hop hpn
    have hall := k nx (parentNext_context hpn).1 hpc hrun.toNextOpRun
    rw [spine_of_parentNext_some hpn]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hQ
    · exact hall x hx

/-- Through a jump node: `Q` at the node and on the spine where the jump went. -/
theorem walk_jump {Q : Nat → Prop} {ctx : CallContext} {nd : Frame.Run.Node} {pc : Nat}
    {j : JumpOp} (hctx : nd.start.context = ctx) (hpc : nd.start.pc = pc)
    (hop : ctx.code.getOp pc = some (.jump j)) (hQ : Q pc)
    (k : ∀ (nx : Frame.Run.Node) (r' : Frame.Running), nx.start.context = ctx →
      JumpOp.step nd.start j = .ok r' → r'.pc = nx.start.pc → r'.state = nx.start.state →
      ∀ x ∈ Frame.Run.spine nx.run, Q x.start.pc) :
    ∀ x ∈ Frame.Run.spine nd.run, Q x.start.pc := by
  subst hctx hpc
  rcases hpn : nd.parentNext with _ | nx
  · rw [spine_of_parentNext_none hpn]
    intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    exact hQ
  · obtain ⟨r', hj, hpc', hst'⟩ := parentNext_jumpOp hop hpn
    have hall := k nx r' (parentNext_context hpn).1 hj hpc' hst'
    rw [spine_of_parentNext_some hpn]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hQ
    · exact hall x hx

/-! ### The last visit of a program point -/

/-- In a list holding `nd` where no other element satisfies `p`, the first element of the reversed
list satisfying `p` is `nd`. -/
theorem find?_reverse_of_unique {α : Type} {p : α → Bool} {l : List α} {nd : α} (hmem : nd ∈ l)
    (hp : p nd = true) (honly : ∀ x ∈ l, x ≠ nd → p x = false) : l.reverse.find? p = some nd := by
  cases h : l.reverse.find? p with
  | none =>
    exact absurd hp (List.find?_eq_none.mp h nd (List.mem_reverse.mpr hmem))
  | some y =>
    have hy := List.mem_reverse.mp (List.mem_of_find?_eq_some h)
    have hpy := List.find?_some h
    by_cases hne : y = nd
    · rw [hne]
    · rw [honly y hy hne] at hpy
      cases hpy

/-- **The last visit of a program point on a spine is a node after which no node satisfies the
predicate**: for `nd` on `F`'s spine with `p nd`, and no other node of `nd`'s own spine with `p`,
the last node of `F`'s spine satisfying `p` is `nd`. -/
theorem spine_reverse_find? {F nd : Frame.Run.Node} {p : Frame.Run.Node → Bool}
    (hmem : nd ∈ Frame.Run.spine F.run) (hp : p nd = true)
    (honly : ∀ x ∈ Frame.Run.spine nd.run, x ≠ nd → p x = false) :
    (Frame.Run.spine F.run).reverse.find? p = some nd := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hmem
  have hdrop := Blanc.Chain.spine_drop F.run j nd hj
  rw [← List.take_append_drop j (Frame.Run.spine F.run), ← hdrop, List.reverse_append,
    List.find?_append, find?_reverse_of_unique (spine_self_mem nd) hp honly]
  rfl

/-! ### Corollaries -/

/-- **Every node of a run from an entry whose frame holds no `.ret`** runs at a program counter in
`Q`, for a closed `(Q, K)` with the entry in `K`: the function never returns, so its closure covers
the whole spine, whatever the run's exit. -/
theorem entry_spine_scan {code : ByteArray} {c : Cert} {Q : Nat → List AVal → Prop} {K : List Nat}
    (hc : Cert.Checked code c) (hK : ScanClosed c Q K) {k : Nat} {e : Entry} {g : SFunc}
    (hk : k ∈ K) (he : c.entries[k]? = some e) (hg : c.prog[k]? = some g)
    (hnr : AVal.ret ∉ e.frame) {nd : Frame.Run.Node} (hcode : nd.start.context.code = code)
    (hpc : nd.start.pc = e.pc) {ρ : U256} {S base : List U256}
    (hs : nd.start.state.stack = S ++ base) (hm : FrameMatches ρ e.frame S) :
    ∀ x ∈ Frame.Run.spine nd.run, NodeIn Q x := by
  have hcg := hc k e g he hg
  have hsg := hK k hk e g he hg
  rw [← hpc] at hcg hsg
  rcases prefix_scan hc hK _ nd (Nat.lt_succ_self _) hcode e.rets e.frame g ρ S base hcg hs hm hsg
    with h | ⟨hret, -⟩
  · exact h
  · exact absurd hret hnr

/-- **Every node of a frame entered at pc `0`** runs at a program counter in `Q`, for a closed
`(Q, K)` with entry `0` in `K`, whatever the run's exit. -/
theorem frame_spine_scan {code : ByteArray} {c : Cert} (hc : Cert.check code c = true)
    {Q : Nat → List AVal → Prop} {K : List Nat} (hK : ScanClosed c Q K) (h0 : 0 ∈ K)
    {F : Frame.Run.Node} (hcode : F.start.context.code = code) (hpc : F.start.pc = 0) :
    ∀ x ∈ Frame.Run.spine F.run, NodeIn Q x := by
  match c, hc, hK with
  | (e, f) :: rest, hc, hK =>
    have hhead : e.pc = 0 ∧ e.frame = [] := by
      simp only [Cert.check, Bool.and_eq_true, beq_iff_eq] at hc
      exact hc.1
    exact entry_spine_scan (Cert.checked_of_check hc) hK h0 rfl rfl
      (by rw [hhead.2]; exact List.not_mem_nil) hcode (by rw [hpc, hhead.1]) (ρ := 0) (S := [])
      (base := F.start.state.stack) rfl (by rw [hhead.2]; exact .nil)
  | [], hc, _ => simp only [Cert.check, Bool.false_eq_true, Bool.and_eq_true, false_and] at hc

/-- `entry_spine_scan` with return addresses: every node of the run is `NodeInR Q R`, for return
constants in `R`. -/
theorem entry_spine_scan_ret {code : ByteArray} {c : Cert} {Q : Nat → List AVal → Prop}
    {R : U256 → Prop} {K : List Nat} (hc : Cert.Checked code c) (hK : ScanClosed c Q K)
    (hR : RetsIn Q R) {k : Nat} {e : Entry} {g : SFunc}
    (hk : k ∈ K) (he : c.entries[k]? = some e) (hg : c.prog[k]? = some g)
    (hnr : AVal.ret ∉ e.frame) {nd : Frame.Run.Node} (hcode : nd.start.context.code = code)
    (hpc : nd.start.pc = e.pc) {ρ : U256} {S base : List U256}
    (hs : nd.start.state.stack = S ++ base) (hm : FrameMatches ρ e.frame S) :
    ∀ x ∈ Frame.Run.spine nd.run, NodeInR Q R x := by
  have hcg := hc k e g he hg
  have hsg := hK k hk e g he hg
  rw [← hpc] at hcg hsg
  rcases prefix_scan_ret hc hK hR _ nd (Nat.lt_succ_self _) hcode e.rets e.frame g ρ S base hcg hs
      hm (fun h => absurd h hnr) hsg with h | ⟨hret, -⟩
  · exact h
  · exact absurd hret hnr

/-- `frame_spine_scan` with return addresses: every node of a frame entered at pc `0` is
`NodeInR Q R`, for a closed `(Q, K)` with entry `0` in `K` and return constants in `R`. -/
theorem frame_spine_scan_ret {code : ByteArray} {c : Cert} (hc : Cert.check code c = true)
    {Q : Nat → List AVal → Prop} {R : U256 → Prop} {K : List Nat} (hK : ScanClosed c Q K)
    (hR : RetsIn Q R) (h0 : 0 ∈ K) {F : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) :
    ∀ x ∈ Frame.Run.spine F.run, NodeInR Q R x := by
  match c, hc, hK with
  | (e, f) :: rest, hc, hK =>
    have hhead : e.pc = 0 ∧ e.frame = [] := by
      simp only [Cert.check, Bool.and_eq_true, beq_iff_eq] at hc
      exact hc.1
    exact entry_spine_scan_ret (Cert.checked_of_check hc) hK hR h0 rfl rfl
      (by rw [hhead.2]; exact List.not_mem_nil) hcode (by rw [hpc, hhead.1]) (ρ := 0) (S := [])
      (base := F.start.state.stack) rfl (by rw [hhead.2]; exact .nil)
  | [], hc, _ => simp only [Cert.check, Bool.false_eq_true, Bool.and_eq_true, false_and] at hc

/-- `entry_spine_scan_ret`, mode-indexed: every node of the run is `NodeInM Q μ R`, for an entry
whose frame holds no `.ret` in the closure of the mode `μ ρ`. -/
theorem entry_spine_scan_mode {M : Type} {code : ByteArray} {c : Cert}
    {Q : M → Nat → List AVal → Prop} {μ : U256 → M} {R : U256 → Prop} {K : M → List Nat}
    (hc : Cert.Checked code c) (hK : ∀ m, ScanClosed c (Q m) (K m)) (hR : ∀ m, RetsIn (Q m) R)
    (hC : CallsIn code c Q K μ) {k : Nat} {e : Entry} {g : SFunc} {ρ : U256}
    (hk : k ∈ K (μ ρ)) (he : c.entries[k]? = some e) (hg : c.prog[k]? = some g)
    (hnr : AVal.ret ∉ e.frame) {nd : Frame.Run.Node} (hcode : nd.start.context.code = code)
    (hpc : nd.start.pc = e.pc) {S base : List U256}
    (hs : nd.start.state.stack = S ++ base) (hm : FrameMatches ρ e.frame S) :
    ∀ x ∈ Frame.Run.spine nd.run, NodeInM Q μ R x := by
  have hcg := hc k e g he hg
  have hsg := hK (μ ρ) k hk e g he hg
  rw [← hpc] at hcg hsg
  rcases prefix_scan_mode hc hK hR hC _ nd (Nat.lt_succ_self _) hcode e.rets e.frame g ρ S base hcg
      hs hm (fun h => absurd h hnr) hsg with h | ⟨hret, -⟩
  · exact h
  · exact absurd hret hnr

/-- `frame_spine_scan_ret`, mode-indexed: every node of a frame entered at pc `0` is
`NodeInM Q μ R`, with entry `0` in the closure of the mode `μ 0`. -/
theorem frame_spine_scan_mode {M : Type} {code : ByteArray} {c : Cert}
    (hc : Cert.check code c = true) {Q : M → Nat → List AVal → Prop} {μ : U256 → M}
    {R : U256 → Prop} {K : M → List Nat} (hK : ∀ m, ScanClosed c (Q m) (K m))
    (hR : ∀ m, RetsIn (Q m) R) (hC : CallsIn code c Q K μ) (h0 : 0 ∈ K (μ 0)) {F : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0) :
    ∀ x ∈ Frame.Run.spine F.run, NodeInM Q μ R x := by
  match c, hc, hK, hC with
  | (e, f) :: rest, hc, hK, hC =>
    have hhead : e.pc = 0 ∧ e.frame = [] := by
      simp only [Cert.check, Bool.and_eq_true, beq_iff_eq] at hc
      exact hc.1
    exact entry_spine_scan_mode (Cert.checked_of_check hc) hK hR hC h0 rfl rfl
      (by rw [hhead.2]; exact List.not_mem_nil) hcode (by rw [hpc, hhead.1]) (S := [])
      (base := F.start.state.stack) rfl (by rw [hhead.2]; exact .nil)
  | [], hc, _, _ => simp only [Cert.check, Bool.false_eq_true, Bool.and_eq_true, false_and] at hc

end Blanc.Lift

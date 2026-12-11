import Blanc.Lift.SpineFinish
import Blanc.Lift.StoresFirst

/-! # A property of every node of a prefix run, walked node by node

Contract-neutral. `SpineAll Φ nd`: every node of `nd`'s spine satisfies `Φ`. Unlike a walk over a
spine relation (`SpineStep`), which must pass its relation through every quiet operation without
being told where it is, a walk for `SpineAll` proves `Φ` at each node it visits, with whatever the
walk knows there: the operation the tree names, the program counter relative to the previous
node, the stack. That lets `Φ` constrain quiet operations such as `TLOAD`.

* `SFunc.RunPrefix.headOp_eq`: a node of a prefix run runs the operation its tree names first.
* `SpineAll.head`, `.tail`, `.of_mem`: the node itself, and the rest of its spine.
* `notTLoad`, `notTStore`: operation filters for `SFunc.opsOk`.
* `SpineAll.next`, `.dest`, `.branch`, `.branchTo`, `.jump`, `.callNext`, `.halt`, `.ret`: one
  node of a prefix run, its obligation `Φ` given, the walk going on at its continuation.
* `SFunc.opsOk`, `entriesOpsOk`: a decided check that every operation of a region (a tree and the
  entries in `mask` it reaches) is admitted by `ok`.
* `SFunc.RunPrefix.spineAll_of_tree`: **a region whose operations are admitted by `ok`** satisfies
  `Φ` at every node, given an invariant `inv` that holds at the region's entry, passes along every
  step from a node whose operation `ok` admits, and gives `Φ` at such a node; the continuation
  after the region's return is the caller's.
-/

namespace Blanc.Lift

open Jaune Blanc.Chain

/-- A two-word pop exposes the branch condition and the remaining stack. -/
theorem PopBurn.branchStack {s s' : Frame.State} {d w a b : U256} {rest : List U256}
    (hs : s.stack = a :: b :: rest) (pb : PopBurn [d, w] s s') : b = w ∧ s'.stack = rest := by
  have h : s.stack = [d, w] ++ s'.stack := pb.machine.stack
  rw [hs] at h
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
  exact ⟨h.2.1, h.2.2.symm⟩

/-- Every node of `nd`'s spine satisfies `Φ`. -/
def SpineAll (Φ : Frame.Run.Node → Prop) (nd : Frame.Run.Node) : Prop :=
  ∀ x ∈ Frame.Run.spine nd.run, Φ x

section

variable {Φ : Frame.Run.Node → Prop} {nd : Frame.Run.Node}

theorem SpineAll.cons {nx : Frame.Run.Node} (next : nd.parentNext = some nx) (here : Φ nd)
    (k : SpineAll Φ nx) : SpineAll Φ nd := by
  intro x hx
  rw [spine_of_parentNext_some next] at hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact here
  · exact k x hx

theorem SpineAll.last (last : nd.parentNext = none) (here : Φ nd) : SpineAll Φ nd := by
  intro x hx
  rw [spine_of_parentNext_none last] at hx
  cases List.mem_singleton.mp hx
  exact here

/-- A node of a spine passes `SpineAll` to every node of its own spine. -/
theorem SpineAll.of_mem {F : Frame.Run.Node} (h : SpineAll Φ F) (hx : nd ∈ Frame.Run.spine F.run) :
    SpineAll Φ nd :=
  fun _ hy => h _ (spine_mem_spine_trans hx hy)

theorem SpineAll.head (h : SpineAll Φ nd) : Φ nd := h nd (spine_self_mem nd)

theorem SpineAll.tail {nx : Frame.Run.Node} (h : SpineAll Φ nd) (next : nd.parentNext = some nx) :
    SpineAll Φ nx := by
  intro x hx
  apply h x
  rw [spine_of_parentNext_some next]
  exact List.mem_cons_of_mem _ hx

end

/-- Admits every operation but `TLOAD`. -/
def notTLoad : Option Op → Bool
  | some (.next (.plain .tload)) => false
  | _ => true

/-- Admits every operation but `TSTORE`. -/
def notTStore : Option Op → Bool
  | some (.next (.plain .tstore)) => false
  | _ => true

theorem ne_tload_of_notTLoad {o : Option Op} (h : notTLoad o = true) :
    o ≠ some (.next (.plain .tload)) := by
  rintro rfl
  cases h

theorem ne_tstore_of_notTStore {o : Option Op} (h : notTStore o = true) :
    o ≠ some (.next (.plain .tstore)) := by
  rintro rfl
  cases h

/-- A node of a prefix run runs the operation its tree names first. -/
theorem SFunc.RunPrefix.headOp_eq {c : Cert} {nd : Frame.Run.Node} {f : SFunc}
    {endN : Option Frame.Run.Node} (hs : SFunc.RunPrefix c nd f endN) :
    nd.start.context.code.getOp nd.start.pc = f.headOp := by
  cases hs with
  | zero _ hop => exact hop
  | succ _ _ _ hop => exact hop
  | toZero _ hop => exact hop
  | toSucc _ _ _ _ hop => exact hop
  | last hop => exact hop
  | next hop => exact hop
  | dest hop => exact hop
  | jump _ _ hop => exact hop
  | ret _ hop => exact hop
  | callHalt _ _ hop => exact hop
  | callRet _ _ _ hop => exact hop
  | pcAt hop => exact hop
  | cut hop => exact hop

/-! ### One node of a prefix run -/

section

variable {c : Cert} {Φ : Frame.Run.Node → Prop} {nd : Frame.Run.Node} {f g : SFunc}
  {endN : Option Frame.Run.Node}

/-- A non-jump operation: the walk goes on at the continuation, which is the operation's step,
one instruction on. -/
theorem SpineAll.next {n : NextOp} (hs : SFunc.RunPrefix c nd (.next n f) endN) (here : Φ nd)
    (k : ∀ nx, nd.parentNext = some nx → NextOp.Run nd.start.context nd.start.state n nx.start.state →
      nx.start.context = nd.start.context → nx.start.pc = nd.start.pc + n.size →
      SFunc.RunPrefix c nx f endN → SpineAll Φ nx) :
    SpineAll Φ nd := by
  cases hs with
  | cut _ hpn => exact SpineAll.last hpn here
  | next hop hrun hpn _ hs' =>
    exact SpineAll.cons hpn here
      (k _ hpn hrun (parentNext_context hpn).1 (parentNext_nextOp hop hpn).2.1 hs')

/-- A `JUMPDEST`. -/
theorem SpineAll.dest (hs : SFunc.RunPrefix c nd (.dest f) endN) (here : Φ nd)
    (k : ∀ nx, nd.parentNext = some nx → Burn nd.start.state nx.start.state →
      nx.start.context = nd.start.context → SFunc.RunPrefix c nx f endN → SpineAll Φ nx) :
    SpineAll Φ nd := by
  cases hs with
  | cut _ hpn => exact SpineAll.last hpn here
  | dest _ hpn hb hs' => exact SpineAll.cons hpn here (k _ hpn hb (parentNext_context hpn).1 hs')

/-- A conditional jump inside the tree: both ways on. -/
theorem SpineAll.branch (hs : SFunc.RunPrefix c nd (.branch f g) endN) (here : Φ nd)
    (kz : ∀ nx d, nd.parentNext = some nx → PopBurn [d, 0] nd.start.state nx.start.state →
      nx.start.context = nd.start.context → SFunc.RunPrefix c nx f endN → SpineAll Φ nx)
    (knz : ∀ nx d w, w ≠ 0 → nd.parentNext = some nx → PopBurn [d, w] nd.start.state nx.start.state →
      nx.start.context = nd.start.context → SFunc.RunPrefix c nx g endN → SpineAll Φ nx) :
    SpineAll Φ nd := by
  cases hs with
  | cut _ hpn => exact SpineAll.last hpn here
  | zero d _ hpn pb hs' => exact SpineAll.cons hpn here (kz _ d hpn pb (parentNext_context hpn).1 hs')
  | succ d w hw _ hpn pb hs' =>
    exact SpineAll.cons hpn here (knz _ d w hw hpn pb (parentNext_context hpn).1 hs')

/-- A conditional jump to a checked entry: both ways on. -/
theorem SpineAll.branchTo {idx : Nat} (hs : SFunc.RunPrefix c nd (.branchTo f idx) endN) (here : Φ nd)
    (kz : ∀ nx d, nd.parentNext = some nx → PopBurn [d, 0] nd.start.state nx.start.state →
      nx.start.context = nd.start.context → SFunc.RunPrefix c nx f endN → SpineAll Φ nx)
    (knz : ∀ nx g d w, w ≠ 0 → c.prog[idx]? = some g → nd.parentNext = some nx →
      PopBurn [d, w] nd.start.state nx.start.state → nx.start.context = nd.start.context →
      SFunc.RunPrefix c nx g endN → SpineAll Φ nx) :
    SpineAll Φ nd := by
  cases hs with
  | cut _ hpn => exact SpineAll.last hpn here
  | toZero d _ hpn pb hs' => exact SpineAll.cons hpn here (kz _ d hpn pb (parentNext_context hpn).1 hs')
  | toSucc d w hw hg _ hpn pb hs' =>
    exact SpineAll.cons hpn here (knz _ _ d w hw hg hpn pb (parentNext_context hpn).1 hs')

/-- A jump into a checked entry. -/
theorem SpineAll.jump {idx : Nat} (hs : SFunc.RunPrefix c nd (.jump idx) endN) (here : Φ nd)
    (k : ∀ nx g d, c.prog[idx]? = some g → nd.parentNext = some nx →
      PopBurn [d] nd.start.state nx.start.state → nx.start.context = nd.start.context →
      SFunc.RunPrefix c nx g endN → SpineAll Φ nx) :
    SpineAll Φ nd := by
  cases hs with
  | cut _ hpn => exact SpineAll.last hpn here
  | jump d hg _ hpn pb hs' => exact SpineAll.cons hpn here (k _ _ d hg hpn pb (parentNext_context hpn).1 hs')

/-- A call of a checked entry: the callee's run from its entry node, which either stops in the
callee or returns to the caller at `mid`, where the caller's tree goes on. -/
theorem SpineAll.callNext {idx : Nat} (hs : SFunc.RunPrefix c nd (.callNext idx f) endN) (here : Φ nd)
    (halts : ∀ nx g d, c.prog[idx]? = some g → nd.parentNext = some nx →
      PopBurn [d] nd.start.state nx.start.state → SFunc.RunPrefix c nx g none → SpineAll Φ nx)
    (returns : ∀ nx mid g d, c.prog[idx]? = some g → nd.parentNext = some nx →
      PopBurn [d] nd.start.state nx.start.state → SFunc.RunPrefix c nx g (some mid) →
      mid.start.context = nd.start.context → SFunc.RunPrefix c mid f endN → SpineAll Φ nx) :
    SpineAll Φ nd := by
  cases hs with
  | cut _ hpn => exact SpineAll.last hpn here
  | callHalt d hg _ hpn pb hs' => exact SpineAll.cons hpn here (halts _ _ d hg hpn pb hs')
  | callRet d _ hg _ hpn pb sub _ cont =>
    exact SpineAll.cons hpn here
      (returns _ _ _ d hg hpn pb sub (sub.end_context.1.trans (parentNext_context hpn).1) cont)

/-- A halting leaf. -/
theorem SpineAll.halt {l : HaltOp} (hs : SFunc.RunPrefix c nd (.last l) endN) (here : Φ nd) :
    SpineAll Φ nd := by
  cases hs with
  | cut _ hpn => exact SpineAll.last hpn here
  | last _ _ hpn _ => exact SpineAll.last hpn here

/-- A function's return: the walk goes on at the return node. -/
theorem SpineAll.ret (hs : SFunc.RunPrefix c nd .ret endN) (here : Φ nd)
    (k : ∀ mid, endN = some mid → nd.parentNext = some mid → SpineAll Φ mid) : SpineAll Φ nd := by
  cases hs with
  | cut _ hpn => exact SpineAll.last hpn here
  | ret _ _ hpn _ => exact SpineAll.cons hpn here (k _ rfl hpn)

end

/-! ### Regions whose operations are admitted -/

/-- Checks `ok` at every position of `f` and, through calls and jumps, that the entries it reaches
are in `mask`. -/
def SFunc.opsOk (ok : Option Op → Bool) (mask : List Bool) : SFunc → Bool
  | .next n f => ok (some (.next n)) && f.opsOk ok mask
  | .pcAt _ f => ok (some (.next (.plain .pc))) && f.opsOk ok mask
  | .dest f => ok (some (.jump .jumpdest)) && f.opsOk ok mask
  | .branch f g => ok (some (.jump .jumpi)) && (f.opsOk ok mask && g.opsOk ok mask)
  | .branchTo f k => ok (some (.jump .jumpi)) && (f.opsOk ok mask && mask.getD k false)
  | .jump k => ok (some (.jump .jump)) && mask.getD k false
  | .callNext k f => ok (some (.jump .jump)) && (mask.getD k false && f.opsOk ok mask)
  | .last l => ok (some (.halt l))
  | .ret => ok (some (.jump .jump))
  | .undefined => ok none

/-- Checks that `mask` marks entries closed under calls and jumps whose trees `ok` admits. -/
def entriesOpsOk (ok : Option Op → Bool) (fs : List SFunc) (mask : List Bool) : Bool :=
  mask.length == fs.length &&
    (List.range fs.length).all fun k =>
      !mask.getD k false || (fs[k]?.elim false (SFunc.opsOk ok mask))

theorem entry_opsOk {ok : Option Op → Bool} {fs : List SFunc} {mask : List Bool} {k : Nat} {g : SFunc}
    (hent : entriesOpsOk ok fs mask = true) (hmk : mask.getD k false = true)
    (hg : fs[k]? = some g) : g.opsOk ok mask = true := by
  unfold entriesOpsOk at hent
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at hent
  have hk : k < fs.length := (List.getElem?_eq_some_iff.mp hg).1
  rcases hent.2 k hk with hfalse | hok
  · rw [hmk] at hfalse; cases hfalse
  · simp only [hg, Option.elim_some] at hok
    exact hok

/-- A checked tree's first operation is admitted. -/
theorem SFunc.opsOk_head {ok : Option Op → Bool} {mask : List Bool} {f : SFunc}
    (hf : f.opsOk ok mask = true) : ok f.headOp = true := by
  cases f <;> simp only [SFunc.opsOk, SFunc.headOp, Bool.and_eq_true] at hf ⊢ <;>
    first | exact hf | exact hf.1

section

variable {c : Cert} {ok : Option Op → Bool} {mask : List Bool} {inv Φ : Frame.Run.Node → Prop}

private theorem ok_of_hop {ok : Option Op → Bool} {o o' : Option Op} (hop : o = o') (h : ok o' = true) :
    ok o = true := by
  rw [hop]; exact h

/-- **A region whose operations `ok` admits** satisfies `Φ` at every node: `inv` holds at its entry,
passes along each step from a node whose operation `ok` admits, and gives `Φ` there. At the
region's return (`endN`) the caller's walk goes on. -/
theorem SFunc.RunPrefix.spineAll_of_tree (hent : entriesOpsOk ok c.prog mask = true)
    (here : ∀ x, inv x → ok (x.start.context.code.getOp x.start.pc) = true → Φ x)
    (step : ∀ x y, inv x → ok (x.start.context.code.getOp x.start.pc) = true →
      x.parentNext = some y → inv y)
    {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    (hs : SFunc.RunPrefix c nd f endN) (hf : f.opsOk ok mask = true) (h0 : inv nd)
    (hend : ∀ mid, endN = some mid → inv mid → SpineAll Φ mid) : SpineAll Φ nd := by
  induction hs with
  | zero _ hop hpn _ _ ih =>
    simp only [SFunc.opsOk, Bool.and_eq_true] at hf
    have ok0 := ok_of_hop hop hf.1
    exact SpineAll.cons hpn (here _ h0 ok0) (ih hf.2.1 (step _ _ h0 ok0 hpn) hend)
  | succ _ _ _ hop hpn _ _ ih =>
    simp only [SFunc.opsOk, Bool.and_eq_true] at hf
    have ok0 := ok_of_hop hop hf.1
    exact SpineAll.cons hpn (here _ h0 ok0) (ih hf.2.2 (step _ _ h0 ok0 hpn) hend)
  | toZero _ hop hpn _ _ ih =>
    simp only [SFunc.opsOk, Bool.and_eq_true] at hf
    have ok0 := ok_of_hop hop hf.1
    exact SpineAll.cons hpn (here _ h0 ok0) (ih hf.2.1 (step _ _ h0 ok0 hpn) hend)
  | toSucc _ _ _ hg hop hpn _ _ ih =>
    simp only [SFunc.opsOk, Bool.and_eq_true] at hf
    have ok0 := ok_of_hop hop hf.1
    exact SpineAll.cons hpn (here _ h0 ok0)
      (ih (entry_opsOk hent hf.2.2 hg) (step _ _ h0 ok0 hpn) hend)
  | last hop _ hpn _ =>
    simp only [SFunc.opsOk] at hf
    exact SpineAll.last hpn (here _ h0 (ok_of_hop hop hf))
  | next hop _ hpn _ _ ih =>
    simp only [SFunc.opsOk, Bool.and_eq_true] at hf
    have ok0 := ok_of_hop hop hf.1
    exact SpineAll.cons hpn (here _ h0 ok0) (ih hf.2 (step _ _ h0 ok0 hpn) hend)
  | dest hop hpn _ _ ih =>
    simp only [SFunc.opsOk, Bool.and_eq_true] at hf
    have ok0 := ok_of_hop hop hf.1
    exact SpineAll.cons hpn (here _ h0 ok0) (ih hf.2 (step _ _ h0 ok0 hpn) hend)
  | jump _ hg hop hpn _ _ ih =>
    simp only [SFunc.opsOk, Bool.and_eq_true] at hf
    have ok0 := ok_of_hop hop hf.1
    exact SpineAll.cons hpn (here _ h0 ok0)
      (ih (entry_opsOk hent hf.2 hg) (step _ _ h0 ok0 hpn) hend)
  | ret _ hop hpn _ =>
    simp only [SFunc.opsOk] at hf
    have ok0 := ok_of_hop hop hf
    exact SpineAll.cons hpn (here _ h0 ok0) (hend _ rfl (step _ _ h0 ok0 hpn))
  | callHalt _ hg hop hpn _ _ ih =>
    simp only [SFunc.opsOk, Bool.and_eq_true] at hf
    have ok0 := ok_of_hop hop hf.1
    exact SpineAll.cons hpn (here _ h0 ok0)
      (ih (entry_opsOk hent hf.2.1 hg) (step _ _ h0 ok0 hpn) (fun _ h => by cases h))
  | callRet _ _ hg hop hpn _ _ _ _ ih1 ih2 =>
    simp only [SFunc.opsOk, Bool.and_eq_true] at hf
    have ok0 := ok_of_hop hop hf.1
    exact SpineAll.cons hpn (here _ h0 ok0) (ih1 (entry_opsOk hent hf.2.1 hg) (step _ _ h0 ok0 hpn)
      (fun _ h hmid => by cases Option.some.inj h; exact ih2 hf.2.2 hmid hend))
  | pcAt hop _ hpn _ _ _ ih =>
    simp only [SFunc.opsOk, Bool.and_eq_true] at hf
    have ok0 := ok_of_hop hop hf.1
    exact SpineAll.cons hpn (here _ h0 ok0) (ih hf.2 (step _ _ h0 ok0 hpn) hend)
  | cut hop hpn => exact SpineAll.last hpn (here _ h0 (ok_of_hop hop (SFunc.opsOk_head hf)))

end

end Blanc.Lift

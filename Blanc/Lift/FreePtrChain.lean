import Blanc.Lift.FreePtr
import Lean.Elab.Tactic.ElabTerm

/-! Range assembly of an annotated certificate check from range decisions
(contract-neutral).

Generic over the per-entry check: a long certificate's annotated check (`fpCert`) is decided one
contiguous range of entries at a time
(`chainRange`, one kernel `decide` each, generated in split modules), and `chainFrom_range` chains
the ranges over the tails `(c.zip ann).drop k`. -/

namespace Blanc.Lift

/-- Every entry from `k` on passes `chk` under its annotation. -/
def chainFrom {α β : Type} (chk : α → β → Bool) (c : List α) (ann : List β) (k : Nat) : Bool :=
  ((c.zip ann).drop k).all fun p => chk p.1 p.2

/-- The entries `k .. k + n - 1` (those that exist) pass `chk` under their annotations. -/
def chainRange {α β : Type} (chk : α → β → Bool) (c : List α) (ann : List β) (k n : Nat) :
    Bool :=
  (((c.zip ann).drop k).take n).all fun p => chk p.1 p.2

/-- One link of the chain: a range and the tail after it give the tail from its start. -/
theorem chainFrom_range {α β : Type} {chk : α → β → Bool} {c : List α} {ann : List β}
    (k n : Nat) (h : chainRange chk c ann k n = true)
    (hrest : chainFrom chk c ann (k + n) = true) : chainFrom chk c ann k = true := by
  unfold chainRange at h
  unfold chainFrom at hrest ⊢
  rw [← List.take_append_drop n ((c.zip ann).drop k), List.all_append, h, List.drop_drop, hrest]
  rfl

/-- The chain's end: past the last entry nothing is left to check. -/
theorem chainFrom_of_le {α β : Type} {chk : α → β → Bool} {c : List α} {ann : List β} {k : Nat}
    (h : c.length ≤ k) : chainFrom chk c ann k = true := by
  unfold chainFrom
  rw [List.drop_eq_nil_of_le
    (by simp only [List.length_zip]; exact Nat.le_trans (Nat.min_le_left _ _) h)]
  rfl

end Blanc.Lift

namespace Blanc.Lift.FreePtr

open Jaune

/-- The free-pointer walk of one certificate entry under its annotation. -/
def fpChk (bounds : StorageBounds) (c : Cert) (ann : List Ann) (p : Entry × SFunc) (A : Ann) : Bool :=
  fpNode bounds c.entries ann A.ret p.1.frame A.entry p.2

/-- Every entry from `k` on passes: the third conjunct of `fpCert c ann` at `k = 0`. -/
def fpFrom (c : Cert) (ann : List Ann) (k : Nat)
    (bounds : StorageBounds := []) : Bool := chainFrom (fpChk bounds c ann) c ann k

/-- The entries `k .. k + n - 1` pass the free-pointer walk: one generated kernel decision. -/
def fpRange (c : Cert) (ann : List Ann) (k n : Nat)
    (bounds : StorageBounds := []) : Bool := chainRange (fpChk bounds c ann) c ann k n

/-- One link of the chain. -/
theorem fpFrom_range {c : Cert} {ann : List Ann} {bounds : StorageBounds} (k n : Nat) (h : fpRange c ann k n bounds = true)
    (hrest : fpFrom c ann (k + n) bounds = true) : fpFrom c ann k bounds = true :=
  chainFrom_range k n h hrest

/-- The chain's end: past the last entry nothing is left to check. -/
theorem fpFrom_of_le {c : Cert} {ann : List Ann} {bounds : StorageBounds} {k : Nat} (h : c.length ≤ k) :
    fpFrom c ann k bounds = true :=
  chainFrom_of_le h

/-- Assemble `fpCert` from its head conditions and the chain. -/
theorem fpCert_of_fpFrom {c : Cert} {ann : List Ann} {bounds : StorageBounds}
    (hhead : (ann.length == c.length && (ann[0]?.map Ann.entry) == some FSt.init) = true)
    (h : fpFrom c ann 0 bounds = true) : fpCert c ann bounds = true := by
  unfold fpCert
  unfold fpFrom chainFrom at h
  rw [List.drop_zero] at h
  rw [hhead]
  exact h

end Blanc.Lift.FreePtr

namespace Blanc.Lift.FreePtr

/-- The state and remaining tree at a boundary of a free-pointer check. -/
structure CheckCursor where
  frame : List AVal
  state : FSt
  tree : SFunc

def CheckCursor.check (bounds : StorageBounds) (es : List Entry) (ann : List Ann) (R : FSt)
    (q : CheckCursor) : Bool :=
  fpNode bounds es ann R q.frame q.state q.tree

/-- The return summary and initial cursor of the selected annotated entry.
A range of length one is empty when the entry or annotation is absent. -/
def checkStart (c : Cert) (ann : List Ann) (k : Nat) : FSt × CheckCursor :=
  match ((c.zip ann).drop k).head? with
  | some (p, A) => (A.ret, ⟨p.1.frame, A.entry, p.2⟩)
  | none => (FSt.init, ⟨[], FSt.init, .undefined⟩)

theorem fpRange_one_of_cursor {c : Cert} {ann : List Ann} {bounds : StorageBounds} {k : Nat}
    (h : (checkStart c ann k).2.check bounds c.entries ann (checkStart c ann k).1 = true) :
    fpRange c ann k 1 bounds = true := by
  unfold checkStart at h
  unfold fpRange chainRange
  cases cut : ((c.zip ann).drop k) with
  | nil => rfl
  | cons p ps =>
    obtain ⟨⟨e, t⟩, A⟩ := p
    simpa only [cut, List.head?_cons, List.take_succ_cons, List.take_zero, List.all_cons,
      List.all_nil, Bool.and_true, CheckCursor.check, fpChk] using h

/-- Follow the first continuation, selecting the second arm instead when requested. The block
equation checks the selected suffix against the actual tree, including at joins. -/
def checkChild (second : Bool) : SFunc → SFunc
  | .branch f g => if second then g else f
  | .next _ f | .dest f | .branchTo f _ | .callNext _ f => f
  | t => t

/-- Advance through `n` first continuations of the actual tree. -/
def checkDrop : Nat → SFunc → SFunc
  | 0, t => t
  | n + 1, t => checkDrop n (checkChild false t)

/-- Check one layer and expose the remaining cursors. Every terminal case is decided by
`fpNode` itself. A branch emits both arms; a non-returning call emits no continuation. -/
private def checkHead (bounds : StorageBounds) (es : List Entry) (ann : List Ann) (R : FSt) :
    CheckCursor → Option (List CheckCursor)
  | ⟨a, σ, .next n f⟩ =>
    match absNext n a, fstep n σ bounds with
    | some a', some σ' => some [⟨a', σ', f⟩]
    | _, _ => none
  | ⟨a, σ, .dest f⟩ => some [⟨a, σ, f⟩]
  | ⟨a, σ, .branch f g⟩ =>
    match a, σ.kv with
    | _ :: _ :: a', _ :: c :: kv =>
      some [⟨a', refine σ c kv true, f⟩, ⟨a', refine σ c kv false, g⟩]
    | _, _ => none
  | ⟨a, σ, .branchTo f k⟩ =>
    match a, σ.kv, es[k]?, ann[k]? with
    | _ :: _ :: a', _ :: c :: kv, some e, some A =>
      bif gotoCompat a' e.frame && compat (refine σ c kv false) A.entry && A.ret == R then
        some [⟨a', refine σ c kv true, f⟩]
      else none
    | _, _, _, _ => none
  | ⟨a, σ, .callNext k f⟩ =>
    match a, σ.kv, es[k]?, ann[k]? with
    | .const _ :: a', _ :: kv, some e, some A =>
      bif compat (popped σ (kv.take e.frame.length)) A.entry && decide (A.ret.kv.length = e.rets) then
        match e.frame.findIdx? (· == .ret) with
        | some i =>
          match a'[i]? with
          | some (.const _) =>
            some [⟨List.replicate e.rets .unk ++ a'.drop e.frame.length,
              resume σ (kv.drop e.frame.length) A.ret, f⟩]
          | _ => none
        | none => some []
      else none
    | _, _, _, _ => none
  | q => bif q.check bounds es ann R then some [] else none

private theorem checkTerminal_correct (verify : CheckCursor → Bool) (b : Bool) :
    ((bif b then some ([] : List CheckCursor) else none).map (·.all verify)).getD false = b := by
  cases b <;> rfl

private theorem checkHead_correct (bounds : StorageBounds) (es : List Entry) (ann : List Ann)
    (R : FSt) (q : CheckCursor) :
    ((checkHead bounds es ann R q).map (·.all (CheckCursor.check bounds es ann R))).getD false =
      q.check bounds es ann R := by
  obtain ⟨a, σ, t⟩ := q
  cases t <;> simp only [checkHead, CheckCursor.check]
  case branch f g =>
    rw [fpNode.eq_def]
    dsimp only
    cases a with
    | nil => rfl
    | cons x a =>
      cases a with
      | nil => rfl
      | cons y a =>
        generalize σ.kv = kv
        cases kv with
        | nil => rfl
        | cons z kv =>
          cases kv with
          | nil => rfl
          | cons cond kv =>
            simp only [Option.map_some, Option.getD_some, List.all_cons, List.all_nil,
              Bool.and_true, CheckCursor.check]
  case branchTo f k =>
    rw [fpNode.eq_def]
    dsimp only
    cases a with
    | nil => rfl
    | cons x a =>
      cases a with
      | nil => rfl
      | cons y a =>
        generalize σ.kv = kv
        cases kv with
        | nil => rfl
        | cons z kv =>
          cases kv with
          | nil => rfl
          | cons cond kv =>
            cases es[k]? with
            | none => rfl
            | some e =>
              cases ann[k]? with
              | none => rfl
              | some A =>
                have reorder (x y z w : Bool) :
                    (x && y && z && w) = ((x && z && w) && y) := by
                  simp only [Bool.and_left_comm, Bool.and_comm]
                dsimp only
                rw [reorder]
                cases gotoCompat a e.frame && compat (refine σ cond kv false) A.entry &&
                    A.ret == R <;> simp only [Bool.false_and, Bool.true_and, Bool.cond_false,
                    Bool.cond_true, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none,
                    List.all_cons, List.all_nil, Bool.and_true, CheckCursor.check]
  case next =>
    rw [fpNode.eq_def]
    dsimp only
    cases absNext _ a <;> cases fstep _ σ bounds <;> simp only [Option.map_none, Option.getD_none,
      Option.map_some, Option.getD_some, List.all_cons, List.all_nil, Bool.and_true, CheckCursor.check]
  case dest =>
    simp only [Option.map_some, Option.getD_some, List.all_cons, List.all_nil, Bool.and_true,
      CheckCursor.check, fpNode]
  case callNext k f =>
    rw [fpNode.eq_def]
    dsimp only
    cases a with
    | nil => rfl
    | cons x a =>
      cases x with
      | unk | ret | nonzero => rfl
      | const x =>
        generalize σ.kv = kv
        cases kv with
        | nil => rfl
        | cons y kv =>
          cases es[k]? with
          | none => rfl
          | some e =>
            cases ann[k]? with
            | none => rfl
            | some A =>
              dsimp only
              cases compat (popped σ (kv.take e.frame.length)) A.entry &&
                  decide (A.ret.kv.length = e.rets)
              · rfl
              · simp only [Bool.cond_true, Bool.true_and]
                cases e.frame.findIdx? (· == .ret) with
                | none => rfl
                | some i =>
                  dsimp only
                  cases a[i]? with
                  | none => rfl
                  | some av =>
                    cases av <;> simp only [Option.map_some, Option.getD_some, Option.map_none,
                      Option.getD_none, List.all_cons, List.all_nil, Bool.and_true,
                      CheckCursor.check]
  all_goals
    exact checkTerminal_correct _ _

/-- Run at most the given number of layers, stopping at a fork or terminal. Each returned
cursor is checked separately, starting from the literal state verified at the boundary. -/
def checkBlock (bounds : StorageBounds) (es : List Entry) (ann : List Ann) (R : FSt) :
    Nat → CheckCursor → Option (List CheckCursor)
  | 0, q => some [q]
  | n + 1, q =>
    match checkHead bounds es ann R q with
    | some [next] => checkBlock bounds es ann R n next
    | rest => rest

private theorem checkBlock_correct (bounds : StorageBounds) (es : List Entry) (ann : List Ann)
    (R : FSt) (n : Nat) (q : CheckCursor) :
    ((checkBlock bounds es ann R n q).map (·.all (CheckCursor.check bounds es ann R))).getD
      false = q.check bounds es ann R := by
  induction n generalizing q with
  | zero =>
    simp only [checkBlock, Option.map_some, Option.getD_some, List.all_cons, List.all_nil,
      Bool.and_true]
  | succ n ih =>
    rw [← checkHead_correct bounds es ann R q, checkBlock]
    cases checkHead bounds es ann R q with
    | none => rfl
    | some rest =>
      cases rest with
      | nil => rfl
      | cons next tail =>
        cases tail with
        | nil =>
          simpa only [Option.map_some, Option.getD_some, List.all_cons,
            List.all_nil, Bool.and_true] using ih next
        | cons _ _ => rfl

/-- Assemble a certified block with proofs of all of its remaining cursors. -/
theorem CheckCursor.of_block {bounds : StorageBounds} {es : List Entry} {ann : List Ann} {R : FSt}
    {n : Nat} {q : CheckCursor} {rest : List CheckCursor}
    (block : checkBlock bounds es ann R n q = some rest)
    (tail : rest.all (CheckCursor.check bounds es ann R) = true) :
    q.check bounds es ann R = true := by
  rw [← checkBlock_correct bounds es ann R n q, block]
  exact tail

end Blanc.Lift.FreePtr


open Lean Meta Elab Tactic in
/-- Check a closed block equality by reflexivity in the kernel. Defer the conversion to the
kernel rather than asking the elaborator to normalize both sides first. -/
elab "kernel_rfl" : tactic => closeMainGoalUsing `kernel_rfl fun type _ => do
  let type ← instantiateMVars type
  let some (α, lhs, _) := type.eq? | throwError "kernel_rfl: the goal is not an equality"
  let u ← getLevel α
  let pf := mkApp2 (mkConst ``Eq.refl [u]) α lhs
  let levelsInType := (collectLevelParams {} type).params
  let lemmaLevels := (← Term.getLevelNames).reverse.filter levelsInType.contains
  let name ← withOptions (Elab.async.set · false) do
    mkAuxLemma lemmaLevels type pf
  return mkConst name (lemmaLevels.map .param)

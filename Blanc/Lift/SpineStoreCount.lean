import Blanc.Lift.Store
import Blanc.Lift.SpinePrefixRun

/-! Bound selected next instructions on a certified frame spine. -/

namespace Blanc.Lift

open Jaune

/-- Boolean test for a successful in-frame `SSTORE`. -/
def isSStore (n : Frame.Run.Node) : Bool :=
  match n.start.getOp, n.head with
  | some (.next (.plain .sstore)), .next .. => true
  | _, _ => false

theorem isSStore_iff {n : Frame.Run.Node} : isSStore n = true ↔ IsSStoreNode n := by
  constructor
  · intro seen
    unfold isSStore at seen
    split at seen
    · exact ⟨by assumption, _, _, by assumption⟩
    · cases seen
  · rintro ⟨op, pc, s, head⟩
    change n.start.getOp = _ at op
    rw [isSStore, op, head]

private theorem cut_to_spine {c : Cert} {r : Frame.Running} {e : Frame.Exit} {f : SFunc}
    (t : Frame.Run r (.exit (.ok e))) (stops : Stops e)
    (op : r.getOp = f.headOp) (last : (Frame.Run.Node.mk r (.ok e) t).parentNext = none) :
    SFunc.RunSpine c ⟨r, .ok e, t⟩ f none := by
  have nextImpossible {n : NextOp} (hop : r.getOp = some (.next n)) : False := by
    obtain ⟨_, _, _, _, _, next⟩ := run_of_nextOp stops t (step_of_next hop)
    rw [last] at next
    cases next
  have jumpImpossible {j : JumpOp} (hop : r.getOp = some (.jump j)) : False := by
    obtain ⟨_, _, _, _, next⟩ := run_of_jump stops t (step_of_jumpOp hop)
    rw [last] at next
    cases next
  cases f <;> simp only [SFunc.headOp] at op
  case last =>
    obtain ⟨result, _⟩ := run_of_halt t (step_of_halt op)
    exact .last op result last rfl
  case undefined => exact (run_not_undefined stops t (step_of_getOp_none op)).elim
  all_goals
    exfalso
    first | exact nextImpossible op | exact jumpImpossible op

/-- A frame prefix whose raw result stops can be read as a spine run. -/
theorem SFunc.RunPrefix.toSpine_of_stops {c : Cert} {n : Frame.Run.Node} {f : SFunc}
    {ending : Option Frame.Run.Node} (run : SFunc.RunPrefix c n f ending) {e : Frame.Exit}
    (out : n.exit = .ok e) (stops : Stops e) : SFunc.RunSpine c n f ending := by
  induction run with
  | zero d op next burn _ ih =>
    exact .zero d op next burn (ih ((parentNext_context next).2.trans out))
  | succ d w nz op next burn _ ih =>
    exact .succ d w nz op next burn (ih ((parentNext_context next).2.trans out))
  | toZero d op next burn _ ih =>
    exact .toZero d op next burn (ih ((parentNext_context next).2.trans out))
  | toSucc d w nz loaded op next burn _ ih =>
    exact .toSucc d w nz loaded op next burn (ih ((parentNext_context next).2.trans out))
  | last op result last same => exact .last op result last same
  | next op step next ran _ ih =>
    exact .next op step next ran (ih ((parentNext_context next).2.trans out))
  | dest op next burn _ ih => exact .dest op next burn (ih ((parentNext_context next).2.trans out))
  | jump d loaded op next burn _ ih =>
    exact .jump d loaded op next burn (ih ((parentNext_context next).2.trans out))
  | ret d op next burn => exact .ret d op next burn
  | callHalt d loaded op next burn _ ih =>
    exact .callHalt d loaded op next burn (ih ((parentNext_context next).2.trans out))
  | callRet d entry loaded op next burn called stack _ ihCall ihRet =>
    have inner := (parentNext_context next).2.trans out
    exact .callRet d entry loaded op next burn (ihCall inner) stack
      (ihRet (called.end_context.2.trans inner))
  | pcAt op step next ran pc _ ih =>
    exact .pcAt op step next ran pc (ih ((parentNext_context next).2.trans out))
  | @cut n f op last =>
    rcases n with ⟨r, raw, t⟩
    cases out
    exact cut_to_spine t stops op last

theorem SFunc.RunPrefix.toSpine_of_rawFinished {c : Cert} {n : Frame.Run.Node} {f : SFunc}
    {ending : Option Frame.Run.Node} (run : SFunc.RunPrefix c n f ending)
    (finished : Frame.rawFinished n.exit = true) : SFunc.RunSpine c n f ending := by
  rcases raw : n.exit with fault | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
  · rw [raw] at finished; cases finished
  · exact run.toSpine_of_stops raw trivial
  · rw [raw] at finished; cases finished
  · rw [raw] at finished; cases finished

private def combineStoreBound (f : Nat → Nat → Nat) (a b : Option Nat) : Option Nat :=
  a.bind (fun n => b.map (f n))

private theorem combineStoreBound_some {f : Nat → Nat → Nat} {a b : Option Nat} {n : Nat}
    (h : combineStoreBound f a b = some n) :
    ∃ x y, a = some x ∧ b = some y ∧ n = f x y := by
  cases a with
  | none => cases h
  | some x =>
    cases b with
    | none => cases h
    | some y => exact ⟨x, y, rfl, rfl, (Option.some.inj h).symm⟩

/-- Count marked store instructions on a tree, taking the maximum at branches and adding the
callee's bound at an internal call. A missing entry bound propagates through its callers. -/
def SFunc.storeCountBound (mark : NextOp → SFunc → Bool) (budgets : Nat → Option Nat) :
    SFunc → Option Nat
  | .branch a b => combineStoreBound max (a.storeCountBound mark budgets) (b.storeCountBound mark budgets)
  | .branchTo a i => combineStoreBound max (a.storeCountBound mark budgets) (budgets i)
  | .callNext i a => combineStoreBound (· + ·) (budgets i) (a.storeCountBound mark budgets)
  | .jump i => budgets i
  | .next op a => (a.storeCountBound mark budgets).map (fun n => n + if mark op a then 1 else 0)
  | .dest a | .pcAt _ a => a.storeCountBound mark budgets
  | .last _ | .ret | .undefined => some 0

/-- Every entry with an assigned bound has a checked body and respects the bound. -/
def StoreCountBounds (c : Cert) (mark : NextOp → SFunc → Bool) (budgets : Nat → Option Nat) : Prop :=
  ∀ i k, budgets i = some k → ∀ g, c.prog[i]? = some g →
    ∃ j, g.storeCountBound mark budgets = some j ∧ j ≤ k

/-- Check the bound of every entry that is used by the count certificate. -/
def checkStoreCountBounds (c : Cert) (mark : NextOp → SFunc → Bool) (budgets : Nat → Option Nat) : Bool :=
  (List.range c.prog.length).all fun i =>
    match budgets i with
    | none => true
    | some k =>
      match c.prog[i]?.bind (SFunc.storeCountBound mark budgets) with
      | none => false
      | some j => decide (j ≤ k)

theorem StoreCountBounds.of_check {c : Cert} {mark : NextOp → SFunc → Bool} {budgets : Nat → Option Nat}
    (ok : checkStoreCountBounds c mark budgets = true) : StoreCountBounds c mark budgets := by
  intro i k assigned g loaded
  have inside : i ∈ List.range c.prog.length :=
    List.mem_range.mpr (List.getElem?_eq_some_iff.mp loaded).1
  have check := List.all_eq_true.mp ok i inside
  change (match budgets i with
    | none => true
    | some k => match c.prog[i]?.bind (SFunc.storeCountBound mark budgets) with
      | none => false
      | some j => decide (j ≤ k)) = true at check
  rw [assigned, loaded] at check
  simp only [Option.bind_some] at check
  cases computed : g.storeCountBound mark budgets with
  | none => rw [computed] at check; cases check
  | some j =>
    rw [computed] at check
    exact ⟨j, rfl, of_decide_eq_true check⟩

private def spineStoreCount (p : Frame.Run.Node → Bool) (n : Frame.Run.Node) : Nat :=
  (Frame.Run.spine n.run).countP p

private def afterStoreCount (p : Frame.Run.Node → Bool) : Option Frame.Run.Node → Nat
  | some n => spineStoreCount p n
  | none => 0

private theorem count_of_parentNext {p : Frame.Run.Node → Bool} {n u : Frame.Run.Node}
    (next : n.parentNext = some u) :
    spineStoreCount p n = spineStoreCount p u + (if p n then 1 else 0) := by
  unfold spineStoreCount
  rw [spine_of_parentNext_some next]
  exact List.countP_cons

/-- A verified tree bound covers the counted next instructions up to an internal return.
The marking proof sees the executed instruction and its tree tail. Exclude `PC`, whose
dedicated `SFunc.pcAt` constructor does not consult the marker. -/
theorem SFunc.RunSpine.count_next_le {c : Cert} {mark : NextOp → SFunc → Bool}
    {budgets : Nat → Option Nat} (entries : StoreCountBounds c mark budgets)
    {p : Frame.Run.Node → Bool}
    (isNext : ∀ n, p n = true → ∃ op : NextOp, op ≠ .plain .pc ∧
      n.start.context.code.getOp n.start.pc = some (.next op))
    (markNext : ∀ {n u op tail ending}, p n = true → n.parentNext = some u →
      SFunc.RunSpine c n (.next op tail) ending → mark op tail = true)
    {nd : Frame.Run.Node} {f : SFunc} {ending : Option Frame.Run.Node}
    (run : SFunc.RunSpine c nd f ending) {k : Nat} (bound : f.storeCountBound mark budgets = some k) :
    spineStoreCount p nd ≤ k + afterStoreCount p ending := by
  have jumpCount {n u : Frame.Run.Node} {j : JumpOp}
      (op : n.start.context.code.getOp n.start.pc = some (.jump j)) (next : n.parentNext = some u) :
      spineStoreCount p n = spineStoreCount p u := by
    have no : p n = false := Bool.eq_false_iff.mpr fun yes => by
      obtain ⟨_, _, hop⟩ := isNext n yes
      have bad := hop.symm.trans op
      cases bad
    rw [count_of_parentNext next, no]
    rfl
  induction run generalizing k with
  | zero _ op next _ _ ih =>
    obtain ⟨a, b, left, _, rfl⟩ := combineStoreBound_some bound
    rw [jumpCount op next]
    exact le_trans (ih left) (Nat.add_le_add_right (Nat.le_max_left _ _) _)
  | succ _ _ _ op next _ _ ih =>
    obtain ⟨a, b, _, right, rfl⟩ := combineStoreBound_some bound
    rw [jumpCount op next]
    exact le_trans (ih right) (Nat.add_le_add_right (Nat.le_max_right _ _) _)
  | toZero _ op next _ _ ih =>
    obtain ⟨a, b, left, _, rfl⟩ := combineStoreBound_some bound
    rw [jumpCount op next]
    exact le_trans (ih left) (Nat.add_le_add_right (Nat.le_max_left _ _) _)
  | toSucc _ _ _ loaded op next _ _ ih =>
    obtain ⟨a, b, _, right, rfl⟩ := combineStoreBound_some bound
    obtain ⟨j, checked, le⟩ := entries _ b right _ loaded
    rw [jumpCount op next]
    exact le_trans (ih checked) (Nat.add_le_add_right (le_trans le (Nat.le_max_right _ _)) _)
  | @last n l e op _ terminal _ =>
    have no : p n = false := Bool.eq_false_iff.mpr fun yes => by
      obtain ⟨_, _, hop⟩ := isNext n yes
      have bad := hop.symm.trans op
      cases bad
    unfold spineStoreCount
    rw [spine_of_parentNext_none terminal]
    simp only [List.countP_singleton, no, Bool.false_eq_true, ite_false, Nat.zero_le]
  | @next n u op tail ending atOp hRun next step tailRun ih =>
    have source : (tail.storeCountBound mark budgets).map (fun n => n + if mark op tail then 1 else 0) = some k :=
      bound
    cases result : tail.storeCountBound mark budgets with
    | none => rw [result] at source; cases source
    | some j =>
      rw [result, Option.map_some, Option.some.injEq] at source
      have after := ih result
      rw [count_of_parentNext next, ← source]
      by_cases yes : p n = true
      · rw [yes, markNext yes next (.next atOp hRun next step tailRun)]
        simp only [ite_true]
        omega
      · rw [Bool.eq_false_iff.mpr yes]
        simp only [Bool.false_eq_true, ite_false]
        omega
  | dest op next _ _ ih =>
    rw [jumpCount op next]
    exact ih bound
  | @jump n u i g ending _ loaded op next _ _ ih =>
    obtain ⟨j, checked, le⟩ := entries i k bound g loaded
    rw [jumpCount op next]
    exact le_trans (ih checked) (Nat.add_le_add_right le _)
  | ret _ op next _ =>
    rw [jumpCount op next]
    exact Nat.le_add_left _ _
  | @callHalt n u i tail g _ loaded op next _ _ ih =>
    obtain ⟨a, b, left, _, rfl⟩ := combineStoreBound_some bound
    obtain ⟨j, checked, le⟩ := entries i a left g loaded
    rw [jumpCount op next]
    exact le_trans (ih checked) (Nat.add_le_add_right (le_trans le (Nat.le_add_right _ _)) _)
  | @callRet n u mid i e tail g ending _ _ loaded op next _ _ _ _ ihCall ihReturn =>
    obtain ⟨a, b, left, right, rfl⟩ := combineStoreBound_some bound
    obtain ⟨j, checked, le⟩ := entries i a left g loaded
    have call := ihCall checked
    have resume := ihReturn right
    change spineStoreCount p u ≤ j + spineStoreCount p mid at call
    rw [jumpCount op next]
    omega
  | @pcAt n u pc tail ending atOp _ next _ _ _ ih =>
    have no : p n = false := Bool.eq_false_iff.mpr fun yes => by
      obtain ⟨_, notPc, hop⟩ := isNext n yes
      exact notPc (Op.next.inj (Option.some.inj (hop.symm.trans atOp)))
    rw [count_of_parentNext next, no]
    exact ih bound

/-- The next-instruction count on a stopping frame has no remaining continuation. -/
theorem SFunc.RunSpine.count_next_le_of_stop {c : Cert} {mark : NextOp → SFunc → Bool}
    {budgets : Nat → Option Nat} (entries : StoreCountBounds c mark budgets)
    {p : Frame.Run.Node → Bool}
    (isNext : ∀ n, p n = true → ∃ op : NextOp, op ≠ .plain .pc ∧
      n.start.context.code.getOp n.start.pc = some (.next op))
    (markNext : ∀ {n u op tail ending}, p n = true → n.parentNext = some u →
      SFunc.RunSpine c n (.next op tail) ending → mark op tail = true)
    {nd : Frame.Run.Node} {f : SFunc} (run : SFunc.RunSpine c nd f none)
    {k : Nat} (bound : f.storeCountBound mark budgets = some k) :
    (Frame.Run.spine nd.run).countP p ≤ k := by
  simpa only [spineStoreCount, afterStoreCount, Nat.add_zero] using
    run.count_next_le entries isNext markNext bound

/-- The counted stores of a spine run are covered by its verified tree bound and the count
after an internal return. The marking proof sees the executed instruction and its tree tail. -/
theorem SFunc.RunSpine.count_stores_le {c : Cert} {mark : NextOp → SFunc → Bool}
    {budgets : Nat → Option Nat} (entries : StoreCountBounds c mark budgets)
    {p : Frame.Run.Node → Bool}
    (isStore : ∀ n, p n = true → n.start.context.code.getOp n.start.pc = some (.next (.plain .sstore)))
    (markNext : ∀ {n u op tail ending}, p n = true → n.parentNext = some u →
      SFunc.RunSpine c n (.next op tail) ending → mark op tail = true)
    {nd : Frame.Run.Node} {f : SFunc} {ending : Option Frame.Run.Node}
    (run : SFunc.RunSpine c nd f ending) {k : Nat} (bound : f.storeCountBound mark budgets = some k) :
    spineStoreCount p nd ≤ k + afterStoreCount p ending :=
  run.count_next_le entries (fun n yes => ⟨.plain .sstore, by decide, isStore n yes⟩) markNext bound

/-- The count on a stopping frame has no remaining continuation. -/
theorem SFunc.RunSpine.count_stores_le_of_stop {c : Cert} {mark : NextOp → SFunc → Bool}
    {budgets : Nat → Option Nat} (entries : StoreCountBounds c mark budgets)
    {p : Frame.Run.Node → Bool}
    (isStore : ∀ n, p n = true → n.start.context.code.getOp n.start.pc = some (.next (.plain .sstore)))
    (markNext : ∀ {n u op tail ending}, p n = true → n.parentNext = some u →
      SFunc.RunSpine c n (.next op tail) ending → mark op tail = true)
    {nd : Frame.Run.Node} {f : SFunc} (run : SFunc.RunSpine c nd f none)
    {k : Nat} (bound : f.storeCountBound mark budgets = some k) :
    (Frame.Run.spine nd.run).countP p ≤ k := by
  simpa only [spineStoreCount, afterStoreCount, Nat.add_zero] using
    run.count_stores_le entries isStore markNext bound

end Blanc.Lift

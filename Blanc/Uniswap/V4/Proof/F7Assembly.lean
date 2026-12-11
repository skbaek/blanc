import Blanc.Uniswap.V4.Proof.F7BeforeHook

/-!
# F7, assembled

`f7 : F7Statement`. `f7_of_paths` proves `F7Statement` from two named statements, each now a
theorem:

* `F7AfterHookOutput` (`f7_afterHookOutput`): for a frame that skips the before hook and calls the
  after hook, the frame's output is the caller's posted delta and the fees (conjuncts 3 and 4).
* `F7BeforeHookPath` (`f7_beforeHookPath`): for a frame whose before hook runs, `F7Core` and
  conjuncts 3 and 4 (`f7Core_beforeHook`).

A frame that skips the before hook has `F7Core` and its output from `f7Core_skipBefore`, on both
paths after the delta join.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager Blanc.V4

/-- `F7Statement`'s premises, for a frame `F`, its update segment `n … m` and last node `last`. -/
def F7Premises (F : Frame.Run.Node) (S : List Bytes) (prev : Option Frame.Run.Node) (n m last : Frame.Run.Node)
    (G : Ghost) : Prop :=
  ManagerFrame F ∧ Frame.rawFinished F.exit = true ∧ AllStaticProtectedKept F ∧ FrameSized F ∧
    managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda ∧
    IsUpdateStart F (liquidityBeforeSel F) prev n ∧ SegEndN n m ∧ finalNode F = some last ∧
    PriorFrameHashes F n S ∧ PriorKeepsPrice F n S ∧
    PreApart (S ++ segPreN n last ++ f7Cells F ++ constantPres) ∧
    FreshZero S (segPreN n m) (nodeWorldN n) ∧
    ParseZero S (S ++ segPreN n m) (nodeWorldN n) ∧
    RelOn S (nodeWorldN n) G

/-- The output's two conjuncts: the first returned word is the caller's posting (3) and the second
is the fees at the update world (4). -/
def F7Output (F : Frame.Run.Node) : Prop :=
  (∀ i, callerPosted F i = liquidityReturned F 0 i) ∧
    ∀ u, liquidityUpdateNode F = some u → ∀ i,
      liquidityReturned F 1 i = (feesOwedToPosition (nodeWorldN u) (sideCurrency (frameKey F) i) (liquidityPos F) : Int)

/-- **The output after an after hook**, for a frame that skips the before hook. -/
def F7AfterHookOutput : Prop :=
  ∀ (F : Frame.Run.Node) (S : List Bytes) (prev : Option Frame.Run.Node) (n m last : Frame.Run.Node) (G : Ghost),
    F7Premises F S prev n m last G → ¬ hookRunsBefore F → liquidityAfterCall F ≠ none → F7Output F

/-- **The frames whose before hook runs.** -/
def F7BeforeHookPath : Prop :=
  ∀ (F : Frame.Run.Node) (S : List Bytes) (prev : Option Frame.Run.Node) (n m last : Frame.Run.Node) (G : Ghost),
    F7Premises F S prev n m last G → hookRunsBefore F → F7Core F m ∧ F7Output F

/-- A frame that skips the before hook, in the walk's form. -/
theorem liquidity_skip_of_not_before {F n m : Frame.Run.Node} {prev : Option Frame.Run.Node}
    (frame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true) (sized : FrameSized F)
    (sel : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda)
    (start : IsUpdateStart F (liquidityBeforeSel F) prev n) (finish : SegEndN n m) (notBefore : ¬ hookRunsBefore F) :
    (frameKey F).hooks = F.start.context.caller ∨
      (UniswapV4.PoolManager.calldataWord F.start.context.calldata 132).and
        (liquidityBeforeFlag (liquidityInputParams F.start.context.calldata).liquidityDelta) = 0 := by
  have member : m ∈ Frame.Run.spine F.run := mem_spine_trans (isUpdateStart_mem start) finish.1
  have addr := (manager_modifyLiquidity_before frame finished sized sel member finish.2.1).1
  rw [hookRunsBefore_iff addr] at notBefore
  by_cases same : (frameKey F).hooks = F.start.context.caller
  · exact Or.inl same
  · exact Or.inr (by by_contra flag; exact notBefore ⟨same, flag⟩)

/-- **F7 for a frame that skips the before hook**: its core and its output. -/
theorem f7_skipBefore {F : Frame.Run.Node} {S : List Bytes} {prev : Option Frame.Run.Node}
    {n m last : Frame.Run.Node} {G : Ghost} (h : F7Premises F S prev n m last G) (notBefore : ¬ hookRunsBefore F) :
    F7Core F m ∧ F7Output F := by
  obtain ⟨frame, finished, -, sized, sel, start, finish, final, prior, keepPrice, apart, fresh, parse, rel⟩ := h
  exact f7Core_skipBefore frame finished sized sel
    (liquidity_skip_of_not_before frame finished sized sel start finish notBefore) start finish final prior keepPrice
    apart fresh parse rel

/-- **The output after an after hook**, for a frame that skips the before hook. -/
theorem f7_afterHookOutput : F7AfterHookOutput :=
  fun _ _ _ _ _ _ _ h notBefore _ => (f7_skipBefore h notBefore).2

/-- **`F7Statement` from what is owed**: the output after an after hook, and the frames whose before
hook runs. -/
theorem f7_of_paths (after : F7AfterHookOutput) (before : F7BeforeHookPath) : F7Statement := by
  intro F S prev n m last G frame finished static sized sel start finish final prior keepPrice apart fresh parse rel
  have h : F7Premises F S prev n m last G :=
    ⟨frame, finished, static, sized, sel, start, finish, final, prior, keepPrice, apart, fresh, parse, rel⟩
  by_cases runs : hookRunsBefore F
  · obtain ⟨core, out⟩ := before F S prev n m last G h runs
    exact f7_of_core core out.1 out.2
  · have core := (f7_skipBefore h runs).1
    by_cases called : liquidityAfterCall F = none
    · have out := (f7_skipBefore h runs).2
      exact f7_of_core core out.1 out.2
    · have out := after F S prev n m last G h runs called
      exact f7_of_core core out.1 out.2

/-- **The frames whose before hook runs.** -/
theorem f7_beforeHookPath : F7BeforeHookPath := by
  intro F S prev n m last G h runs
  obtain ⟨frame, finished, -, sized, sel, start, finish, final, prior, keepPrice, apart, fresh, parse, rel⟩ := h
  exact f7Core_beforeHook frame finished sized sel start finish final prior keepPrice apart fresh parse rel runs

/-- **Outcome F7: liquidity calls are exact, at the manager's level.** -/
theorem f7 : F7Statement := f7_of_paths f7_afterHookOutput f7_beforeHookPath

/-- **F7's walk fact (a1)**: for a returning `modifyLiquidity` frame of the manager whose update
segment starts at `n`, a call or finish `m` from `n` on, if a call, is the after-callback, and no
node after it calls (`afterLast_beforeHook`, `afterLast_skipBefore`). -/
theorem liquidity_afterLast {F : Frame.Run.Node} {prev : Option Frame.Run.Node} {n m : Frame.Run.Node}
    (frame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true) (sized : FrameSized F)
    (sel : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda)
    (start : IsUpdateStart F (liquidityBeforeSel F) prev n) (ahead : m ∈ Frame.Run.spine n.run)
    (bound : (IsCallNode m || IsFinishNode m) = true) : F7AfterLast F m := by
  by_cases runs : hookRunsBefore F
  · exact afterLast_beforeHook frame finished sized sel start ahead bound runs
  · have addr := (manager_modifyLiquidity_before frame finished sized sel
      (mem_spine_trans (isUpdateStart_mem start) ahead) bound).1
    rw [hookRunsBefore_iff addr] at runs
    refine afterLast_skipBefore frame finished sized sel ?_ start ahead bound
    by_cases same : (frameKey F).hooks = F.start.context.caller
    · exact Or.inl same
    · exact Or.inr (by by_contra flag; exact runs ⟨same, flag⟩)

/-- **F7's walk fact (a1) under `F7Statement`'s premises**, for the update segment's end. -/
theorem f7_afterLast {F : Frame.Run.Node} {S : List Bytes} {prev : Option Frame.Run.Node}
    {n m last : Frame.Run.Node} {G : Ghost} (h : F7Premises F S prev n m last G) : F7AfterLast F m :=
  liquidity_afterLast h.1 h.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1.1 h.2.2.2.2.2.2.1.2.1

end Blanc.V4.Proof

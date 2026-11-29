import Blanc.Uniswap.V4.Proof.F7SkipCore

/-!
# F7 from what remains of it

`f7_of_paths` proves `F7Statement` from two named statements of what is still owed, so that what is
proved and what is not are separate theorems:

* `F7AfterHookOutput`: for a frame that skips the before hook and calls the after hook, the frame's
  output is the caller's posted delta and the fees (conjuncts 3 and 4). The tail after the
  after hook is walked with its room condition unproved (`LiquidityPosted`'s `ok` is `False`
  there): the after hook's reply moves the free pointer.
* `F7BeforeHookPath`: for a frame whose before hook runs, `F7Core` and conjuncts 3 and 4.

A frame that skips the before hook has `F7Core` from `f7Core_skipBefore`, and when it makes no
after-hook call, conjuncts 3 and 4 too: `f7_skipBoth` is `F7Statement`'s conclusion for every frame
that runs neither hook.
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
      liquidityReturned F 1 i = (fees (nodeWorldN u) (sideCurrency (frameKey F) i) (liquidityPos F) : Int)

/-- **Owed: the output after an after hook**, for a frame that skips the before hook. -/
def F7AfterHookOutput : Prop :=
  ∀ (F : Frame.Run.Node) (S : List Bytes) (prev : Option Frame.Run.Node) (n m last : Frame.Run.Node) (G : Ghost),
    F7Premises F S prev n m last G → ¬ hookRunsBefore F → liquidityAfterCall F ≠ none → F7Output F

/-- **Owed: the frames whose before hook runs.** -/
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

/-- **F7 for a frame that skips the before hook**: its core, and its output when it makes no
after-hook call. -/
theorem f7_skipBefore {F : Frame.Run.Node} {S : List Bytes} {prev : Option Frame.Run.Node}
    {n m last : Frame.Run.Node} {G : Ghost} (h : F7Premises F S prev n m last G) (notBefore : ¬ hookRunsBefore F) :
    F7Core F m ∧ (liquidityAfterCall F = none → F7Output F) := by
  obtain ⟨frame, finished, -, sized, sel, start, finish, final, prior, keepPrice, apart, fresh, parse, rel⟩ := h
  exact f7Core_skipBefore frame finished sized sel
    (liquidity_skip_of_not_before frame finished sized sel start finish notBefore) start finish final prior keepPrice
    apart fresh parse rel

/-- **`F7Statement` from what is owed**: the output after an after hook, and the frames whose before
hook runs. -/
theorem f7_of_paths (after : F7AfterHookOutput) (before : F7BeforeHookPath) : F7Statement := by
  intro F S prev n m last G frame finished static sized sel start finish final prior keepPrice apart fresh parse rel
  have h : F7Premises F S prev n m last G :=
    ⟨frame, finished, static, sized, sel, start, finish, final, prior, keepPrice, apart, fresh, parse, rel⟩
  by_cases runs : hookRunsBefore F
  · obtain ⟨core, out⟩ := before F S prev n m last G h runs
    exact f7_of_core core out.1 out.2
  · obtain ⟨core, quiet⟩ := f7_skipBefore h runs
    by_cases called : liquidityAfterCall F = none
    · exact f7_of_core core (quiet called).1 (quiet called).2
    · have out := after F S prev n m last G h runs called
      exact f7_of_core core out.1 out.2

/-- **`F7Statement`'s conclusion for a frame that runs neither hook.** -/
theorem f7_skipBoth {F : Frame.Run.Node} {S : List Bytes} {prev : Option Frame.Run.Node}
    {n m last : Frame.Run.Node} {G : Ghost} (h : F7Premises F S prev n m last G) (notBefore : ¬ hookRunsBefore F)
    (noAfter : liquidityAfterCall F = none) :
    ∃ u, liquidityUpdateNode F = some u ∧ liquidityUpdatedNode F = some m ∧
      ∀ i : Fin 2,
        let key := frameKey F
        let p := liquidityPos F
        let d := liquidityAsked F
        let wu := nodeWorldN u
        let wm := nodeWorldN m
        let c := sideCurrency key i
        ((positionLiquidity wm p : Int) = positionLiquidity wu p + d) ∧
        (liquidityReturned F 0 i + hookPosted F i =
          Blanc.CL.principalSigned i d p.lo.val p.hi.val (sqrtPrice wu key) (tick wu key) + (fees wu c p : Int)) ∧
        callerPosted F i = liquidityReturned F 0 i ∧
        liquidityReturned F 1 i = (fees wu c p : Int) ∧
        (¬ hookMayAdjust F → hookPosted F i = 0) ∧
        (hookMayAdjust F → hookPosted F i = hookReturned F i) ∧
        (d = -(positionLiquidity wu p : Int) →
          liquidityReturned F 0 i + hookPosted F i = (claim wu c p : Int)) ∧
        (0 < positionLiquidity wm p → positionLast wm p i = feeGrowthInsideAt wm key i p.lo.val p.hi.val) ∧
        (¬ hookRunsBefore F → wu = nodeWorldN F) := by
  obtain ⟨core, out⟩ := f7_skipBefore h notBefore
  exact f7_of_core core (out noAfter).1 (out noAfter).2

end Blanc.V4.Proof

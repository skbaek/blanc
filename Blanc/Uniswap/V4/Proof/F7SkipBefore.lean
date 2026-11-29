import Blanc.Uniswap.V4.Proof.F7JoinReaders

/-!
# F7 for a frame that skips the before hook

`F7Core F m` is `F7Statement`'s conclusion for a frame `F` with updated node `m`, less the two
conjuncts that read the frame's output (3 and 4), with conjuncts 2 and 6 read through the caller's
posting `callerPosted` in place of the returned caller delta. `f7_of_core` gives `F7Statement`'s
conclusion from it, from conjunct 3 (the caller's posting is the returned delta) and from
conjunct 4.

`f7Core_skipBefore` proves `F7Core` for every frame that skips the before hook, on both of its
paths after the delta join (`LiquidityJoinAt.afterSkip_finish`, `LiquidityJoinAt.afterHook_call`),
and conjunct 3 on the path with no after hook (the tail's room condition holds there). The update
node is the node after the entry (`liquidity_skip_update`); the books there are refined by the
ghost the update segment carries, and `modifyLiquidity_join_step` with `liquidityJoin_readers`
reads the change at the world; the postings are read from the tail (`callerPosted_tail`,
`hookPosted_tail`), whose read cells are the four the statement lists.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager Blanc.V4

/-- The four delta cells `F7Statement` lists: the caller's and the hook's, in the key's two
currencies. -/
def f7Cells (F : Frame.Run.Node) : List Bytes :=
  [deltaPre F.start.context.caller (frameKey F).currency0, deltaPre F.start.context.caller (frameKey F).currency1,
    deltaPre (frameKey F).hooks (frameKey F).currency0, deltaPre (frameKey F).hooks (frameKey F).currency1]

/-- **`F7Statement`'s conclusion less the output's conjuncts**, for the updated node `m`: conjuncts
1, 2, 5, 6, 7 and 8, with the caller's share in 2 and 6 read as the caller's posting. -/
def F7Core (F m : Frame.Run.Node) : Prop :=
  ∃ u, liquidityUpdateNode F = some u ∧ liquidityUpdatedNode F = some m ∧
    ∀ i : Fin 2,
      let key := frameKey F
      let p := liquidityPos F
      let d := liquidityAsked F
      let wu := nodeWorldN u
      let wm := nodeWorldN m
      let c := sideCurrency key i
      ((positionLiquidity wm p : Int) = positionLiquidity wu p + d) ∧
      (callerPosted F i + hookPosted F i =
        Blanc.CL.principalSigned i d p.lo.val p.hi.val (sqrtPrice wu key) (tick wu key) + (fees wu c p : Int)) ∧
      (¬ hookMayAdjust F → hookPosted F i = 0) ∧
      (hookMayAdjust F → hookPosted F i = hookReturned F i) ∧
      (d = -(positionLiquidity wu p : Int) → callerPosted F i + hookPosted F i = (claim wu c p : Int)) ∧
      (0 < positionLiquidity wm p → positionLast wm p i = feeGrowthInsideAt wm key i p.lo.val p.hi.val) ∧
      (¬ hookRunsBefore F → wu = nodeWorldN F)

/-- **`F7Statement`'s conclusion from the core and the output's two conjuncts.** -/
theorem f7_of_core {F m : Frame.Run.Node} (core : F7Core F m)
    (returned : ∀ i, callerPosted F i = liquidityReturned F 0 i)
    (feesReturned : ∀ u, liquidityUpdateNode F = some u → ∀ i,
      liquidityReturned F 1 i = (fees (nodeWorldN u) (sideCurrency (frameKey F) i) (liquidityPos F) : Int)) :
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
  obtain ⟨u, hu, hm, all⟩ := core
  refine ⟨u, hu, hm, fun i => ?_⟩
  obtain ⟨c1, c2, c5a, c5b, c6, c7, c8⟩ := all i
  refine ⟨c1, ?_, returned i, feesReturned u hu i, c5a, c5b, fun h => ?_, c7, c8⟩
  · rw [← returned i]
    exact c2
  · rw [← returned i]
    exact c6 h

/-! ## Spine facts -/

/-- A node whose spine is itself alone is the frame's last node. -/
theorem finalNode_of_last {F m : Frame.Run.Node} (hm : m ∈ Frame.Run.spine F.run)
    (alone : Frame.Run.spine m.run = [m]) : finalNode F = some m := by
  obtain ⟨P, eq⟩ := Keys.spine_split_of_mem hm
  unfold finalNode
  rw [eq, alone, List.getLast?_concat]

/-- The frame's last node lies on the spine of each of its nodes. -/
theorem last_mem_of_final {F m last : Frame.Run.Node} (hm : m ∈ Frame.Run.spine F.run)
    (final : finalNode F = some last) : last ∈ Frame.Run.spine m.run := by
  obtain ⟨P, eq⟩ := Keys.spine_split_of_mem hm
  unfold finalNode at final
  rw [eq, List.getLast?_append] at final
  obtain ⟨l, hl⟩ : ∃ l, (Frame.Run.spine m.run).getLast? = some l :=
    ⟨_, List.getLast?_eq_getLast (List.ne_nil_of_mem (spine_self_mem m))⟩
  rw [hl, Option.some_or] at final
  cases final
  exact List.mem_of_getLast? hl

/-- A node's spine starts at the node. -/
theorem spine_cons_self (m : Frame.Run.Node) : ∃ t, Frame.Run.spine m.run = m :: t := by
  have zero := spine_zero m.run
  cases h : Frame.Run.spine m.run with
  | nil => rw [h] at zero; cases zero
  | cons a t =>
    rw [h, List.getElem?_cons_zero] at zero
    cases Option.some.inj zero
    exact ⟨t, rfl⟩

/-- Across a quiet prefix, the first node satisfying a test that only calls pass is found at the
end, when the end passes. -/
theorem _root_.Blanc.Lift.QuietPrefix.find_of_call {a b : Frame.Run.Node} {q : Frame.Run.Node → Bool} (h : QuietPrefix a b)
    (onlyCalls : ∀ x, q x = true → (IsCallNode x || IsFinishNode x) = true) :
    (Frame.Run.spine a.run).find? q = (Frame.Run.spine b.run).find? q := by
  obtain ⟨p, eq, hp⟩ := h
  have skip : p.find? q = none := List.find?_eq_none.mpr (fun x hx hq => by
    have quiet := hp x hx
    rw [onlyCalls x hq] at quiet
    cases quiet)
  rw [← eq, List.find?_append, skip, Option.none_or]

/-- The first boundary from the node after the entry of a frame whose quiet prefix ends at a
boundary `m` is `m`. -/
theorem firstBoundary_of_quiet {F u m : Frame.Run.Node} (frame : ManagerFrame F) (hu : F.parentNext = some u)
    (quiet : QuietPrefix F m) (bound : (IsCallNode m || IsFinishNode m) = true) :
    firstBoundary u = some m := by
  have whole := quiet.find_of_call (q := fun x => IsCallNode x || IsFinishNode x) (fun _ h => h)
  obtain ⟨t, ht⟩ := spine_cons_self m
  have notB : ¬ ((IsCallNode F || IsFinishNode F) = true) := by
    rw [managerFrame_entry_not_call frame, managerFrame_entry_not_finish frame]
    decide
  rw [ht, List.find?_cons_of_pos (p := fun x => IsCallNode x || IsFinishNode x) (l := t) bound,
    spine_of_parentNext_some hu, List.find?_cons_of_neg (p := fun x => IsCallNode x || IsFinishNode x) notB] at whole
  exact whole

/-! ## Readers at a world with the same persistent words -/

/-- The position and range readers read only the manager's persistent words. -/
theorem readers_of_sload {w w' : World} (h : ∀ k, sload manager w' k = sload manager w k) (key : PoolKey)
    (p : Pos) (i : Fin 2) (lo hi : Int) :
    positionLiquidity w' p = positionLiquidity w p ∧ positionLast w' p i = positionLast w p i ∧
      feeGrowthInsideAt w' key i lo hi = feeGrowthInsideAt w key i lo hi := by
  unfold positionLiquidity positionLast feeGrowthInsideAt tick slot0 feeGrowthGlobal tickInfo
  simp only [h, and_self]

/-! ## The words of the record's memory -/

/-- `x.and mask160W` is the word of `x`'s address. -/
theorem and_mask160W_eq (x : U256) : x.and mask160W = x.toAddress.toU256 := by
  apply U256.toNat_inj
  rw [toNat_and_mask160, ← mask160_and_toAddress_toU256]
  change _ = (U256.and x mask160).toNat
  rw [U256.toNat_and, show mask160.toNat = 2 ^ 160 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

/-- The hook word and the change word of the record's memory at a join of a frame that skips the
before hook. -/
theorem _root_.Blanc.Lift.UniswapV4.PoolManager.LiquidityJoinAt.words {F ne nf nj : Frame.Run.Node}
    {p : ModifyLiquidityParams} {off len liq c0 c1 x y z pd : U256} {Wf Wc : World}
    (J : LiquidityJoinAt F ne nf nj (frameKey F) p off len liq c0 c1 x y z pd Wf Wc) :
    nf.start.state.memory.wordAt 0x120 = UniswapV4.PoolManager.calldataWord F.start.context.calldata 132 ∧
      nf.start.state.memory.wordAt 0x180 = (liquidityInputParams F.start.context.calldata).liquidityDelta := by
  obtain ⟨keyMem, decoded, kept⟩ := J.record.entry.positionMemory
  have below (k : Nat) (lo : 0x80 + 32 ≤ k) (hi : k + 32 ≤ 0x1c0) :
      nf.start.state.memory.wordAt k = (liquidityPoolMemory keyMem F.start.context.calldata).wordAt k := by
    rw [Memory.wordAt_eq_of_agreeOn_off J.record.memory (by omega) (by omega),
      Memory.wordAt_eq_of_agreeOn_off kept (by omega) (by omega)]
    unfold positionInputMemory
    dsimp only
    iterate 6 rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (Nat.le_trans hi (by decide)))]
    exact Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by rw [U256.length_toBytes]; omega))
  refine ⟨?_, ?_⟩
  · rw [below 0x120 (by decide) (by decide)]
    unfold liquidityPoolMemory
    dsimp only
    iterate 3 rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by rw [U256.length_toBytes]; omega))]
    unfold liquidityInputMemory
    dsimp only
    iterate 4 rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega))]
    rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by rw [U256.length_toBytes]; omega))]
    exact decoded.hooks
  · rw [below 0x180 (by decide) (by decide)]
    unfold liquidityPoolMemory
    dsimp only
    iterate 3 rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by rw [U256.length_toBytes]; omega))]
    unfold liquidityInputMemory
    dsimp only
    rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)), Memory.wordAt_write_self]

end Blanc.V4.Proof

import Blanc.Uniswap.V4.Proof.FeesOwedHelpers
import Blanc.Uniswap.V4.Proof.F2Integrity
import Blanc.Uniswap.V4.Proof.SolvencyCallCore

/-!
# Moment-by-moment operation chains on the recorded call view

* `opsOf` and `everywhereBy`/`splitAfterFirstCall` algebraic lemmas (`splitAfterFirstCall_append_self`,
  `everywhereBy_append`, `opsOf_append`, `opsOf_nonOp_call`, `opsOf_op_call_early`,
  `opsOf_op_call_late`, `opsOf_did_eq_spine`, `splitAfterFirstCall_did_firstCall`).
* `QuietOnPool`, `OpStep`, `OpChain` inductive span predicates capturing what happens to every
  tracked position `y` on pool `key` across quiet stretches and across each `PoolOp`.
* `retainedFrame_opChain` and `recordedBlock_opChain`: proves `OpChain` for every recorded block
  from `FreshAtBlockEnd` onward. Pre-before-hook and post-after-hook segments of `modifyLiquidity`
  use `manager_modifyLiquidity_firstChild` and `SpineSStoreP` + `sload_after_quiet` directly rather
  than F2.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Proof Blanc.Lift
open Blanc.Lift.UniswapV4.PoolManager

/-! ## 1. `opsOf`, `everywhereBy`, and `splitAfterFirstCall` algebra -/

/-- The operations on pool `key` from a list of call-view items, in effect order. -/
def opsOf (key : PoolKey) (items : List Item) : List PoolOp :=
  (inEffectOrder items).filterMap fun
    | .call made inside after => if isOpOn key made then some ⟨made, inside, after⟩ else none
    | .step _ => none

theorem opsIn_eq_opsOf {cfg : ChainConfig} (block : Block.Run cfg) (key : PoolKey) :
    opsIn block key = opsOf key (blockDid block) := rfl

theorem splitAfterFirstCall_append_self (items : List Item) :
    (splitAfterFirstCall items).1 ++ (splitAfterFirstCall items).2 = items := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    cases item with
    | step before =>
      simp only [splitAfterFirstCall, List.cons_append]
      exact congrArg (Item.step before :: ·) ih
    | call made inside after => rfl

theorem everywhereBy_append (late : Call → List Item → Bool) (a b : List Item) :
    everywhereBy late (a ++ b) = everywhereBy late a ++ everywhereBy late b := by
  induction a with
  | nil => rw [List.nil_append, everywhereBy, List.nil_append]
  | cons item rest ih =>
    cases item with
    | step before =>
      rw [List.cons_append, everywhereBy, everywhereBy, List.cons_append, ih]
    | call made inside after =>
      rw [List.cons_append, everywhereBy, everywhereBy]
      by_cases hl : late made inside = true
      · simp only [ite_eq_left hl, ih, List.cons_append, List.append_assoc]
      · simp only [ite_eq_right hl, ih, List.cons_append, List.append_assoc]

theorem opsOf_append (key : PoolKey) (a b : List Item) :
    opsOf key (a ++ b) = opsOf key a ++ opsOf key b := by
  unfold opsOf inEffectOrder
  rw [everywhereBy_append, List.filterMap_append]

theorem opsOf_nil (key : PoolKey) : opsOf key [] = [] := by
  unfold opsOf inEffectOrder
  rw [everywhereBy, List.filterMap_nil]

theorem opsOf_step (key : PoolKey) (r : Frame.Running) (rest : List Item) :
    opsOf key (.step r :: rest) = opsOf key rest := by
  unfold opsOf inEffectOrder
  rw [everywhereBy, List.filterMap_cons]

theorem opsOf_flatMap {α : Type*} (key : PoolKey) (xs : List α) (f : α → List Item) :
    opsOf key (xs.flatMap f) = xs.flatMap fun x => opsOf key (f x) := by
  induction xs with
  | nil => exact opsOf_nil key
  | cons x rest ih =>
    rw [List.flatMap_cons, List.flatMap_cons, opsOf_append, ih]

theorem opsOf_nonOp_call (key : PoolKey) {made : Call} {inside : List Item} {after : World}
    (h : isOpOn key made = false) :
    opsOf key [.call made inside after] = opsOf key inside := by
  unfold opsOf inEffectOrder
  rw [everywhereBy]
  by_cases hl : takesEffectLate made inside = true
  · rw [ite_eq_left hl, everywhereBy, List.append_nil, List.filterMap_append, List.filterMap_cons]
    simp only [h, Bool.false_eq_true, ↓reduceIte]
    rw [← List.filterMap_append, ← everywhereBy_append, splitAfterFirstCall_append_self]
  · rw [ite_eq_right hl, everywhereBy, List.append_nil, List.filterMap_cons]
    dsimp only
    rw [h]
    rfl

theorem opsOf_op_call_early (key : PoolKey) {made : Call} {inside : List Item} {after : World}
    (hop : isOpOn key made = true) (hlate : takesEffectLate made inside = false) :
    opsOf key [.call made inside after] = ⟨made, inside, after⟩ :: opsOf key inside := by
  unfold opsOf inEffectOrder
  rw [everywhereBy, ite_eq_right (by rw [hlate]; decide), everywhereBy, List.append_nil,
    List.filterMap_cons]
  dsimp only
  rw [hop]
  rfl

theorem opsOf_op_call_late (key : PoolKey) {made : Call} {inside : List Item} {after : World}
    (hop : isOpOn key made = true) (hlate : takesEffectLate made inside = true) :
    opsOf key [.call made inside after] =
      opsOf key (splitAfterFirstCall inside).1 ++ ⟨made, inside, after⟩ :: opsOf key (splitAfterFirstCall inside).2 := by
  unfold opsOf inEffectOrder
  rw [everywhereBy, ite_eq_left hlate, everywhereBy, List.append_nil, List.filterMap_append,
    List.filterMap_cons]
  dsimp only
  rw [hop]
  rfl

/-- The raw items contributed at one spine node (before flattening child calls). -/
def nodeRawItems (n : Frame.Run.Node) : List Item :=
  (did n.run).take
    (match n.head with
     | .callDone .. | .callRan .. => 2
     | _ => 1)

theorem did_eq_spine_flatMap {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) :
    did t = (Frame.Run.spine t).flatMap nodeRawItems := by
  suffices aux : ∀ {r e} (t : Frame.Run r e) (out : Except Fault Frame.Exit)
      (exited : e = .exit out), did t = (Frame.Run.spine (exited ▸ t)).flatMap nodeRawItems from
    aux t out rfl
  intro r e t
  induction t with
  | stop => intro _ h; cases h
  | halt stepped =>
    intro out h; cases h
    rw [did, Frame.Run.spine, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    simp only [nodeRawItems, Frame.Run.Node.head, did, List.take_succ_cons, List.take_zero]
  | next stepped rest ih =>
    intro out h; cases h
    rw [did, Frame.Run.spine, List.flatMap_cons, ← ih out rfl]
    simp only [nodeRawItems, Frame.Run.Node.head, did, List.take_succ_cons, List.take_zero, List.singleton_append]
  | callDone stepped entered returned rest ih =>
    intro out h; cases h
    rw [did, Frame.Run.spine, List.flatMap_cons, ← ih out rfl]
    simp only [nodeRawItems, Frame.Run.Node.head, did, List.take_succ_cons, List.take_zero, List.cons_append,
      List.nil_append]
  | callRan stepped entered child returned rest _ ih =>
    intro out h; cases h
    rw [did, Frame.Run.spine, List.flatMap_cons, ← ih out rfl]
    simp only [nodeRawItems, Frame.Run.Node.head, did, List.take_succ_cons, List.take_zero, List.cons_append,
      List.nil_append]
  | callDoneEnd stepped entered returned =>
    intro out h; cases h
    rw [did, Frame.Run.spine, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    simp only [nodeRawItems, Frame.Run.Node.head, did, List.take_succ_cons, List.take_zero]
  | callRanEnd stepped entered child returned _ =>
    intro out h; cases h
    rw [did, Frame.Run.spine, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    simp only [nodeRawItems, Frame.Run.Node.head, did, List.take_succ_cons, List.take_zero]

theorem opsOf_did_eq_spine (key : PoolKey) {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) :
    opsOf key (did t) = (Frame.Run.spine t).flatMap fun n => opsOf key (nodeRawItems n) := by
  rw [did_eq_spine_flatMap t, opsOf_flatMap]

theorem opsOf_did_next (key : PoolKey) {w u : Frame.Run.Node} (next : w.parentNext = some u) :
    opsOf key (did w.run) = opsOf key (nodeRawItems w) ++ opsOf key (did u.run) := by
  rw [opsOf_did_eq_spine key w.run, spine_of_parentNext_some next, List.flatMap_cons,
    ← opsOf_did_eq_spine key u.run]

theorem opsOf_did_last (key : PoolKey) {w : Frame.Run.Node} (last : w.parentNext = none) :
    opsOf key (did w.run) = opsOf key (nodeRawItems w) := by
  rw [opsOf_did_eq_spine key w.run, spine_of_parentNext_none last,
    List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem opsOf_nodeRawItems_noRan (key : PoolKey) {w : Frame.Run.Node} (noChild : IsRanCall w = false) :
    opsOf key (nodeRawItems w) = [] := by
  rcases w with ⟨r, out, run⟩
  cases run with
  | callRan => cases noChild
  | halt | next | callDoneEnd | callRanEnd =>
    simp only [nodeRawItems, Frame.Run.Node.head, did, List.take_succ_cons, List.take_zero, opsOf_step, opsOf_nil]
  | @callDone _ f _ _ res state _ stepped entered returned rest =>
    simp only [nodeRawItems, Frame.Run.Node.head, did, List.take_succ_cons, List.take_zero, opsOf_step]
    have notOp : isOpOn key ⟨some r.context, f.message, false, f.enteredWorld, res⟩ = false := by
      simp only [isOpOn, Bool.false_eq_true, false_and, and_false, decide_false]
    rw [opsOf_nonOp_call key notOp, opsOf_nil]

theorem opsOf_did_segEnd (key : PoolKey) {n m : Frame.Run.Node} (finish : SegEndN n m) :
    opsOf key (did n.run) = opsOf key (did m.run) := by
  obtain ⟨k, atEnd⟩ := List.mem_iff_getElem?.mp finish.1
  let prefixNodes := (Frame.Run.spine n.run).take k
  have hsplit : opsOf key (did n.run) =
      (prefixNodes.flatMap fun w => opsOf key (nodeRawItems w)) ++ opsOf key (did m.run) := by
    rw [opsOf_did_eq_spine key n.run, opsOf_did_eq_spine key m.run, spine_drop n.run k m atEnd, ← List.flatMap_append]
    unfold prefixNodes
    rw [List.take_append_drop]
  have hempty : prefixNodes.flatMap (fun w => opsOf key (nodeRawItems w)) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro w member
    obtain ⟨j, bound, wAt⟩ := List.getElem_of_mem member
    have before : j < k := Nat.lt_of_lt_of_le bound (List.length_take_le _ _)
    have atW : (Frame.Run.spine n.run)[j]? = some w := by
      have taken : prefixNodes[j]? = some w := List.getElem?_eq_some_iff.mpr ⟨bound, wAt⟩
      unfold prefixNodes at taken
      rwa [List.getElem?_take_of_lt before] at taken
    have ne : w ≠ m := by
      intro eq
      rw [eq] at atW
      exact (Nat.ne_of_lt before) (spine_index_unique n.run atW atEnd)
    apply opsOf_nodeRawItems_noRan key
    rcases finish.2.2.2 w (List.mem_of_getElem? atW)
        (spine_mem_drop n.run atW atEnd (Nat.le_of_lt before)) ne with quiet | ⟨_, done⟩
    · apply Bool.eq_false_iff.mpr
      intro ran
      rw [(isRanCall_isCallNode ran).1, Bool.true_or] at quiet
      cases quiet
    · apply Bool.eq_false_iff.mpr
      intro ran
      rw [(isRanCall_isCallNode ran).2] at done
      cases done
  rw [hsplit, hempty, List.nil_append]

theorem splitAfterFirstCall_did_firstCall (key : PoolKey) {F c u : Frame.Run.Node}
    (finished : Frame.rawFinished F.exit = true)
    (first : firstCallNode F = some c) (next : c.parentNext = some u) :
    opsOf key (splitAfterFirstCall (did F.run)).1 = opsOf key (nodeRawItems c) ∧
      (splitAfterFirstCall (did F.run)).2 = did u.run := by
  rcases F with ⟨r, out, run⟩
  suffices aux : ∀ {r e} (t : Frame.Run r e) (out : Except Fault Frame.Exit) (exited : e = .exit out),
      Frame.rawFinished out = true → firstCallNode ⟨r, out, exited ▸ t⟩ = some c →
      opsOf key (splitAfterFirstCall (did t)).1 = opsOf key (nodeRawItems c) ∧
        (splitAfterFirstCall (did t)).2 = did u.run from aux run out rfl finished first
  intro r e t
  induction t with
  | stop => intro _ h; cases h
  | halt stepped =>
    intro out h _ hf
    cases h
    simp only [firstCallNode, Frame.Run.spine, List.find?_cons, IsCallNode, Frame.Run.Node.head,
      Frame.Run.Head.spawned?, Option.isSome_none, List.find?_nil, reduceCtorEq] at hf
  | next stepped rest ih =>
    intro out h fin hf
    cases h
    have hf' : firstCallNode ⟨_, out, rest⟩ = some c := by
      simpa only [firstCallNode, Frame.Run.spine, List.find?_cons, IsCallNode, Frame.Run.Node.head,
        Frame.Run.Head.spawned?, Option.isSome_none] using hf
    obtain ⟨h1, h2⟩ := ih out rfl fin hf'
    rw [did, splitAfterFirstCall]
    exact ⟨by rw [opsOf_step]; exact h1, h2⟩
  | @callDone r' _ _ _ _ _ _ stepped entered returned rest _ =>
    intro out h _ hf
    cases h
    have hc : (⟨r', out, .callDone stepped entered returned rest⟩ : Frame.Run.Node) = c := by
      simp only [firstCallNode, Frame.Run.spine, List.find?_cons, IsCallNode, Frame.Run.Node.head,
        Frame.Run.Head.spawned?, Option.isSome_some, Option.some.injEq] at hf
      exact hf
    subst hc
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at next
    subst next
    simp only [did, splitAfterFirstCall, opsOf_step, nodeRawItems, Frame.Run.Node.head,
      List.take_succ_cons, List.take_zero, and_self]
  | @callRan r' _ _ _ _ _ _ _ stepped entered child returned rest _ _ =>
    intro out h _ hf
    cases h
    have hc : (⟨r', out, .callRan stepped entered child returned rest⟩ : Frame.Run.Node) = c := by
      simp only [firstCallNode, Frame.Run.spine, List.find?_cons, IsCallNode, Frame.Run.Node.head,
        Frame.Run.Head.spawned?, Option.isSome_some, Option.some.injEq] at hf
      exact hf
    subst hc
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at next
    subst next
    simp only [did, splitAfterFirstCall, opsOf_step, nodeRawItems, Frame.Run.Node.head,
      List.take_succ_cons, List.take_zero, and_self]
  | callDoneEnd stepped entered returned =>
    intro out h fin _
    cases h
    rw [resumeCaller_error_raw returned] at fin; cases fin
  | callRanEnd stepped entered child returned _ =>
    intro out h fin _
    cases h
    rw [resumeCaller_error_raw returned] at fin; cases fin

theorem opsOf_roots (key : PoolKey) (roots : List TopLevel.Execution) :
    opsOf key (roots.map executionDid) = roots.flatMap fun r => opsOf key [executionDid r] := by
  induction roots with
  | nil => exact opsOf_nil key
  | cons r rest ih =>
    rw [List.map_cons, List.flatMap_cons, ← List.singleton_append, opsOf_append, ih]

/-! ## 2. `QuietOnPool`, `OpStep`, and `OpChain` -/

/-- A quiet stretch on pool `key` (no operation on `key` takes effect): every tracked position
on `key` keeps its recorded liquidity, its snapshots, and (while holding liquidity) the fee growth
inside its range. -/
structure QuietOnPool (S : List Bytes) (key : PoolKey) (w₁ w₂ : World) : Prop where
  liq : ∀ y : Pos, y.key = key → (∀ b ∈ y.readPre, b ∈ S) →
    positionLiquidity w₂ y = positionLiquidity w₁ y
  last : ∀ y : Pos, y.key = key → (∀ b ∈ y.readPre, b ∈ S) → ∀ i : Fin 2,
    positionLast w₂ y i = positionLast w₁ y i
  growth : ∀ y : Pos, y.key = key → (∀ b ∈ y.readPre, b ∈ S) → 0 < positionLiquidity w₂ y → ∀ i : Fin 2,
    feeGrowthInsideAt w₂ key i y.lo y.hi = feeGrowthInsideAt w₁ key i y.lo y.hi

theorem QuietOnPool.refl (S : List Bytes) (key : PoolKey) (w : World) : QuietOnPool S key w w :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

theorem QuietOnPool.trans {S : List Bytes} {key : PoolKey} {w₁ w₂ w₃ : World}
    (h₁ : QuietOnPool S key w₁ w₂) (h₂ : QuietOnPool S key w₂ w₃) : QuietOnPool S key w₁ w₃ :=
  ⟨fun y hk hs => (h₂.liq y hk hs).trans (h₁.liq y hk hs),
   fun y hk hs i => (h₂.last y hk hs i).trans (h₁.last y hk hs i),
   fun y hk hs hpos i => (h₂.growth y hk hs hpos i).trans
     (h₁.growth y hk hs (by rwa [← h₂.liq y hk hs]) i)⟩

theorem QuietOnPool.of_sload {S : List Bytes} {key : PoolKey} {w₁ w₂ : World}
    (words : ∀ k, sload manager w₂ k = sload manager w₁ k) : QuietOnPool S key w₁ w₂ :=
  ⟨fun y _ _ => by unfold positionLiquidity; rw [words],
   fun y _ _ i => by unfold positionLast; rw [words],
   fun y _ _ _ i => feeGrowthInsideAt_congr words key i y.lo y.hi⟩

theorem QuietOnPool.of_sload_lt {S : List Bytes} {key : PoolKey} {w₁ w₂ : World}
    (words : ∀ k < 2 ^ 256, sload manager w₂ k = sload manager w₁ k) : QuietOnPool S key w₁ w₂ :=
  QuietOnPool.of_sload fun k => by
    unfold sload
    have hmod := words (k % 2 ^ 256) (Nat.mod_lt k (by decide))
    unfold sload at hmod
    have heq : (k % 2 ^ 256).toU256 = k.toU256 := by
      apply U256.toNat_inj
      simp only [U256.toNat_toU256, Nat.lowBits, Nat.mod_mod]
    rwa [heq] at hmod

theorem QuietOnPool.of_storageUnchanged {S : List Bytes} {key : PoolKey} {w₁ w₂ : World}
    (storage : StorageUnchanged manager w₁.state w₂.state) : QuietOnPool S key w₁ w₂ :=
  QuietOnPool.of_sload fun _ => by unfold sload; rw [show (w₂.state.get manager).storage = _ from storage]

/-- What one `PoolOp` on `key` does from `op.reads` to `wAfter` for every tracked position on `key`. -/
structure OpStep (S : List Bytes) (key : PoolKey) (op : PoolOp) (wAfter : World) : Prop where
  isOp : isOpOn key op.call = true
  relStart : ∃ G, RelOn S op.reads G
  relAfter : ∃ G, RelOn S wAfter G
  onModify : calldataSelector op.call.message.context.calldata = selModifyLiquidity →
    let p := positionNamed op.call
    p.key = key ∧ (∀ b ∈ p.readPre, b ∈ S) ∧
    (positionLiquidity wAfter p : Int) = positionLiquidity op.reads p + op.liquidityAsked ∧
    (0 < positionLiquidity wAfter p → ∀ i : Fin 2,
      positionLast wAfter p i = feeGrowthInsideAt wAfter key i p.lo.val p.hi.val) ∧
    (∀ side : Side, op.feesReported side = some (feesOwed op.reads p side : Int)) ∧
    (∀ y : Pos, y.key = key → y ≠ p → (∀ b ∈ y.readPre, b ∈ S) →
      positionLiquidity wAfter y = positionLiquidity op.reads y ∧
      (∀ i : Fin 2, positionLast wAfter y i = positionLast op.reads y i) ∧
      (0 < positionLiquidity wAfter y → ∀ i : Fin 2,
        feeGrowthInsideAt wAfter key i y.lo y.hi = feeGrowthInsideAt op.reads key i y.lo y.hi))
  onSwap : calldataSelector op.call.message.context.calldata = selSwap →
    (∀ y : Pos, y.key = key → (∀ b ∈ y.readPre, b ∈ S) →
      positionLiquidity wAfter y = positionLiquidity op.reads y ∧
      (∀ i : Fin 2, positionLast wAfter y i = positionLast op.reads y i)) ∧
    (∀ y : Pos, y.key = key → (∀ b ∈ y.readPre, b ∈ S) → 0 < positionLiquidity wAfter y →
      ∃ q res,
        swapParams op.call.message.context.calldata key ((beforeCallback op.inside selBeforeSwap).map (·.1.result)) = some q ∧
        Blanc.CL.swap (poolView op.reads key) q = .ok res ∧
        SwapCoreListed S key (poolView op.reads key) q ∧
        ∀ side : Side,
          (feeGrowthInsideAt wAfter key side.idx y.lo y.hi).toU256 =
            (feeGrowthInsideAt op.reads key side.idx y.lo y.hi).toU256 +
              if side.idx = (if Blanc.Chain.calldataWord op.call.message.context.calldata 5 ≠ 0 then 0 else 1) then
                totalGrowth (res.credits.filter (isInRange y))
              else 0)
  onDonate : calldataSelector op.call.message.context.calldata = selDonate →
    (∀ y : Pos, y.key = key → (∀ b ∈ y.readPre, b ∈ S) →
      positionLiquidity wAfter y = positionLiquidity op.reads y ∧
      (∀ i : Fin 2, positionLast wAfter y i = positionLast op.reads y i)) ∧
    (∀ y : Pos, y.key = key → (∀ b ∈ y.readPre, b ∈ S) → 0 < positionLiquidity wAfter y →
      ∀ side : Side, ∃ c,
        Blanc.CL.donateCredit (poolView op.reads key)
          (Blanc.Chain.calldataWord op.call.message.context.calldata 5)
          (Blanc.Chain.calldataWord op.call.message.context.calldata 6) side.idx = some c ∧
        (feeGrowthInsideAt wAfter key side.idx y.lo y.hi).toU256 =
          (feeGrowthInsideAt op.reads key side.idx y.lo y.hi).toU256 +
            totalGrowth ([c].filter (isInRange y)))

/-- A chain of pool operations separating quiet stretches between two worlds. -/
inductive OpChain (S : List Bytes) (key : PoolKey) : World → World → List PoolOp → Prop where
  | quiet {w₁ w₂ : World} : QuietOnPool S key w₁ w₂ → OpChain S key w₁ w₂ []
  | step {w₁ wAfter w₂ : World} {op : PoolOp} {rest : List PoolOp} :
      QuietOnPool S key w₁ op.reads →
      OpStep S key op wAfter →
      OpChain S key wAfter w₂ rest →
      OpChain S key w₁ w₂ (op :: rest)

theorem OpChain.prependQuiet {S : List Bytes} {key : PoolKey} {w₀ w₁ w₂ : World} {ops : List PoolOp}
    (q : QuietOnPool S key w₀ w₁) (c : OpChain S key w₁ w₂ ops) : OpChain S key w₀ w₂ ops := by
  cases c with
  | quiet q' => exact .quiet (q.trans q')
  | step q' st rest => exact .step (q.trans q') st rest

theorem OpChain.append {S : List Bytes} {key : PoolKey} {w₁ w₂ w₃ : World} {l₁ l₂ : List PoolOp}
    (h₁ : OpChain S key w₁ w₂ l₁) (h₂ : OpChain S key w₂ w₃ l₂) :
    OpChain S key w₁ w₃ (l₁ ++ l₂) := by
  induction h₁ with
  | quiet q => exact h₂.prependQuiet q
  | step q st _ ih => exact .step q st (ih h₂)

theorem OpChain.extendWords {S : List Bytes} {key : PoolKey} {entry before after exit : World}
    {ops : List PoolOp} (c : OpChain S key before after ops)
    (prior : ∀ k, sload manager before k = sload manager entry k)
    (post : ∀ k, sload manager exit k = sload manager after k) : OpChain S key entry exit ops := by
  simpa only [List.append_nil] using (c.prependQuiet (.of_sload prior)).append (.quiet (.of_sload post))

theorem OpChain.extendStorage {S : List Bytes} {key : PoolKey} {entry before after exit : World}
    {ops : List PoolOp} (c : OpChain S key before after ops)
    (prior : StorageUnchanged manager entry.state before.state)
    (post : StorageUnchanged manager after.state exit.state) : OpChain S key entry exit ops := by
  simpa only [List.append_nil] using
    (c.prependQuiet (.of_storageUnchanged prior)).append (.quiet (.of_storageUnchanged post))

/-! ## 3. Private helpers for frame/segment walks -/

private theorem FrameEntryFacts.sized' {F : Frame.Run.Node} (facts : FrameEntryFacts F) : FrameSized F :=
  ⟨facts.calldata.trans (by decide), frame_spine_reply_length_lt facts.noStateGas
    (Blanc.Chain.entered_memoryPotential_lt facts.entered)⟩

private theorem FrameEntryFacts.spineHasCode' {F w : Frame.Run.Node} (facts : FrameEntryFacts F)
    (member : w ∈ Frame.Run.spine F.run) : ((nodeWorldN w).state.get manager).code.size ≠ 0 := by
  change ((nodeWorldN w).state.getCode manager).size ≠ 0
  unfold nodeWorldN
  rw [facts.spineCode member]
  exact managerCode_size_ne

private theorem finishNode_managerKept' {F w : Frame.Run.Node} (facts : FrameEntryFacts F)
    (inSpine : w ∈ Frame.Run.spine F.run) (finishes : IsFinishNode w = true)
    {e : Frame.Exit} (exited : F.exit = .ok e) :
    AccountKept manager (nodeWorldN w) e.state.world := by
  have safe := code_spine_safe facts.entered.pc facts.executes w inSpine
  have code := facts.spineHasCode' inSpine
  obtain ⟨_, eqExit, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F w).mpr inSpine
  have exitHere := eqExit.trans exited
  unfold IsFinishNode at finishes
  split at finishes
  · rename_i out s head
    have exitHead : w.exit = .ok (.finished out s) := by
      rcases w with ⟨r, raw, run⟩
      cases run with
      | halt => exact Frame.Run.Head.halt.inj head
      | next | callDone | callRan | callDoneEnd | callRanEnd => cases head
    have eq := Except.ok.inj (exitHere.symm.trans exitHead)
    rw [eq]
    exact finished_node_keeps_account (protected_of_code code) (fun h => (safe h).1) head
  · cases finishes

private theorem preApart_f2 {S₀ listed : List Bytes}
    (apart : PreApart (S₀ ++ listed ++ constantPres))
    {F : Frame.Run.Node} (frame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true)
    (sized : FrameSized F)
    (seeded : HashedAmong S₀ (did F.run))
    {y : Pos} (hy : ∀ b ∈ y.readPre, b ∈ S₀ ++ listed) :
    PreApart (frameHashes F ++ namedPre F ++ y.readPre) := by
  have hframe : ∀ b ∈ frameHashes F, b ∈ S₀ ++ listed := by
    intro b hb
    obtain ⟨node, inSpine, hashed⟩ := List.mem_filterMap.mp hb
    exact List.mem_append_left _ (spine_hashes_mem_seeds seeded frame.runsAs node inSpine b hashed)
  refine preApart_sub apart fun b hb => ?_
  apply List.mem_append_left
  rcases List.mem_append.mp hb with left | hy'
  · rcases List.mem_append.mp left with hf | hn
    · exact hframe b hf
    · unfold namedPre at hn
      by_cases hsel : calldataSelector F.start.context.calldata = Blanc.V4.selModifyLiquidity
      · rw [ite_eq_left hsel] at hn
        have selW := managerSelectorWord_of_selector (by decide) (hsel.trans selModifyLiquidity_eq)
        exact hframe b (manager_modifyLiquidity_readPre_mem_frameHashes frame finished sized selW b hn)
      · rw [ite_eq_right hsel] at hn; cases hn
  · exact hy b hy'

/-- Any segment of a manager frame `F` that does not write to `y`'s position record preserves
`positionLiquidity` and `positionLast` for `y`. -/
private theorem segment_keeps_position {S₀ listed : List Bytes}
    (apart : PreApart (S₀ ++ listed ++ constantPres))
    {F n m : Frame.Run.Node} (frame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true)
    (sized : FrameSized F) (facts : FrameEntryFacts F)
    (seeded : HashedAmong S₀ (did F.run))
    (nF : n ∈ Frame.Run.spine F.run) (finish : SegEndN n m)
    {y : Pos} (hy : ∀ b ∈ y.readPre, b ∈ S₀ ++ listed)
    (notOwner : ¬ (calldataSelector F.start.context.calldata = Blanc.V4.selModifyLiquidity ∧
      liquidityPos F = y)) :
    positionLiquidity (nodeWorldN m) y = positionLiquidity (nodeWorldN n) y ∧
      ∀ i : Fin 2, positionLast (nodeWorldN m) y i = positionLast (nodeWorldN n) y i := by
  have apart := preApart_f2 apart frame finished sized seeded hy
  have keepSlot (j : Nat) (hj : j < 3) :
      sload manager (nodeWorldN m) (hashSlot (positionPre y) j) =
        sload manager (nodeWorldN n) (hashSlot (positionPre y) j) := by
    refine segment_sload_eq_of_sstore_ne finish (hashSlot_lt _ _) (facts.spineHasCode' nF) ?_
    intro w hw _ store eq
    have wF : w ∈ Frame.Run.spine F.run := mem_spine_trans nF (List.mem_of_mem_take hw)
    exact notOwner (positionStoresOwned F frame finished sized y j w wF store hj eq apart)
  refine ⟨by unfold positionLiquidity; rw [keepSlot 0 (by decide)], fun i => ?_⟩
  unfold positionLast
  exact keepSlot (1 + i.val) (by omega)

/-- A non-update segment of a manager frame `F` that does not own any tracked position on `key`
(i.e. not `modifyLiquidity` on `key`) is `QuietOnPool`. -/
private theorem segment_quiet_nonOp {S₀ listed : List Bytes}
    (apart : PreApart (S₀ ++ listed ++ constantPres))
    {F n m : Frame.Run.Node} {prev : Option Frame.Run.Node} {Gstart Gend : Ghost} {key : PoolKey}
    (frame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true)
    (facts : FrameEntryFacts F)
    (seeded : HashedAmong S₀ (did F.run))
    (start : SegStartDone F prev n) (finish : SegEndN n m)
    (booksStart : RelOn (S₀ ++ listed) (nodeWorldN n) Gstart)
    (booksEnd : RelOn (S₀ ++ listed) (nodeWorldN m) Gend)
    (notModKey : ¬ (calldataSelector F.start.context.calldata = Blanc.V4.selModifyLiquidity ∧
      (frameKey F).id = key.id))
    (notUpdate : ¬ IsUpdateSegment F (feeSegmentPrev n prev) n key) :
    QuietOnPool (S₀ ++ listed) key (nodeWorldN n) (nodeWorldN m) := by
  let S := S₀ ++ listed
  have track : ∀ pre ∈ segPreN n m, pre ∈ S := fun pre prod => by
    obtain ⟨w, within, hashed⟩ := List.mem_filterMap.mp prod
    exact List.mem_append_left _ (spine_hashes_mem_seeds seeded frame.runsAs w
      (mem_spine_trans start.mem (List.mem_of_mem_take within)) pre hashed)
  have keepPos : ∀ y : Pos, y.key = key → (∀ b ∈ y.readPre, b ∈ S) →
      positionLiquidity (nodeWorldN m) y = positionLiquidity (nodeWorldN n) y ∧
        ∀ i : Fin 2, positionLast (nodeWorldN m) y i = positionLast (nodeWorldN n) y i := by
    intro y hk hy
    refine segment_keeps_position apart frame finished facts.sized' facts seeded
      start.mem finish hy ?_
    rintro ⟨hsel, hpos⟩
    apply notModKey
    refine ⟨hsel, ?_⟩
    have hkey : (liquidityPos F).key = y.key := congrArg Pos.key hpos
    change frameKey F = y.key at hkey
    rw [hkey, hk]
  refine ⟨fun y hk hy => (keepPos y hk hy).1, fun y hk hy => (keepPos y hk hy).2, ?_⟩
  intro y hk hy hpos i
  have hposStart : 0 < positionLiquidity (nodeWorldN n) y := by rwa [← (keepPos y hk hy).1]
  obtain ⟨ord, loS, hiS⟩ := position_ticks_of_relOn booksStart hy hposStart
  obtain ⟨_, loE, hiE⟩ := position_ticks_of_relOn booksEnd hy hpos
  rw [hk] at loS hiS loE hiE
  let r : TickRange := ⟨y.lo, y.hi, ord⟩
  have idMem : key.idPre ∈ S := by rw [← hk]; exact hy _ (by simp only [Pos.readPre, List.mem_cons, true_or])
  have baseMem : poolPre key ∈ S := by rw [← hk]; exact hy _ (by simp only [Pos.readPre, List.mem_cons, true_or, or_true])
  have loMem : tickPre key y.lo ∈ S := by rw [← hk]; exact hy _ (by simp only [Pos.readPre, List.mem_cons, true_or, or_true])
  have hiMem : tickPre key y.hi ∈ S := by rw [← hk]; exact hy _ (by simp only [Pos.readPre, List.mem_cons, true_or, or_true])
  have apartSeg : PreApart (S ++ segPreN n m ++ constantPres) := preApart_sub apart fun b hb => by
    rcases List.mem_append.mp hb with left | c
    · exact List.mem_append_left _ ((List.mem_append.mp left).elim id (track b))
    · exact List.mem_append_right _ c
  have freshSeg : FreshZero S (segPreN n m) (nodeWorldN n) := fun b hb absent => (absent (track b hb)).elim
  exact growthFrame_of_swap_modify growthFrameAt_swapCase growthFrameAt_modifyCase
    F S (feeSegmentPrev n prev) n m Gstart frame finished (allStaticProtectedKept F) facts.sized'
    (feeSegmentStart frame start) finish (priorFrameHashes_of_seeds seeded frame.runsAs listed)
    (facts.spineHasCode' start.mem) apartSeg freshSeg booksStart key r i notUpdate
    (mem_poolKeysOf_iff.mpr ⟨idMem, baseMem⟩) baseMem loMem hiMem loS hiS loE hiE

/-- Fold a suffix of `RelatedSegments` in which every manager segment is `QuietOnPool`. -/
private theorem opChain_of_quietSegments {S : List Bytes} {F : Frame.Run.Node} {key : PoolKey}
    {prev₀ n₀ last : Frame.Run.Node} (walk : RelatedSegments S F (some prev₀) n₀ last)
    (resumeChain : ∀ m ∈ Frame.Run.spine F.run, ∀ u, m.parentNext = some u → IsRanCall m = true →
      ∀ G, RelOn S (nodeWorldN m) G →
        OpChain S key (nodeWorldN m) (nodeWorldN u) (opsOf key (nodeRawItems m)))
    (quietSeg : ∀ prev n m, RelatedSegment S F prev n m →
      n ∈ Frame.Run.spine n₀.run → QuietOnPool S key (nodeWorldN n) (nodeWorldN m)) :
    OpChain S key (nodeWorldN n₀) (nodeWorldN last) (opsOf key (did n₀.run)) := by
  suffices aux : ∀ {prev n} (w : RelatedSegments S F prev n last),
      n ∈ Frame.Run.spine n₀.run →
      OpChain S key (nodeWorldN n) (nodeWorldN last) (opsOf key (did n.run)) from
    aux walk (spine_self_mem n₀)
  clear walk
  intro prev n w
  induction w with
  | @finish prev n m seg finishes =>
    intro hn
    have term := finishNode_shape finishes
    have noRan : IsRanCall m = false := by
      apply Bool.eq_false_iff.mpr; intro ran
      rw [(isRanCall_isCallNode ran).1] at term; cases term.2
    rw [opsOf_did_segEnd key seg.finish, opsOf_did_last key term.1, opsOf_nodeRawItems_noRan key noRan]
    exact .quiet (quietSeg prev n m seg hn)
  | @next prev n m u last seg advance rest ih =>
    intro hn
    have qSeg := quietSeg prev n m seg hn
    rw [opsOf_did_segEnd key seg.finish]
    have mInN₀ : m ∈ Frame.Run.spine n₀.run := mem_spine_trans hn seg.finish.1
    rcases advance with ⟨rfl, _⟩ | ⟨resumes, ran⟩
    · exact (ih mInN₀).prependQuiet qSeg
    · obtain ⟨G, books⟩ := seg.atEnd
      have mInF := mem_spine_trans seg.start.mem seg.finish.1
      have child := resumeChain m mInF u resumes ran G books
      have uInN₀ : u ∈ Frame.Run.spine n₀.run := mem_spine_trans mInN₀ (by
        rw [spine_of_parentNext_some resumes]; exact List.mem_cons_of_mem _ (spine_self_mem u))
      rw [opsOf_did_next key resumes]
      exact (child.append (ih uInN₀)).prependQuiet qSeg

/-- Same fold starting from `prev₀ = none` (used for non-op manager frames). -/
private theorem opChain_of_allQuietSegments {S : List Bytes} {F last : Frame.Run.Node} {key : PoolKey}
    (walk : RelatedSegments S F none F last)
    (resumeChain : ∀ m ∈ Frame.Run.spine F.run, ∀ u, m.parentNext = some u → IsRanCall m = true →
      ∀ G, RelOn S (nodeWorldN m) G →
        OpChain S key (nodeWorldN m) (nodeWorldN u) (opsOf key (nodeRawItems m)))
    (quietSeg : ∀ prev n m, RelatedSegment S F prev n m →
      QuietOnPool S key (nodeWorldN n) (nodeWorldN m)) :
    OpChain S key (nodeWorldN F) (nodeWorldN last) (opsOf key (did F.run)) := by
  suffices aux : ∀ {prev n} (w : RelatedSegments S F prev n last),
      OpChain S key (nodeWorldN n) (nodeWorldN last) (opsOf key (did n.run)) from
    aux walk
  clear walk
  intro prev n w
  induction w with
  | @finish prev n m seg finishes =>
    have term := finishNode_shape finishes
    have noRan : IsRanCall m = false := by
      apply Bool.eq_false_iff.mpr; intro ran
      rw [(isRanCall_isCallNode ran).1] at term; cases term.2
    rw [opsOf_did_segEnd key seg.finish, opsOf_did_last key term.1, opsOf_nodeRawItems_noRan key noRan]
    exact .quiet (quietSeg prev n m seg)
  | @next prev n m u last seg advance rest ih =>
    have qSeg := quietSeg prev n m seg
    rw [opsOf_did_segEnd key seg.finish]
    rcases advance with ⟨rfl, _⟩ | ⟨resumes, ran⟩
    · exact ih.prependQuiet qSeg
    · obtain ⟨G, books⟩ := seg.atEnd
      have mInF := mem_spine_trans seg.start.mem seg.finish.1
      have child := resumeChain m mInF u resumes ran G books
      rw [opsOf_did_next key resumes]
      exact (child.append ih).prependQuiet qSeg

private theorem swapCoreListed_mono {T S : List Bytes} {key : PoolKey} {v : Blanc.CL.PoolView}
    {q : Blanc.CL.SwapParams} (sub : ∀ b ∈ T, b ∈ S) (h : SwapCoreListed T key v q) :
    SwapCoreListed S key v q := fun pf lp sf hf x reach =>
  ⟨fun hstop => sub _ ((h pf lp sf hf x reach).1 hstop),
   fun hcross => sub _ ((h pf lp sf hf x reach).2 hcross)⟩

private theorem growthInside_add_u256 {w₁ w₂ : World} {key : PoolKey} {i : Fin 2} {lo hi : Int}
    {growth : Nat}
    (changes : feeGrowthInsideAt w₂ key i lo hi = (feeGrowthInsideAt w₁ key i lo hi + growth) % 2 ^ 256) :
    (feeGrowthInsideAt w₂ key i lo hi).toU256 = (feeGrowthInsideAt w₁ key i lo hi).toU256 + growth.toU256 := by
  rw [changes, Nat.toU256_add_toU256]
  apply U256.toNat_inj
  simp only [U256.toNat_toU256, Nat.lowBits, Nat.mod_mod]

private theorem totalGrowth_isInRange (y : Pos) (credits : List Blanc.CL.StepCredit) :
    totalGrowth (credits.filter (isInRange y)) = (Blanc.CL.creditsIn y.lo y.hi credits).toU256 := by
  rw [totalGrowth_eq_sum]
  congr 1

/-- **What a liquidity call's update segment does, over seeds** (the modify-liquidity branch of
`updateSegment_opStep`). For a manager frame that ran `modifyLiquidity` on the pool with key `key`
and returned, whose manager hashes are among the seeds `S₀`, and its update segment `n … m`: the
position the call names is on the pool with its preimages tracked; its liquidity moves by the
amount asked; its snapshot is the fee growth inside after (while it holds liquidity); the fees the
call reports on each side are the fees owed to it where the call reads the pool (`feesOwed`); every
other tracked position on the pool keeps its liquidity, its snapshots and (while it holds
liquidity) its fee growth inside; and the rest of the spine writes no storage of the manager. -/
theorem updateSegment_opStep_modify {S₀ listed : List Bytes}
    (apart : PreApart (S₀ ++ listed ++ constantPres))
    {F n m u : Frame.Run.Node} {prev : Option Frame.Run.Node} {made : Call} {resumed : World}
    {key : PoolKey} {Gstart Gend : Ghost} {sel : Nat}
    (view : ManagerCallOnView made F) (facts : FrameEntryFacts F)
    (ctxEq : made.message.context = F.start.context)
    (reply : ∀ out sf, F.exit = .ok (.finished out sf) → replyBytes? made.result = some out)
    (seeded : HashedAmong S₀ (did F.run))
    (idListed : key.idPre ∈ listed) (hpoolId : (frameKey F).id = key.id)
    (hBeforeSel : beforeSelOf made = some sel)
    (start : SegStartDone F prev n) (finish : SegEndN n m)
    (updStart : IsUpdateStart F sel (feeSegmentPrev n prev) n)
    (updNode : updateNode F sel = some u)
    (booksStart : RelOn (S₀ ++ listed) (nodeWorldN n) Gstart)
    (booksEnd : RelOn (S₀ ++ listed) (nodeWorldN m) Gend)
    (keepEntryPrice : KeepsPoolPrices (S₀ ++ listed) (nodeWorldN F) (nodeWorldN n))
    (hsel : calldataSelector F.start.context.calldata = selModifyLiquidity) :
    let S := S₀ ++ listed
    let op : PoolOp := ⟨made, did F.run, resumed⟩
    let p := positionNamed made
    (p.key = key ∧ (∀ b ∈ p.readPre, b ∈ S) ∧
      (positionLiquidity (nodeWorldN m) p : Int) = positionLiquidity op.reads p + op.liquidityAsked ∧
      (0 < positionLiquidity (nodeWorldN m) p → ∀ i : Fin 2,
        positionLast (nodeWorldN m) p i = feeGrowthInsideAt (nodeWorldN m) key i p.lo.val p.hi.val) ∧
      (∀ side : Side, op.feesReported side = some (feesOwed op.reads p side : Int)) ∧
      (∀ y : Pos, y.key = key → y ≠ p → (∀ b ∈ y.readPre, b ∈ S) →
        positionLiquidity (nodeWorldN m) y = positionLiquidity op.reads y ∧
        (∀ i : Fin 2, positionLast (nodeWorldN m) y i = positionLast op.reads y i) ∧
        (0 < positionLiquidity (nodeWorldN m) y → ∀ i : Fin 2,
          feeGrowthInsideAt (nodeWorldN m) key i y.lo y.hi = feeGrowthInsideAt op.reads key i y.lo y.hi))) ∧
    SpineSStoreP m (fun _ => False) := by
  let S := S₀ ++ listed
  let op : PoolOp := ⟨made, did F.run, resumed⟩
  have track : ∀ b ∈ segPreN n m, b ∈ S := fun b hb => by
    obtain ⟨w, within, hashed⟩ := List.mem_filterMap.mp hb
    exact List.mem_append_left _ (spine_hashes_mem_seeds seeded view.frame.runsAs w
      (mem_spine_trans start.mem (List.mem_of_mem_take within)) b hashed)
  have hreads : op.reads = nodeWorldN u := by
    unfold PoolOp.reads readsPoolIn; rw [hBeforeSel]; dsimp only
    exact (callInputs_atUpdate view.frame view.finished view.start updNode).2
  have selW : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda :=
    managerSelectorWord_of_selector (by decide) (hsel.trans selModifyLiquidity_eq)
  have hselEq : sel = liquidityBeforeSel F :=
    Option.some.inj (hBeforeSel.symm.trans (beforeSelOf_eq_modify view.calldata hsel))
  subst hselEq
  have hposEq : positionNamed made = liquidityPos F := positionNamed_eq_liquidityPos ctxEq
  have apartM : PreApart (S ++ segPreN n m ++ constantPres) := preApart_sub apart fun b hb => by
    rcases List.mem_append.mp hb with left | c
    · exact List.mem_append_left _ ((List.mem_append.mp left).elim id (track b))
    · exact List.mem_append_right _ c
  have freshM : FreshZero S (segPreN n m) (nodeWorldN n) :=
    fun b hb absent => (absent (track b hb)).elim
  have parseM : ParseZero S (S ++ segPreN n m) (nodeWorldN n) := by
    have same (b : Bytes) : b ∈ S ++ segPreN n m ↔ b ∈ S :=
      ⟨fun h => (List.mem_append.mp h).elim id (track b), List.mem_append_left _⟩
    exact ⟨fun a ha new => (new (mem_claimHoldersOf_iff.mpr ((same _).mp (mem_claimHoldersOf_iff.mp ha)))).elim,
      fun k hk new => (new ((mem_poolKeysOf_congr same k).mp hk)).elim,
      fun _ _ _ _ new hm => (new ((same _).mp hm)).elim⟩
  obtain ⟨⟨u', hu', hwu'⟩, hc1, hc7, ⟨out, sf, hex, hlen, hc4⟩, hquietM, hdistinct⟩ :=
    modifyLiquidity_feesOwed view.frame view.finished facts.sized' selW updStart finish
      (priorFrameHashes_of_seeds seeded view.frame.runsAs listed)
      (fun hb nz => keepEntryPrice (frameKey F) hb nz) apartM freshM parseM booksStart
  have huEq : u' = u := Option.some.inj (hu'.symm.trans updNode)
  subst huEq
  have hreadN : op.reads = nodeWorldN n := hreads.trans hwu'
  have hreadPre : ∀ b ∈ (liquidityPos F).readPre, b ∈ S := fun b hb => by
    have hmem := manager_modifyLiquidity_readPre_mem_frameHashes view.frame view.finished facts.sized' selW b hb
    obtain ⟨node, inSpine, hashed⟩ := List.mem_filterMap.mp hmem
    exact List.mem_append_left _ (spine_hashes_mem_seeds seeded view.frame.runsAs node inSpine b hashed)
  have hidFrame : (frameKey F).idPre ∈ S :=
    hreadPre (frameKey F).idPre (by show (frameKey F).idPre ∈ (liquidityPos F).readPre; exact List.mem_cons_self)
  have hfk : frameKey F = key :=
    key_eq_of_id keyOfPre_holds apart (List.mem_append_left _ hidFrame)
      (List.mem_append_left _ (List.mem_append_right _ idListed)) hpoolId
  have hposKey : (liquidityPos F).key = key := hfk
  refine ⟨?_, hquietM⟩
  change _ ∧ _ ∧ (positionLiquidity (nodeWorldN m) (positionNamed made) : Int) =
      positionLiquidity op.reads (positionNamed made) + op.liquidityAsked ∧ _
  rw [hposEq, hreadN]
  refine ⟨hposKey, hreadPre, ?_, ?_, ?_, ?_⟩
  · rw [show op.liquidityAsked = liquidityAsked F from liquidityAsked_eq view.calldata]
    exact hc1
  · intro hpos i
    rw [← hfk]
    exact hc7 hpos i
  · intro side
    unfold PoolOp.feesReported
    change (match replyBytes? made.result with
      | some out => if 64 ≤ out.length then some (balanceDeltaPart (replyWord out 1) side.idx) else none
      | none => none) = _
    rw [reply out sf hex]
    dsimp only
    rw [hlen, ite_eq_left (by decide), hc4 side.idx]
    have hdistP : (liquidityPos F).key.currency0 ≠ (liquidityPos F).key.currency1 := hdistinct
    rw [feesOwed_eq_fees hdistP]
    rfl
  · intro y hyk hne hyS
    have hkp := segment_keeps_position apart view.frame view.finished facts.sized' facts
      seeded start.mem finish hyS (fun h => hne h.2.symm)
    refine ⟨hkp.1, hkp.2, fun hpos i => ?_⟩
    have hposStart : 0 < positionLiquidity (nodeWorldN n) y := by rwa [← hkp.1]
    obtain ⟨ord, loS, hiS⟩ := position_ticks_of_relOn booksStart hyS hposStart
    obtain ⟨_, loE, hiE⟩ := position_ticks_of_relOn booksEnd hyS hpos
    rw [hyk] at loS hiS loE hiE
    let r : TickRange := ⟨y.lo, y.hi, ord⟩
    have notUpd : ¬ IsUpdateSegment F (feeSegmentPrev n prev) n key := by
      rintro ⟨_, ⟨hs, _⟩ | ⟨hd, _⟩⟩
      · exact (show selModifyLiquidity ≠ selSwap by decide +kernel) (hsel.symm.trans hs)
      · exact (show selModifyLiquidity ≠ selDonate by decide +kernel) (hsel.symm.trans hd)
    have idMem : key.idPre ∈ S := by rw [← hyk]; exact hyS _ (by simp only [Pos.readPre, List.mem_cons, true_or])
    have baseMem : poolPre key ∈ S := by rw [← hyk]; exact hyS _ (by simp only [Pos.readPre, List.mem_cons, true_or, or_true])
    have loMem : tickPre key y.lo ∈ S := by rw [← hyk]; exact hyS _ (by simp only [Pos.readPre, List.mem_cons, true_or, or_true])
    have hiMem : tickPre key y.hi ∈ S := by rw [← hyk]; exact hyS _ (by simp only [Pos.readPre, List.mem_cons, true_or, or_true])
    exact growthFrame_of_swap_modify growthFrameAt_swapCase growthFrameAt_modifyCase
      F S (feeSegmentPrev n prev) n m Gstart view.frame view.finished (allStaticProtectedKept F) facts.sized'
      (feeSegmentStart view.frame start) finish (priorFrameHashes_of_seeds seeded view.frame.runsAs listed)
      (facts.spineHasCode' start.mem) apartM freshM booksStart key r i notUpd
      (mem_poolKeysOf_iff.mpr ⟨idMem, baseMem⟩) baseMem loMem hiMem loS hiS loE hiE

/-- Swap branch of `updateSegment_opStep`. -/
private theorem updateSegment_opStep_swap {S₀ listed : List Bytes}
    (apart : PreApart (S₀ ++ listed ++ constantPres))
    {F n m u : Frame.Run.Node} {prev : Option Frame.Run.Node} {made : Call} {resumed : World}
    {key : PoolKey} {Gstart G₀ : Ghost} {sel : Nat}
    (view : ManagerCallOnView made F) (facts : FrameEntryFacts F)
    (seeded : HashedAmong S₀ (did F.run))
    (idListed : key.idPre ∈ listed) (hpoolId : (frameKey F).id = key.id)
    (hBeforeSel : beforeSelOf made = some sel)
    (start : SegStartDone F prev n) (finish : SegEndN n m)
    (updStart : IsUpdateStart F sel (feeSegmentPrev n prev) n)
    (updNode : updateNode F sel = some u)
    (booksStart : RelOn (S₀ ++ listed) (nodeWorldN n) Gstart)
    (booksEntry : RelOn (S₀ ++ listed) (nodeWorldN F) G₀)
    (hsel : calldataSelector F.start.context.calldata = selSwap) :
    let S := S₀ ++ listed
    let op : PoolOp := ⟨made, did F.run, resumed⟩
    (∀ y : Pos, y.key = key → (∀ b ∈ y.readPre, b ∈ S) →
      positionLiquidity (nodeWorldN m) y = positionLiquidity op.reads y ∧
      (∀ i : Fin 2, positionLast (nodeWorldN m) y i = positionLast op.reads y i)) ∧
    (∀ y : Pos, y.key = key → (∀ b ∈ y.readPre, b ∈ S) → 0 < positionLiquidity (nodeWorldN m) y →
      ∃ q res,
        swapParams op.call.message.context.calldata key ((beforeCallback op.inside selBeforeSwap).map (·.1.result)) = some q ∧
        Blanc.CL.swap (poolView op.reads key) q = .ok res ∧
        SwapCoreListed S key (poolView op.reads key) q ∧
        ∀ side : Side,
          (feeGrowthInsideAt (nodeWorldN m) key side.idx y.lo y.hi).toU256 =
            (feeGrowthInsideAt op.reads key side.idx y.lo y.hi).toU256 +
              if side.idx = (if Blanc.Chain.calldataWord op.call.message.context.calldata 5 ≠ 0 then 0 else 1) then
                totalGrowth (res.credits.filter (isInRange y))
              else 0) := by
  let S := S₀ ++ listed
  let op : PoolOp := ⟨made, did F.run, resumed⟩
  have track : ∀ b ∈ segPreN F m, b ∈ S := fun b hb => by
    obtain ⟨w, within, hashed⟩ := List.mem_filterMap.mp hb
    exact List.mem_append_left _ (spine_hashes_mem_seeds seeded view.frame.runsAs w
      (List.mem_of_mem_take within) b hashed)
  have hreads : op.reads = nodeWorldN u := by
    unfold PoolOp.reads readsPoolIn; rw [hBeforeSel]; dsimp only
    exact (callInputs_atUpdate view.frame view.finished view.start updNode).2
  have hEqUN : ∀ k, sload manager (nodeWorldN u) k = sload manager (nodeWorldN n) k :=
    Owed.update_prefix_of_recipientOK view.frame facts.recipient updStart updNode
  have hselEq : sel = selBeforeSwap :=
    Option.some.inj (hBeforeSel.symm.trans (beforeSelOf_eq_swap (by rw [view.calldata]; exact hsel)))
  subst hselEq
  have notMod : ¬ (calldataSelector F.start.context.calldata = Blanc.V4.selModifyLiquidity) :=
    fun h => (show selSwap ≠ Blanc.V4.selModifyLiquidity by
      rw [selSwap_eq, selModifyLiquidity_eq]; decide) (hsel.symm.trans h)
  have hkp : ∀ y : Pos, y.key = key → (∀ b ∈ y.readPre, b ∈ S) →
      positionLiquidity (nodeWorldN m) y = positionLiquidity op.reads y ∧
        ∀ i : Fin 2, positionLast (nodeWorldN m) y i = positionLast op.reads y i := by
    intro y _ hyS
    have h1 := segment_keeps_position apart view.frame view.finished facts.sized' facts
      seeded start.mem finish hyS (fun h => notMod h.1)
    have hreadsEq : positionLiquidity op.reads y = positionLiquidity (nodeWorldN n) y ∧
        ∀ i : Fin 2, positionLast op.reads y i = positionLast (nodeWorldN n) y i := by
      rw [hreads]
      exact ⟨by unfold positionLiquidity; rw [hEqUN], fun i => by unfold positionLast; rw [hEqUN]⟩
    exact ⟨h1.1.trans hreadsEq.1.symm, fun i => (h1.2 i).trans (hreadsEq.2 i).symm⟩
  refine ⟨hkp, fun y hyk hyS hpos => ?_⟩
  have hposN : 0 < positionLiquidity (nodeWorldN n) y := by
    have h1 := (segment_keeps_position apart view.frame view.finished facts.sized' facts
      seeded start.mem finish hyS (fun h => notMod h.1)).1
    rwa [← h1]
  obtain ⟨ord, loS, hiS⟩ := position_ticks_of_relOn booksStart hyS hposN
  rw [hyk] at loS hiS
  let r : TickRange := ⟨y.lo, y.hi, ord⟩
  have apartF : PreApart (S ++ segPreN F m ++ constantPres) := preApart_sub apart fun b hb => by
    rcases List.mem_append.mp hb with left | c
    · exact List.mem_append_left _ ((List.mem_append.mp left).elim id (track b))
    · exact List.mem_append_right _ c
  have idMem : key.idPre ∈ S := List.mem_append_right _ idListed
  have baseMem : poolPre key ∈ S := by rw [← hyk]; exact hyS _ (by simp only [Pos.readPre, List.mem_cons, true_or, or_true])
  have loMem : tickPre key y.lo ∈ S := by rw [← hyk]; exact hyS _ (by simp only [Pos.readPre, List.mem_cons, true_or, or_true])
  have hiMem : tickPre key y.hi ∈ S := by rw [← hyk]; exact hyS _ (by simp only [Pos.readPre, List.mem_cons, true_or, or_true])
  obtain ⟨q, hq, res, hres, hlisted, _, hgrowth⟩ :=
    swap_segment_listed (r := r) view.frame facts.recipient view.finished (allStaticProtectedKept F) facts.sized'
      hsel hpoolId updStart finish updNode apartF idMem baseMem loMem hiMem booksStart booksEntry loS hiS
  obtain ⟨hcb, _⟩ := callInputs_atUpdate view.frame view.finished view.start updNode
  have hlistedS : SwapCoreListed S key (poolView op.reads key) q := by
    rw [hreads]
    exact swapCoreListed_mono (fun b hb => (List.mem_append.mp hb).elim id (track b)) hlisted
  refine ⟨q, res, ?_, by rw [hreads]; exact hres, hlistedS, fun side => ?_⟩
  · dsimp only [op]; rw [view.calldata, hcb]; exact hq
  · have hgrow := growthInside_add_u256 (hgrowth side.idx)
    rw [feeGrowthInsideAt_congr (fun k => (hEqUN k).symm) key side.idx y.lo y.hi, ← hreads] at hgrow
    rw [hgrow]
    apply congrArg (_ + ·)
    dsimp only [op]
    rw [view.calldata]
    unfold paidOf
    by_cases hp : side.idx = (if Blanc.Chain.calldataWord F.start.context.calldata 5 ≠ 0 then 0 else 1)
    · rw [ite_eq_left hp, ite_eq_left hp, totalGrowth_isInRange]
    · rw [ite_eq_right hp, ite_eq_right hp]; rfl

/-- Donate branch of `updateSegment_opStep`. -/
private theorem updateSegment_opStep_donate {S₀ listed : List Bytes}
    (apart : PreApart (S₀ ++ listed ++ constantPres))
    {F n m u : Frame.Run.Node} {prev : Option Frame.Run.Node} {made : Call} {resumed : World}
    {key : PoolKey} {Gstart : Ghost} {sel : Nat}
    (view : ManagerCallOnView made F) (facts : FrameEntryFacts F)
    (seeded : HashedAmong S₀ (did F.run))
    (hpoolId : (frameKey F).id = key.id)
    (hBeforeSel : beforeSelOf made = some sel)
    (start : SegStartDone F prev n) (finish : SegEndN n m)
    (updStart : IsUpdateStart F sel (feeSegmentPrev n prev) n)
    (updNode : updateNode F sel = some u)
    (booksStart : RelOn (S₀ ++ listed) (nodeWorldN n) Gstart)
    (hsel : calldataSelector F.start.context.calldata = selDonate) :
    let S := S₀ ++ listed
    let op : PoolOp := ⟨made, did F.run, resumed⟩
    (∀ y : Pos, y.key = key → (∀ b ∈ y.readPre, b ∈ S) →
      positionLiquidity (nodeWorldN m) y = positionLiquidity op.reads y ∧
      (∀ i : Fin 2, positionLast (nodeWorldN m) y i = positionLast op.reads y i)) ∧
    (∀ y : Pos, y.key = key → (∀ b ∈ y.readPre, b ∈ S) → 0 < positionLiquidity (nodeWorldN m) y →
      ∀ side : Side, ∃ c,
        Blanc.CL.donateCredit (poolView op.reads key)
          (Blanc.Chain.calldataWord op.call.message.context.calldata 5)
          (Blanc.Chain.calldataWord op.call.message.context.calldata 6) side.idx = some c ∧
        (feeGrowthInsideAt (nodeWorldN m) key side.idx y.lo y.hi).toU256 =
          (feeGrowthInsideAt op.reads key side.idx y.lo y.hi).toU256 +
            totalGrowth ([c].filter (isInRange y))) := by
  let S := S₀ ++ listed
  let op : PoolOp := ⟨made, did F.run, resumed⟩
  have track : ∀ b ∈ segPreN F m, b ∈ S := fun b hb => by
    obtain ⟨w, within, hashed⟩ := List.mem_filterMap.mp hb
    exact List.mem_append_left _ (spine_hashes_mem_seeds seeded view.frame.runsAs w
      (List.mem_of_mem_take within) b hashed)
  have hreads : op.reads = nodeWorldN u := by
    unfold PoolOp.reads readsPoolIn; rw [hBeforeSel]; dsimp only
    exact (callInputs_atUpdate view.frame view.finished view.start updNode).2
  have hEqUN : ∀ k, sload manager (nodeWorldN u) k = sload manager (nodeWorldN n) k :=
    Owed.update_prefix_of_recipientOK view.frame facts.recipient updStart updNode
  have hselEq : sel = selBeforeDonate :=
    Option.some.inj (hBeforeSel.symm.trans (beforeSelOf_eq_donate (by rw [view.calldata]; exact hsel)))
  subst hselEq
  have notMod : ¬ (calldataSelector F.start.context.calldata = Blanc.V4.selModifyLiquidity) :=
    fun h => (show selDonate ≠ Blanc.V4.selModifyLiquidity by
      rw [selDonate_eq, selModifyLiquidity_eq]; decide) (hsel.symm.trans h)
  have hkp : ∀ y : Pos, y.key = key → (∀ b ∈ y.readPre, b ∈ S) →
      positionLiquidity (nodeWorldN m) y = positionLiquidity op.reads y ∧
        ∀ i : Fin 2, positionLast (nodeWorldN m) y i = positionLast op.reads y i := by
    intro y _ hyS
    have h1 := segment_keeps_position apart view.frame view.finished facts.sized' facts
      seeded start.mem finish hyS (fun h => notMod h.1)
    have hreadsEq : positionLiquidity op.reads y = positionLiquidity (nodeWorldN n) y ∧
        ∀ i : Fin 2, positionLast op.reads y i = positionLast (nodeWorldN n) y i := by
      rw [hreads]
      exact ⟨by unfold positionLiquidity; rw [hEqUN], fun i => by unfold positionLast; rw [hEqUN]⟩
    exact ⟨h1.1.trans hreadsEq.1.symm, fun i => (h1.2 i).trans (hreadsEq.2 i).symm⟩
  refine ⟨hkp, fun y hyk hyS hpos side => ?_⟩
  have hposN : 0 < positionLiquidity (nodeWorldN n) y := by
    have h1 := (segment_keeps_position apart view.frame view.finished facts.sized' facts
      seeded start.mem finish hyS (fun h => notMod h.1)).1
    rwa [← h1]
  obtain ⟨ord, _, _⟩ := position_ticks_of_relOn booksStart hyS hposN
  let r : TickRange := ⟨y.lo, y.hi, ord⟩
  have apartF : PreApart (S ++ segPreN F m ++ constantPres) := preApart_sub apart fun b hb => by
    rcases List.mem_append.mp hb with left | c
    · exact List.mem_append_left _ ((List.mem_append.mp left).elim id (track b))
    · exact List.mem_append_right _ c
  have freshF : FreshZero S (segPreN F m) (nodeWorldN F) :=
    fun b hb absent => (absent (track b hb)).elim
  have loMem : tickPre key y.lo ∈ S := by rw [← hyk]; exact hyS _ (by simp only [Pos.readPre, List.mem_cons, true_or, or_true])
  have hiMem : tickPre key y.hi ∈ S := by rw [← hyk]; exact hyS _ (by simp only [Pos.readPre, List.mem_cons, true_or, or_true])
  obtain ⟨c, hdon, hgrowth⟩ := donate_segment donateRefines F S (feeSegmentPrev n prev) n m u key r
    view.frame facts.recipient view.finished (allStaticProtectedKept F) facts.sized'
    hsel hpoolId updStart finish updNode apartF freshF loMem hiMem side.idx
  refine ⟨c, ?_, ?_⟩
  · dsimp only [op]; rw [view.calldata, hreads]; exact hdon
  · have hgrow := growthInside_add_u256 hgrowth
    rw [feeGrowthInsideAt_congr (fun k => (hEqUN k).symm) key side.idx y.lo y.hi, ← hreads] at hgrow
    rw [hgrow]
    apply congrArg (_ + ·)
    by_cases hr : r.Contains c.tick
    · have hir : isInRange y c = true := decide_eq_true hr
      rw [ite_eq_left hr, List.filter_cons_of_pos hir, List.filter_nil]
      change (c.growth.toNat).toU256 = c.growth + 0
      rw [U256.add_zero, toU256_toNat]
    · have hir : isInRange y c = false := decide_eq_false hr
      rw [ite_eq_right hr, List.filter_cons_of_neg (by rw [hir]; decide), List.filter_nil]
      rfl

/-- Build the `OpStep` for the update segment `n … m` of an op manager frame `F` on `key`,
together with `SpineSStoreP m (fun _ => False)` when `F` is `modifyLiquidity`. -/
private theorem updateSegment_opStep {S₀ listed : List Bytes}
    (apart : PreApart (S₀ ++ listed ++ constantPres))
    {F n m u : Frame.Run.Node} {prev : Option Frame.Run.Node} {made : Call} {resumed : World}
    {key : PoolKey} {Gstart Gend G₀ : Ghost} {sel : Nat}
    (view : ManagerCallOnView made F) (facts : FrameEntryFacts F)
    (ctxEq : made.message.context = F.start.context)
    (reply : ∀ out sf, F.exit = .ok (.finished out sf) → replyBytes? made.result = some out)
    (seeded : HashedAmong S₀ (did F.run))
    (idListed : key.idPre ∈ listed)
    (isOp : isOpOn key made = true)
    (hBeforeSel : beforeSelOf made = some sel)
    (start : SegStartDone F prev n) (finish : SegEndN n m)
    (updStart : IsUpdateStart F sel (feeSegmentPrev n prev) n)
    (updNode : updateNode F sel = some u)
    (booksStart : RelOn (S₀ ++ listed) (nodeWorldN n) Gstart)
    (booksEnd : RelOn (S₀ ++ listed) (nodeWorldN m) Gend)
    (booksEntry : RelOn (S₀ ++ listed) (nodeWorldN F) G₀)
    (keepEntryPrice : calldataSelector F.start.context.calldata = selModifyLiquidity →
      KeepsPoolPrices (S₀ ++ listed) (nodeWorldN F) (nodeWorldN n)) :
    OpStep (S₀ ++ listed) key ⟨made, did F.run, resumed⟩ (nodeWorldN m) ∧
      (calldataSelector F.start.context.calldata = selModifyLiquidity → SpineSStoreP m (fun _ => False)) := by
  have hreads : (PoolOp.mk made (did F.run) resumed).reads = nodeWorldN u := by
    unfold PoolOp.reads readsPoolIn; rw [hBeforeSel]; dsimp only
    exact (callInputs_atUpdate view.frame view.finished view.start updNode).2
  have hEqUN : ∀ k, sload manager (nodeWorldN u) k = sload manager (nodeWorldN n) k :=
    Owed.update_prefix_of_recipientOK view.frame facts.recipient updStart updNode
  have hRelReads : RelOn (S₀ ++ listed) (PoolOp.mk made (did F.run) resumed).reads Gstart := by
    rw [hreads]; exact relOn_sload hEqUN booksStart
  have hpoolId : (frameKey F).id = key.id := by
    have hop := of_decide_eq_true isOp; rw [view.calldata] at hop; exact hop.2.2.2.2
  refine ⟨⟨isOp, ⟨Gstart, hRelReads⟩, ⟨Gend, booksEnd⟩, ?_, ?_, ?_⟩, ?_⟩
  · intro hsel; rw [view.calldata] at hsel
    exact (updateSegment_opStep_modify apart view facts ctxEq reply seeded idListed
      hpoolId hBeforeSel start finish updStart updNode booksStart booksEnd (keepEntryPrice hsel) hsel).1
  · intro hsel; rw [view.calldata] at hsel
    exact updateSegment_opStep_swap apart view facts seeded idListed
      hpoolId hBeforeSel start finish updStart updNode booksStart booksEntry hsel
  · intro hsel; rw [view.calldata] at hsel
    exact updateSegment_opStep_donate apart view facts seeded
      hpoolId hBeforeSel start finish updStart updNode booksStart hsel
  · intro hsel
    exact (updateSegment_opStep_modify (resumed := resumed) apart view facts ctxEq reply seeded idListed
      hpoolId hBeforeSel start finish updStart updNode booksStart booksEnd (keepEntryPrice hsel) hsel).2

/-- Helper: if `beforeCall F sel = none` then `beforeCallback (did F.run) sel = none`, and if
`beforeCall F sel = some c` then `(beforeCallback (did F.run) sel).isSome = true`. -/
private theorem beforeCallback_isSome_iff {F u : Frame.Run.Node} {sel : Nat} {made : Call}
    (frame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true)
    (atEntry : made.start = F.start.state.world) (upd : updateNode F sel = some u) :
    (beforeCallback (did F.run) sel).isSome = (beforeCall F sel).isSome := by
  have h1 := (callInputs_atUpdate frame finished atEntry upd).1
  cases hb : beforeCall F sel with
  | none =>
    cases hc : beforeCallback (did F.run) sel with
    | none => rfl
    | some x =>
      simp only [hc, hb, beforeSpawn, Option.bind_none, Option.map_some, Option.map_none, reduceCtorEq] at h1
  | some c =>
    cases hc : beforeCallback (did F.run) sel with
    | some x => rfl
    | none =>
      have hsp : ∃ sp, nodeSpawn c = some sp := by
        unfold beforeCall at hb
        split at hb
        · split at hb
          · split at hb
            · cases hb; exact ⟨_, ‹_›⟩
            · cases hb
          · cases hb
        · cases hb
      obtain ⟨sp, hsp⟩ := hsp
      simp only [hc, hb, beforeSpawn, hsp, Option.bind_some, Option.map_none, Option.map_some, reduceCtorEq] at h1

/-- Helper: a `SegEndN F m` starting at `F` ends at `firstCallNode F` whenever `firstCallNode F = some c`. -/
private theorem segEnd_eq_firstCall {F c m : Frame.Run.Node}
    (frame : ManagerFrame F) (first : firstCallNode F = some c) (finish : SegEndN F m) : m = c := by
  unfold firstCallNode at first
  obtain ⟨cCall, j, hj, hcj, hprev⟩ := List.find?_eq_some_iff_getElem.mp first
  have cMem : c ∈ Frame.Run.spine F.run := hcj ▸ List.getElem_mem hj
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp finish.1
  have hiLt : i < (Frame.Run.spine F.run).length := (List.getElem?_eq_some_iff.mp hi).1
  have hmi : (Frame.Run.spine F.run)[i] = m := (List.getElem?_eq_some_iff.mp hi).2
  by_cases hlt : i < j
  · have notCall : IsCallNode m = false := by
      rw [← hmi]
      exact Bool.eq_false_iff.mpr fun h => by
        have hp := hprev i hlt
        rw [h] at hp; cases hp
    have mFin : IsFinishNode m = true := by
      have b := finish.2.1; rw [notCall, Bool.false_or] at b; exact b
    have term := finishNode_shape mFin
    have cInM : c ∈ Frame.Run.spine m.run :=
      spine_mem_drop F.run hi (by rw [List.getElem?_eq_getElem hj, hcj]) (Nat.le_of_lt hlt)
    rw [spine_of_parentNext_none term.1, List.mem_singleton] at cInM
    exact cInM.symm
  · by_cases heq : i = j
    · subst heq; exact hmi.symm.trans hcj
    · exfalso
      have jLtI : j < i := by omega
      have mInC : m ∈ Frame.Run.spine c.run :=
        spine_mem_drop F.run (by rw [List.getElem?_eq_getElem hj, hcj]) hi (Nat.le_of_lt jLtI)
      have cNeM : c ≠ m := fun eq =>
        (Nat.ne_of_lt jLtI) (spine_index_unique F.run (by rw [List.getElem?_eq_getElem hj, hcj, eq]) hi)
      rcases finish.2.2.2 c cMem mInC cNeM with quiet | ⟨rfl, _⟩
      · rw [cCall, Bool.true_or] at quiet; cases quiet
      · rw [managerFrame_entry_not_call frame] at cCall; cases cCall

/-- Non-manager frame `OpChain` walk along its spine. -/
private theorem opChain_nonManager {S : List Bytes} {F : Frame.Run.Node} {key : PoolKey}
    (facts : FrameEntryFacts F) (other : F.start.context.recipient ≠ manager)
    (finished : Frame.rawFinished F.exit = true) {e : Frame.Exit} (exited : F.exit = .ok e)
    (childChain : ∀ w ∈ Frame.Run.spine F.run, ∀ u, w.parentNext = some u → IsRanCall w = true →
      OpChain S key (nodeWorldN w) (nodeWorldN u) (opsOf key (nodeRawItems w))) :
    OpChain S key F.start.state.world e.state.world (opsOf key (did F.run)) := by
  have walk : ∀ len (w : Frame.Run.Node), (Frame.Run.spine w.run).length = len → w ∈ Frame.Run.spine F.run →
      OpChain S key (nodeWorldN w) e.state.world (opsOf key (did w.run)) := by
    intro len
    induction len using Nat.strong_induction_on with
    | h len ih =>
      intro w length member
      cases next : w.parentNext with
      | none =>
        obtain ⟨_, sameExit, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F w).mpr member
        obtain ⟨last, atEnd, atFinish⟩ := spine_last_finish w.run (sameExit ▸ finished)
        rw [spine_of_parentNext_none next, List.getLast?_singleton, Option.some.injEq] at atEnd
        subst last
        have noRan : IsRanCall w = false := by
          apply Bool.eq_false_iff.mpr; intro ran
          have notCall := (finishNode_shape atFinish).2
          rw [(isRanCall_isCallNode ran).1] at notCall; cases notCall
        rw [opsOf_did_last key next, opsOf_nodeRawItems_noRan key noRan]
        exact .quiet (.of_sload (finishNode_managerKept' facts member atFinish exited).sload_eq)
      | some u =>
        have uMem := mem_spine_trans member (by
          rw [spine_of_parentNext_some next]; exact List.mem_cons_of_mem _ (spine_self_mem u))
        have shorter : (Frame.Run.spine u.run).length < len := by
          rw [spine_of_parentNext_some next, List.length_cons] at length; omega
        have after := ih _ shorter u rfl uMem
        have stepChain : OpChain S key (nodeWorldN w) (nodeWorldN u) (opsOf key (nodeRawItems w)) := by
          have protectedManager := protected_of_code (facts.spineHasCode' member)
          by_cases ran : IsRanCall w = true
          · exact childChain w member u next ran
          · rw [opsOf_nodeRawItems_noRan key (Bool.eq_false_iff.mpr ran)]
            rcases parentNext_head next with ⟨pc, st, head, state⟩ | ⟨f, rs, pc, st, head, _⟩ |
              ⟨f, cr, raw, pc, st, head, _⟩
            · have recipient : w.start.context.recipient ≠ manager := by
                rw [spine_context F.run w member]; exact other
              have kept := head_keeps manager w recipient protectedManager
              unfold HeadKeeps at kept; rw [head] at kept
              exact .quiet (.of_sload fun k => by
                change sload manager u.start.state.world k = _; rw [state]; exact kept.sload_eq k)
            · have done : IsDoneCall w = true := by rw [IsDoneCall, head]
              exact .quiet (.of_sload (parentNext_done_keeps done next protectedManager).sload_eq)
            · exact (ran (by rw [IsRanCall, head])).elim
        rw [opsOf_did_next key next]
        exact stepChain.append after
  exact walk _ F rfl (spine_self_mem F)

private theorem firstCallNode_of_beforeCall {F c : Frame.Run.Node} {sel : Nat}
    (hb : beforeCall F sel = some c) : firstCallNode F = some c := by
  unfold beforeCall at hb
  cases hf : firstCallNode F with
  | none => rw [hf] at hb; cases hb
  | some x =>
    rw [hf] at hb
    dsimp only at hb
    cases hs : nodeSpawn x with
    | none => rw [hs] at hb; cases hb
    | some sp =>
      rw [hs] at hb
      dsimp only at hb
      split at hb
      · cases hb; rfl
      · cases hb

private theorem modifyLiquidity_beforeCall_world_ran {F c u : Frame.Run.Node}
    (frame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true) (sized : FrameSized F)
    (sel : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda)
    (hb : beforeCall F (liquidityBeforeSel F) = some c) (next : c.parentNext = some u) :
    nodeWorldN c = nodeWorldN F ∧ IsRanCall c = true := by
  have first := firstCallNode_of_beforeCall hb
  have cMem : c ∈ Frame.Run.spine F.run := List.mem_of_find?_eq_some first
  have cCall : IsCallNode c = true := List.find?_some first
  have cBound : (IsCallNode c || IsFinishNode c) = true := by rw [cCall, Bool.true_or]
  obtain ⟨addr, -, -, -, -⟩ := manager_modifyLiquidity_before frame finished sized sel cMem cBound
  obtain ⟨_, _, _, skipped | ⟨other, enabled, child⟩⟩ :=
    manager_modifyLiquidity_firstChild frame finished sized sel cMem cBound
  · have none := liquidity_beforeCall_none frame finished sized sel skipped.1
    rw [none] at hb; cases hb
  · obtain ⟨site, sp, first', -, -, atWorld, spawn, -, -, recipient, -, -⟩ := child
    have eq : site = c := Option.some.inj (first'.symm.trans first)
    subst eq
    have runs : hookRunsBefore F := (hookRunsBefore_iff addr).mpr ⟨other, enabled⟩
    exact ⟨atWorld, beforeHook_ran frame cMem next spawn recipient runs⟩

/-- Close a `RelatedSegments` walk starting at the update segment `(prevStart, nStart)` of an op
manager frame `F` on `key`: yields `op :: opsOf key (did nStart.run)` from `nStart` to `last`. -/
private theorem opChain_fromUpdateSegment {S₀ listed : List Bytes}
    (apart : PreApart (S₀ ++ listed ++ constantPres))
    {F nStart last uUpd : Frame.Run.Node} {prevStart : Option Frame.Run.Node}
    {made : Call} {resumed : World} {key : PoolKey} {G₀ : Ghost} {sel : Nat}
    (view : ManagerCallOnView made F) (facts : FrameEntryFacts F)
    (ctxEq : made.message.context = F.start.context)
    (reply : ∀ out sf, F.exit = .ok (.finished out sf) → replyBytes? made.result = some out)
    (seeded : HashedAmong S₀ (did F.run))
    (idListed : key.idPre ∈ listed)
    (hop : isOpOn key made = true)
    (hBeforeSel : beforeSelOf made = some sel)
    (hUpdStart : IsUpdateStart F sel (feeSegmentPrev nStart prevStart) nStart)
    (hUpdNode : updateNode F sel = some uUpd)
    (notUpdLater : ∀ prev' n' m', RelatedSegment (S₀ ++ listed) F prev' n' m' →
      n' ≠ nStart → ¬ IsUpdateSegment F (feeSegmentPrev n' prev') n' key)
    (hNotSelfCall : ∀ m, SegEndN nStart m → IsCallNode m = true → m ≠ nStart)
    (entryBooks : RelOn (S₀ ++ listed) (nodeWorldN F) G₀)
    (hKeepEntry : calldataSelector F.start.context.calldata = selModifyLiquidity →
      KeepsPoolPrices (S₀ ++ listed) (nodeWorldN F) (nodeWorldN nStart))
    (resumeOnly : ∀ m ∈ Frame.Run.spine F.run, ∀ u, m.parentNext = some u → IsRanCall m = true →
      ∀ G, RelOn (S₀ ++ listed) (nodeWorldN m) G →
        OpChain (S₀ ++ listed) key (nodeWorldN m) (nodeWorldN u) (opsOf key (nodeRawItems m)))
    (walkUpd : RelatedSegments (S₀ ++ listed) F prevStart nStart last) :
    OpChain (S₀ ++ listed) key (nodeWorldN nStart) (nodeWorldN last)
      (⟨made, did F.run, resumed⟩ :: opsOf key (did nStart.run)) := by
  let S := S₀ ++ listed
  have hreads : (PoolOp.mk made (did F.run) resumed).reads = nodeWorldN uUpd := by
    unfold PoolOp.reads readsPoolIn; rw [hBeforeSel]; dsimp only
    exact (callInputs_atUpdate view.frame view.finished view.start hUpdNode).2
  have hStartToReads : QuietOnPool S key (nodeWorldN nStart) (PoolOp.mk made (did F.run) resumed).reads := by
    rw [hreads]
    exact .of_sload (Owed.update_prefix_of_recipientOK view.frame facts.recipient hUpdStart hUpdNode)
  have tailQuiet : ∀ {prevM nM : Frame.Run.Node}
      (afterUpd : ∀ prev' n' m', RelatedSegment S F prev' n' m' → n' ∈ Frame.Run.spine nM.run →
        ¬ IsUpdateSegment F (feeSegmentPrev n' prev') n' key)
      (modQuiet : calldataSelector F.start.context.calldata = selModifyLiquidity →
        SpineSStoreP nM (fun _ => False))
      (restWalk : RelatedSegments S F (some prevM) nM last),
      OpChain S key (nodeWorldN nM) (nodeWorldN last) (opsOf key (did nM.run)) := by
    intro prevM nM afterUpd modQuiet restWalk
    refine opChain_of_quietSegments restWalk resumeOnly fun prev' n' m' seg hn' => ?_
    by_cases hmod : calldataSelector F.start.context.calldata = selModifyLiquidity
    · have qn' : SpineSStoreP n' (fun _ => False) :=
        fun w hw store => modQuiet hmod w (mem_spine_trans hn' hw) store
      exact QuietOnPool.of_sload_lt fun k hk =>
        sload_after_quiet seg.finish (facts.spineHasCode' seg.start.mem) (spine_self_mem n') seg.finish.1 qn' hk
    · obtain ⟨Gs, bs⟩ := seg.atStart
      obtain ⟨Ge, be⟩ := seg.atEnd
      exact segment_quiet_nonOp apart view.frame view.finished facts seeded
        seg.start seg.finish bs be (fun h => hmod h.1) (afterUpd prev' n' m' seg hn')
  cases walkUpd with
  | finish seg finishes =>
    obtain ⟨Gs, bs⟩ := seg.atStart
    obtain ⟨Ge, be⟩ := seg.atEnd
    obtain ⟨hStep, _⟩ := updateSegment_opStep apart view facts ctxEq reply seeded idListed
      hop hBeforeSel seg.start seg.finish hUpdStart hUpdNode bs be entryBooks hKeepEntry
    have term := finishNode_shape finishes
    have noRan : IsRanCall last = false := by
      apply Bool.eq_false_iff.mpr; intro ran
      rw [(isRanCall_isCallNode ran).1] at term; cases term.2
    rw [opsOf_did_segEnd key seg.finish, opsOf_did_last key term.1, opsOf_nodeRawItems_noRan key noRan]
    exact .step hStartToReads hStep (.quiet (.refl S key _))
  | @next _ _ m u _ seg advance rest =>
    obtain ⟨Gs, bs⟩ := seg.atStart
    obtain ⟨Ge, be⟩ := seg.atEnd
    obtain ⟨hStep, hModQuiet⟩ := updateSegment_opStep apart view facts ctxEq reply seeded idListed
      hop hBeforeSel seg.start seg.finish hUpdStart hUpdNode bs be entryBooks hKeepEntry
    rw [opsOf_did_segEnd key seg.finish]
    have mCall : IsCallNode m = true := by
      rcases advance with ⟨_, hd⟩ | ⟨_, hr⟩
      · exact isDoneCall_isCall hd
      · exact (isRanCall_isCallNode hr).1
    have mNeStart : m ≠ nStart := hNotSelfCall m seg.finish mCall
    have restChain : OpChain S key (nodeWorldN m) (nodeWorldN last) (opsOf key (did m.run)) := by
      rcases advance with ⟨rfl, _⟩ | ⟨resumes, ran⟩
      · exact tailQuiet (fun _ n' _ seg' hn' =>
          notUpdLater _ n' _ seg' (fun eq => mNeStart (spine_mem_antisymm seg.finish.1 (eq ▸ hn'))))
          hModQuiet rest
      · have mInF := mem_spine_trans seg.start.mem seg.finish.1
        have child := resumeOnly m mInF u resumes ran Ge be
        have uInM : u ∈ Frame.Run.spine m.run := by
          rw [spine_of_parentNext_some resumes]; exact List.mem_cons_of_mem _ (spine_self_mem u)
        have afterU := tailQuiet (fun _ n' _ seg' hn' =>
          notUpdLater _ n' _ seg' (fun eq => mNeStart (spine_mem_antisymm seg.finish.1 (mem_spine_trans uInM (eq ▸ hn')))))
          (fun hmod w hw store => hModQuiet hmod w (mem_spine_trans uInM hw) store) rest
        rw [opsOf_did_next key resumes]
        exact child.append afterU
    exact .step hStartToReads hStep restChain

/-- Late-effect (`beforeCall F sel = some c`) branch of `retainedManager_opChain`. -/
private theorem retainedManager_opChain_late {S₀ listed : List Bytes}
    (apart : PreApart (S₀ ++ listed ++ constantPres))
    {F last c uUpd : Frame.Run.Node} {made : Call} {resumed : World} {key : PoolKey} {G₀ : Ghost} {sel : Nat}
    (view : ManagerCallOnView made F) (facts : FrameEntryFacts F)
    (ctxEq : made.message.context = F.start.context)
    (reply : ∀ out sf, F.exit = .ok (.finished out sf) → replyBytes? made.result = some out)
    (seeded : HashedAmong S₀ (did F.run))
    (idListed : key.idPre ∈ listed)
    (hop : isOpOn key made = true) (hBeforeSel : beforeSelOf made = some sel)
    (hUpdNode : updateNode F sel = some uUpd) (hbc : beforeCall F sel = some c)
    (hLateEq : takesEffectLate made (did F.run) = (beforeCall F sel).isSome)
    (walk : RelatedSegments (S₀ ++ listed) F none F last)
    (entryBooks : RelOn (S₀ ++ listed) (nodeWorldN F) G₀)
    (resumeChain : ∀ m ∈ Frame.Run.spine F.run, ∀ u, m.parentNext = some u → IsRanCall m = true →
      ∀ G, RelOn (S₀ ++ listed) (nodeWorldN m) G →
        KeepsPoolPrices (S₀ ++ listed) (nodeWorldN m) (nodeWorldN u) ∧
        OpChain (S₀ ++ listed) key (nodeWorldN m) (nodeWorldN u) (opsOf key (nodeRawItems m))) :
    OpChain (S₀ ++ listed) key (nodeWorldN F) (nodeWorldN last)
      (opsOf key [.call made (did F.run) resumed]) := by
  let S := S₀ ++ listed
  have resumeOnly : ∀ m ∈ Frame.Run.spine F.run, ∀ u, m.parentNext = some u → IsRanCall m = true →
      ∀ G, RelOn S (nodeWorldN m) G →
        OpChain S key (nodeWorldN m) (nodeWorldN u) (opsOf key (nodeRawItems m)) :=
    fun m hm u hu ran G b => (resumeChain m hm u hu ran G b).2
  have hIsLate : takesEffectLate made (did F.run) = true := by rw [hLateEq, hbc]; rfl
  have hFirst : firstCallNode F = some c := firstCallNode_of_beforeCall hbc
  have hcNext : c.parentNext = some uUpd := by simpa only [updateNode, hbc] using hUpdNode
  have hcMem : c ∈ Frame.Run.spine F.run := List.mem_of_find?_eq_some hFirst
  have hcCall : IsCallNode c = true := List.find?_some hFirst
  rw [opsOf_op_call_late key hop hIsLate]
  obtain ⟨hSplit1, hSplit2⟩ := splitAfterFirstCall_did_firstCall key view.finished hFirst hcNext
  rw [hSplit1, hSplit2]
  cases walk with
  | finish seg₀ fin₀ =>
    exfalso
    have eq : last = c := segEnd_eq_firstCall view.frame hFirst seg₀.finish
    subst eq
    have term := finishNode_shape fin₀
    rw [hcCall] at term; cases term.2
  | @next _ _ m₀ u₀ _ seg₀ adv₀ rest₀ =>
    have eq : c = m₀ := (segEnd_eq_firstCall view.frame hFirst seg₀.finish).symm
    subst m₀
    have preQuiet : QuietOnPool S key (nodeWorldN F) (nodeWorldN c) := by
      by_cases hmod : calldataSelector F.start.context.calldata = selModifyLiquidity
      · have selW : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda :=
          managerSelectorWord_of_selector (by decide) (hmod.trans selModifyLiquidity_eq)
        have hselEq : sel = liquidityBeforeSel F :=
          Option.some.inj (hBeforeSel.symm.trans (beforeSelOf_eq_modify view.calldata hmod))
        have hworld := (modifyLiquidity_beforeCall_world_ran view.frame view.finished facts.sized' selW
          (hselEq ▸ hbc) hcNext).1
        exact QuietOnPool.of_sload (fun _ => by rw [hworld])
      · obtain ⟨Gs₀, bs₀⟩ := seg₀.atStart
        obtain ⟨Ge₀, be₀⟩ := seg₀.atEnd
        have notUpdF : ¬ IsUpdateSegment F (feeSegmentPrev F none) F key := by
          rintro ⟨_, ⟨hs, hus⟩ | ⟨hd, hus⟩⟩
          · have hselEq : sel = selBeforeSwap :=
              Option.some.inj (hBeforeSel.symm.trans (beforeSelOf_eq_swap (by rw [view.calldata]; exact hs)))
            rw [← hselEq] at hus; simp only [IsUpdateStart, hbc] at hus
            split at hus
            · exact not_mem_next hus.2 hcMem
            · have hcf : IsCallNode F = true := hus.2 ▸ hcCall
              rw [managerFrame_entry_not_call view.frame] at hcf; cases hcf
          · have hselEq : sel = selBeforeDonate :=
              Option.some.inj (hBeforeSel.symm.trans (beforeSelOf_eq_donate (by rw [view.calldata]; exact hd)))
            rw [← hselEq] at hus; simp only [IsUpdateStart, hbc] at hus
            split at hus
            · exact not_mem_next hus.2 hcMem
            · have hcf : IsCallNode F = true := hus.2 ▸ hcCall
              rw [managerFrame_entry_not_call view.frame] at hcf; cases hcf
        exact segment_quiet_nonOp apart view.frame view.finished facts seeded
          seg₀.start seg₀.finish bs₀ be₀ (fun h => hmod h.1) notUpdF
    rcases adv₀ with ⟨huC, hcDone⟩ | ⟨hcRes, hcRan⟩
    · subst u₀
      have hcNotRan : IsRanCall c = false := by
        apply Bool.eq_false_iff.mpr; intro ran
        rw [(isRanCall_isCallNode ran).2] at hcDone; cases hcDone
      have hNotMod : calldataSelector F.start.context.calldata ≠ selModifyLiquidity := by
        intro hmod
        have selW : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda :=
          managerSelectorWord_of_selector (by decide) (hmod.trans selModifyLiquidity_eq)
        have hselEq : sel = liquidityBeforeSel F :=
          Option.some.inj (hBeforeSel.symm.trans (beforeSelOf_eq_modify view.calldata hmod))
        have hran := (modifyLiquidity_beforeCall_world_ran view.frame view.finished facts.sized' selW
          (hselEq ▸ hbc) hcNext).2
        rw [hran] at hcNotRan; cases hcNotRan
      rw [opsOf_nodeRawItems_noRan key hcNotRan, List.nil_append]
      have hdidEq : opsOf key (did uUpd.run) = opsOf key (did c.run) := by
        rw [opsOf_did_next key hcNext, opsOf_nodeRawItems_noRan key hcNotRan, List.nil_append]
      rw [hdidEq]
      have hUpdStartC : IsUpdateStart F sel (feeSegmentPrev c (some c)) c := by
        simp only [IsUpdateStart, hbc, hcNotRan, Bool.false_eq_true, ↓reduceIte, feeSegmentPrev, hcDone]
        exact ⟨trivial, trivial⟩
      have hFromC := opChain_fromUpdateSegment (resumed := resumed) apart view facts ctxEq reply seeded idListed
        hop hBeforeSel hUpdStartC hUpdNode (fun prev' n' _ _ hne => by
          rintro ⟨_, ⟨hs, hus⟩ | ⟨hd, hus⟩⟩
          · have hselEq : sel = selBeforeSwap :=
              Option.some.inj (hBeforeSel.symm.trans (beforeSelOf_eq_swap (by rw [view.calldata]; exact hs)))
            rw [← hselEq] at hus; simp only [IsUpdateStart, hbc, hcNotRan, Bool.false_eq_true, ↓reduceIte] at hus
            exact hne hus.2
          · have hselEq : sel = selBeforeDonate :=
              Option.some.inj (hBeforeSel.symm.trans (beforeSelOf_eq_donate (by rw [view.calldata]; exact hd)))
            rw [← hselEq] at hus; simp only [IsUpdateStart, hbc, hcNotRan, Bool.false_eq_true, ↓reduceIte] at hus
            exact hne hus.2)
        (fun m hm _ eq => by
          have hnd := hm.2.2.1 eq; rw [eq, hcDone] at hnd; cases hnd)
        entryBooks (fun h => (hNotMod h).elim) resumeOnly rest₀
      exact hFromC.prependQuiet preQuiet
    · have huEq : u₀ = uUpd := Option.some.inj (hcRes.symm.trans hcNext)
      subst huEq
      obtain ⟨Ge₀, be₀⟩ := seg₀.atEnd
      obtain ⟨hChildPrice, hChildChain⟩ := resumeChain c hcMem u₀ hcNext hcRan Ge₀ be₀
      have hNotCallU : IsCallNode u₀ = false :=
        managerFrame_resume_not_call view.frame c hcMem hcCall u₀ hcNext
      have hNotDoneU : IsDoneCall u₀ ≠ true := fun done => by
        rw [isDoneCall_isCall done] at hNotCallU; cases hNotCallU
      have hUpdStartU : IsUpdateStart F sel (feeSegmentPrev u₀ (some c)) u₀ := by
        simp only [IsUpdateStart, hbc, hcRan, ↓reduceIte, feeSegmentPrev, ite_eq_right hNotDoneU]
        exact ⟨trivial, hcNext⟩
      have hKeepEntryU : calldataSelector F.start.context.calldata = selModifyLiquidity →
          KeepsPoolPrices S (nodeWorldN F) (nodeWorldN u₀) := by
        intro hmod
        have selW : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda :=
          managerSelectorWord_of_selector (by decide) (hmod.trans selModifyLiquidity_eq)
        have hselEq : sel = liquidityBeforeSel F :=
          Option.some.inj (hBeforeSel.symm.trans (beforeSelOf_eq_modify view.calldata hmod))
        have hworld := (modifyLiquidity_beforeCall_world_ran view.frame view.finished facts.sized' selW
          (hselEq ▸ hbc) hcNext).1
        intro k hk nz
        exact hChildPrice k hk (by rw [hworld]; exact nz)
      have hFromU := opChain_fromUpdateSegment (resumed := resumed) apart view facts ctxEq reply seeded idListed
        hop hBeforeSel hUpdStartU hUpdNode (fun prev' n' _ _ hne => by
          rintro ⟨_, ⟨hs, hus⟩ | ⟨hd, hus⟩⟩
          · have hselEq : sel = selBeforeSwap :=
              Option.some.inj (hBeforeSel.symm.trans (beforeSelOf_eq_swap (by rw [view.calldata]; exact hs)))
            rw [← hselEq] at hus; simp only [IsUpdateStart, hbc, hcRan, ↓reduceIte] at hus
            exact hne (Option.some.inj (hus.2.symm.trans hcNext))
          · have hselEq : sel = selBeforeDonate :=
              Option.some.inj (hBeforeSel.symm.trans (beforeSelOf_eq_donate (by rw [view.calldata]; exact hd)))
            rw [← hselEq] at hus; simp only [IsUpdateStart, hbc, hcRan, ↓reduceIte] at hus
            exact hne (Option.some.inj (hus.2.symm.trans hcNext)))
        (fun m _ mCall eq => by rw [eq, hNotCallU] at mCall; cases mCall)
        entryBooks hKeepEntryU resumeOnly rest₀
      exact (hChildChain.prependQuiet preQuiet).append hFromU

/-- A seeded manager frame produces an `OpChain` for `opsOf key [.call made (did F.run) resumed]`. -/
private theorem retainedManager_opChain {S₀ listed : List Bytes}
    (apart : PreApart (S₀ ++ listed ++ constantPres))
    {F last : Frame.Run.Node} {made : Call} {resumed : World} {key : PoolKey} {G₀ : Ghost}
    (view : ManagerCallOnView made F) (facts : FrameEntryFacts F)
    (ctxEq : made.message.context = F.start.context)
    (reply : ∀ out sf, F.exit = .ok (.finished out sf) → replyBytes? made.result = some out)
    (seeded : HashedAmong S₀ (did F.run))
    (idListed : key.idPre ∈ listed)
    (walk : RelatedSegments (S₀ ++ listed) F none F last)
    (entryBooks : RelOn (S₀ ++ listed) (nodeWorldN F) G₀)
    (resumeChain : ∀ m ∈ Frame.Run.spine F.run, ∀ u, m.parentNext = some u → IsRanCall m = true →
      ∀ G, RelOn (S₀ ++ listed) (nodeWorldN m) G →
        KeepsPoolPrices (S₀ ++ listed) (nodeWorldN m) (nodeWorldN u) ∧
        OpChain (S₀ ++ listed) key (nodeWorldN m) (nodeWorldN u) (opsOf key (nodeRawItems m))) :
    OpChain (S₀ ++ listed) key (nodeWorldN F) (nodeWorldN last)
      (opsOf key [.call made (did F.run) resumed]) := by
  let S := S₀ ++ listed
  have resumeOnly : ∀ m ∈ Frame.Run.spine F.run, ∀ u, m.parentNext = some u → IsRanCall m = true →
      ∀ G, RelOn S (nodeWorldN m) G →
        OpChain S key (nodeWorldN m) (nodeWorldN u) (opsOf key (nodeRawItems m)) :=
    fun m hm u hu ran G b => (resumeChain m hm u hu ran G b).2
  by_cases hop : isOpOn key made = true
  · have hcond := of_decide_eq_true hop
    rw [view.calldata] at hcond
    obtain ⟨_, _, _, hselDisj, _⟩ := hcond
    have hBeforeEx : ∃ sel, beforeSelOf made = some sel := by
      rcases hselDisj with hs | hd | hm
      · exact ⟨selBeforeSwap, beforeSelOf_eq_swap (by rw [view.calldata]; exact hs)⟩
      · exact ⟨selBeforeDonate, beforeSelOf_eq_donate (by rw [view.calldata]; exact hd)⟩
      · exact ⟨liquidityBeforeSel F, beforeSelOf_eq_modify view.calldata hm⟩
    obtain ⟨sel, hBeforeSel⟩ := hBeforeEx
    have hLate : takesEffectLate made (did F.run) = (beforeCallback (did F.run) sel).isSome := by
      unfold takesEffectLate; rw [hBeforeSel]
    obtain ⟨_, _, uUpd, _, _, hUpdNode⟩ := retainedManager_updateStart view.frame view.finished sel
    have hLateEq : takesEffectLate made (did F.run) = (beforeCall F sel).isSome :=
      hLate.trans (beforeCallback_isSome_iff view.frame view.finished view.start hUpdNode)
    cases hbc : beforeCall F sel with
    | none =>
      have hNotLate : takesEffectLate made (did F.run) = false := by rw [hLateEq, hbc]; rfl
      rw [opsOf_op_call_early key hop hNotLate]
      have hUpdStartF : IsUpdateStart F sel (feeSegmentPrev F none) F := by
        simp only [IsUpdateStart, hbc, feeSegmentPrev]
        split <;> exact ⟨rfl, trivial⟩
      refine opChain_fromUpdateSegment apart view facts ctxEq reply seeded idListed
        hop hBeforeSel hUpdStartF hUpdNode ?_ (fun m _ mCall eq => by
          rw [eq, managerFrame_entry_not_call view.frame] at mCall; cases mCall)
        entryBooks (fun _ _ _ h => h) resumeOnly walk
      intro prev' n' m' _ hne
      rintro ⟨_, ⟨hs, hus⟩ | ⟨hd, hus⟩⟩
      · have hselEq : sel = selBeforeSwap :=
          Option.some.inj (hBeforeSel.symm.trans (beforeSelOf_eq_swap (by rw [view.calldata]; exact hs)))
        rw [← hselEq] at hus; simp only [IsUpdateStart, hbc] at hus; exact hne hus.2
      · have hselEq : sel = selBeforeDonate :=
          Option.some.inj (hBeforeSel.symm.trans (beforeSelOf_eq_donate (by rw [view.calldata]; exact hd)))
        rw [← hselEq] at hus; simp only [IsUpdateStart, hbc] at hus; exact hne hus.2
    | some c =>
      exact retainedManager_opChain_late apart view facts ctxEq reply seeded idListed
        hop hBeforeSel hUpdNode hbc hLateEq walk entryBooks resumeChain
  · have hnot : isOpOn key made = false := Bool.eq_false_iff.mpr hop
    rw [opsOf_nonOp_call key hnot]
    have hcond : ¬ ((calldataSelector F.start.context.calldata = selSwap ∨
        calldataSelector F.start.context.calldata = selDonate ∨
        calldataSelector F.start.context.calldata = selModifyLiquidity) ∧ (frameKey F).id = key.id) := by
      rintro ⟨hsel, hpool⟩
      apply hop
      apply decide_eq_true
      refine ⟨by unfold RunsAs; rw [view.recipient]; exact view.frame.runsAs, view.ranCode, view.success, ?_, ?_⟩
      · rw [view.calldata]; exact hsel
      · rw [view.calldata]; exact hpool
    refine opChain_of_allQuietSegments walk resumeOnly fun prev n m seg => ?_
    obtain ⟨Gs, bs⟩ := seg.atStart
    obtain ⟨Ge, be⟩ := seg.atEnd
    exact segment_quiet_nonOp apart view.frame view.finished facts seeded seg.start seg.finish
      bs be (fun h => hcond ⟨.inr (.inr h.1), h.2⟩) (by
        rintro ⟨hpool, ⟨hs, _⟩ | ⟨hd, _⟩⟩
        · exact hcond ⟨.inl hs, hpool⟩
        · exact hcond ⟨.inr (.inl hd), hpool⟩)

private theorem poolBooks_nonManagerSpine' {S : List Bytes} {F : Frame.Run.Node} (facts : FrameEntryFacts F)
    (other : F.start.context.recipient ≠ manager)
    (resumeBooks : ∀ m ∈ Frame.Run.spine F.run, ∀ u, m.parentNext = some u → IsRanCall m = true →
      ∀ G, RelOn S (nodeWorldN m) G →
        ∃ G', RelOn S (nodeWorldN u) G' ∧ KeepsPoolPrices S (nodeWorldN m) (nodeWorldN u))
    {G : Ghost} (initial : RelOn S F.start.state.world G) :
    ∀ m ∈ Frame.Run.spine F.run, ∃ G', RelOn S (nodeWorldN m) G' ∧
      KeepsPoolPrices S F.start.state.world (nodeWorldN m) := by
  intro m member
  obtain ⟨i, atIndex⟩ := List.mem_iff_getElem?.mp member
  clear member
  induction i generalizing m with
  | zero =>
    rcases F with ⟨r, out, run⟩
    rw [spine_zero run, Option.some.injEq] at atIndex
    subst m
    exact ⟨G, initial, fun _ _ nonzero => nonzero⟩
  | succ i ih =>
    have before : i < (Frame.Run.spine F.run).length :=
      Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp atIndex).1
    let w := (Frame.Run.spine F.run)[i]
    have atPrior : (Frame.Run.spine F.run)[i]? = some w := List.getElem?_eq_getElem before
    have onSpine := List.mem_of_getElem? atPrior
    have edge := spine_next F.run i w m atPrior atIndex
    obtain ⟨G', books, price⟩ := ih w atPrior
    have protect : w.start.state.world.state.Protected manager := protected_of_code (facts.spineHasCode' onSpine)
    have after : ∃ G'', RelOn S (nodeWorldN m) G'' ∧ KeepsPoolPrices S (nodeWorldN w) (nodeWorldN m) := by
      rcases parentNext_head edge with ⟨pc, s, head, state⟩ | ⟨f, res, pc, s, head, _⟩ |
        ⟨f, cr, raw, pc, s, head, _⟩
      · have recipient : w.start.context.recipient ≠ manager := by
          rw [spine_context F.run w onSpine]; exact other
        have kept := head_keeps manager w recipient protect
        unfold HeadKeeps at kept; rw [head] at kept
        have hw : ∀ k, sload manager (nodeWorldN m) k = sload manager (nodeWorldN w) k := fun k => by
          change sload manager m.start.state.world k = _; rw [state]; exact kept.sload_eq k
        exact ⟨G', relOn_sload hw books, keepsPoolPrices_of_sload hw⟩
      · have done : IsDoneCall w = true := by rw [IsDoneCall, head]
        have hw := (parentNext_done_keeps done edge protect).sload_eq
        exact ⟨G', relOn_sload hw books, keepsPoolPrices_of_sload hw⟩
      · exact resumeBooks w onSpine m edge (by rw [IsRanCall, head]) G' books
    obtain ⟨G'', booksM, priceM⟩ := after
    exact ⟨G'', booksM, fun key listed nonzero => priceM key listed (price key listed nonzero)⟩

/-- The manager's spine walk over seeds: `manager_spineWalk` for a frame whose manager hashes
are among the seeds `S₀`, wherever it ran. -/
private theorem seededManager_spineWalk {S₀ listed : List Bytes}
    (apart : PreApart (S₀ ++ listed ++ constantPres))
    {F : Frame.Run.Node} (facts : FrameEntryFacts F) (frame : ManagerFrame F)
    (finished : Frame.rawFinished F.exit = true) (seeded : HashedAmong S₀ (did F.run))
    (resumeBooks : ∀ m ∈ Frame.Run.spine F.run, ∀ u, m.parentNext = some u → IsRanCall m = true →
      ∀ G, RelOn (S₀ ++ listed) (nodeWorldN m) G →
        ∃ G', RelOn (S₀ ++ listed) (nodeWorldN u) G' ∧
          KeepsPoolPrices (S₀ ++ listed) (nodeWorldN m) (nodeWorldN u))
    {G : Ghost} (initial : RelOn (S₀ ++ listed) F.start.state.world G) :
    ∃ m ∈ Frame.Run.spine F.run, IsFinishNode m = true ∧
      ∃ G', RelOn (S₀ ++ listed) (nodeWorldN m) G' ∧
        KeepsPoolPrices (S₀ ++ listed) F.start.state.world (nodeWorldN m) ∧
          RelatedSegments (S₀ ++ listed) F none F m :=
  manager_spineWalk facts frame finished facts.sized' apart
    (fun _ => priorFrameHashes_of_seeds seeded frame.runsAs listed)
    (fun _ _ _ start => segPreN_mem_seeds seeded frame.runsAs start)
    (fun _ _ start => seededSegment_priorUnlock apart facts finished seeded start)
    resumeBooks initial

/-- The books over seeds across a finished frame: `frame_poolBooks` with the seeded spine walk. -/
private theorem seededFrame_poolBooks {S₀ listed : List Bytes}
    (apart : PreApart (S₀ ++ listed ++ constantPres)) :
    ∀ F : Frame.Run.Node, FrameEntryFacts F → Frame.rawFinished F.exit = true →
      HashedAmong S₀ (did F.run) →
      ∀ G, RelOn (S₀ ++ listed) F.start.state.world G →
        ∀ e, F.exit = .ok e →
          ∃ G', RelOn (S₀ ++ listed) e.state.world G' ∧
            KeepsPoolPrices (S₀ ++ listed) F.start.state.world e.state.world :=
  frame_poolBooks (fun item => ∀ pre, managerHash? item = some pre → pre ∈ S₀)
    (fun _ facts frame finished seeded resumeBooks _ initial =>
      (seededManager_spineWalk apart facts frame finished seeded resumeBooks initial).imp
        fun _ ⟨member, finishes, G', books, prices, _⟩ => ⟨member, finishes, G', books, prices⟩)

/-- **Every seeded frame produces an `OpChain`** for `opsOf key [.call made (did F.run) resumed]`:
a finished frame whose manager hashes are among the seeds `S₀` (`HashedAmong`), wherever it ran,
entered with books over `S₀ ++ listed`. `retainedFrame_opChain` reads it for a frame of a block
of a history. -/
theorem seededFrame_opChain {S₀ listed : List Bytes}
    (apart : PreApart (S₀ ++ listed ++ constantPres))
    {key : PoolKey} (idListed : key.idPre ∈ listed) :
    ∀ F : Frame.Run.Node, FrameEntryFacts F → Frame.rawFinished F.exit = true →
      HashedAmong S₀ (did F.run) →
      ∀ G, RelOn (S₀ ++ listed) F.start.state.world G →
        ∀ (made : Call) resumed, made.message.context = F.start.context → made.start = F.start.state.world →
          made.ranCode = true → succeeded made.result = true →
          (∀ out sf, F.exit = .ok (.finished out sf) → replyBytes? made.result = some out) →
          ∀ e, F.exit = .ok e →
            OpChain (S₀ ++ listed) key F.start.state.world e.state.world
              (opsOf key [.call made (did F.run) resumed]) := by
  let S := S₀ ++ listed
  intro F
  induction F using Frame.Run.Node.strongRec with
  | step F ih =>
    intro facts finished seeded G initial made resumed context start ranCode success reply e exited
    have childCase : ∀ m ∈ Frame.Run.spine F.run, ∀ u, m.parentNext = some u → IsRanCall m = true →
        ∀ G, RelOn S (nodeWorldN m) G →
          (∃ G', RelOn S (nodeWorldN u) G' ∧ KeepsPoolPrices S (nodeWorldN m) (nodeWorldN u)) ∧
          OpChain S key (nodeWorldN m) (nodeWorldN u) (opsOf key (nodeRawItems m)) := by
      intro m onSpine u resumes ran GM atM
      have code := facts.spineHasCode' onSpine
      rcases m with ⟨running, out, run⟩
      cases run with
      | halt | callDoneEnd | callRanEnd => cases resumes
      | next | callDone => cases ran
      | @callRan _ f pending pc cr raw state _ stepped entered child returned rest =>
        let m : Frame.Run.Node := ⟨running, out, .callRan stepped entered child returned rest⟩
        let c : Frame.Run.Node := ⟨cr, raw, child⟩
        simp only [Frame.Run.Node.parentNext, Option.some.injEq] at resumes
        subst u
        have head : m.head = .callRan f cr raw pc state := rfl
        by_cases commits : Frame.settlementCommits f raw = true
        · obtain ⟨bytes, gas, sg, world, sub, trail, result⟩ := Frame.settlementCommits_iff.mp commits
          have childOf : Frame.Run.Node.Sub c m := List.mem_cons_self
          have smaller : Frame.Run.Node.lt c F := by
            by_cases same : m = F
            · exact .single (same ▸ childOf)
            · exact Relation.TransGen.trans (.single childOf)
                (((Frame.Run.Node.prefix_iff_mem_spine F m).mpr onSpine).lt same)
          have ok : succeeded (raw >>= settle f) = true := by rw [result]; rfl
          have childRetained : HashedAmong S₀ (did child) :=
            seeded.of_subset fun item seen => everywhere_of_spine F.run onSpine item
              (everywhere_of_keptChild stepped entered child returned rest ok item seen)
          have entryWords := (callRan_entry_words (a := manager) head code).1
          have childFacts := facts.childAt onSpine child stepped entered
          have childFinishes := Frame.finished_of_settlementCommits commits
          obtain ⟨ex, rawExit, _⟩ := Except.bind_eq_ok result
          have startsRelated : RelOn S cr.state.world GM := relOn_sload entryWords atM
          obtain ⟨G', books, prices⟩ := seededFrame_poolBooks apart c childFacts
            childFinishes childRetained GM startsRelated ex rawExit
          have exitKept := (return_keeps manager m f cr raw pc state head).1 ex rawExit commits
            (create_recipient_ne stepped code)
          have childPrice : KeepsPoolPrices S (nodeWorldN m) state.world :=
            keepsPoolPrices_trans (keepsPoolPrices_trans (keepsPoolPrices_of_sload entryWords) prices)
              (keepsPoolPrices_of_sload exitKept.sload_eq)
          refine ⟨⟨G', relOn_sload exitKept.sload_eq books, childPrice⟩, ?_⟩
          let item : Call := ⟨some running.context, f.message, true, cr.state.world, raw >>= settle f⟩
          have childReply : ∀ out' sf', c.exit = .ok (.finished out' sf') → replyBytes? item.result = some out' :=
            fun _ _ hex => settle_call_output hex ok
          have chain := ih c smaller childFacts childFinishes childRetained GM startsRelated item state.world
            (Frame.enter_run_context entered).symm rfl rfl ok childReply ex rawExit
          have shifted := chain.extendWords entryWords exitKept.sload_eq
          simpa only [nodeRawItems, Frame.Run.Node.head, did, List.take_succ_cons, List.take_zero,
            opsOf_step, ok, ↓reduceIte, item, c, m, nodeWorldN] using shifted
        · have rollback := (undo_world_all m f cr raw pc state head (Bool.eq_false_iff.mpr commits)).2 manager
          have words : ∀ k, sload manager state.world k = sload manager (nodeWorldN m) k := by
            intro k; unfold nodeWorldN sload; rw [rollback.1]
          have failed : succeeded (raw >>= settle f) = false := by
            apply Bool.eq_false_iff.mpr; intro ok; exact commits ok
          have notOp : isOpOn key ⟨some running.context, f.message, true, cr.state.world, raw >>= settle f⟩ = false := by
            simp only [isOpOn, failed, Bool.false_eq_true, false_and, and_false, decide_false]
          have hEmpty : opsOf key (nodeRawItems m) = [] := by
            simp only [m, nodeRawItems, Frame.Run.Node.head, did, List.take_succ_cons, List.take_zero,
              opsOf_step, failed, Bool.false_eq_true, ↓reduceIte, opsOf_nonOp_call key notOp, opsOf_nil]
          rw [hEmpty]
          exact ⟨⟨GM, relOn_sload words atM, keepsPoolPrices_of_sload words⟩,
            .quiet (.of_sload words)⟩
    have resumeBooks : ∀ m ∈ Frame.Run.spine F.run, ∀ u, m.parentNext = some u → IsRanCall m = true →
        ∀ G, RelOn S (nodeWorldN m) G →
          ∃ G', RelOn S (nodeWorldN u) G' ∧ KeepsPoolPrices S (nodeWorldN m) (nodeWorldN u) :=
      fun m member u next ran G books => (childCase m member u next ran G books).1
    by_cases isManager : F.start.context.recipient = manager
    · have frame : ManagerFrame F :=
        ⟨beq_iff_eq.mpr isManager, facts.executes isManager, facts.entered, facts.noStateGas⟩
      have view : ManagerCallOnView made F :=
        ⟨frame, finished, ranCode, success, congrArg CallContext.calldata context,
          congrArg CallContext.recipient context, start⟩
      obtain ⟨last, member, finishes, _, _, _, walk⟩ := seededManager_spineWalk apart facts
        frame finished seeded resumeBooks initial
      have chain := retainedManager_opChain (resumed := resumed) apart view facts context reply seeded idListed
        walk initial (fun m hm u hu ran G b =>
          ⟨(childCase m hm u hu ran G b).1.choose_spec.2, (childCase m hm u hu ran G b).2⟩)
      exact chain.extendWords (fun _ => rfl) (finishNode_managerKept' facts member finishes exited).sload_eq
    · have atSpine := poolBooks_nonManagerSpine' facts isManager resumeBooks initial
      have chain := opChain_nonManager (S := S) (key := key) facts isManager finished exited
        (fun m member u next ran => by
          obtain ⟨GM, books, _⟩ := atSpine m member
          exact (childCase m member u next ran GM books).2)
      have notOp : isOpOn key made = false := by
        have noRun : RunsAs manager made.message.context = false := by
          rw [context]
          exact Bool.eq_false_iff.mpr fun equal => isManager (beq_iff_eq.mp equal)
        simp only [isOpOn, noRun, Bool.false_eq_true, false_and, decide_false]
      rw [opsOf_nonOp_call key notOp]
      exact chain

/-- A top-level call's code starts with the manager's storage as at the call's checkpoint. -/
theorem root_entry_storage {root : TopLevel.Execution}
    (entry : enterWith root.frame root.frame.checkpoint = .run root.running)
    (code : RootCodeAt root manager managerCode) :
    StorageUnchanged manager root.frame.checkpoint.world.state root.running.state.world.state := by
  have codeSize : (root.frame.checkpoint.world.state.get manager).code.size ≠ 0 := by
    change (root.frame.checkpoint.world.state.getCode manager).size ≠ 0
    rw [code.checkpoint]; exact managerCode_size_ne
  exact ((enterWith_keeps_account manager root.frame root.frame.checkpoint
    (protected_of_code codeSize) code.depositOther).1 root.running entry).storage

/-- **A top-level call produces an `OpChain`, over seeds**, and carries the books from where its
code starts to where it settles: a call that enters as `RootEntry` says, with the manager's code in
place, whose manager hashes (when it succeeds) are among the seeds `S₀`, wherever it ran. -/
theorem seededRoot_opChain {S₀ listed : List Bytes}
    (apart : PreApart (S₀ ++ listed ++ constantPres))
    {root : TopLevel.Execution} (rootOK : RootEntry root)
    (seeded : succeeded root.settled = true → HashedAmong S₀ (did root.run))
    (entry : enterWith root.frame root.frame.checkpoint = .run root.running)
    (code : RootCodeAt root manager managerCode)
    {G : Ghost} (books : RelOn (S₀ ++ listed) root.frame.checkpoint.world G)
    {key : PoolKey} (idListed : key.idPre ∈ listed) :
    (∃ G', RelOn (S₀ ++ listed) (settledWorld root) G') ∧
      OpChain (S₀ ++ listed) key root.frame.checkpoint.world (settledWorld root)
        (opsOf key [executionDid root]) := by
  let S := S₀ ++ listed
  have entryKept := root_entry_storage entry code
  have runBooks : RelOn S root.running.state.world G := relOn_of_storageUnchanged entryKept books
  cases kept : succeeded root.settled with
  | false =>
    have failed : Frame.settlementCommits root.frame root.outcome = false := by
      apply Bool.eq_false_iff.mpr; intro commits
      obtain ⟨o, gas, meter, world, sub, trail, success⟩ := Frame.settlementCommits_iff.mp commits
      change succeeded (root.outcome >>= settle root.frame) = false at kept
      rw [success] at kept; cases kept
    have notOp : isOpOn key ⟨none, root.frame.message, true, root.running.state.world, root.settled⟩ = false := by
      simp only [isOpOn, kept, Bool.false_eq_true, false_and, and_false, decide_false]
    simp only [executionDid, kept, Bool.false_eq_true, ↓reduceIte, opsOf_nonOp_call key notOp, opsOf_nil]
    rw [settledWorld_of_not_commits failed]
    exact ⟨⟨G, books⟩, .quiet (.refl S key _)⟩
  | true =>
    have commits : Frame.settlementCommits root.frame root.outcome = true := by
      rcases result : root.settled with err | resultValue
      · rw [result] at kept; cases kept
      · cases resultValue with
        | halt | revert => rw [result] at kept; cases kept
        | success bytes gas meter world sub trail =>
          exact Frame.settlementCommits_iff.mpr ⟨bytes, gas, meter, world, sub, trail, result⟩
    obtain ⟨bytes, gas, meter, world, sub, trail, success⟩ := Frame.settlementCommits_iff.mp commits
    obtain ⟨ex, rawExit, settlement⟩ := Except.bind_eq_ok success
    have exitKept := (settle_world settlement).2 manager code.depositOther
    have settledState : settledWorld root = world := by unfold settledWorld TopLevel.Execution.settled; rw [success]
    have context := (Frame.enterWith_run entry).2.1
    have rootReply : ∀ out' sf', root.outcome = .ok (.finished out' sf') → replyBytes? root.settled = some out' :=
      fun _ _ hex => settle_call_output hex kept
    have facts := rootOK.facts code
    have finishes := Frame.finished_of_settlementCommits commits
    obtain ⟨G', exitBooks, _⟩ := seededFrame_poolBooks apart ⟨root.running, root.outcome, root.run⟩
      facts finishes (seeded kept) G runBooks ex rawExit
    have chain := seededFrame_opChain apart idListed
      ⟨root.running, root.outcome, root.run⟩ facts finishes (seeded kept) G runBooks
      ⟨none, root.frame.message, true, root.running.state.world, root.settled⟩ (settledWorld root)
      context.symm rfl rfl kept rootReply ex rawExit
    simp only [executionDid, kept, ↓reduceIte]
    rw [settledState] at chain ⊢
    exact ⟨⟨G', relOn_of_storageUnchanged exitKept.storage exitBooks⟩,
      chain.extendStorage entryKept exitKept.storage⟩

/-- Every retained frame produces an `OpChain` for `opsOf key [.call made (did F.run) resumed]`:
`seededFrame_opChain` for a frame of a block of a history. -/
theorem retainedFrame_opChain {hist : History} {block : Block.Run hist.cfg}
    (inHistory : block ∈ hist.runs) {listed : List Bytes} (separated : NoSlotCollision hist listed.toFinset)
    {key : PoolKey} (idListed : key.idPre ∈ listed) :
    ∀ F : Frame.Run.Node, FrameEntryFacts F → Frame.rawFinished F.exit = true →
      (∀ item ∈ everywhere (did F.run), item ∈ everywhere (blockDid block)) →
      ∀ G, RelOn (managerHashed hist ++ listed) F.start.state.world G →
        ∀ (made : Call) resumed, made.message.context = F.start.context → made.start = F.start.state.world →
          made.ranCode = true → succeeded made.result = true →
          (∀ out sf, F.exit = .ok (.finished out sf) → replyBytes? made.result = some out) →
          ∀ e, F.exit = .ok e →
            OpChain (managerHashed hist ++ listed) key F.start.state.world e.state.world
              (opsOf key [.call made (did F.run) resumed]) :=
  fun F facts finished retained =>
    seededFrame_opChain separated.preApart_listed idListed F facts finished
      (hashedAmong_of_retained inHistory retained)

private def opItems (key : PoolKey) (record : Body.OperationResult) : List PoolOp :=
  match record.execution? with
  | some root => opsOf key [executionDid root]
  | none => []

private theorem opChain_recordedBody {S : List Bytes} {key : PoolKey} {ctx : BlockContext}
    {At : State → Prop} {before after : Body.InterimResult} {ops : List BodyOperation}
    {records : List Body.OperationResult}
    (executed : Body.runRecorded ctx before ops = .ok ⟨records, after⟩)
    (preserve : ∀ {before after : Body.InterimResult} {op record},
      Body.stepRecorded ctx before op = .ok (record, after) → record ∈ records → At before.state →
        At after.state ∧ OpChain S key (stateWorld before.state) (stateWorld after.state) (opItems key record))
    (initial : At before.state) :
    At after.state ∧ OpChain S key (stateWorld before.state) (stateWorld after.state)
      ((records.filterMap Body.OperationResult.execution?).flatMap fun root => opsOf key [executionDid root]) := by
  induction ops generalizing before records with
  | nil =>
    rw [Body.runRecorded] at executed
    cases executed
    exact ⟨initial, .quiet (.refl S key _)⟩
  | cons op remaining ih =>
    rw [Body.runRecorded] at executed
    obtain ⟨⟨record, next⟩, accepted, following⟩ := Except.bind_eq_ok executed
    obtain ⟨⟨later, final⟩, followed, result⟩ := Except.bind_eq_ok following
    cases result
    obtain ⟨mid, firstChain⟩ := preserve accepted List.mem_cons_self initial
    obtain ⟨last, restChain⟩ := ih followed (fun ran member => preserve ran (List.mem_cons_of_mem _ member)) mid
    have combined := firstChain.append restChain
    refine ⟨last, ?_⟩
    cases entered : record.execution? with
    | none => simpa only [opItems, entered, List.filterMap_cons, List.nil_append] using combined
    | some root => simpa only [opItems, entered, List.filterMap_cons, List.flatMap_cons] using combined

private theorem topLevel_opChain {S : List Bytes} {key : PoolKey} {input : TopLevel.Input}
    {run : TopLevel.Result} (B : World → Prop)
    (keepsB : ∀ {w w' : World}, StorageUnchanged manager w.state w'.state → B w → B w')
    (noGas : input.message.context.block.rules.stateGas = none)
    (inputCode : InputCodeOK input) (code : input.checkpoint.world.state.getCode manager = managerCode)
    (noDeletion : manager ∉ input.checkpoint.selfDestructs) (accepted : TopLevel.run input = .ok run)
    (initial : B input.checkpoint.world)
    (rootChain : ∀ root, run.execution? = some root →
      enterWith root.frame root.frame.checkpoint = .run root.running → RootCodeAt root manager managerCode →
        B root.frame.checkpoint.world →
        B (settledWorld root) ∧
          OpChain S key root.frame.checkpoint.world (settledWorld root) (opsOf key [executionDid root])) :
    ((run.settlement input).state.getCode manager = managerCode ∧
      manager ∉ (run.settlement input).accountsToDelete) ∧
    B (stateWorld (run.settlement input).state) ∧
    OpChain S key input.checkpoint.world (stateWorld (run.settlement input).state)
      (match run.execution? with | some root => opsOf key [executionDid root] | none => []) := by
  have rootCode {root : TopLevel.Execution} (entered : run.execution? = some root) : RootCodeAt root manager managerCode :=
    topLevel_root_code_noStateGas managerCode_size_ne Owed.managerCode_not_designator noGas inputCode code accepted entered
  refine ⟨topLevel_settlement_code_noDeletion managerCode_size_ne Owed.managerCode_not_designator noGas
    inputCode code noDeletion accepted
    (fun _ entered v seen recipient => (code_in_root (rootCode entered) seen (beq_iff_eq.mpr recipient)).2.1), ?_⟩
  have contract : HoldsContractCode input.checkpoint.world manager := by
    change (input.checkpoint.world.state.getCode manager).size ≠ 0 ∧
      ¬ isValidDelegation (input.checkpoint.world.state.getCode manager)
    rw [code]
    exact ⟨managerCode_size_ne, Owed.managerCode_not_designator⟩
  rcases topLevel_settlement_storage contract noGas accepted with ⟨noRoot, keeps⟩ |
      ⟨root, entered, entry, before, after⟩
  · rw [noRoot]
    exact ⟨keepsB keeps initial, .quiet (.of_storageUnchanged keeps)⟩
  · rw [entered]
    have settled : StorageUnchanged manager (settledWorld root).state (run.settlement input).state := by
      rw [after]; exact StorageUnchanged.refl _ _
    obtain ⟨atSettled, chain⟩ := rootChain root entered entry (rootCode entered) (keepsB before initial)
    exact ⟨keepsB settled atSettled, chain.extendStorage before settled⟩

private theorem creditFold_storage' {α : Type} (payments : List α) (payee : α → Address) (amount : α → U256)
    {s : State} (code : s.getCode manager = managerCode) :
    StorageUnchanged manager s (payments.foldl (fun s payment => s.addBalance (payee payment) (amount payment)) s) :=
  (List.foldlRecOn (motive := fun st => st.getCode manager = managerCode ∧ StorageUnchanged manager s st)
    payments (fun s payment => s.addBalance (payee payment) (amount payment))
    ⟨code, StorageUnchanged.refl manager s⟩ (fun st ⟨coded, words⟩ payment _ => by
      have prot : st.Protected manager := protected_of_code (by change (st.getCode manager).size ≠ 0; rw [coded]; exact managerCode_size_ne)
      exact ⟨code_addBalance managerCode_size_ne coded _ _, words.trans (addBalance_storageUnchanged manager prot _ _)⟩)).2

/-- **The operations of a block body produce an `OpChain`**, for operations run under a fork
without state gas from a state with the manager's code, given an `OpChain` for each top-level call
they record that carries a property `B` of worlds (which every step keeping the manager's storage
keeps) from where the call is prepared to where it settles. The property is carried to the end. -/
theorem body_opChain {S : List Bytes} {key : PoolKey} {ctx : BlockContext}
    (noGas : ctx.rules.stateGas = none) (B : World → Prop)
    (keepsB : ∀ {w w' : World}, StorageUnchanged manager w.state w'.state → B w → B w')
    {before : Body.InterimResult} {ops : List BodyOperation} {ran : Body.RecordedResult}
    (executed : Body.runRecorded ctx before ops = .ok ran)
    (code : before.state.getCode manager = managerCode) (initial : B (stateWorld before.state))
    (rootChain : ∀ root ∈ ran.executions,
      enterWith root.frame root.frame.checkpoint = .run root.running → RootCodeAt root manager managerCode →
        B root.frame.checkpoint.world →
        B (settledWorld root) ∧
          OpChain S key root.frame.checkpoint.world (settledWorld root) (opsOf key [executionDid root])) :
    (ran.final.state.getCode manager = managerCode ∧ B (stateWorld ran.final.state)) ∧
      OpChain S key (stateWorld before.state) (stateWorld ran.final.state)
        (opsOf key (ran.executions.map executionDid)) := by
  obtain ⟨records, final⟩ := ran
  have folded := opChain_recordedBody (S := S) (key := key) (ctx := ctx)
    (At := fun s => s.getCode manager = managerCode ∧ B (stateWorld s))
    (before := before) (after := final) (records := records)
    executed (fun {before after op record} stepOk inRecs ⟨code, atBefore⟩ => by
      have rootIn (root) (entered : record.execution? = some root) :
          root ∈ (Body.RecordedResult.mk records final).executions :=
        List.mem_filterMap.mpr ⟨record, inRecs, entered⟩
      have codeAtRoot {root : TopLevel.Execution} (entered : record.execution? = some root) : RootCodeAt root manager managerCode :=
        stepRun_root_code managerCode_size_ne Owed.managerCode_not_designator noGas code stepOk entered
      have codeAfter := (stepRun_code_noDeletion managerCode_size_ne Owed.managerCode_not_designator noGas code stepOk
        (fun _ entered v seen recipient => (code_in_root (codeAtRoot entered) seen (beq_iff_eq.mpr recipient)).2.1)).1
      have quietStep {s : State} (keeps : StorageUnchanged manager before.state s) :
          B (stateWorld s) ∧ OpChain S key (stateWorld before.state) (stateWorld s) [] :=
        ⟨keepsB keeps atBefore, .quiet (.of_storageUnchanged keeps)⟩
      cases op with
      | transaction tx index =>
        simp only [Body.stepRecorded, Body.stepWith] at stepOk
        obtain ⟨⟨run, output⟩, ran, stepOk⟩ := Except.bind_eq_ok stepOk
        cases stepOk
        obtain ⟨admitted, prepared, preparedOk, entryEq, messageRan⟩ := transaction_run_input ran
        obtain ⟨inputCode, inputBlock, codeAtInput⟩ := transaction_prepare_code managerCode_size_ne code preparedOk
        obtain ⟨_, _, _, noDelete⟩ := transaction_prepare_start preparedOk
        have inputNoGas : run.entry.message.context.block.rules.stateGas = none := by rw [entryEq, inputBlock, noGas]
        have prepKeeps : StorageUnchanged manager (stateWorld before.state).state run.entry.checkpoint.world.state := by
          rw [show (stateWorld before.state).state = before.state from rfl, entryEq]
          exact transaction_prepare_storageUnchanged (by rw [code]; exact managerCode_size_ne) preparedOk
        obtain ⟨⟨settledCode, noDelete⟩, atSettled, chain⟩ := topLevel_opChain (S := S) (key := key) B keepsB
          inputNoGas (entryEq.symm ▸ inputCode) (entryEq.symm ▸ codeAtInput) (entryEq.symm ▸ noDelete manager)
          messageRan (keepsB prepKeeps atBefore) (fun root entered => rootChain root (rootIn root entered))
        have postKeeps : StorageUnchanged manager (run.messageResult.settlement run.entry).state run.state := by
          rw [← txSettledState_of_run ran]
          exact txSettledState_storageUnchanged managerCode_size_ne inputNoGas settledCode noDelete
        exact ⟨⟨codeAfter, keepsB (w := stateWorld (run.messageResult.settlement run.entry).state)
          (w' := stateWorld run.state) postKeeps atSettled⟩, chain.extendStorage prepKeeps postKeeps⟩
      | systemCall target data index =>
        simp only [Body.stepRecorded, Body.stepWith] at stepOk
        obtain ⟨bytes, _, stepOk⟩ := Except.bind_eq_ok stepOk
        obtain ⟨run, ran, stepOk⟩ := Except.bind_eq_ok stepOk
        cases stepOk
        obtain ⟨stateEq, atBlock, inputCode, noDelete, messageRan⟩ := systemRun_input (Except.mapError_eq_ok_iff.mp ran)
        have prepKeeps : StorageUnchanged manager (stateWorld before.state).state run.input.checkpoint.world.state := by
          rw [StorageUnchanged, stateWorld, stateEq]
        obtain ⟨_, atSettled, chain⟩ := topLevel_opChain (S := S) (key := key) B keepsB (by rw [atBlock, noGas])
          inputCode (by rw [stateEq, code]) (noDelete manager) messageRan (keepsB prepKeeps atBefore)
          (fun root entered => rootChain root (rootIn root entered))
        exact ⟨⟨codeAfter, atSettled⟩, chain.extendStorage prepKeeps (StorageUnchanged.refl _ _)⟩
      | requestCall kind target index =>
        simp only [Body.stepRecorded, Body.stepWith] at stepOk
        obtain ⟨run, ran, stepOk⟩ := Except.bind_eq_ok stepOk
        cases stepOk
        obtain ⟨stateEq, atBlock, inputCode, noDelete, messageRan⟩ := systemRun_input (requestCall_native ran)
        have prepKeeps : StorageUnchanged manager (stateWorld before.state).state run.input.checkpoint.world.state := by
          rw [StorageUnchanged, stateWorld, stateEq]
        obtain ⟨_, atSettled, chain⟩ := topLevel_opChain (S := S) (key := key) B keepsB (by rw [atBlock, noGas])
          inputCode (by rw [stateEq, code]) (noDelete manager) messageRan (keepsB prepKeeps atBefore)
          (fun root entered => rootChain root (rootIn root entered))
        exact ⟨⟨codeAfter, atSettled⟩, chain.extendStorage prepKeeps (StorageUnchanged.refl _ _)⟩
      | withdrawals payments index =>
        simp only [Body.stepRecorded, Body.stepWith] at stepOk
        cases stepOk
        refine ⟨⟨codeAfter, ?_⟩, ?_⟩ <;>
        · have keeps : StorageUnchanged manager before.state (payments.foldl withdrawalStep before.state) :=
            (List.foldlRecOn (motive := fun st => st.getCode manager = managerCode ∧ StorageUnchanged manager before.state st)
              payments withdrawalStep ⟨code, StorageUnchanged.refl manager before.state⟩ (fun st ⟨coded, words⟩ payment _ => by
                have prot : st.Protected manager := protected_of_code (by change (st.getCode manager).size ≠ 0; rw [coded]; exact managerCode_size_ne)
                unfold withdrawalStep
                exact ⟨code_addBalance managerCode_size_ne coded _ _, words.trans (addBalance_storageUnchanged manager prot _ _)⟩)).2
          first
          | exact (quietStep keeps).1
          | exact (quietStep keeps).2
      | rewards coinbase reward payments =>
        simp only [Body.stepRecorded, Body.stepWith] at stepOk
        cases stepOk
        let credited := before.state.addBalance coinbase reward.toU256
        have prot : before.state.Protected manager := protected_of_code (by change (before.state.getCode manager).size ≠ 0; rw [code]; exact managerCode_size_ne)
        have creditedCode : credited.getCode manager = managerCode := code_addBalance managerCode_size_ne code _ _
        have keeps := (addBalance_storageUnchanged manager prot coinbase reward.toU256).trans
          (creditFold_storage' (s := credited) payments Prod.fst (fun p => p.2.toU256) creditedCode)
        exact ⟨⟨codeAfter, (quietStep keeps).1⟩, (quietStep keeps).2⟩
      | depositRequests | checkAccessListLimit =>
        simp only [Body.stepRecorded, Body.stepWith] at stepOk
        obtain ⟨_, _, stepOk⟩ := Except.bind_eq_ok stepOk
        cases stepOk
        exact ⟨⟨codeAfter, atBefore⟩, .quiet (.refl S key _)⟩
      | buildAccessList =>
        simp only [Body.stepRecorded, Body.stepWith] at stepOk
        cases stepOk
        exact ⟨⟨codeAfter, atBefore⟩, .quiet (.refl S key _)⟩) ⟨code, initial⟩
  refine ⟨folded.1, ?_⟩
  rw [opsOf_roots]
  exact folded.2

/-- Every accepted block after a fresh block end produces an `OpChain` for `opsIn block key`
from `stateWorld block.parent.state` to `stateWorld block.post.state`. -/
theorem recordedBlock_opChain {hist : History} (forks : UnderManagerForks hist)
    {listed : List Bytes} (separated : NoSlotCollision hist listed.toFinset)
    {block : Block.Run hist.cfg} (inHistory : block ∈ hist.runs)
    (parentCode : block.parent.state.getCode manager = managerCode)
    (rootBooks : ∀ root ∈ block.body.executions, PoolBooksAtRoot (managerHashed hist ++ listed) root)
    {key : PoolKey} (idListed : key.idPre ∈ listed) :
    OpChain (managerHashed hist ++ listed) key (stateWorld block.parent.state) (stateWorld block.post.state)
      (opsIn block key) := by
  let ctx := initBlockContext block.fork block.parent block.block.header
  have noGas : ctx.rules.stateGas = none := forks.noStateGas block inHistory
  have accepted := block.run_eq
  unfold Block.runBodyRecorded at accepted
  obtain ⟨decoded, _, accepted⟩ := Except.bind_eq_ok accepted
  obtain ⟨⟨records, final⟩, executed, accepted⟩ := Except.bind_eq_ok accepted
  have body := (Except.ok.inj accepted).symm
  have post := block.post_state
  rw [body] at post
  change final.state = block.post.state at post
  have chain := (body_opChain (S := managerHashed hist ++ listed) (key := key) (ctx := ctx) noGas
    (fun _ => True) (fun _ _ => trivial) (before := Body.InterimResult.init block.parent.state)
    executed parentCode trivial (fun root member entry code _ => by
      have inBlock : root ∈ block.body.executions := by rw [body]; exact member
      obtain ⟨⟨G, books⟩, _⟩ := rootBooks root inBlock
      exact ⟨trivial, (seededRoot_opChain separated.preApart_listed (RootEntry.ofBlock inHistory inBlock)
        (fun kept => hashedAmong_of_retained inHistory (everywhere_of_keptRoot inBlock kept))
        entry code (relOn_of_storageUnchanged (root_entry_storage entry code).symm books) idListed).2⟩)).2
  rw [opsIn_eq_opsOf, blockDid, Block.BodyRecord.executions, body, ← post]
  exact chain

end Blanc.V4.Headline

import Blanc.CL.SwapCreditsCongr
import Blanc.Uniswap.V4.Proof.FeesOwedMoments

/-!
# Native proof of `Blanc.V4.Headline.v4_fees_owed_headline`

Chains of moments (`MomentChain`: a quiet stretch to the first moment, a `MomentStep` from each
moment to the next and from the last to an end world) join end to start, and the operations of an
`OpChain` (`FeesOwedMoments.lean`) form one. Over any chain of moments from a fresh manager this
file proves (`feesOwed_of_momentChain`):
1. Generalized Clause 1 (`positionLiquidity m.world y = replayedLiquidity moments y i`) for every
   position `y` on the pool whose read preimages are tracked;
2. Clause 2 (`op.feesReported side = some (feesOwed op.reads x side : Int)`) from `OpStep.onModify`;
3. Agreement of `positionsView moments i op.reads x.key` with the ghost model's `s.toView` on
   price, tick, fees, spacing, active liquidity, tick gross/net liquidity, and bitmap, bridging
   `callCredits` via `swapWith_congr_reads`, `swapWith_sim`, and `Blanc.CL.swapCredits_congr`;
4. Clause 3 (`accruedGrowthAfter` across every adjacent moment pair while `x` holds liquidity).
The moments of a pool in a history are such a chain (`momentsOnPool_momentChain`, splicing the
per-block `OpChain`s), which exports `v4_fees_owed_headline_native : v4_fees_owed_headline`.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Proof Blanc.Lift Blanc.Lift.Keys
open Blanc.Lift.UniswapV4.PoolManager

/-! ## 1. Moment transitions and chains of moments -/

/-- The execution world used by the moment-chain proof, with the empty transaction context at a
block boundary. -/
def Moment.world : Moment → World
  | .op operation => operation.reads
  | .blockEnd s => stateWorld s

private theorem Moment.world_state (m : Moment) : m.world.state = m.state := by
  cases m <;> rfl

/-- **Transition relation from one moment to a world**: from a block end, a quiet stretch; from an
operation, the operation's step and then a quiet stretch. -/
def MomentStep (S : List Bytes) (key : PoolKey) : Moment → World → Prop
  | .blockEnd s, wNext => QuietOnPool S key (stateWorld s) wNext
  | .op op, wNext => ∃ wAfter, OpStep S key op wAfter ∧ QuietOnPool S key wAfter wNext

theorem MomentStep.quiet {S : List Bytes} {key : PoolKey} {m : Moment} {w w' : World}
    (step : MomentStep S key m w) (q : QuietOnPool S key w w') : MomentStep S key m w' := by
  cases m with
  | blockEnd _ => exact QuietOnPool.trans step q
  | op _ =>
    obtain ⟨wAfter, st, q'⟩ := step
    exact ⟨wAfter, st, q'.trans q⟩

/-- **A chain of moments on pool `key`**, from world `w₀` to world `wEnd`: a quiet stretch from
`w₀` to the first moment's world, a `MomentStep` from each moment to the next one's world, and one
from the last moment to `wEnd` (a quiet stretch from `w₀` to `wEnd` if there is no moment). The
moments of a pool (`momentsOnPool`) form one from the end of the block the manager is read fresh
at; the generic fee statement `feesOwed_of_momentChain` reads clauses 1 to 3 off any. -/
structure MomentChain (S : List Bytes) (key : PoolKey) (w₀ : World) (ms : List Moment) (wEnd : World) :
    Prop where
  head : ∀ m, ms[0]? = some m → QuietOnPool S key w₀ m.world
  step : ∀ i m next, ms[i]? = some m → ms[i + 1]? = some next → MomentStep S key m next.world
  last : ∀ i m, ms[i]? = some m → i + 1 = ms.length → MomentStep S key m wEnd
  empty : ms = [] → QuietOnPool S key w₀ wEnd

theorem MomentChain.nil {S : List Bytes} {key : PoolKey} {w₀ wEnd : World}
    (q : QuietOnPool S key w₀ wEnd) : MomentChain S key w₀ [] wEnd :=
  ⟨fun _ hm => by simp only [List.getElem?_nil, reduceCtorEq] at hm,
   fun _ _ _ hm => by simp only [List.getElem?_nil, reduceCtorEq] at hm,
   fun _ _ hm => by simp only [List.getElem?_nil, reduceCtorEq] at hm,
   fun _ => q⟩

/-- One moment, from a quiet stretch to its world and its step to `wEnd`. -/
theorem MomentChain.single {S : List Bytes} {key : PoolKey} {w₀ wEnd : World} {m : Moment}
    (q : QuietOnPool S key w₀ m.world) (st : MomentStep S key m wEnd) :
    MomentChain S key w₀ [m] wEnd := by
  refine ⟨fun m' hm => ?_, fun i _ _ _ hnext => ?_, fun i m' hm hi => ?_, fun h => by cases h⟩
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at hm
    subst hm; exact q
  · have hlt := (List.getElem?_eq_some_iff.mp hnext).1
    simp only [List.length_singleton] at hlt
    omega
  · simp only [List.length_singleton] at hi
    obtain rfl : i = 0 := by omega
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hm
    subst hm; exact st

/-- **Two chains of moments join**, end world to start world. -/
theorem MomentChain.append {S : List Bytes} {key : PoolKey} {w₀ w₁ w₂ : World} {a b : List Moment}
    (ca : MomentChain S key w₀ a w₁) (cb : MomentChain S key w₁ b w₂) :
    MomentChain S key w₀ (a ++ b) w₂ := by
  refine ⟨fun m hm => ?_, fun i m next hm hnext => ?_, fun i m hm hi => ?_, fun h => ?_⟩
  · rcases a with _ | ⟨x, a⟩
    · exact (ca.empty rfl).trans (cb.head m hm)
    · exact ca.head m hm
  · by_cases h1 : i + 1 < a.length
    · rw [List.getElem?_append_left (Nat.lt_of_succ_lt h1)] at hm
      rw [List.getElem?_append_left h1] at hnext
      exact ca.step i m next hm hnext
    · by_cases h2 : i < a.length
      · rw [List.getElem?_append_left h2] at hm
        rw [List.getElem?_append_right (by omega), show i + 1 - a.length = 0 by omega] at hnext
        exact (ca.last i m hm (by omega)).quiet (cb.head next hnext)
      · rw [List.getElem?_append_right (by omega)] at hm
        rw [List.getElem?_append_right (by omega),
          show i + 1 - a.length = (i - a.length) + 1 by omega] at hnext
        exact cb.step (i - a.length) m next hm hnext
  · rw [List.length_append] at hi
    rcases b with _ | ⟨y, b⟩
    · rw [List.append_nil] at hm
      exact (ca.last i m hm (by simpa only [List.length_nil, Nat.add_zero] using hi)).quiet
        (cb.empty rfl)
    · have hge : a.length ≤ i := by simp only [List.length_cons] at hi; omega
      rw [List.getElem?_append_right hge] at hm
      exact cb.last (i - a.length) m hm (by omega)
  · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h
    exact (ca.empty rfl).trans (cb.empty rfl)

/-- **The operations of an `OpChain` are a chain of moments**, with the same end worlds. -/
theorem MomentChain.ofOpChain {S : List Bytes} {key : PoolKey} {w₁ w₂ : World} {ops : List PoolOp}
    (chain : OpChain S key w₁ w₂ ops) : MomentChain S key w₁ (ops.map .op) w₂ := by
  induction chain with
  | quiet q => exact .nil q
  | step q st _ ih =>
    exact (MomentChain.single (m := .op _) q ⟨_, st, .refl _ _ _⟩).append ih

/-- The operations of a block and its end, from the block's start to its end. -/
theorem MomentChain.ofBlock {S : List Bytes} {key : PoolKey} {w : World} {s : State}
    {ops : List PoolOp} (chain : OpChain S key w (stateWorld s) ops) :
    MomentChain S key w (ops.map .op ++ [.blockEnd s]) (stateWorld s) :=
  (MomentChain.ofOpChain chain).append
    (MomentChain.single (m := .blockEnd s) (.refl _ _ _) (QuietOnPool.refl S key (stateWorld s)))

/-- **Every operation of a chain of moments has a step.** -/
theorem MomentChain.opStep {S : List Bytes} {key : PoolKey} {w₀ wEnd : World} {ms : List Moment}
    (chain : MomentChain S key w₀ ms wEnd) {i : Nat} {op : PoolOp} (hm : ms[i]? = some (.op op)) :
    ∃ wAfter, OpStep S key op wAfter := by
  have hlt := (List.getElem?_eq_some_iff.mp hm).1
  by_cases hnext : i + 1 < ms.length
  · obtain ⟨wAfter, st, _⟩ := chain.step i (.op op) ms[i + 1] hm (List.getElem?_eq_getElem hnext)
    exact ⟨wAfter, st⟩
  · obtain ⟨wAfter, st, _⟩ := chain.last i (.op op) hm (by omega)
    exact ⟨wAfter, st⟩

private theorem momentChain_blocks {S : List Bytes} {key : PoolKey} :
    ∀ (blocks : List (Block.Run cfg)) (w₀ : World),
      (∀ (j : Nat) (hj : j < blocks.length),
        OpChain S key (stateWorld blocks[j].parent.state) (stateWorld blocks[j].post.state)
          (opsIn blocks[j] key)) →
      (∀ (h0 : 0 < blocks.length), stateWorld blocks[0].parent.state = w₀) →
      (∀ (j : Nat) (hj : j + 1 < blocks.length),
        (blocks[j]'(Nat.lt_of_succ_lt hj)).post = blocks[j + 1].parent) →
      ∃ wEnd, MomentChain S key w₀
        (blocks.flatMap fun b => (opsIn b key).map .op ++ [.blockEnd b.post.state]) wEnd
  | [], w₀, _, _, _ => ⟨w₀, .nil (.refl S key w₀)⟩
  | b :: rest, w₀, hchains, hstart, hlink => by
    rw [List.flatMap_cons]
    have hb : OpChain S key w₀ (stateWorld b.post.state) (opsIn b key) := by
      have h0 := hstart (by simp only [List.length_cons]; omega)
      have hc := hchains 0 (by simp only [List.length_cons]; omega)
      simp only [List.getElem_cons_zero] at h0 hc
      rwa [h0] at hc
    obtain ⟨wEnd, hrest⟩ := momentChain_blocks rest (stateWorld b.post.state)
      (fun j hj => hchains (j + 1) (by simp only [List.length_cons]; omega))
      (fun h0 => by
        have hl := hlink 0 (by simp only [List.length_cons]; omega)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hl
        exact congrArg (fun bc => stateWorld bc.state) hl.symm)
      (fun j hj => hlink (j + 1) (by simp only [List.length_cons]; omega))
    exact ⟨wEnd, (MomentChain.ofBlock hb).append hrest⟩

/-- **The moments of a pool from a fresh block end are a chain of moments**, over what the
manager hashed in the history with the listed preimages, from the world at that block's end. -/
theorem momentsOnPool_momentChain {hist : History} (forks : UnderManagerForks hist)
    {listed : List Bytes} (separated : NoSlotCollision hist listed.toFinset)
    {k : Nat} (fresh : FreshAtBlockEnd hist k) {key : PoolKey} (idListed : key.idPre ∈ listed) :
    ∃ wEnd, MomentChain (managerHashed hist ++ listed) key
      (stateWorld (hist.runs[k]'fresh.1).post.state) (momentsOnPool hist key k) wEnd := by
  let S := managerHashed hist ++ listed
  let w₀ := stateWorld (hist.runs[k]'fresh.1).post.state
  have books := poolBooks_fromFresh forks separated fresh
  have hk : k < hist.runs.length := fresh.1
  have hchains : ∀ (j : Nat) (hj : j < (hist.runs.drop (k + 1)).length),
      OpChain S key (stateWorld (hist.runs.drop (k + 1))[j].parent.state)
        (stateWorld (hist.runs.drop (k + 1))[j].post.state) (opsIn (hist.runs.drop (k + 1))[j] key) := by
    intro j hj
    have hj' : k + 1 + j < hist.runs.length := by rw [List.length_drop] at hj; omega
    have hidx : (hist.runs.drop (k + 1))[j] = hist.runs[k + 1 + j] := List.getElem_drop
    rw [hidx]
    have blockMem : hist.runs[k + 1 + j] ∈ hist.runs := List.getElem_mem _
    have atParent : hist.runs[k + 1 + j].parent.state.getCode manager = managerCode := by
      have bnd := consecutive_block_boundary hist.isHistory (k + j) (by omega)
      have hpeq : hist.runs[k + 1 + j].parent = (hist.runs[k + j]'(by omega)).post := by
        simpa only [show k + j + 1 = k + 1 + j by omega] using bnd.symm
      rw [hpeq]
      exact (books (k + j) (by omega) (by omega)).1.1
    have rbooks := (books (k + 1 + j) hj' (by omega)).2 (by omega)
    exact recordedBlock_opChain forks separated blockMem atParent rbooks idListed
  have hstart : ∀ (h0 : 0 < (hist.runs.drop (k + 1)).length),
      stateWorld (hist.runs.drop (k + 1))[0].parent.state = w₀ := by
    intro h0
    have hidx : (hist.runs.drop (k + 1))[0] = hist.runs[k + 1]'(by rw [List.length_drop] at h0; omega) :=
      List.getElem_drop
    rw [hidx]
    have bnd := consecutive_block_boundary hist.isHistory k (by rw [List.length_drop] at h0; omega)
    exact congrArg (fun bc => stateWorld bc.state) bnd.symm
  have hlink : ∀ (j : Nat) (hj : j + 1 < (hist.runs.drop (k + 1)).length),
      ((hist.runs.drop (k + 1))[j]'(Nat.lt_of_succ_lt hj)).post = (hist.runs.drop (k + 1))[j + 1].parent := by
    intro j hj
    have hj' : k + 1 + j + 1 < hist.runs.length := by rw [List.length_drop] at hj; omega
    have h1 : (hist.runs.drop (k + 1))[j]'(Nat.lt_of_succ_lt hj) = hist.runs[k + 1 + j]'(by omega) :=
      List.getElem_drop
    have h2 : (hist.runs.drop (k + 1))[j + 1] = hist.runs[k + 1 + j + 1] := by
      simpa only [Nat.add_assoc] using (List.getElem_drop (xs := hist.runs) (i := k + 1) (j := j + 1))
    rw [h1, h2]
    exact consecutive_block_boundary hist.isHistory (k + 1 + j) hj'
  obtain ⟨wEnd, htail⟩ := momentChain_blocks (S := S) (key := key) (hist.runs.drop (k + 1)) w₀ hchains hstart hlink
  refine ⟨wEnd, ?_⟩
  have hmomEq : momentsOnPool hist key k = [.blockEnd hist.runs[k].post.state] ++
      (hist.runs.drop (k + 1)).flatMap fun b => (opsIn b key).map .op ++ [.blockEnd b.post.state] := by
    unfold momentsOnPool
    rw [List.getElem?_eq_getElem hk]
    rfl
  rw [hmomEq]
  exact (MomentChain.single (m := .blockEnd hist.runs[k].post.state)
    (.refl S key w₀) (QuietOnPool.refl S key w₀)).append htail

/-! ## 2. Generalized Clause 1: position liquidity equals replayed liquidity -/

private theorem fresh_positionLiquidity_zero {S : List Bytes} {s : State} {y : Pos}
    (hfresh : FreshManager s) (apart : PreApart (S ++ constantPres))
    (hposS : positionPre y ∈ S) :
    positionLiquidity (stateWorld s) y = 0 := by
  have hslot : hashSlot (positionPre y) 0 < 2 ^ 256 := hashSlot_lt _ _
  have hne : (hashSlot (positionPre y) 0).toU256.toNat ≠ ownerSlot := by
    rw [U256.toNat_toU256_of_lt hslot]
    exact apart.2 (positionPre y) (List.mem_append_left _ hposS) 0 (mem_slotOffsets (by decide))
      ownerSlot (by unfold ownerSlot plainSlots; decide)
  have hzero : (s.getStorage manager).get (hashSlot (positionPre y) 0).toU256 = 0 := by
    rcases hfresh.2 (hashSlot (positionPre y) 0).toU256 with heq | hz
    · exact (hne heq).elim
    · exact hz
  unfold positionLiquidity sload stateWorld
  change bits ((s.getStorage manager).get (hashSlot (positionPre y) 0).toU256).toNat 0 128 = 0
  rw [hzero]
  rfl

private def momentDelta (y : Pos) : Moment → Int
  | .op op => if op.IsLiquidityCallOn y then op.liquidityAsked else 0
  | .blockEnd _ => 0

private theorem replayedLiquidity_zero (moments : List Moment) (y : Pos) :
    replayedLiquidity moments y 0 = 0 := by
  simp only [replayedLiquidity, List.take_zero, List.map_nil, List.sum_nil]

private theorem replayedLiquidity_succ {moments : List Moment} {i : Nat} {m : Moment}
    (hm : moments[i]? = some m) (y : Pos) :
    replayedLiquidity moments y (i + 1) =
      replayedLiquidity moments y i + momentDelta y m := by
  change ((moments.take (i + 1)).map (momentDelta y)).sum =
    ((moments.take i).map (momentDelta y)).sum + momentDelta y m
  rw [List.take_add_one, hm, Option.toList_some, List.map_append, List.map_singleton,
    List.sum_append, List.sum_singleton]

private theorem momentStep_positionLiquidity {S : List Bytes} {key : PoolKey}
    {m : Moment} {wNext : World} (hstep : MomentStep S key m wNext)
    {y : Pos} (hyk : y.key = key) (hyS : ∀ b ∈ y.readPre, b ∈ S) :
    (positionLiquidity wNext y : Int) =
      (positionLiquidity m.world y : Int) + momentDelta y m := by
  cases m with
  | blockEnd w =>
    dsimp only [momentDelta]
    rw [add_zero]
    exact congrArg (fun n : Nat => (n : Int)) (hstep.liq y hyk hyS)
  | op op =>
    obtain ⟨wAfter, hOp, hQuiet⟩ := hstep
    rw [hQuiet.liq y hyk hyS]
    dsimp only [momentDelta]
    by_cases hmod : calldataSelector op.call.message.context.calldata = selModifyLiquidity
    · obtain ⟨_, _, hSelfLiq, _, _, hOther⟩ := hOp.onModify hmod
      by_cases hsame : positionNamed op.call = y
      · have his : op.IsLiquidityCallOn y := ⟨hmod, hsame⟩
        rw [ite_eq_left his, ← hsame]
        exact hSelfLiq
      · have hnot : ¬ op.IsLiquidityCallOn y := fun h => hsame h.2
        rw [ite_eq_right hnot, add_zero]
        exact congrArg (fun n : Nat => (n : Int)) (hOther y hyk (Ne.symm hsame) hyS).1
    · have hnot : ¬ op.IsLiquidityCallOn y := fun h => hmod h.1
      rw [ite_eq_right hnot, add_zero]
      have hcond := of_decide_eq_true hOp.isOp
      rcases hcond.2.2.2.1 with hsw | hdn | hmd
      · exact congrArg (fun n : Nat => (n : Int)) ((hOp.onSwap hsw).1 y hyk hyS).1
      · exact congrArg (fun n : Nat => (n : Int)) ((hOp.onDonate hdn).1 y hyk hyS).1
      · exact (hmod hmd).elim

/-- Generalized Clause 1: holds for EVERY position `y` on `key` whose read preimages are in `S`. -/
private theorem replayedLiquidity_eq_positionLiquidity {S : List Bytes} {key : PoolKey}
    {moments : List Moment} {s₀ : State}
    (hfresh : FreshManager s₀) (apart : PreApart (S ++ constantPres))
    (hhead : ∀ m, moments[0]? = some m → QuietOnPool S key (stateWorld s₀) m.world)
    (hsteps : ∀ i m next, moments[i]? = some m → moments[i + 1]? = some next → MomentStep S key m next.world)
    {y : Pos} (hyk : y.key = key) (hyS : ∀ b ∈ y.readPre, b ∈ S) :
    ∀ i m, moments[i]? = some m → (positionLiquidity m.world y : Int) = replayedLiquidity moments y i := by
  intro i
  induction i with
  | zero =>
    intro m hm
    rw [replayedLiquidity_zero, (hhead m hm).liq y hyk hyS]
    have hposS : positionPre y ∈ S := hyS _ (by simp only [Pos.readPre, List.mem_cons, true_or, or_true])
    exact congrArg (fun n : Nat => (n : Int)) (fresh_positionLiquidity_zero hfresh apart hposS)
  | succ i ih =>
    intro next hnext
    have hlt : i < moments.length := Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp hnext).1
    let m := moments[i]
    have hm : moments[i]? = some m := List.getElem?_eq_getElem hlt
    rw [replayedLiquidity_succ hm y, ← ih m hm]
    exact momentStep_positionLiquidity (hsteps i m next hm hnext) hyk hyS

/-! ## 3. `positionsView` agreement with the ghost model's `s.toView` -/

private theorem kOf_posOf (key : PoolKey) (pk : Blanc.CL.Model.V4KeyW) :
    kOf (posOf key pk) = pk := by
  rcases pk with ⟨⟨owner, lo, hi, salt⟩, howner, hlo, hhi, hsalt⟩
  apply Subtype.ext
  unfold kOf posOf
  dsimp only
  have h1 : owner.toU256.toAddress.toU256.toNat = owner :=
    owner_toAddress_inj (Blanc.Chain.Address.toU256_toNat_lt _) howner (by rw [toU256_toNat, toAddress_toU256])
  have h2 : salt.toU256.toNat = salt := U256.toNat_toU256_of_lt hsalt
  rw [h1, h2]

private theorem positionsOn_props {S : List Bytes} {key : PoolKey} {moments : List Moment}
    (hop : ∀ (i : Nat) (op : PoolOp), moments[i]? = some (Moment.op op) → ∃ wAfter, OpStep S key op wAfter)
    {y : Pos} (hy : y ∈ positionsOn moments) :
    y.key = key ∧ ∀ b ∈ y.readPre, b ∈ S := by
  unfold positionsOn at hy
  rw [List.mem_toFinset, List.mem_filterMap] at hy
  obtain ⟨m, hmMem, hmEq⟩ := hy
  cases m with
  | blockEnd _ => cases hmEq
  | op op =>
    dsimp only at hmEq
    by_cases hmod : calldataSelector op.call.message.context.calldata = selModifyLiquidity
    · rw [ite_eq_left hmod, Option.some.injEq] at hmEq
      subst hmEq
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hmMem
      obtain ⟨wAfter, hOp⟩ := hop j op hj
      obtain ⟨hpk, hpS, _, _, _, _⟩ := hOp.onModify hmod
      exact ⟨hpk, hpS⟩
    · rw [ite_eq_right hmod] at hmEq
      cases hmEq

private theorem replayedLiquidity_pos_mem_positionsOn {moments : List Moment} {y : Pos} {i : Nat}
    (hpos : 0 < replayedLiquidity moments y i) :
    y ∈ positionsOn moments := by
  have hex : ∃ m ∈ moments.take i,
      (match m with | .op op => if op.IsLiquidityCallOn y then op.liquidityAsked else 0 | .blockEnd _ => 0) ≠ 0 := by
    by_contra hall
    have hzero : replayedLiquidity moments y i = 0 := by
      unfold replayedLiquidity
      have h0 : ∀ x ∈ (moments.take i).map (fun
          | .op op => if op.IsLiquidityCallOn y then op.liquidityAsked else 0
          | .blockEnd _ => 0), x = 0 := by
        intro x hx
        obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
        by_contra hne
        exact hall ⟨m, hm, hne⟩
      exact List.sum_eq_zero h0
    omega
  obtain ⟨m, hmTake, hne⟩ := hex
  have hmMem : m ∈ moments := List.mem_of_mem_take hmTake
  cases m with
  | blockEnd _ => exact (hne rfl).elim
  | op op =>
    by_cases his : op.IsLiquidityCallOn y
    · unfold positionsOn
      rw [List.mem_toFinset, List.mem_filterMap]
      exact ⟨.op op, hmMem, by simp only [his.1, ↓reduceIte, his.2]⟩
    · dsimp only at hne
      rw [ite_eq_right his] at hne
      exact (hne rfl).elim

private theorem live_subset_positionsOn_image {S : List Bytes} {key : PoolKey}
    {moments : List Moment} {i : Nat} {w : World} {s : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW}
    (hidS : key.idPre ∈ S) (hpoolS : poolPre key ∈ S)
    (hI : Blanc.CL.Model.Inv s) (hR : Blanc.CL.Model.Refines (poolStoreOn S w key) s)
    (hGen1 : ∀ y : Pos, y.key = key → (∀ b ∈ y.readPre, b ∈ S) →
      (positionLiquidity w y : Int) = replayedLiquidity moments y i) :
    s.live ⊆ (positionsOn moments).image kOf := by
  intro pk hpk
  let y := posOf key pk
  have hposLiq : 0 < (s.pos pk).liquidity := (hI.1.live pk).mp hpk
  have hstoreLiq : 0 < ((poolStoreOn S w key).positions pk).liquidity := by
    rw [hR.posLiquidity pk]; exact hposLiq
  have hposMem : positionPre y ∈ S ∧ y.keyPre ∈ S ∧ 0 < positionLiquidity w y := by
    unfold poolStoreOn at hstoreLiq
    dsimp only at hstoreLiq
    by_cases hcond : positionPre y ∈ S ∧ y.keyPre ∈ S
    · rw [ite_eq_left hcond] at hstoreLiq
      exact ⟨hcond.1, hcond.2, hstoreLiq⟩
    · rw [ite_eq_right hcond] at hstoreLiq
      dsimp only at hstoreLiq
      omega
  have hloGross : 0 < (s.ticks (Blanc.CL.Model.PositionKey.lower pk)).gross := by
    have hg := Blanc.CL.Model.gross_ge_one hI.1 hpk (Or.inl rfl)
    omega
  have hhiGross : 0 < (s.ticks (Blanc.CL.Model.PositionKey.upper pk)).gross := by
    have hg := Blanc.CL.Model.gross_ge_one hI.1 hpk (Or.inr rfl)
    omega
  have hloS : tickPre key y.lo ∈ S := by
    have hrg := hR.gross (Blanc.CL.Model.PositionKey.lower pk) pk.2.2.1
    change ((viewOn S w key).ticks y.lo.val).liquidityGross = _ at hrg
    unfold viewOn at hrg
    dsimp only at hrg
    by_contra hnot
    rw [ite_eq_right hnot] at hrg
    dsimp only at hrg
    omega
  have hhiS : tickPre key y.hi ∈ S := by
    have hrg := hR.gross (Blanc.CL.Model.PositionKey.upper pk) pk.2.2.2.1
    change ((viewOn S w key).ticks y.hi.val).liquidityGross = _ at hrg
    unfold viewOn at hrg
    dsimp only at hrg
    by_contra hnot
    rw [ite_eq_right hnot] at hrg
    dsimp only at hrg
    omega
  have hyS : ∀ b ∈ y.readPre, b ∈ S := by
    intro b hb
    simp only [Pos.readPre, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hidS
    · exact hpoolS
    · exact hloS
    · exact hhiS
    · exact hposMem.2.1
    · exact hposMem.1
  have hrep : 0 < replayedLiquidity moments y i := by
    rw [← hGen1 y rfl hyS]
    omega
  exact Finset.mem_image.mpr ⟨y, replayedLiquidity_pos_mem_positionsOn hrep, kOf_posOf key pk⟩

private theorem finset_sum_positionsOn_eq_live {S : List Bytes} {key : PoolKey}
    {moments : List Moment} {i : Nat} {w : World} {s : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW}
    (hPprops : ∀ y ∈ positionsOn moments, y.key = key ∧ ∀ b ∈ y.readPre, b ∈ S)
    (hSub : s.live ⊆ (positionsOn moments).image kOf)
    (hI : Blanc.CL.Model.Inv s) (hR : Blanc.CL.Model.Refines (poolStoreOn S w key) s)
    (hGen1 : ∀ y : Pos, y.key = key → (∀ b ∈ y.readPre, b ∈ S) →
      (positionLiquidity w y : Int) = replayedLiquidity moments y i)
    {β : Type} [AddCommMonoid β] (f : Pos → Nat → β) (g : Blanc.CL.Model.V4KeyW → Nat → β)
    (hfg : ∀ y ∈ positionsOn moments, ∀ n, f y n = g (kOf y) n)
    (hg0 : ∀ pk, g pk 0 = 0) :
    ∑ y ∈ positionsOn moments, f y (replayedLiquidity moments y i).toNat =
      ∑ pk ∈ s.live, g pk (s.pos pk).liquidity := by
  have hheld : ∀ y ∈ positionsOn moments,
      (replayedLiquidity moments y i).toNat = (s.pos (kOf y)).liquidity := by
    intro y hy
    obtain ⟨hyk, hyS⟩ := hPprops y hy
    rw [← hGen1 y hyk hyS, Int.toNat_natCast]
    have hposS : positionPre y ∈ S := hyS _ (by simp only [Pos.readPre, List.mem_cons, true_or, or_true])
    have hkeyS : y.keyPre ∈ S := hyS _ (by simp only [Pos.readPre, List.mem_cons, true_or, or_true])
    have hr := hR.posLiquidity (kOf y)
    unfold poolStoreOn at hr
    dsimp only at hr
    rw [← hyk, posOf_kOf, ite_eq_left ⟨hposS, hkeyS⟩] at hr
    exact hr
  calc ∑ y ∈ positionsOn moments, f y (replayedLiquidity moments y i).toNat
      = ∑ y ∈ positionsOn moments, g (kOf y) (s.pos (kOf y)).liquidity :=
        Finset.sum_congr rfl fun y hy => by rw [hheld y hy, hfg y hy]
    _ = ∑ pk ∈ (positionsOn moments).image kOf, g pk (s.pos pk).liquidity := by
        symm
        exact Finset.sum_image fun a ha b hb hab =>
          kOf_inj ((hPprops a ha).1.trans (hPprops b hb).1.symm) hab
    _ = ∑ pk ∈ s.live, g pk (s.pos pk).liquidity := by
        symm
        refine Finset.sum_subset hSub fun pk _ hnot => ?_
        have h0 : (s.pos pk).liquidity = 0 := by
          have := (hI.1.live pk).not.mp hnot
          omega
        rw [h0, hg0]

private theorem viewOn_eq_poolView {S : List Bytes} {w : World} {key : PoolKey} (hp : poolPre key ∈ S) :
    (poolStoreOn S w key).view.sqrtPrice = (poolView w key).sqrtPrice ∧
    (poolStoreOn S w key).view.tick = (poolView w key).tick ∧
    (poolStoreOn S w key).view.protocolFee = (poolView w key).protocolFee ∧
    (poolStoreOn S w key).view.lpFee = (poolView w key).lpFee ∧
    (poolStoreOn S w key).view.liquidity = (poolView w key).liquidity ∧
    (poolStoreOn S w key).view.feeGrowthGlobal0 = (poolView w key).feeGrowthGlobal0 ∧
    (poolStoreOn S w key).view.feeGrowthGlobal1 = (poolView w key).feeGrowthGlobal1 ∧
    (poolStoreOn S w key).view.tickSpacing = (poolView w key).tickSpacing := by
  unfold poolStoreOn viewOn poolView
  simp only [hp, ↓reduceIte, and_self]

/-- `positionsView moments i w key` agrees with `s.toView` on all fields that govern swaps and
donations (`sqrtPrice`, `tick`, `protocolFee`, `lpFee`, `liquidity`, `tickSpacing`, `bitmap`,
and every tick's `liquidityGross` and `liquidityNet`). -/
private theorem positionsView_agrees_toView {S : List Bytes} {key : PoolKey}
    {moments : List Moment} {i : Nat} {w : World} {s : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW}
    (hidS : key.idPre ∈ S) (hpoolS : poolPre key ∈ S)
    (hPprops : ∀ y ∈ positionsOn moments, y.key = key ∧ ∀ b ∈ y.readPre, b ∈ S)
    (hI : Blanc.CL.Model.Inv s) (hR : Blanc.CL.Model.Refines (poolStoreOn S w key) s)
    (hGen1 : ∀ y : Pos, y.key = key → (∀ b ∈ y.readPre, b ∈ S) →
      (positionLiquidity w y : Int) = replayedLiquidity moments y i) :
    let pv := positionsView moments i w key
    pv.sqrtPrice = s.toView.sqrtPrice ∧
    pv.tick = s.toView.tick ∧
    pv.protocolFee = s.toView.protocolFee ∧
    pv.lpFee = s.toView.lpFee ∧
    pv.liquidity = s.toView.liquidity ∧
    pv.tickSpacing = s.toView.tickSpacing ∧
    pv.bitmap = s.toView.bitmap ∧
    (∀ t, (pv.ticks t).liquidityNet = (s.toView.ticks t).liquidityNet) := by
  have hSub := live_subset_positionsOn_image hidS hpoolS hI hR hGen1
  obtain ⟨vP, vT, vPF, vLF, vL, _, _, vS⟩ := viewOn_eq_poolView (w := w) hpoolS
  have hsp : (poolView w key).sqrtPrice = s.sqrtPrice := vP.symm.trans hR.sqrtPrice
  have htk : (poolView w key).tick = s.tick := vT.symm.trans hR.tick
  have hpf : (poolView w key).protocolFee = s.protocolFee := vPF.symm.trans hR.protocolFee
  have hlf : (poolView w key).lpFee = s.lpFee := vLF.symm.trans hR.lpFee
  have hts : (poolView w key).tickSpacing = s.tickSpacing := vS.symm.trans hR.tickSpacing
  have hActive : (positionsView moments i w key).liquidity = s.liquidity := by
    have hsum :
        (∑ y ∈ positionsOn moments,
            if (y.lo : Int) ≤ (poolView w key).tick ∧ (poolView w key).tick < (y.hi : Int) then
              (replayedLiquidity moments y i).toNat
            else 0) =
        ∑ pk ∈ s.live,
          if Blanc.CL.Model.PositionKey.lower pk ≤ s.tick ∧ s.tick < Blanc.CL.Model.PositionKey.upper pk then
            (s.pos pk).liquidity
          else 0 := by
      rw [htk]
      exact finset_sum_positionsOn_eq_live hPprops hSub hI hR hGen1
        (fun y n => if (y.lo : Int) ≤ s.tick ∧ s.tick < (y.hi : Int) then n else 0)
        (fun pk n => if Blanc.CL.Model.PositionKey.lower pk ≤ s.tick ∧ s.tick < Blanc.CL.Model.PositionKey.upper pk then n else 0)
        (fun _ _ _ => rfl) (fun _ => by split <;> rfl)
    have hint : ((positionsView moments i w key).liquidity : Int) = (s.liquidity : Int) := by
      change ((∑ y ∈ positionsOn moments,
          if (y.lo : Int) ≤ (poolView w key).tick ∧ (poolView w key).tick < (y.hi : Int) then
            (replayedLiquidity moments y i).toNat
          else 0 : Nat) : Int) = _
      rw [hsum, hI.1.active]
      unfold Blanc.CL.Model.Pool.liqSum
      rw [Finset.sum_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun pk _ => ?_
      split <;> rfl
    exact Int.ofNat.inj hint
  have hUsed : ∀ t : Int,
      (∑ y ∈ positionsOn moments,
          if (y.lo : Int) = t ∨ (y.hi : Int) = t then (replayedLiquidity moments y i).toNat else 0) =
        (s.ticks t).gross := by
    intro t
    have hsum := finset_sum_positionsOn_eq_live hPprops hSub hI hR hGen1
      (fun y n => if (y.lo : Int) = t ∨ (y.hi : Int) = t then n else 0)
      (fun pk n => if Blanc.CL.Model.PositionKey.lower pk = t ∨ Blanc.CL.Model.PositionKey.upper pk = t then n else 0)
      (fun _ _ _ => rfl) (fun _ => by split <;> rfl)
    have hint : ((∑ y ∈ positionsOn moments,
          if (y.lo : Int) = t ∨ (y.hi : Int) = t then (replayedLiquidity moments y i).toNat else 0 : Nat) : Int) =
        ((s.ticks t).gross : Int) := by
      rw [hsum, hI.1.gross t]
      unfold Blanc.CL.Model.Pool.liqSum
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib, Nat.cast_sum]
      refine Finset.sum_congr rfl fun pk hpk => ?_
      have hlt : Blanc.CL.Model.PositionKey.lower pk < Blanc.CL.Model.PositionKey.upper pk :=
        (hI.1.range pk hpk).1
      by_cases h1 : Blanc.CL.Model.PositionKey.lower pk = t
      · have h2 : Blanc.CL.Model.PositionKey.upper pk ≠ t := by omega
        simp only [h1, h2, true_or, ↓reduceIte, add_zero]
      · by_cases h2 : Blanc.CL.Model.PositionKey.upper pk = t
        · simp only [h1, h2, or_true, ↓reduceIte, zero_add]
        · simp only [h1, h2, or_self, ↓reduceIte, add_zero, Nat.cast_zero]
    exact Int.ofNat.inj hint
  have hNet : ∀ t : Int, ((positionsView moments i w key).ticks t).liquidityNet = (s.ticks t).net := by
    intro t
    change (∑ y ∈ positionsOn moments,
        ((if (y.lo : Int) = t then ((replayedLiquidity moments y i).toNat : Int) else 0) -
          (if (y.hi : Int) = t then ((replayedLiquidity moments y i).toNat : Int) else 0))) = _
    have hsum := finset_sum_positionsOn_eq_live hPprops hSub hI hR hGen1
      (fun y n => (if (y.lo : Int) = t then (n : Int) else 0) - (if (y.hi : Int) = t then (n : Int) else 0))
      (fun pk n => (if Blanc.CL.Model.PositionKey.lower pk = t then (n : Int) else 0) -
        (if Blanc.CL.Model.PositionKey.upper pk = t then (n : Int) else 0))
      (fun _ _ _ => rfl) (fun _ => by split <;> split <;> rfl)
    rw [hsum, hI.1.net t]
    unfold Blanc.CL.Model.Pool.liqSum
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  have hBm : (positionsView moments i w key).bitmap = s.bitmapWord := by
    funext word
    unfold positionsView usedTicksWord liquidityUsing heldAt Blanc.CL.Model.Pool.bitmapWord
    dsimp only
    rw [hts]
    have hstep : (fun (acc b : Nat) =>
        if 0 < (∑ y ∈ positionsOn moments,
            if (y.lo : Int) = (word * 256 + (b : Int)) * s.tickSpacing ∨
                (y.hi : Int) = (word * 256 + (b : Int)) * s.tickSpacing
            then (replayedLiquidity moments y i).toNat else 0)
        then acc + 2 ^ b else acc) =
        (fun (acc b : Nat) =>
          if 0 < (s.ticks ((word * 256 + (b : Int)) * s.tickSpacing)).gross then acc + 2 ^ b else acc) := by
      funext acc b
      rw [hUsed ((word * 256 + (b : Int)) * s.tickSpacing)]
    rw [hstep]
  exact ⟨by dsimp only [positionsView, Blanc.CL.Model.Pool.toView]; exact hsp,
    by dsimp only [positionsView, Blanc.CL.Model.Pool.toView]; exact htk,
    by dsimp only [positionsView, Blanc.CL.Model.Pool.toView]; exact hpf,
    by dsimp only [positionsView, Blanc.CL.Model.Pool.toView]; exact hlf,
    by dsimp only [Blanc.CL.Model.Pool.toView]; exact hActive,
    by dsimp only [positionsView, Blanc.CL.Model.Pool.toView]; exact hts,
    by dsimp only [Blanc.CL.Model.Pool.toView]; exact hBm,
    fun t => by dsimp only [Blanc.CL.Model.Pool.toView]; exact hNet t⟩

/-- Bridge `Blanc.CL.swapCredits` from `poolView w key` (with `SwapCoreListed`) to `positionsView`. -/
private theorem swapCredits_positionsView {S : List Bytes} {key : PoolKey}
    {moments : List Moment} {i : Nat} {w : World} {s : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW}
    {q : Blanc.CL.SwapParams} {res : Blanc.CL.SwapResult}
    (hidS : key.idPre ∈ S) (hpoolS : poolPre key ∈ S)
    (hPprops : ∀ y ∈ positionsOn moments, y.key = key ∧ ∀ b ∈ y.readPre, b ∈ S)
    (hI : Blanc.CL.Model.Inv s) (hR : Blanc.CL.Model.Refines (poolStoreOn S w key) s)
    (hGen1 : ∀ y : Pos, y.key = key → (∀ b ∈ y.readPre, b ∈ S) →
      (positionLiquidity w y : Int) = replayedLiquidity moments y i)
    (hswap : Blanc.CL.swap (poolView w key) q = .ok res)
    (hlisted : SwapCoreListed S key (poolView w key) q) :
    Blanc.CL.swapCredits (positionsView moments i w key) q = .ok res.credits := by
  -- Step 1: `poolView w key` -> `(poolStoreOn S w key).view` via `swapWith_congr_reads`.
  obtain ⟨vP, vT, vPF, vLF, vL, vg0, vg1, vS⟩ := viewOn_eq_poolView (w := w) hpoolS
  have hcongr := swapWith_congr_reads (D := fun t => tickPre key t ∈ S)
    (v := poolView w key) (v' := (poolStoreOn S w key).view) (q := q)
    vP vT vPF vLF vL vg0 vg1 vS
    (fun t ht => by rw [poolStoreOn_view, viewOn_ticks ht]; rfl)
    (fun pf lp sf hfees st hreach =>
      ⟨fun hgo => by
         have hb := (hlisted pf lp sf hfees st hreach).1 hgo
         rw [poolStoreOn_view, viewOn_bitmap, ite_eq_left hb]
         rfl,
       fun hcross => (hlisted pf lp sf hfees st hreach).2 hcross⟩)
    Blanc.CL.swapFuel
  have hraw : Blanc.CL.swapWith Blanc.CL.swapFuel (poolView w key) q = .ok res := hswap
  rw [hraw] at hcongr
  rcases hmasked : Blanc.CL.swapWith Blanc.CL.swapFuel (poolStoreOn S w key).view q with res₁ | _ | _
  · rw [hmasked] at hcongr
    obtain ⟨_, hres1, _, _⟩ := hcongr
    have hcred1 : res₁.credits = res.credits := by rw [hres1]
    -- Step 2: `(poolStoreOn S w key).view` -> `s` -> `s.toView` via `swapWith_sim`.
    have hsim1 := Blanc.CL.Model.swapWith_sim hI.1 hR.view Blanc.CL.swapFuel q
    rw [hmasked] at hsim1
    rcases hmod : Blanc.CL.Model.swapWith Blanc.CL.swapFuel s q with o | _ | _
    · rw [hmod] at hsim1
      have hsim2 := Blanc.CL.Model.swapWith_sim hI.1 (Blanc.CL.Model.toView_refines s) Blanc.CL.swapFuel q
      rw [hmod] at hsim2
      rcases htoV : Blanc.CL.swapWith Blanc.CL.swapFuel s.toView q with res₂ | _ | _
      · rw [htoV] at hsim2
        have hcred2 : Blanc.CL.swapCredits s.toView q = .ok res.credits := by
          unfold Blanc.CL.swapCredits Blanc.CL.swap
          rw [htoV]
          exact congrArg Blanc.CL.Outcome.ok (hsim2.credits.trans (hsim1.credits.symm.trans hcred1))
        -- Step 3: `s.toView` -> `positionsView` via `Blanc.CL.swapCredits_congr`.
        obtain ⟨hsp, htk, hpf, hlf, hliq, hts, hbm, hnet⟩ :=
          positionsView_agrees_toView hidS hpoolS hPprops hI hR hGen1
        rw [Blanc.CL.swapCredits_congr q hsp htk hpf hlf hliq hts hbm hnet]
        exact hcred2
      · rw [htoV] at hsim2; exact hsim2.elim
      · rw [htoV] at hsim2; exact hsim2.elim
    · rw [hmod] at hsim1; exact hsim1.elim
    · rw [hmod] at hsim1; exact hsim1.elim
  · rw [hmasked] at hcongr; exact hcongr.elim
  · rw [hmasked] at hcongr; exact hcongr.elim

/-- Bridge `Blanc.CL.donateCredit` from `poolView w key` to `positionsView`. -/
private theorem donateCredit_positionsView {S : List Bytes} {key : PoolKey}
    {moments : List Moment} {i : Nat} {w : World} {s : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW}
    (hidS : key.idPre ∈ S) (hpoolS : poolPre key ∈ S)
    (hPprops : ∀ y ∈ positionsOn moments, y.key = key ∧ ∀ b ∈ y.readPre, b ∈ S)
    (hI : Blanc.CL.Model.Inv s) (hR : Blanc.CL.Model.Refines (poolStoreOn S w key) s)
    (hGen1 : ∀ y : Pos, y.key = key → (∀ b ∈ y.readPre, b ∈ S) →
      (positionLiquidity w y : Int) = replayedLiquidity moments y i)
    (a0 a1 : Nat) (side : Fin 2) :
    Blanc.CL.donateCredit (positionsView moments i w key) a0 a1 side =
      Blanc.CL.donateCredit (poolView w key) a0 a1 side := by
  obtain ⟨_, htk, _, _, hliq, _, _, _⟩ :=
    positionsView_agrees_toView hidS hpoolS hPprops hI hR hGen1
  obtain ⟨_, vT, _, _, vL, _, _, _⟩ := viewOn_eq_poolView (w := w) hpoolS
  have hliqEq : (positionsView moments i w key).liquidity = (poolView w key).liquidity :=
    hliq.trans (hR.liquidity.symm.trans vL)
  have htickEq : (positionsView moments i w key).tick = (poolView w key).tick :=
    htk.trans (hR.tick.symm.trans vT)
  unfold Blanc.CL.donateCredit
  rw [hliqEq, htickEq]

/-! ## 4. Clause 3 and the native headline theorem -/

private theorem u256_add_sub_comm (a b c : U256) : (a + b) - c = (a - c) + b := by
  apply U256.toNat_inj
  simp only [U256.toNat_add, U256.toNat_sub, Nat.lowBits]
  have ha := U256.toNat_lt a
  have hb := U256.toNat_lt b
  have hc := U256.toNat_lt c
  rw [show 2 ^ 256 + (a.toNat + b.toNat) % 2 ^ 256 - c.toNat =
        (a.toNat + b.toNat) % 2 ^ 256 + (2 ^ 256 - c.toNat) by omega,
      show 2 ^ 256 + a.toNat - c.toNat = a.toNat + (2 ^ 256 - c.toNat) by omega]
  have hmod : (a.toNat + b.toNat) % 2 ^ 256 + (2 ^ 256 - c.toNat) ≡
      (a.toNat + (2 ^ 256 - c.toNat)) % 2 ^ 256 + b.toNat [MOD 2 ^ 256] := by
    have h1 := Nat.ModEq.add_right (2 ^ 256 - c.toNat) (Nat.mod_modEq (a.toNat + b.toNat) (2 ^ 256))
    have h2 := Nat.ModEq.add_right b.toNat (Nat.mod_modEq (a.toNat + (2 ^ 256 - c.toNat)) (2 ^ 256))
    have heq : a.toNat + b.toNat + (2 ^ 256 - c.toNat) = a.toNat + (2 ^ 256 - c.toNat) + b.toNat := by omega
    exact h1.trans (heq ▸ h2.symm)
  exact hmod

private theorem relOn_init_of_posLiq {S : List Bytes} {w : World} {G : Ghost} {x : Pos}
    (hrel : RelOn S w G) (hxS : ∀ b ∈ x.readPre, b ∈ S) (hpos : 0 < positionLiquidity w x) :
    Blanc.CL.Model.Inv (G x.key) ∧ Blanc.CL.Model.Refines (poolStoreOn S w x.key) (G x.key) := by
  have hidS : x.key.idPre ∈ S := hxS _ (by simp only [Pos.readPre, List.mem_cons, true_or])
  have hpoolS : poolPre x.key ∈ S := hxS _ (by simp only [Pos.readPre, List.mem_cons, true_or, or_true])
  have hposS : positionPre x ∈ S := hxS _ (by simp only [Pos.readPre, List.mem_cons, true_or, or_true])
  have hkeyS : x.keyPre ∈ S := hxS _ (by simp only [Pos.readPre, List.mem_cons, true_or, or_true])
  rcases hrel x.key (mem_poolKeysOf_iff.mpr ⟨hidS, hpoolS⟩) with ⟨hI, hR, _⟩ | ⟨hun, _⟩
  · exact ⟨hI, hR⟩
  · exfalso
    have h0 := congrArg Blanc.CL.Model.PositionStore.liquidity (hun.positions (kOf x))
    unfold poolStoreOn at h0
    dsimp only at h0
    rw [posOf_kOf, ite_eq_left ⟨hposS, hkeyS⟩] at h0
    dsimp only at h0
    omega

/-- **The fees owed to a position, over any chain of moments.** For moments that form a chain
(`MomentChain`) on pool `key` over a list `S` of preimages that, with the manager's constants, is
apart, starting from the world of a state where the manager is fresh, and a position on the pool
whose preimages are in `S`, on each side: the three clauses of `v4_fees_owed_headline` hold of the
moments. `v4_fees_owed_headline_native` reads it for the moments of a pool in a history. -/
theorem feesOwed_of_momentChain {S : List Bytes} {key : PoolKey} {moments : List Moment}
    {s₀ : State} {wEnd : World} (hfresh : FreshManager s₀) (apart : PreApart (S ++ constantPres))
    (chain : MomentChain S key (stateWorld s₀) moments wEnd)
    {x : Pos} (hxk : x.key = key) (hxS : ∀ b ∈ x.readPre, b ∈ S) (side : Side) :
    (∀ (place : Nat) (moment : Moment), moments[place]? = some moment →
        (positionLiquidityAt moment.state x : Int) = replayedLiquidity moments x place) ∧
    (∀ (place : Nat) (call : PoolOp), moments[place]? = some (Moment.op call) →
        call.IsLiquidityCallOn x →
        call.feesReported side = some (feesOwedInState call.reads.state x side : Int)) ∧
    (∀ (place : Nat) (moment next : Moment), moments[place]? = some moment →
        moments[place + 1]? = some next →
        0 < positionLiquidityAt next.state x →
        accruedGrowthAfter moments place x side moment (accruedGrowthInState moment.state x side) =
          .ok (accruedGrowthInState next.state x side)) := by
  subst hxk
  have hsteps := chain.step
  have hidS : x.key.idPre ∈ S := hxS _ (by simp only [Pos.readPre, List.mem_cons, true_or])
  have hpoolS : poolPre x.key ∈ S := hxS _ (by simp only [Pos.readPre, List.mem_cons, true_or, or_true])
  have hGen1 : ∀ y : Pos, y.key = x.key → (∀ b ∈ y.readPre, b ∈ S) →
      ∀ i m, moments[i]? = some m → (positionLiquidity m.world y : Int) = replayedLiquidity moments y i :=
    fun y hyk hyS => replayedLiquidity_eq_positionLiquidity hfresh apart chain.head hsteps hyk hyS
  have hPprops : ∀ y ∈ positionsOn moments, y.key = x.key ∧ ∀ b ∈ y.readPre, b ∈ S :=
    fun y hy => positionsOn_props (fun _ _ hm => chain.opStep hm) hy
  refine ⟨?_, ?_, ?_⟩
  · intro i m hm
    rw [← Moment.world_state m]
    exact hGen1 x rfl hxS i m hm
  · -- Clause 2: fee report of every liquidity call on `x`.
    intro i op hm his
    obtain ⟨wAfter, hOp⟩ := chain.opStep hm
    obtain ⟨_, _, _, _, hfees, _⟩ := hOp.onModify his.1
    rw [← his.2]
    exact hfees side
  · -- Clause 3: accrued growth evolution from moment `i` to moment `i + 1`.
    intro i m next hm hnext hposNext
    rw [← Moment.world_state next] at hposNext
    change 0 < positionLiquidity next.world x at hposNext
    rw [← Moment.world_state m, ← Moment.world_state next]
    change accruedGrowthAfter moments i x side m (accruedGrowth m.world x side) =
      .ok (accruedGrowth next.world x side)
    cases m with
    | blockEnd s =>
      have hq : QuietOnPool S x.key (stateWorld s) next.world := hsteps i (.blockEnd s) next hm hnext
      change Blanc.CL.Outcome.ok (accruedGrowth (stateWorld s) x side) =
        .ok (accruedGrowth next.world x side)
      unfold accruedGrowth
      rw [hq.last x rfl hxS side.idx, hq.growth x rfl hxS hposNext side.idx]
    | op op =>
      obtain ⟨wAfter, hOp, hQuiet⟩ := hsteps i (.op op) next hm hnext
      have hposAfter : 0 < positionLiquidity wAfter x := by
        rw [← hQuiet.liq x rfl hxS]; exact hposNext
      have hAccAfter : accruedGrowth next.world x side = accruedGrowth wAfter x side := by
        unfold accruedGrowth
        rw [hQuiet.last x rfl hxS side.idx, hQuiet.growth x rfl hxS hposNext side.idx]
      rw [hAccAfter]
      unfold accruedGrowthAfter
      dsimp only
      by_cases hmod : calldataSelector op.call.message.context.calldata = selModifyLiquidity
      · rw [ite_eq_left hmod]
        obtain ⟨_, _, _, hSelfSnap, _, hOther⟩ := hOp.onModify hmod
        by_cases hsame : positionNamed op.call = x
        · rw [ite_eq_left hsame]
          apply congrArg Blanc.CL.Outcome.ok
          symm
          have hposP : 0 < positionLiquidity wAfter (positionNamed op.call) := by rwa [hsame]
          have hsn := hSelfSnap hposP side.idx
          rw [hsame] at hsn
          unfold accruedGrowth
          rw [hsn]
          exact U256.sub_self _
        · rw [ite_eq_right hsame]
          apply congrArg Blanc.CL.Outcome.ok
          obtain ⟨_, hlast, hgrow⟩ := hOther x rfl (Ne.symm hsame) hxS
          unfold accruedGrowth
          rw [hlast side.idx, hgrow hposAfter side.idx]
          rfl
      · rw [ite_eq_right hmod]
        have hcond := of_decide_eq_true hOp.isOp
        obtain ⟨Greads, hRelReads⟩ := hOp.relStart
        rcases hcond.2.2.2.1 with hsw | hdn | hmd
        · -- Swap case
          obtain ⟨hkp, hswSpec⟩ := hOp.onSwap hsw
          have hposReads : 0 < positionLiquidity op.reads x := by
            rw [← (hkp x rfl hxS).1]; exact hposAfter
          obtain ⟨hI, hR⟩ := relOn_init_of_posLiq hRelReads hxS hposReads
          obtain ⟨q, res, hq, hres, hlisted, hgrow⟩ := hswSpec x rfl hxS hposAfter
          have hGenAtI : ∀ y : Pos, y.key = x.key → (∀ b ∈ y.readPre, b ∈ S) →
              (positionLiquidity op.reads y : Int) = replayedLiquidity moments y i :=
            fun y hyk hyS => hGen1 y hyk hyS i (.op op) hm
          unfold callCredits
          dsimp only
          rw [ite_eq_left hsw]
          by_cases hpaid : (if Blanc.Chain.calldataWord op.call.message.context.calldata 5 ≠ 0 then (0 : Fin 2) else 1) ≠ side.idx
          · rw [ite_eq_left hpaid]
            dsimp only [Blanc.CL.Outcome.map]
            apply congrArg Blanc.CL.Outcome.ok
            have hne : side.idx ≠ (if Blanc.Chain.calldataWord op.call.message.context.calldata 5 ≠ 0 then (0 : Fin 2) else 1) :=
              Ne.symm hpaid
            have hgi := hgrow side
            rw [ite_eq_right hne, U256.add_zero] at hgi
            change accruedGrowth op.reads x side + 0 = accruedGrowth wAfter x side
            unfold accruedGrowth
            rw [U256.add_zero, (hkp x rfl hxS).2 side.idx, hgi]
          · rw [ite_eq_right hpaid, hq]
            dsimp only
            have hcred := swapCredits_positionsView hidS hpoolS hPprops hI hR hGenAtI hres hlisted
            rw [hcred]
            dsimp only [Blanc.CL.Outcome.map]
            apply congrArg Blanc.CL.Outcome.ok
            have heq : side.idx = (if Blanc.Chain.calldataWord op.call.message.context.calldata 5 ≠ 0 then (0 : Fin 2) else 1) :=
              (Classical.not_not.mp hpaid).symm
            have hgi := hgrow side
            rw [ite_eq_left heq] at hgi
            unfold accruedGrowth
            rw [(hkp x rfl hxS).2 side.idx, hgi, u256_add_sub_comm]
            rfl
        · -- Donate case
          obtain ⟨hkp, hdnSpec⟩ := hOp.onDonate hdn
          have hposReads : 0 < positionLiquidity op.reads x := by
            rw [← (hkp x rfl hxS).1]; exact hposAfter
          obtain ⟨hI, hR⟩ := relOn_init_of_posLiq hRelReads hxS hposReads
          obtain ⟨c, hdon, hgrow⟩ := hdnSpec x rfl hxS hposAfter side
          have hGenAtI : ∀ y : Pos, y.key = x.key → (∀ b ∈ y.readPre, b ∈ S) →
              (positionLiquidity op.reads y : Int) = replayedLiquidity moments y i :=
            fun y hyk hyS => hGen1 y hyk hyS i (.op op) hm
          have hneSwap : calldataSelector op.call.message.context.calldata ≠ selSwap := by
            rw [hdn, selDonate_eq, selSwap_eq]; decide
          unfold callCredits
          dsimp only
          rw [ite_eq_right hneSwap, ite_eq_left hdn,
            donateCredit_positionsView hidS hpoolS hPprops hI hR hGenAtI, hdon]
          dsimp only [Blanc.CL.Outcome.map]
          apply congrArg Blanc.CL.Outcome.ok
          unfold accruedGrowth
          rw [(hkp x rfl hxS).2 side.idx, hgrow, u256_add_sub_comm]
          rfl
        · exact (hmod hmd).elim

/-- Native proof of `Blanc.V4.Headline.v4_fees_owed_headline` directly on the recorded call view:
`feesOwed_of_momentChain` for the moments of the position's pool from the fresh block end. -/
theorem v4_fees_owed_headline_native : v4_fees_owed_headline := by
  intro hist forks x side k fresh apart
  have separated := managerHashesApart_iff.mp apart
  have hidListed : x.key.idPre ∈ x.readPre := by
    simp only [Pos.readPre, List.mem_cons, true_or]
  obtain ⟨_, chain⟩ := momentsOnPool_momentChain forks separated fresh hidListed
  exact feesOwed_of_momentChain fresh.2 separated.preApart_listed chain rfl
    (fun _ hb => List.mem_append_right _ hb) side

end Blanc.V4.Headline

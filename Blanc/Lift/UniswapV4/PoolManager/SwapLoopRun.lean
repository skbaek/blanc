import Blanc.Lift.UniswapV4.PoolManager.SwapIter
import Blanc.Lift.UniswapV4.PoolManager.SwapTickAtPrice
import Blanc.CL.SwapFuel

/-!
# Whole swap loop (`c190` to `c89` exit) over `iterRules_instance`

Assembles the arbitrary-iteration `while` loop of `Pool.swap` (`t_4ad3_c190` exiting at `t_5420_c89`)
by strong induction on `Blanc.CL.fuelMeasure q s` over `swapIter_spec iterRules_instance`:

* `swapLoop_spec`: runs the loop from any `LoopRel S` state satisfying `FuelInv q s`, ending at
  `t_5420_c89` with `∃ n s', swapLoop v q pf sf n s = .ok s'`, `LoopRel S` preserved, memory kept
  outside `IterKept`, world kept outside the crossed ticks' words 1 and 2 (`LoopWorldFrame`),
  and tick changes attributed to crossed steps;
* `swapLoop_spec_fuel`: upgrades `∃ n, swapLoop ... n s = .ok s'` to the default fuel `swapFuel`
  using `swapLoop_mono` and `swapLoop_ne_outOfFuel`.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.CL

variable [origin : SpineOrigin]

/-! ### Reachability, world frame, and tick changes across loop iterations -/

/-- States `s'` reachable from `s` along non-terminating steps of `swapLoop`. -/
inductive LoopReach (v : PoolView) (q : SwapParams) (pf sf : Nat) :
    SwapState → SwapState → Prop where
  | refl (s : SwapState) : LoopReach v q pf sf s s
  | step {s s' s'' : SwapState} :
      ¬ (s.remaining = 0 ∨ s.sqrtPrice = q.sqrtPriceLimit) →
      swapStep v q pf sf s = some s' →
      LoopReach v q pf sf s' s'' →
      LoopReach v q pf sf s s''

/-- Every nonterminal model step reads a listed bitmap word, and every crossing reads a listed
tick. A terminating state has no further read obligations. -/
def LoopReads (S : List Bytes) (pool : U256) (v : PoolView) (q : SwapParams) (pf sf : Nat)
    (s : SwapState) : Prop :=
  ∀ st, LoopReach v q pf sf s st →
    (¬ (st.remaining = 0 ∨ st.sqrtPrice = q.sqrtPriceLimit) →
      bitmapPreAt pool (stepWordPos v q st) ∈ S) ∧
    (CrossingIteration v q sf st → tickPreAt pool (stepTickNext v q st) ∈ S)

private theorem LoopReads.terminal {S : List Bytes} {pool : U256} {v : PoolView} {q : SwapParams}
    {pf sf : Nat} {s : SwapState}
    (exit : s.remaining = 0 ∨ s.sqrtPrice = q.sqrtPriceLimit) : LoopReads S pool v q pf sf s := by
  intro st reach
  cases reach with
  | refl => exact ⟨fun h => (h exit).elim, fun h => (h.1 exit).elim⟩
  | step go _ _ => exact (go exit).elim

private theorem LoopReads.step {S : List Bytes} {pool : U256} {v : PoolView} {q : SwapParams}
    {pf sf : Nat} {s s' : SwapState}
    (hs : swapStep v q pf sf s = some s') (bitmap : bitmapPreAt pool (stepWordPos v q s) ∈ S)
    (tick : StepCrosses v q sf s → tickPreAt pool (stepTickNext v q s) ∈ S)
    (tail : LoopReads S pool v q pf sf s') : LoopReads S pool v q pf sf s := by
  intro st reach
  cases reach with
  | refl => exact ⟨fun _ => bitmap, fun h => tick h.2⟩
  | step _ hs' rest => rw [hs] at hs'; cases Option.some.inj hs'; exact tail _ rest

/-- **Multi-step world frame of the swap loop**: transient storage and other accounts are
unchanged, and storage at `k` of `a` is unchanged unless some reachable crossing step wrote `k`. -/
structure LoopWorldFrame (a : Address) (s10 : U256) (v : PoolView) (q : SwapParams) (pf sf : Nat)
    (s : SwapState) (W W' : Jaune.World) : Prop where
  transient : W'.transientStorage = W.transientStorage
  others : ∀ a', a' ≠ a → Jaune.State.get W'.state a' = Jaune.State.get W.state a'
  storage : ∀ k, (∀ st, LoopReach v q pf sf s st → CrossingIteration v q sf st →
      k ∉ stepWrites s10 v q st) → sget W' a k = sget W a k

theorem LoopWorldFrame.refl (a : Address) (s10 : U256) (v : PoolView) (q : SwapParams)
    (pf sf : Nat) (s : SwapState) (W : Jaune.World) :
    LoopWorldFrame a s10 v q pf sf s W W :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem LoopWorldFrame.step {a : Address} {s10 : U256} {v : PoolView} {q : SwapParams}
    {pf sf : Nat} {s s' : SwapState} {W W1 W' : Jaune.World}
    (hgo : ¬ (s.remaining = 0 ∨ s.sqrtPrice = q.sqrtPriceLimit))
    (hstep : swapStep v q pf sf s = some s')
    (hW1 : WorldStep (StepCrosses v q sf s) a (stepWrites s10 v q s) W W1)
    (hW' : LoopWorldFrame a s10 v q pf sf s' W1 W') :
    LoopWorldFrame a s10 v q pf sf s W W' := by
  refine ⟨hW'.transient.trans hW1.1.transient,
    fun a' ha => (hW'.others a' ha).trans (hW1.1.others a' ha), fun k hk => ?_⟩
  have hk1 : sget W' a k = sget W1 a k :=
    hW'.storage k fun st hreach hcr => hk st (LoopReach.step hgo hstep hreach) hcr
  have hk0 : sget W1 a k = sget W a k := by
    by_cases hcr : StepCrosses v q sf s
    · exact hW1.1.storage k (hk s (LoopReach.refl s) ⟨hgo, hcr⟩)
    · rw [hW1.2 hcr]
  exact hk1.trans hk0

theorem LoopWorldFrame.storage_diff {a : Address} {s10 : U256} {v : PoolView} {q : SwapParams}
    {pf sf : Nat} {s : SwapState} {W W' : Jaune.World}
    (hWF : LoopWorldFrame a s10 v q pf sf s W W') {k : U256} (hne : sget W' a k ≠ sget W a k) :
    ∃ st, LoopReach v q pf sf s st ∧ CrossingIteration v q sf st ∧ k ∈ stepWrites s10 v q st := by
  by_contra hno
  apply hne
  refine hWF.storage k fun st hr hcr hk => hno ⟨st, hr, hcr, hk⟩

private theorem swapStep_ticks_ne {v : PoolView} {q : SwapParams} {pf sf : Nat}
    {s s' : SwapState} (hstep : swapStep v q pf sf s = some s') {t : Int}
    (hne : s'.ticks t ≠ s.ticks t) :
    StepCrosses v q sf s ∧ stepTickNext v q s = t := by
  rw [swapStep_split] at hstep
  simp only [Option.bind_eq_some_iff] at hstep
  obtain ⟨pNext, hpNext, r, hr, rc, -, htail⟩ := hstep
  unfold stepTail stepBase at htail
  dsimp only at htail
  by_cases hpe : r.sqrtPriceNext = pNext
  · rw [ite_eq_left hpe] at htail
    cases hinit : stepInit v q s
    · rw [hinit] at htail
      dsimp only [bind, Option.bind, pure, Option.pure_def] at htail
      simp only [Bool.false_eq_true, ite_false] at htail
      obtain ⟨rfl⟩ := Option.some.inj htail
      exact absurd rfl hne
    · rw [hinit] at htail
      simp only [ite_true] at htail
      rcases hl : LiquidityMath.addDelta s.liquidity
          (if q.zeroForOne = true then wrapI 128 (-((s.ticks (stepTickNext v q s)).liquidityNet))
          else (s.ticks (stepTickNext v q s)).liquidityNet)
        with _ | liq
      · rw [hl] at htail; cases htail
      · rw [hl] at htail
        dsimp only [bind, Option.bind, pure, Option.pure_def] at htail
        obtain ⟨rfl⟩ := Option.some.inj htail
        by_cases ht : t = stepTickNext v q s
        · exact ⟨⟨hinit, pNext, r, hpNext, hr, hpe⟩, ht.symm⟩
        · exact absurd (ite_eq_right ht) hne
  · rw [ite_eq_right hpe] at htail
    split at htail
    · rcases ht : Blanc.CL.TickMath.getTickAtSqrtPrice r.sqrtPriceNext with _ | tk
      · rw [ht] at htail; cases htail
      · rw [ht] at htail
        dsimp only [bind, Option.bind, pure, Option.pure_def] at htail
        obtain ⟨rfl⟩ := Option.some.inj htail
        exact absurd rfl hne
    · obtain ⟨rfl⟩ := Option.some.inj htail
      exact absurd rfl hne

private theorem memKeeps_trans {s9 s11 : U256} {M M1 M2 : Memory}
    (h1 : MemKeeps s9 s11 M M1) (h2 : MemKeeps s9 s11 M1 M2) : MemKeeps s9 s11 M M2 :=
  fun j hj => (h2 j hj).trans (h1 j hj)

private theorem fuelMeasure_lt_swapFuel {q : SwapParams} {s : SwapState} (hi : FuelInv q s) :
    fuelMeasure q s < swapFuel := by
  have ht1 := hi.tick_lo
  have ht2 := hi.tick_hi
  unfold fuelMeasure swapFuel
  split <;> omega

/-! ### Inductive swap loop theorem -/

private theorem swapLoop_aux (m : Nat) :
    ∀ {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
      {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {M : Memory} {W : Jaune.World}
      {s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : U256} {rest : List U256}
      {v : PoolView} {q : SwapParams} {pf sf : Nat} {s : SwapState} {S : List Bytes},
      fuelMeasure q s = m →
      FuelInv q s →
      SFunc.RunSpine cert nd t_4ad3_c190 endN → nd.start.context = ctx →
      nd.start.state.stack =
        s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: s8 :: s9 :: s10 :: s11 :: rest →
      nd.start.state.memory.ByteEq M → nd.start.state.world = W →
      LoopRel S ctx.recipient W M s0 s2 s3 s5 s6 s7 s8 s9 s10 s11 v q pf sf s →
      1 ≤ v.tickSpacing → v.tickSpacing ≤ 32767 → sf ≤ Blanc.CL.SwapMath.maxSwapFee →
      (if q.zeroForOne then Blanc.CL.TickMath.minSqrtPrice < q.sqrtPriceLimit
        else q.sqrtPriceLimit < Blanc.CL.TickMath.maxSqrtPrice) →
      PoolHashes S s10 →
      (∀ st, LoopReach v q pf sf s st → ¬ (st.remaining = 0 ∨ st.sqrtPrice = q.sqrtPriceLimit) →
        SwapReadWitness endN (bitmapPreAt s10 (stepWordPos v q st)) → bitmapPreAt s10 (stepWordPos v q st) ∈ S) →
      (∀ st, LoopReach v q pf sf s st → CrossingIteration v q sf st →
        SwapReadWitness endN (tickPreAt s10 (stepTickNext v q st)) → tickPreAt s10 (stepTickNext v q st) ∈ S) →
      (∀ st, LoopReach v q pf sf s st → CrossingIteration v q sf st → tickPreAt s10 (stepTickNext v q st) ∈ S → ∀ w, IsSStoreNode w →
        (SStoreKey w = tickWord s10 (wordOfInt (stepTickNext v q st)) 1 ∨
          SStoreKey w = tickWord s10 (wordOfInt (stepTickNext v q st)) 2) → P w) →
      (∀ nx (M' : Memory) (W' : Jaune.World) (s' : SwapState) (n : Nat) (s0' s3' s7' : U256),
        SFunc.RunSpine cert nx t_5420_c89 endN → nx.start.context = ctx →
        nx.start.state.stack =
          s0' :: s1 :: s2 :: s3' :: s4 :: s5 :: s6 :: s7' :: s8 :: s9 :: s10 :: s11 :: rest →
        nx.start.state.memory.ByteEq M' → nx.start.state.world = W' →
        Blanc.CL.swapLoop v q pf sf n s = .ok s' →
        LoopRel S ctx.recipient W' M' s0' s2 s3' s5 s6 s7' s8 s9 s10 s11 v q pf sf s' →
        MemKeeps s9 s11 M M' →
        LoopWorldFrame ctx.recipient s10 v q pf sf s W W' →
        (∀ t, s'.ticks t ≠ s.ticks t →
          ∃ st, LoopReach v q pf sf s st ∧ CrossingIteration v q sf st ∧ stepTickNext v q st = t) →
        LoopReads S s10 v q pf sf s →
        (s'.remaining = 0 ∨ s'.sqrtPrice = q.sqrtPriceLimit) →
        SpineSegAt P Q nx endN) →
      SpineSegAt P Q nd endN := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro nd endN P Q ctx M W s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rest
      v q pf sf s S hm_eq hi hs hc hst hm hw hR hs1 hs2 hsf hlim hAp hInB hInT hP kExit
    subst hm_eq
    refine swapIter_spec iterRules_instance hs hc hst hm hw hR (by omega) hAp
      (hInB s (LoopReach.refl s))
      (hInT s (LoopReach.refl s))
      (hP s (LoopReach.refl s))
      (fun nx hs' hc' hst' hm' hw' hend => ?_)
      (fun nx M1 W1 s1' s0' s3' s7' hs' hc' hst' hm' hw' hgo bitmap tick hstep hR1 hMo1 hWK1 => ?_)
    · refine kExit nx M W s 0 s0 s3 s7 hs' hc' hst' hm' hw' ?_ hR
        (fun _ _ => rfl) (LoopWorldFrame.refl _ _ _ _ _ _ _ _)
        (fun t hne => absurd rfl hne) (LoopReads.terminal hend) hend
      unfold Blanc.CL.swapLoop
      rw [ite_eq_left hend]
    · rcases swapStep_progress hs1 hs2 hsf hlim hi hgo hstep with hend1 | ⟨hi1, hm1lt⟩
      · refine swapIter_spec iterRules_instance hs' hc' hst' hm' hw' hR1 (by omega) hAp
          (fun hnot => False.elim (hnot hend1))
          (fun hcr => False.elim (hcr.1 hend1))
          (fun hcr => False.elim (hcr.1 hend1))
          (fun nx' hs'' hc'' hst'' hm'' hw'' hend' => ?_)
          (fun _ _ _ _ _ _ _ _ _ _ _ _ hnot _ _ _ _ _ _ => False.elim (hnot hend1))
        refine kExit nx' M1 W1 s1' 1 s0' s3' s7' hs'' hc'' hst'' hm'' hw'' ?_ hR1 hMo1
          (LoopWorldFrame.step hgo hstep hWK1 (LoopWorldFrame.refl _ _ _ _ _ _ _ _))
          (fun t ht => by
            obtain ⟨hcr, htn⟩ := swapStep_ticks_ne hstep ht
            exact ⟨s, LoopReach.refl s, ⟨hgo, hcr⟩, htn⟩)
          (LoopReads.step hstep bitmap tick (LoopReads.terminal hend1)) hend'
        unfold Blanc.CL.swapLoop
        rw [ite_eq_right hgo, hstep]
        unfold Blanc.CL.swapLoop
        dsimp only
        rw [ite_eq_left hend1]
      · refine ih (fuelMeasure q s1') hm1lt rfl hi1 hs' hc' hst' hm' hw' hR1
          hs1 hs2 hsf hlim hAp
          (fun st hr => hInB st (LoopReach.step hgo hstep hr))
          (fun st hr => hInT st (LoopReach.step hgo hstep hr))
          (fun st hr => hP st (LoopReach.step hgo hstep hr))
          fun nx' M' W' s'' n s0'' s3'' s7'' hs'' hc'' hst'' hm'' hw'' hloop hR' hMo2 hWF2
            hticks' reads' hend' => ?_
        refine kExit nx' M' W' s'' (n + 1) s0'' s3'' s7'' hs'' hc'' hst'' hm'' hw'' ?_ hR'
          (memKeeps_trans hMo1 hMo2)
          (LoopWorldFrame.step hgo hstep hWK1 hWF2)
          (fun t ht => ?_) (LoopReads.step hstep bitmap tick reads') hend'
        · unfold Blanc.CL.swapLoop
          rw [ite_eq_right hgo, hstep]
          exact hloop
        · by_cases ht1 : s''.ticks t = s1'.ticks t
          · rw [ht1] at ht
            obtain ⟨hcr, htn⟩ := swapStep_ticks_ne hstep ht
            exact ⟨s, LoopReach.refl s, ⟨hgo, hcr⟩, htn⟩
          · obtain ⟨st, hr, hcr, htn⟩ := hticks' t ht1
            exact ⟨st, LoopReach.step hgo hstep hr, hcr, htn⟩

/-- **The full `Pool.swap` loop on the bytes (`c190` to `c89` exit).** Runs arbitrarily many
iterations from any `LoopRel S` state satisfying `FuelInv q s`, stopping at `t_5420_c89` with
`∃ n s', Blanc.CL.swapLoop v q pf sf n s = .ok s'`, `LoopRel S` preserved, memory kept outside
`IterKept`, world kept outside the crossed ticks' words 1 and 2, and every modified tick
record witnessed by a reachable crossing step. -/
theorem swapLoop_spec {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : U256} {rest : List U256}
    {v : PoolView} {q : SwapParams} {pf sf : Nat} {s : SwapState} {S : List Bytes}
    (hs : SFunc.RunSpine cert nd t_4ad3_c190 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: s8 :: s9 :: s10 :: s11 :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (hR : LoopRel S ctx.recipient W M s0 s2 s3 s5 s6 s7 s8 s9 s10 s11 v q pf sf s)
    (hs1 : 1 ≤ v.tickSpacing) (hs2 : v.tickSpacing ≤ 32767)
    (hsf : sf ≤ Blanc.CL.SwapMath.maxSwapFee)
    (hlim : if q.zeroForOne then Blanc.CL.TickMath.minSqrtPrice < q.sqrtPriceLimit
      else q.sqrtPriceLimit < Blanc.CL.TickMath.maxSqrtPrice)
    (hi : FuelInv q s) (hAp : PoolHashes S s10)
    (hInB : ∀ st, LoopReach v q pf sf s st → ¬ (st.remaining = 0 ∨ st.sqrtPrice = q.sqrtPriceLimit) →
      SwapReadWitness endN (bitmapPreAt s10 (stepWordPos v q st)) → bitmapPreAt s10 (stepWordPos v q st) ∈ S)
    (hInT : ∀ st, LoopReach v q pf sf s st → CrossingIteration v q sf st →
      SwapReadWitness endN (tickPreAt s10 (stepTickNext v q st)) → tickPreAt s10 (stepTickNext v q st) ∈ S)
    (hP : ∀ st, LoopReach v q pf sf s st → CrossingIteration v q sf st → tickPreAt s10 (stepTickNext v q st) ∈ S → ∀ w, IsSStoreNode w →
      (SStoreKey w = tickWord s10 (wordOfInt (stepTickNext v q st)) 1 ∨
        SStoreKey w = tickWord s10 (wordOfInt (stepTickNext v q st)) 2) → P w)
    (kExit : ∀ nx (M' : Memory) (W' : Jaune.World) (s' : SwapState) (n : Nat) (s0' s3' s7' : U256),
      SFunc.RunSpine cert nx t_5420_c89 endN → nx.start.context = ctx →
      nx.start.state.stack =
        s0' :: s1 :: s2 :: s3' :: s4 :: s5 :: s6 :: s7' :: s8 :: s9 :: s10 :: s11 :: rest →
      nx.start.state.memory.ByteEq M' → nx.start.state.world = W' →
      Blanc.CL.swapLoop v q pf sf n s = .ok s' →
      LoopRel S ctx.recipient W' M' s0' s2 s3' s5 s6 s7' s8 s9 s10 s11 v q pf sf s' →
      MemKeeps s9 s11 M M' →
      LoopWorldFrame ctx.recipient s10 v q pf sf s W W' →
      (∀ t, s'.ticks t ≠ s.ticks t →
        ∃ st, LoopReach v q pf sf s st ∧ CrossingIteration v q sf st ∧ stepTickNext v q st = t) →
      LoopReads S s10 v q pf sf s →
      (s'.remaining = 0 ∨ s'.sqrtPrice = q.sqrtPriceLimit) →
      SpineSegAt P Q nx endN) :
    SpineSegAt P Q nd endN :=
  swapLoop_aux (fuelMeasure q s) rfl hi hs hc hst hm hw hR hs1 hs2 hsf hlim hAp hInB hInT hP kExit

/-- **The full `Pool.swap` loop evaluated at `Blanc.CL.swapFuel`.** Connects `swapLoop_spec`
to the canonical `swapFuel = 2 ^ 21` bound used by `Blanc.CL.swap`. -/
theorem swapLoop_spec_fuel {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : U256} {rest : List U256}
    {v : PoolView} {q : SwapParams} {pf sf : Nat} {s : SwapState} {S : List Bytes}
    (hs : SFunc.RunSpine cert nd t_4ad3_c190 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: s8 :: s9 :: s10 :: s11 :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (hR : LoopRel S ctx.recipient W M s0 s2 s3 s5 s6 s7 s8 s9 s10 s11 v q pf sf s)
    (hs1 : 1 ≤ v.tickSpacing) (hs2 : v.tickSpacing ≤ 32767)
    (hsf : sf ≤ Blanc.CL.SwapMath.maxSwapFee)
    (hlim : if q.zeroForOne then Blanc.CL.TickMath.minSqrtPrice < q.sqrtPriceLimit
      else q.sqrtPriceLimit < Blanc.CL.TickMath.maxSqrtPrice)
    (hi : FuelInv q s) (hAp : PoolHashes S s10)
    (hInB : ∀ st, LoopReach v q pf sf s st → ¬ (st.remaining = 0 ∨ st.sqrtPrice = q.sqrtPriceLimit) →
      SwapReadWitness endN (bitmapPreAt s10 (stepWordPos v q st)) → bitmapPreAt s10 (stepWordPos v q st) ∈ S)
    (hInT : ∀ st, LoopReach v q pf sf s st → CrossingIteration v q sf st →
      SwapReadWitness endN (tickPreAt s10 (stepTickNext v q st)) → tickPreAt s10 (stepTickNext v q st) ∈ S)
    (hP : ∀ st, LoopReach v q pf sf s st → CrossingIteration v q sf st → tickPreAt s10 (stepTickNext v q st) ∈ S → ∀ w, IsSStoreNode w →
      (SStoreKey w = tickWord s10 (wordOfInt (stepTickNext v q st)) 1 ∨
        SStoreKey w = tickWord s10 (wordOfInt (stepTickNext v q st)) 2) → P w)
    (kExit : ∀ nx (M' : Memory) (W' : Jaune.World) (s' : SwapState) (s0' s3' s7' : U256),
      SFunc.RunSpine cert nx t_5420_c89 endN → nx.start.context = ctx →
      nx.start.state.stack =
        s0' :: s1 :: s2 :: s3' :: s4 :: s5 :: s6 :: s7' :: s8 :: s9 :: s10 :: s11 :: rest →
      nx.start.state.memory.ByteEq M' → nx.start.state.world = W' →
      Blanc.CL.swapLoop v q pf sf swapFuel s = .ok s' →
      LoopRel S ctx.recipient W' M' s0' s2 s3' s5 s6 s7' s8 s9 s10 s11 v q pf sf s' →
      MemKeeps s9 s11 M M' →
      LoopWorldFrame ctx.recipient s10 v q pf sf s W W' →
      (∀ t, s'.ticks t ≠ s.ticks t →
        ∃ st, LoopReach v q pf sf s st ∧ CrossingIteration v q sf st ∧ stepTickNext v q st = t) →
      LoopReads S s10 v q pf sf s →
      (s'.remaining = 0 ∨ s'.sqrtPrice = q.sqrtPriceLimit) →
      SpineSegAt P Q nx endN) :
    SpineSegAt P Q nd endN := by
  refine swapLoop_spec hs hc hst hm hw hR hs1 hs2 hsf hlim hi hAp hInB hInT hP
    fun nx M' W' s' n s0' s3' s7' hs' hc' hst' hm' hw' hloop hR' hMo hWF hticks reads hend => ?_
  refine kExit nx M' W' s' s0' s3' s7' hs' hc' hst' hm' hw' ?_ hR' hMo hWF hticks reads hend
  by_cases hn : n ≤ swapFuel
  · exact (swapLoop_mono hn (by rw [hloop]; intro e; cases e)).trans hloop
  · have hle : swapFuel ≤ n := by omega
    have hne := swapLoop_ne_outOfFuel (pf := pf) hs1 hs2 hsf hlim swapFuel s hi
      (fuelMeasure_lt_swapFuel hi)
    rw [← swapLoop_mono hle hne, hloop]

end Blanc.Lift.UniswapV4.PoolManager

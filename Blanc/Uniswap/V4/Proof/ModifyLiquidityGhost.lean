import Blanc.Uniswap.V4.Proof.ModifyLiquidityTailRefine
import Blanc.CL.Model.ModifyLiquidityCharge

/-!
# The pool store across `modifyLiquidity`'s writes refines the model step

`LiquidityJoinAtB.refinesOn`: for a public liquidity change, the walk from a start node (the
frame's entry, or the node resuming after the before hook) to the delta join with the record at
any base (`LiquidityJoinAtB`, from `LiquidityBodyAt.join`) carries a model pool the masked store
refines at the start node, keeping C2's invariant, to the model's
`modifyLiquidity` of the caller's position: the model returns, keeps the invariant and its law,
the masked store at the join refines its result, and the charge is the negation of the two checked
sums the body posts (`liquidity_delta_toAfterB`'s casts); the fees the body computes are those owed
at the growth inside and the snapshot the model pool holds before the change
(`Blanc.CL.Model.positionUpdate_fees_before`).

`modifyLiquidity_relOn`: the ghost with the frame key's pool replaced is related to the world at the
join, when every other touched pool's masked store is unchanged (mirrors `swap_relOn`).

Hypotheses the walks do not carry are explicit: the flipped bitmap words and the position record
are listed, and no other key of the model's key type names the position's record.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.Lift Blanc.Lift.UniswapV4.PoolManager

/-- The key's spacing, read from its clean calldata word. -/
theorem calldataKey_spacing_val (cd : Bytes)
    (clean : U256.signextend 2 (Blanc.Lift.UniswapV4.PoolManager.calldataWord cd 100) =
      Blanc.Lift.UniswapV4.PoolManager.calldataWord cd 100) :
    (calldataKey cd 0).tickSpacing.val = (Blanc.Lift.UniswapV4.PoolManager.calldataWord cd 100).toInt := by
  unfold calldataKey TickIndex.ofInt
  dsimp only
  rw [← calldataWord_eq cd 3, bits, Nat.pow_zero, Nat.div_one, Int.natCast_emod]
  have h2 : ((2 ^ 24 : Nat) : Int) = 2 ^ 24 := by decide
  rw [h2, wrapI24_emod, ← toInt_signextend_two, clean]

/-- The spacing word the tick updates read is the frame key's spacing, in `int24` form. -/
theorem _root_.Blanc.Lift.UniswapV4.PoolManager.TicksWrittenAtB.spacing {F nU ne : Frame.Run.Node} {p : ModifyLiquidityParams}
    {r : Nat} {gross net grossU netU off len : U256} {Wi W2 W3 : World}
    (tw : TicksWrittenAtB F nU ne (frameKey F) p r gross net grossU netU off len Wi W2 W3) :
    (Bytes.toU256 [2]).signextend (nU.start.state.memory.wordAt (r + 0x80)) = nU.start.state.memory.wordAt (r + 0x80) ∧
      (nU.start.state.memory.wordAt (r + 0x80)).toInt = (frameKey F).tickSpacing.val := by
  obtain ⟨keyMem, decoded, -⟩ := tw.upper.positionMemory.pool
  have clean := decoded.cleanSpacing
  rw [tw.upper.positionMemory.fields.2.2]
  refine ⟨by rw [show Bytes.toU256 [2] = (2 : U256) by decide]; exact clean, ?_⟩
  exact (calldataKey_spacing_val F.start.context.calldata clean).symm

/-- The first posted sum of a liquidity change: side 0 of the principal plus the fees. -/
abbrev liquiditySum0 (pd c0 c1 : U256) : U256 :=
  pd.arithmeticShiftRight (Bytes.toU256 [128]).toNat + (feesDeltaWord c0 c1).arithmeticShiftRight (Bytes.toU256 [128]).toNat

/-- The second posted sum: side 1 of the principal plus the fees. -/
abbrev liquiditySum1 (pd c0 c1 : U256) : U256 :=
  (Bytes.toU256 [15]).signextend pd + (Bytes.toU256 [15]).signextend (feesDeltaWord c0 c1)

/-- **The pool store across `modifyLiquidity`'s writes refines the model step.** -/
theorem _root_.Blanc.Lift.UniswapV4.PoolManager.LiquidityJoinAtB.refinesOn {T : List Bytes}
    (apart : PreApart (T ++ constantPres)) {F ne nf nj : Frame.Run.Node} {p : ModifyLiquidityParams} {r : Nat}
    {off len liq c0 c1 x y z pd : U256} {Wf Wc : World}
    (J : LiquidityJoinAtB F ne nf nj (frameKey F) p r off len liq c0 c1 x y z pd Wf Wc)
    (fits : Blanc.CL.InI 128 p.liquidityDelta.toInt) (ck : Blanc.CL.checkTicks p.tickLower.toInt p.tickUpper.toInt)
    (base : poolPre (frameKey F) ∈ T) (lowSeen : tickPre (frameKey F) p.tickLower.toInt ∈ T)
    (upSeen : tickPre (frameKey F) p.tickUpper.toInt ∈ T)
    (bitmaps : p.liquidityDelta ≠ 0 → ∀ nU gross net grossU netU Wi W2 W3,
      TicksWrittenAtB F nU ne (frameKey F) p r gross net grossU netU off len Wi W2 W3 →
      (lowerFlag F (frameKey F) p gross ≠ 0 →
          bitmapPre (frameKey F) (p.tickLower.toInt / (frameKey F).tickSpacing.val / 256) ∈ T) ∧
        (upperFlag nU (frameKey F) p grossU ≠ 0 →
          bitmapPre (frameKey F) (p.tickUpper.toInt / (frameKey F).tickSpacing.val / 256) ∈ T))
    {k : Blanc.CL.Model.V4KeyW}
    (hk : posOf (frameKey F) k = toPos (frameKey F) F.start.context.caller p.tickLower p.tickUpper p.salt)
    (posSeen : positionPre (toPos (frameKey F) F.start.context.caller p.tickLower p.tickUpper p.salt) ∈ T)
    (keySeen : (toPos (frameKey F) F.start.context.caller p.tickLower p.tickUpper p.salt).keyPre ∈ T)
    (cast0 : Blanc.CL.toInt128 (liquiditySum0 pd c0 c1).toInt = some (liquiditySum0 pd c0 c1).toInt)
    (cast1 : Blanc.CL.toInt128 (liquiditySum1 pd c0 c1).toInt = some (liquiditySum1 pd c0 c1).toInt)
    {s : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW} (I : Blanc.CL.Model.Inv s)
    (R : Blanc.CL.Model.Refines (poolStoreOn T F.start.state.world (frameKey F)) s) :
    ∃ (s' : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW) (c : Blanc.CL.Model.Charge),
      Blanc.CL.Model.modifyLiquidity s k p.liquidityDelta.toInt = some (s', c) ∧
      Blanc.CL.Model.Refines (poolStoreOn T nj.start.state.world (frameKey F)) s' ∧
      Blanc.CL.Model.Inv s' ∧ (∀ i, s'.potential i + c.protocol i ≤ s.potential i + c.amount i) ∧
      c = ⟨-(liquiditySum0 pd c0 c1).toInt, -(liquiditySum1 pd c0 c1).toInt, 0, 0⟩ ∧
      ∀ i : Fin 2, (if i = 0 then c0 else c1).toNat =
        Blanc.CL.feesOwed (Blanc.CL.wrapU 256 (s.insideU i (Blanc.CL.Model.PositionKey.lower k)
            (Blanc.CL.Model.PositionKey.upper k)))
          (Blanc.CL.wrapU 256 ((s.pos k).last i)) (s.pos k).liquidity := by
  have hlo : Blanc.CL.Model.PositionKey.lower k = p.tickLower.toInt := by
    have := congrArg (fun q : Pos => (q.lo : Int)) hk
    exact this.trans (tickOf_val_of_range (by unfold Blanc.CL.checkTicks at ck; omega)
      (by unfold Blanc.CL.checkTicks at ck; omega))
  have hhi : Blanc.CL.Model.PositionKey.upper k = p.tickUpper.toInt := by
    have := congrArg (fun q : Pos => (q.hi : Int)) hk
    exact this.trans (tickOf_val_of_range (by unfold Blanc.CL.checkTicks at ck; omega)
      (by unfold Blanc.CL.checkTicks at ck; omega))
  have distinct : p.tickLower.toInt ≠ p.tickUpper.toInt := by unfold Blanc.CL.checkTicks at ck; omega
  -- the ticks update
  have ticked : ∃ (s1 : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW) (flL flU : Bool) (flagL flagU : U256),
      (if p.liquidityDelta.toInt ≠ 0 then Blanc.CL.Model.updateTicks s p.tickLower.toInt p.tickUpper.toInt
          p.liquidityDelta.toInt else some (s, false, false)) = some (s1, flL, flU) ∧
      Blanc.CL.Model.Refines (poolStoreOn T ne.start.state.world (frameKey F)) s1 ∧
      (flagL ≠ 0 ↔ flL = true) ∧ (flagU ≠ 0 ↔ flU = true) ∧
      (p.liquidityDelta.toInt < 0 → flL = true → (s1.ticks p.tickLower.toInt).gross = 0) ∧
      (p.liquidityDelta.toInt < 0 → flU = true → (s1.ticks p.tickUpper.toInt).gross = 0) ∧
      (p.liquidityDelta.toInt < 0 → ∃ Wl, ClearAt manager (frameKey F) flagL p.tickLower Wf Wl ∧
        ClearAt manager (frameKey F) flagU p.tickUpper Wl Wc) := by
    by_cases zero : p.liquidityDelta = 0
    · have z := (toInt_eq_zero_iff _).mp zero
      refine ⟨s, false, false, 0, 0, by rw [ite_eq_right (not_not.mpr z)], ?_, ⟨fun h => absurd rfl h, nofun⟩,
        ⟨fun h => absurd rfl h, nofun⟩, fun n => absurd z (by omega), fun n => absurd z (by omega),
        fun n => absurd z (by omega)⟩
      rw [J.zeroWorld zero]
      exact R
    · have nz : p.liquidityDelta.toInt ≠ 0 := fun e => zero ((toInt_eq_zero_iff _).mpr e)
      obtain ⟨nU, gross, net, grossU, netU, Wi, W2, W3, tw, clr⟩ := J.written zero
      obtain ⟨clean, spacingWord⟩ := tw.spacing
      obtain ⟨bmL, bmU⟩ := bitmaps zero _ _ _ _ _ _ _ _ tw
      obtain ⟨s1, flL, flU, model, R1, hL, hU⟩ :=
        tw.refinesOn apart clean spacingWord base lowSeen upSeen ck bmL bmU I.1 R
      exact ⟨s1, flL, flU, _, _, by rw [ite_eq_left nz]; exact model, R1, hL, hU,
        fun neg => (Blanc.CL.Model.updateTicks_cleared distinct model neg).1,
        fun neg => (Blanc.CL.Model.updateTicks_cleared distinct model neg).2, fun neg => by
          obtain ⟨Wl, cl, cu⟩ := clr neg
          exact ⟨Wl, cl.worlds, cu.worlds⟩⟩
  obtain ⟨s1, flL, flU, flagL, flagU, hT, R1, hL, hU, emptyL, emptyU, clr⟩ := ticked
  have fees := J.fees
  dsimp only at fees
  obtain ⟨L', δ, act, pu, fd, zδ, nzδ, charge, R'⟩ :=
    positionTail_refinesOn apart (key := frameKey F) (caller := F.start.context.caller) R1 base lowSeen upSeen ck fits
      posSeen keySeen hk J.record.liquidity fees hL hU emptyL emptyU clr J.kept J.amounts cast0 cast1
  have step := @Blanc.CL.Model.modifyLiquidity_of _ _ _ s k p.liquidityDelta.toInt fits
  rw [hlo, hhi] at step
  have m := step ck hT pu fd zδ nzδ charge
  refine ⟨_, _, m, R', ?_⟩
  obtain ⟨inv', law⟩ := Blanc.CL.Model.poolOp_law (op := .modify k p.liquidityDelta.toInt) I trivial m
  refine ⟨inv', law, rfl, fun i => ?_⟩
  rw [← hlo, ← hhi] at hT pu
  have paid := Blanc.CL.Model.positionUpdate_fees_before I.1 m hT pu i
  by_cases hi : i = 0
  · rw [ite_eq_left hi] at paid ⊢
    exact paid
  · rw [ite_eq_right hi] at paid ⊢
    exact paid

/-- **The ghost across a liquidity change's pool update.** A ghost related to the world before
the update of an initialised pool, a model step for every model pool the masked store refines
(`LiquidityJoinAtB.refinesOn`), and every other touched pool's masked store unchanged give a ghost
related to the world after it: the pool's model pool is the model's `modifyLiquidity` of the old
one with the model's law for the charge, and every other pool keeps its model pool. -/
theorem modifyLiquidity_relOn {T : List Bytes} {W W' : World} {G : Ghost} {key : PoolKey}
    {k : Blanc.CL.Model.V4KeyW} {d : Int} {C : Blanc.CL.Model.Charge}
    (rel : RelOn T W G) (listed : key ∈ poolKeysOf T) (initialized : (poolView W key).sqrtPrice ≠ 0)
    (step : ∀ s : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW, Blanc.CL.Model.Inv s →
      Blanc.CL.Model.Refines (poolStoreOn T W key) s →
      ∃ (s' : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW) (c : Blanc.CL.Model.Charge),
        Blanc.CL.Model.modifyLiquidity s k d = some (s', c) ∧
        Blanc.CL.Model.Refines (poolStoreOn T W' key) s' ∧ Blanc.CL.Model.Inv s' ∧
        (∀ i, s'.potential i + c.protocol i ≤ s.potential i + c.amount i) ∧ c = C)
    (others : ∀ k' ∈ poolKeysOf T, k' ≠ key → poolStoreOn T W' k' = poolStoreOn T W k') :
    ∃ G' : Ghost, RelOn T W' G' ∧ (∀ k', k' ≠ key → G' k' = G k') ∧
      Blanc.CL.Model.modifyLiquidity (G key) k d = some (G' key, C) ∧
      (∀ i, (G' key).potential i + (C.protocol i : ℚ) ≤ (G key).potential i + (C.amount i : ℚ)) ∧
      Blanc.CL.Model.Inv (G' key) ∧ Blanc.CL.Model.Refines (poolStoreOn T W' key) (G' key) := by
  classical
  have base : poolPre key ∈ T := (mem_poolKeysOf_iff.mp listed).2
  rcases rel key listed with ⟨I, R, ord⟩ | ⟨blank, -⟩
  swap
  · have zero := blank.sqrtPrice
    unfold viewOn at zero
    dsimp only at zero
    rw [ite_eq_left base] at zero
    unfold poolView at initialized
    exact absurd zero initialized
  obtain ⟨s', c, run, refines, inv, law, rfl⟩ := step (G key) I R
  refine ⟨fun k' => if k' = key then s' else G k', fun k' hk => ?_, fun k' ne => ite_eq_right ne, ?_, ?_, ?_⟩
  · by_cases same : k' = key
    · subst same
      dsimp only
      rw [ite_eq_left rfl]
      exact Or.inl ⟨inv, refines, ord⟩
    · dsimp only
      rw [ite_eq_right same]
      have store := others k' hk same
      have view : viewOn T W' k' = viewOn T W k' := congrArg Blanc.CL.Model.Store.view store
      rw [store, view]
      exact rel k' hk
  · dsimp only
    rw [ite_eq_left rfl]
    exact run
  · intro i
    dsimp only
    rw [ite_eq_left rfl]
    exact law i
  · dsimp only
    rw [ite_eq_left rfl]
    exact ⟨inv, refines⟩

end Blanc.V4.Proof

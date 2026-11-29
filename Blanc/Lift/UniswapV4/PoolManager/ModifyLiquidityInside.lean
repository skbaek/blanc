import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityUpper

/-!
# The deployed `modifyLiquidity` fee growth inside the range

From the shared node `t_165a_c17` (both the zero and the nonzero liquidity change reach it), the
deployed code rehashes both ticks, reads the stored tick, and computes `getFeeGrowthInside` on each
side by the three-way comparison with the range, up to the position record at `t_16aa_c18`.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits Blanc.Chain

/-- `Pool.getFeeGrowthInside` on side word `i` (`1` or `2`, the outside word's offset) as the
deployed code computes it from the stored words of the pool at `base`, by the stored tick's place
relative to the range; the subtractions wrap. -/
def insideWord (W : World) (a : Address) (base lo up i : U256) : U256 :=
  let ct := (Bytes.toU256 [2]).signextend (sget W a base >>> 160)
  let oL := sget W a (tickSlot base lo + i)
  let oU := sget W a (tickSlot base up + i)
  if ct.toInt < lo.toInt then oL - oU
  else if up.toInt ≤ ct.toInt then oU - oL
  else sget W a (base + i) - oL - oU

/-- From the shared node `t_165a_c17` to the position record: both tick hashes, the stored tick,
and the fee growth inside the range on both sides. Storage does not move. -/
theorem liquidity_inside_walk {F m nd : Frame.Run.Node} {G : Prop} {ctx : CallContext} {W : World} {M : Memory}
    {pid off len up d lo base rp tp : U256}
    (hs : SFunc.RunSpine cert nd t_165a_c17 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = [0, Nat.toU256 0x140, pid, tp, off, len, up, d, lo,
        Nat.toU256 0xa0, rp, Nat.toU256 0x5a6bcfda])
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W) (hb : M.wordAt 0x80 = base)
    (k : ∀ nx, SFunc.RunSpine cert nx t_16aa_c18 none → nx.start.context = ctx →
      nx.start.state.stack = [rp, d, 0, Nat.toU256 0x140, pid, tp, off, len, up,
        insideWord W ctx.recipient base lo up (Bytes.toU256 [1]), lo, Nat.toU256 0xa0,
        insideWord W ctx.recipient base lo up (Bytes.toU256 [2]), Nat.toU256 0x5a6bcfda] →
      nx.start.state.memory.AgreeOn 0x40 (2 ^ 64) M → nx.start.state.world = W → SwapInputWalk F m G nx none) :
    SwapInputWalk F m G nd none := by
  dsimp only [t_165a_c17] at hs
  step_spine_all
  try norm_stack hst
  rw [show (Bytes.toU256 [128]).toNat = 0x80 by decide, hb] at hst hm
  have loHash : keccakBytes (((M.write (Bytes.toU256 []).toNat ((Bytes.toU256 [2]).signextend lo).toBytes).write
      (Bytes.toU256 [32]).toNat (base + Bytes.toU256 [4]).toBytes).read (Bytes.toU256 []).toNat
      (Bytes.toU256 [64]).toNat).1 = tickSlot base lo := by
    rw [scratch_pair_bytes (Memory.ByteEq.refl _) (Memory.ByteEq.refl _)]
    rfl
  obtain ⟨N, hm, hN⟩ := memory_byteEq_exists hm
  rw [← hN, loHash] at hst
  have upHash : keccakBytes (N.read (Bytes.toU256 []).toNat (Bytes.toU256 [64]).toNat).1 = tickSlot base up := by
    rw [hN, scratch_pair_bytes (Memory.ByteEq.refl _) (Memory.ByteEq.refl _)]
    rfl
  have slot0At : N.wordAt 0x80 = base := by
    rw [hN]
    iterate 4 rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by rw [U256.length_toBytes]; decide))]
    exact hb
  have agree : N.AgreeOn 0x40 (2 ^ 64) M := by
    rw [hN]
    refine (Memory.agreeOn_write_of_lt _ _ _ _ _ (by rw [U256.length_toBytes]; decide)).trans ?_
    refine (Memory.agreeOn_write_of_lt _ _ _ _ _ (by rw [U256.length_toBytes]; decide)).trans ?_
    refine (Memory.agreeOn_write_of_lt _ _ _ _ _ (by rw [U256.length_toBytes]; decide)).trans ?_
    exact Memory.agreeOn_write_of_lt _ _ _ _ _ (by rw [U256.length_toBytes]; decide)
  rw [upHash, slot0At, show (Bytes.toU256 [160]).toNat = 160 by decide] at hst
  let ct := (Bytes.toU256 [2]).signextend (sget W ctx.recipient base >>> 160)
  have done {n : Frame.Run.Node} {in0 in1 : U256} (hs : SFunc.RunSpine cert n t_16aa_c18 none)
      (hc : n.start.context = ctx)
      (hst : n.start.state.stack = [rp, d, 0, Nat.toU256 0x140, pid, tp, off, len, up,
        in0, lo, Nat.toU256 0xa0, in1, Nat.toU256 0x5a6bcfda])
      (hm : n.start.state.memory.ByteEq N) (hw : n.start.state.world = W)
      (e0 : in0 = insideWord W ctx.recipient base lo up (Bytes.toU256 [1]))
      (e1 : in1 = insideWord W ctx.recipient base lo up (Bytes.toU256 [2])) : SwapInputWalk F m G n none := by
    rw [e0, e1] at hst
    exact k n hs hc hst (Memory.agreeOn_of_byteEq_left hm agree) hw
  apply cpsStep_branch hs hc hst hm hw
  · intro nx below hs hc hst hm hw
    have lt : ct.toInt < lo.toInt := by
      have h := U256.eqCheck_eq_zero_iff.mp below
      rw [sltCheck_eq] at h
      split at h
      · assumption
      · exact absurd rfl h
    dsimp only [t_1691_c17] at hs
    iterate 22 step_spine
    try norm_stack hst
    exact done hs hc hst hm hw (by unfold insideWord; rw [ite_eq_left lt]; rfl) (by unfold insideWord; rw [ite_eq_left lt]; rfl)
  · intro nx notBelow hs hc hst hm hw
    have ge : ¬ ct.toInt < lo.toInt := by
      have h := U256.eqCheck_ne_zero_iff.mp notBelow
      rw [sltCheck_eq] at h
      split at h
      · exact absurd h (by decide)
      · assumption
    dsimp only [t_1acf_c17] at hs
    step_spine_all
    try norm_stack hst
    apply cpsStep_branch hs hc hst hm hw
    · intro nx inside hs hc hst hm hw
      have le : up.toInt ≤ ct.toInt := by
        rw [sgtCheck_eq] at inside
        split at inside
        · exact absurd inside (by decide)
        next h => exact Int.not_lt.mp h
      dsimp only [t_1ad9_c17] at hs
      step_spine_all
      try norm_stack hst
      refine cpsStep_jump (f := t_16aa_c18) rfl hs hc hst hm hw ?_
      intro nx hs hc hst hm hw
      exact done hs hc hst hm hw (by unfold insideWord; rw [ite_eq_right ge, ite_eq_left le]; rfl)
        (by unfold insideWord; rw [ite_eq_right ge, ite_eq_left le]; rfl)
    · intro nx above hs hc hst hm hw
      have gt : ¬ up.toInt ≤ ct.toInt := by
        rw [sgtCheck_eq] at above
        split at above
        next h => exact Int.not_le.mpr h
        · exact absurd rfl above
      dsimp only [t_1af5_c17] at hs
      step_spine_all
      try norm_stack hst
      rw [show (Bytes.toU256 [128]).toNat = 0x80 by decide, slot0At] at hst
      refine cpsStep_jump (f := t_16aa_c18) rfl hs hc hst hm hw ?_
      intro nx hs hc hst hm hw
      exact done hs hc hst hm hw (by unfold insideWord; rw [ite_eq_right ge, ite_eq_right gt]; rfl)
        (by unfold insideWord; rw [ite_eq_right ge, ite_eq_right gt]; rfl)

/-- The state at the shared fee-growth-inside computation `t_165a_c17` on both the zero and the
nonzero path: the stack, the free pointer past the temporary tick record, and the six position
fields. -/
structure InsideEntryAt (F nd : Frame.Run.Node) (pool : V4.PoolKey) (p : ModifyLiquidityParams)
    (off len : U256) : Prop where
  path : QuietPrefix F nd
  run : SFunc.RunSpine cert nd t_165a_c17 none
  context : nd.start.context = F.start.context
  stack : nd.start.state.stack = [0, Nat.toU256 0x140, keccakBytes pool.idPre, Nat.toU256 0x280, off, len,
    p.tickUpper, p.liquidityDelta, p.tickLower, Nat.toU256 0xa0, Nat.toU256 0x1c0, Nat.toU256 0x5a6bcfda]
  free : nd.start.state.memory.wordAt 0x40 = Nat.toU256 0x300
  positionMemory : ∃ keyMem, SwapInputKey F.start.context.calldata keyMem ∧ nd.start.state.memory.AgreeOn 0x80 0x280
    (positionInputMemory (liquidityPoolMemory keyMem F.start.context.calldata) (Nat.toU256 0x1c0) F.start.context.caller
      p.tickLower p.tickUpper p.liquidityDelta (calldataWord F.start.context.calldata 100) p.salt)
  length : len.toNat < 2^64

/-- `InsideEntryAt` for a record at base `r`. -/
structure InsideEntryAtB (F nd : Frame.Run.Node) (pool : V4.PoolKey) (p : ModifyLiquidityParams) (r : Nat)
    (off len : U256) : Prop where
  path : QuietPrefix F nd
  run : SFunc.RunSpine cert nd t_165a_c17 none
  context : nd.start.context = F.start.context
  stack : nd.start.state.stack = [0, Nat.toU256 0x140, keccakBytes pool.idPre, Nat.toU256 (r + 0xc0), off, len,
    p.tickUpper, p.liquidityDelta, p.tickLower, Nat.toU256 0xa0, Nat.toU256 r, Nat.toU256 0x5a6bcfda]
  free : nd.start.state.memory.wordAt 0x40 = Nat.toU256 (r + 0xc0 + 0x80)
  positionMemory : LiquidityRecordAt F p r nd.start.state.memory
  fits : r + 0xc0 + 0x80 < 2 ^ 64
  length : len.toNat < 2 ^ 64

theorem InsideEntryAtB.toOld {F nd : Frame.Run.Node} {pool : V4.PoolKey} {p : ModifyLiquidityParams} {off len : U256}
    (h : InsideEntryAtB F nd pool p 0x1c0 off len) : InsideEntryAt F nd pool p off len :=
  ⟨h.path, h.run, h.context, h.stack, h.free, h.positionMemory.old, h.length⟩

/-- The nonzero path's tick writes at a record base `r` end in the shared entry state. -/
theorem TicksWrittenAtB.entry {F nU nd : Frame.Run.Node} {pool : V4.PoolKey} {p : ModifyLiquidityParams} {r : Nat}
    {gross net grossU netU off len : U256} {Wi W2 W3 : World}
    (h : TicksWrittenAtB F nU nd pool p r gross net grossU netU off len Wi W2 W3) : InsideEntryAtB F nd pool p r off len := by
  have rlo := h.upper.positionMemory.low
  have rfit := h.upper.fits
  refine ⟨h.path, h.run, h.context, h.stack, h.free, h.upper.positionMemory.mono ?_, h.upper.fits, h.upper.length⟩
  refine (Memory.agreeOn_mono h.memory (by omega) (by omega)).trans ?_
  refine (Memory.agreeOn_write_of_ge _ _ _ _ _ (by omega)).trans ?_
  exact Memory.agreeOn_write_of_ge _ _ _ _ _ (by omega)

/-- A zero liquidity change reaches the shared entry state directly from the tick lookup, with the
start node's world. -/
theorem LiquidityBodyAt.zeroEntry {F m n0 : Frame.Run.Node} {r : Nat} {off len : U256}
    (B : LiquidityBodyAt F n0 r off len)
    (member : m ∈ Frame.Run.spine F.run) (bound : (IsCallNode m || IsFinishNode m) = true)
    (zero : (liquidityInputParams F.start.context.calldata).liquidityDelta = 0) :
    ∃ nd, InsideEntryAtB F nd (V4.Proof.frameKey F) (liquidityInputParams F.start.context.calldata) r off len ∧
      nd.start.state.world = F.start.state.world := by
  obtain ⟨_, _, nx, z, choice, pre, run, cx, world, stack, record, fp, fits⟩ := B.tickLookup member bound
  obtain rfl : z = true := choice.mpr zero
  exact ⟨nx, ⟨pre, run, cx, stack, fp, record, fits, B.length⟩, world⟩

/-- The nonzero path's tick writes end in the shared entry state. -/
theorem TicksWrittenAt.entry {F nU nd : Frame.Run.Node} {pool : V4.PoolKey} {p : ModifyLiquidityParams}
    {gross net grossU netU off len : U256} {Wi W2 W3 : World}
    (h : TicksWrittenAt F nU nd pool p gross net grossU netU off len Wi W2 W3) : InsideEntryAt F nd pool p off len := by
  obtain ⟨keyMem, decoded, kept⟩ := h.upper.positionMemory
  refine ⟨h.path, h.run, h.context, h.stack, h.free, ⟨keyMem, decoded, ?_⟩, h.upper.length⟩
  refine (Memory.agreeOn_mono h.memory (by decide) (by decide)).trans ?_
  refine (Memory.agreeOn_write_of_ge _ _ _ _ _ (by decide)).trans ?_
  refine (Memory.agreeOn_write_of_ge _ _ _ _ _ (by decide)).trans ?_
  exact kept

/-- A public zero liquidity change that skips the before hook reaches the shared entry state
directly from the tick lookup, with the original world. -/
theorem manager_modifyLiquidity_zero_entry {F m : Frame.Run.Node}
    (frame : V4.Proof.ManagerFrame F) (finish : Frame.rawFinished F.exit = true) (sized : V4.Proof.FrameSized F)
    (entry : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda)
    (member : m ∈ Frame.Run.spine F.run) (bound : (IsCallNode m || IsFinishNode m) = true)
    (skip : (V4.Proof.frameKey F).hooks = F.start.context.caller ∨ (calldataWord F.start.context.calldata 132).and
      (liquidityBeforeFlag (liquidityInputParams F.start.context.calldata).liquidityDelta) = 0)
    (zero : (liquidityInputParams F.start.context.calldata).liquidityDelta = 0) :
    let key := V4.Proof.frameKey F
    let p := liquidityInputParams F.start.context.calldata
    ∃ nd off len, InsideEntryAt F nd key p off len ∧ nd.start.state.world = F.start.state.world := by
  obtain ⟨_, off, len, B⟩ := manager_modifyLiquidity_body frame finish sized entry member bound skip
  obtain ⟨nd, at0, world⟩ := B.zeroEntry member bound zero
  exact ⟨nd, off, len, at0.toOld, world⟩

end Blanc.Lift.UniswapV4.PoolManager

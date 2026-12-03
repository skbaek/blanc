import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityPosition

/-!
# The deployed `modifyLiquidity` tick clearing

On a negative liquidity change, `modifyLiquidity` clears each tick whose bitmap bit it flipped
(`clearTick`): the tick's packed liquidity word and both outside fee-growth words are zeroed.
`liquidity_clear_walk` walks `t_19dc_c19` to the principal-amount branch `t_1794_c20`.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits Blanc.Chain

/-- A conditional `clearTick` from `W` to `W'`: nothing moves on a zero flag; otherwise the tick's
three words are zeroed and nothing else moves. -/
def ClearAt (a : Address) (pool : V4.PoolKey) (flag tick : U256) (W W' : World) : Prop :=
  (flag = 0 → W' = W) ∧
    (flag ≠ 0 → sget W' a (liquidityTickKey pool tick) = 0 ∧ sget W' a (liquidityTickKey pool tick + 1) = 0 ∧
      sget W' a (liquidityTickKey pool tick + 2) = 0 ∧
      WorldKeeps a [liquidityTickKey pool tick, liquidityTickKey pool tick + 1, liquidityTickKey pool tick + 2] W W')

/-- The storage outcome of a conditional clear and its concrete packed-word store
when the clear is taken. -/
structure ClearAtPrefix (F : Frame.Run.Node) (a : Address) (pool : V4.PoolKey)
    (flag tick : U256) (W W' : World) : Prop where
  worlds : ClearAt a pool flag tick W W'
  storeSite : flag ≠ 0 → LiquidityStoreSite F (liquidityTickKey pool tick) 0

/-- The scratch pair `clearTick` hashes is the tick's storage key. -/
theorem liquidity_clear_digest {N : Memory} {pool : V4.PoolKey} {tick : U256} (base : N.wordAt 128 = liftBase pool)
    (lo : -(2 : Int)^23 ≤ tick.toInt) (hi : tick.toInt < 2^23) :
    keccakBytes (((N.write (Bytes.toU256 []).toNat ((Bytes.toU256 [2]).signextend tick).toBytes).write
        (Bytes.toU256 [32]).toNat (N.wordAt (Bytes.toU256 [128]).toNat + Bytes.toU256 [4]).toBytes).read
      (Bytes.toU256 []).toNat (Bytes.toU256 [64]).toNat).1 = liquidityTickKey pool tick := by
  have signed : (Bytes.toU256 [2]).signextend tick = wordOfInt tick.toInt := by
    conv_lhs => rw [eq_wordOfInt (x := tick) rfl]
    exact signextend_two_wordOfInt lo hi
  rw [scratch_pair_bytes (Memory.ByteEq.refl _) (Memory.ByteEq.refl _), show (Bytes.toU256 [128]).toNat = 128 by decide,
    base]
  unfold liquidityTickKey
  rw [← tickPreAt_liftBase, tickPreAt, mapPre, wordOf_toNat, signed]
  rfl

private theorem liquidity_clear_scratch {N : Memory} (a b : U256) (hi : Nat) :
    ((N.write (Bytes.toU256 []).toNat a.toBytes).write (Bytes.toU256 [32]).toNat b.toBytes).AgreeOn 0x40 hi N :=
  (Memory.agreeOn_write_of_lt _ _ _ 32 _ (by rw [U256.length_toBytes])).trans
    (Memory.agreeOn_write_of_lt _ _ _ 0 _ (by rw [U256.length_toBytes]; decide))

/-- The three zeroing stores of an inlined `clearTick` at `key`. -/
private theorem liquidity_clear_stores {F m n : Frame.Run.Node} {G : Prop} {ctx : CallContext} {W : World} {M : Memory}
    {f : SFunc} {key : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert n (.next (.plain .sstore) (.next (.plain (.dup 2)) (.next (.push [0x01] (by decide))
      (.next (.plain (.dup 2)) (.next (.plain .add) (.next (.plain .sstore) (.next (.plain .add)
        (.next (.plain .sstore) f)))))))) none)
    (hc : n.start.context = ctx)
    (hst : n.start.state.stack = key :: Bytes.toU256 [] :: key :: Bytes.toU256 [2] :: Bytes.toU256 [] :: rest)
    (hm : n.start.state.memory.ByteEq M) (hw : n.start.state.world = W)
    (k : ∀ nx, SFunc.RunSpine cert nx f none → nx.start.context = ctx → nx.start.state.stack = rest →
      nx.start.state.memory.ByteEq M → LiquidityStoreSite F key 0 →
      sget nx.start.state.world ctx.recipient key = 0 →
      sget nx.start.state.world ctx.recipient (key + 1) = 0 → sget nx.start.state.world ctx.recipient (key + 2) = 0 →
      WorldKeeps ctx.recipient [key, key + 1, key + 2] W nx.start.state.world → SwapInputWalk F m G nx none) :
    SwapInputWalk F m G n none := by
  obtain ⟨ne01, ne02, ne12⟩ := liquidity_slot_ne key
  refine liquidity_store_withSite (ks := [key]) hs hc hst hm hw (List.mem_singleton_self _) ?_
  intro nx hs hc hst hm site z0 keeps0
  obtain ⟨W0, hw⟩ : ∃ W0, nx.start.state.world = W0 := ⟨_, rfl⟩
  rw [hw] at z0 keeps0
  step_spine_all
  rw [show Bytes.toU256 [1] = (1 : U256) by decide] at hst
  refine liquidity_store (ks := [key + 1]) hs hc hst hm hw (List.mem_singleton_self _) ?_
  intro nx hs hc hst hm z1 keeps1
  obtain ⟨W1, hw⟩ : ∃ W1, nx.start.state.world = W1 := ⟨_, rfl⟩
  rw [hw] at z1 keeps1
  step_spine_all
  rw [show Bytes.toU256 [2] = (2 : U256) by decide] at hst
  refine liquidity_store (ks := [key + 2]) hs hc hst hm hw (List.mem_singleton_self _) ?_
  intro nx hs hc hst hm z2 keeps2
  have zero : Bytes.toU256 [] = (0 : U256) := by decide
  rw [zero] at site z0 z1 z2
  have w3 (j : U256) (h : j ∈ [key]) : j ∈ [key, key + 1, key + 2] := by
    rw [List.mem_singleton.mp h]; exact List.mem_cons_self ..
  refine k nx hs hc hst hm site ?_ ?_ z2 ?_
  · rw [keeps2.storage _ (fun h => ne02 (List.mem_singleton.mp h)),
      keeps1.storage _ (fun h => ne01 (List.mem_singleton.mp h))]
    exact z0
  · rw [keeps2.storage _ (fun h => ne12 (List.mem_singleton.mp h))]
    exact z1
  · refine liquidityKeeps_trans (liquidityKeeps_trans (keeps0.widen w3) (keeps1.widen ?_)) (keeps2.widen ?_)
    · intro j h
      rw [List.mem_singleton.mp h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    · intro j h
      rw [List.mem_singleton.mp h]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))

/-- From the tick-clearing branch `t_19dc_c19` of a negative change to the principal amounts
`t_1794_c20`: each tick whose flag word (memory `0x280` for the lower, `0x2c0` for the upper tick)
is nonzero is cleared. -/
theorem liquidity_clear_walk {F m nd : Frame.Run.Node} {G : Prop} {ctx : CallContext} {W : World} {M : Memory}
    {pool : V4.PoolKey} {d pid off len up lo fees : U256} {r : Nat}
    (hs : SFunc.RunSpine cert nd t_19dc_c19 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = [Nat.toU256 (r + 0xc0), lo, up, d, 0, Nat.toU256 0x140, pid, fees, off, len,
        Bytes.toU256 [0x18, 0x4e], Bytes.toU256 [0x18, 0x60], fees, Nat.toU256 0xa0,
        Bytes.toU256 [0x40], Nat.toU256 0x5a6bcfda])
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (base : M.wordAt 0x80 = liftBase pool) (rlo : 0x1c0 ≤ r) (rfit : r + 0x140 < 2 ^ 64)
    (loLow : -(2 : Int)^23 ≤ lo.toInt) (loHigh : lo.toInt < 2^23)
    (upLow : -(2 : Int)^23 ≤ up.toInt) (upHigh : up.toInt < 2^23)
    (k : ∀ nx Wl, SFunc.RunSpine cert nx t_1794_c20 none → nx.start.context = ctx →
      nx.start.state.stack = [Nat.toU256 0x5a6bcfda, lo, up, d, 0, Nat.toU256 0x140, pid, fees, off, len,
        Bytes.toU256 [0x18, 0x4e], Bytes.toU256 [0x18, 0x60], fees, Nat.toU256 0xa0,
        Bytes.toU256 [0x40], Nat.toU256 0x5a6bcfda] →
      (∀ hi, nx.start.state.memory.AgreeOn 0x40 hi M) →
      ClearAtPrefix F ctx.recipient pool (M.wordAt (r + 0xc0)) lo W Wl →
      ClearAtPrefix F ctx.recipient pool (M.wordAt (r + 0x100)) up Wl nx.start.state.world →
      SwapInputWalk F m G nx none) :
    SwapInputWalk F m G nd none := by
  have baseAt {N : Memory} (agree : ∀ hi, N.AgreeOn 0x40 hi M) : N.wordAt 128 = liftBase pool :=
    (Memory.wordAt_eq_of_agreeOn_off (agree 0x100) (by decide) (by decide)).trans base
  have tail {n : Frame.Run.Node} {N : Memory} {Wl : World} (hs : SFunc.RunSpine cert n t_19ec_c25 none)
      (hc : n.start.context = ctx)
      (hst : n.start.state.stack = [lo, up, d, 0, Nat.toU256 0x140, pid, fees, off, len,
        Bytes.toU256 [0x18, 0x4e], Bytes.toU256 [0x18, 0x60], fees, Nat.toU256 0xa0,
        Bytes.toU256 [0x40], Nat.toU256 0x5a6bcfda])
      (hm : n.start.state.memory.ByteEq N) (agree : ∀ hi, N.AgreeOn 0x40 hi M)
      (lower : ClearAtPrefix F ctx.recipient pool (M.wordAt (r + 0xc0)) lo W Wl)
      (upper : ClearAtPrefix F ctx.recipient pool (M.wordAt (r + 0x100)) up Wl n.start.state.world) :
      SwapInputWalk F m G n none := by
    have hw := rfl (a := n.start.state.world)
    dsimp only [t_19ec_c25] at hs
    step_spine_all
    refine cpsStep_jump (f := t_1794_c20) rfl hs hc hst hm hw ?_
    intro nx run cx st mem w
    rw [← w] at upper
    exact k nx Wl run cx st (fun hi => Memory.agreeOn_of_byteEq_left mem (agree hi)) lower upper
  have upperStage {n : Frame.Run.Node} {N : Memory} {Wl : World} (hs : SFunc.RunSpine cert n t_19e5_c24 none)
      (hc : n.start.context = ctx)
      (hst : n.start.state.stack = [Nat.toU256 (r + 0xc0), Bytes.toU256 [0x40], lo, up, d, 0, Nat.toU256 0x140, pid, fees,
        off, len, Bytes.toU256 [0x18, 0x4e], Bytes.toU256 [0x18, 0x60], fees, Nat.toU256 0xa0,
        Bytes.toU256 [0x40], Nat.toU256 0x5a6bcfda])
      (hm : n.start.state.memory.ByteEq N) (agree : ∀ hi, N.AgreeOn 0x40 hi M) (hw : n.start.state.world = Wl)
      (lower : ClearAtPrefix F ctx.recipient pool (M.wordAt (r + 0xc0)) lo W Wl) : SwapInputWalk F m G n none := by
    dsimp only [t_19e5_c24] at hs
    step_spine_all
    rw [show (Nat.toU256 (r + 0xc0) + Bytes.toU256 [0x40]).toNat = r + 0x100 from toU256_off (c := 64) rfl (by omega) (by omega),
      Memory.wordAt_eq_of_agreeOn_off (i := r + 0x100) (agree (r + 0x140)) (by omega) (by omega)] at hst
    apply cpsStep_branch hs hc hst hm hw
    · intro nx keepU hs hc hst hm hw
      exact tail hs hc hst hm agree lower ⟨⟨fun _ => hw, fun h => absurd keepU h⟩, fun h => absurd keepU h⟩
    · intro nx clearU hs hc hst hm hw
      dsimp only [t_19f2_c24] at hs
      step_spine_all
      rw [liquidity_clear_digest (baseAt agree) upLow upHigh] at hst
      refine liquidity_clear_stores hs hc hst hm hw ?_
      intro nx hs hc hst hm site z0 z1 z2 keeps
      have hw := rfl (a := nx.start.state.world)
      refine cpsStep_jump (f := t_1a19_c168) rfl hs hc hst hm hw ?_
      intro nx hs hc hst hm hw
      dsimp only [t_1a19_c168] at hs
      step_spine_all
      refine cpsStep_jump (f := t_19ec_c25) rfl hs hc hst hm hw ?_
      intro nx hs hc hst hm hw
      rw [← hw] at z0 z1 z2 keeps
      exact tail hs hc hst hm (fun hi => (liquidity_clear_scratch _ _ hi).trans (agree hi)) lower
        ⟨⟨fun h => absurd h clearU, fun _ => ⟨z0, z1, z2, keeps⟩⟩, fun _ => site⟩
  dsimp only [t_19dc_c19] at hs
  step_spine_all
  rw [show (Nat.toU256 (r + 0xc0)).toNat = r + 0xc0 from U256.toNat_toU256_of_lt (by omega)] at hst
  apply cpsStep_branch hs hc hst hm hw
  · intro nx keepL hs hc hst hm hw
    norm_stack hst
    exact upperStage hs hc hst hm (fun _ => Memory.agreeOn_of_byteEq (Memory.ByteEq.refl M)) hw
      ⟨⟨fun _ => rfl, fun h => absurd keepL h⟩, fun h => absurd keepL h⟩
  · intro nx clearL hs hc hst hm hw
    dsimp only [t_1a1e_c19] at hs
    step_spine_all
    rw [liquidity_clear_digest (show M.wordAt 128 = liftBase pool from base) loLow loHigh] at hst
    refine liquidity_clear_stores hs hc hst hm hw ?_
    intro nx hs hc hst hm site z0 z1 z2 keeps
    have hw := rfl (a := nx.start.state.world)
    refine cpsStep_jump (f := t_1a45_c163) rfl hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    dsimp only [t_1a45_c163] at hs
    step_spine_all
    refine cpsStep_jump (f := t_19e5_c24) rfl hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    norm_stack hst
    exact upperStage hs hc hst hm (fun hi => liquidity_clear_scratch _ _ hi) hw
      ⟨⟨fun h => absurd h clearL, fun _ => ⟨z0, z1, z2, keeps⟩⟩, fun _ => site⟩

end Blanc.Lift.UniswapV4.PoolManager

import Blanc.Lift.UniswapV4.PoolManager.GasModifyTicks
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

namespace Blanc.Lift.UniswapV4.PoolManager.GasModify

open Jaune Blanc.Lift
open Blanc.Lift.UniswapV4.PoolManager.GasUnlock (nextAt_trie jumpAt_trie)

/-- Clear the packed tick liquidity word and both fee-growth-outside words. -/
def clearTickWorld (W : World) (recipient : Address) (key : U256) : World :=
  sstoreWorld (sstoreWorld (sstoreWorld W recipient key 0) recipient (key + 1) 0)
    recipient (key + 2) 0

private theorem clearTick_scratchSize {m : Memory} (paid : m.size = 864) (base tick : U256) :
    (insideScratch m base tick).size = 864 := by
  have first := (size_mstore paid (by decide) 0 (U256.signextend 2 tick)).trans
    (by decide : memorySizeAfterAccess 864 0 32 = 864)
  exact (size_mstore first (by decide) 32 (base + 4)).trans (by decide)

private theorem clearTick_threeStoresFromZero {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {G pc : Nat} {key ret : U256} {S : List U256} {P : Frame.Running → Prop}
    (R : Req ctx) (site : pc = 0x1a3b ∨ pc = 0x1a0f)
    (h : Sh W s (key :: 0 :: key :: 2 :: 0 :: ret :: S) m G 0)
    (dest : jumpdestOk code ret.toNat = true) (gas : 66323 ≤ G) (room : S.length + 8 < 1024)
    (k : ∀ t G', G ≤ G' → G' ≤ G + 66300 →
      Sh (clearTickWorld W ctx.recipient key) t S m G' 66323 →
      Reach ⟨ret.toNat, ctx, t⟩ P) :
    Reach ⟨pc, ctx, s⟩ P := by
  have hc := R.code
  refine h.sstore hc (pc := pc) (nextAt_trie (by rcases site with rfl | rfl <;> decide +kernel))
    R.fork R.notStatic (by omega) 22100 (by omega)
    fun _ G1 lower1 upper1 h22100 => ?_
  refine h22100.dup hc (pc := pc + 1) 2 (v := 0) rfl
    (nextAt_trie (by rcases site with rfl | rfl <;> decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 22103 (by omega) fun _ h22103 => ?_
  refine h22103.push hc (pc := pc + 2) [0x01] (by decide)
    (nextAt_trie (by rcases site with rfl | rfl <;> decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    1 22106 rfl (by omega) fun _ h22106 => ?_
  refine h22106.dup hc (pc := pc + 4) 2 (v := key) rfl
    (nextAt_trie (by rcases site with rfl | rfl <;> decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 22109 (by omega) fun _ h22109 => ?_
  refine h22109.bin hc (pc := pc + 5) (op := .add) rfl
    (nextAt_trie (by rcases site with rfl | rfl <;> decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (key + 1) rfl
    22112 (by omega) fun _ h22112 => ?_
  refine h22112.sstore hc (pc := pc + 6)
    (nextAt_trie (by rcases site with rfl | rfl <;> decide +kernel))
    R.fork R.notStatic (by omega) 44212 (by omega)
    fun _ G2 lower2 upper2 h44212 => ?_
  refine h44212.bin hc (pc := pc + 7) (op := .add) rfl
    (nextAt_trie (by rcases site with rfl | rfl <;> decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (key + 2) rfl
    44215 (by omega) fun _ h44215 => ?_
  refine h44215.sstore hc (pc := pc + 8)
    (nextAt_trie (by rcases site with rfl | rfl <;> decide +kernel))
    R.fork R.notStatic (by omega) 66315 (by omega)
    fun _ G3 lower3 upper3 h66315 => ?_
  exact h66315.jump hc (pc := pc + 9)
    (jumpAt_trie (by rcases site with rfl | rfl <;> decide +kernel)) dest
    (by omega) ret.toNat 66323 rfl (by omega) fun t ready =>
      k t G3 (lower1.trans (lower2.trans lower3)) (by omega) ready

/-- The two inlined copies of clearTick share the same three zeroing stores. -/
private theorem clearTick_threeStores {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {G c pc : Nat} {key ret : U256} {S : List U256} {P : Frame.Running → Prop}
    (R : Req ctx) (site : pc = 0x1a3b ∨ pc = 0x1a0f)
    (h : Sh W s (key :: 0 :: key :: 2 :: 0 :: ret :: S) m G c)
    (dest : jumpdestOk code ret.toNat = true) (gas : c + 66323 ≤ G) (room : S.length + 8 < 1024)
    (k : ∀ t G', G ≤ G' → G' ≤ G + 66300 →
      Sh (clearTickWorld W ctx.recipient key) t S m G' (c + 66323) →
      Reach ⟨ret.toNat, ctx, t⟩ P) :
    Reach ⟨pc, ctx, s⟩ P := by
  have fresh := h.regas (G' := G - c) (c' := 0) (Nat.zero_le _) (Nat.sub_zero _).symm
  refine clearTick_threeStoresFromZero R site fresh dest (by omega) room fun t G' lower upper stored => ?_
  exact k t (G' + c) (by omega) (by omega)
    (stored.regas (G' := G' + c) (c' := c + 66323) (by omega) (by omega))

private theorem clearTick_hash {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {G c pc : Nat} {base tick ret : U256} {S : List U256} {P : Frame.Running → Prop}
    (R : Req ctx) (site : pc = 0x1a23 ∨ pc = 0x19f7)
    (h : Sh W s (tick :: ret :: S) m G c) (paid : m.size = 864) (baseWord : m.wordAt 0x80 = base)
    (gas : c + 93 ≤ G) (room : S.length + 8 < 1024)
    (k : ∀ t, Sh W t (tickSlot base tick :: 0 :: tickSlot base tick :: 2 :: 0 :: ret :: S)
        (insideScratch m base tick) G (c + 93) →
      Reach ⟨pc + 24, ctx, t⟩ P) :
    Reach ⟨pc, ctx, s⟩ P := by
  have hc := R.code
  have push0 := (forks_opcodes _ R.fork).1
  let first := m.write 0 (U256.signextend 2 tick).toBytes
  let scratch := insideScratch m base tick
  let key := tickSlot base tick
  have firstPaid : first.size = 864 :=
    (size_mstore paid (by decide) 0 (U256.signextend 2 tick)).trans (by decide)
  have scratchPaid : scratch.size = 864 := clearTick_scratchSize paid base tick
  have baseInside : memorySizeAfterAccess m.size 0x80 32 = m.size := by rw [paid]; decide
  have hashInside : memorySizeAfterAccess scratch.size 0 64 = scratch.size := by rw [scratchPaid]; decide
  have hash : keccakBytes (Array.sliceD scratch.data 0 64 0) = key :=
    scratch_hash _ _ _
      ((wordAt_mstore_ne _ 0 32 (base + 4) (by decide)).trans (wordAt_mstore _ 0 _))
      (wordAt_mstore _ 32 (base + 4))
  refine h.push hc (pc := pc) [0x80] (by decide)
    (nextAt_trie (by rcases site with rfl | rfl <;> decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x80 (c + 3) rfl (by omega) fun _ h3 => ?_
  refine h3.mload hc (pc := pc + 2)
    (nextAt_trie (by rcases site with rfl | rfl <;> decide +kernel))
    baseInside (by omega) (by simp only [List.length_cons]; omega)
    base baseWord (c + 6) (by omega) fun _ h6 => ?_
  refine h6.push hc (pc := pc + 3) [0x04] (by decide)
    (nextAt_trie (by rcases site with rfl | rfl <;> decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    4 (c + 9) rfl (by omega) fun _ h9 => ?_
  refine h9.swap hc (pc := pc + 5) 1 (S' := tick :: base :: 4 :: ret :: S)
    rfl (nextAt_trie (by rcases site with rfl | rfl <;> decide +kernel))
    (by omega) (c + 12) (by omega) fun _ h12 => ?_
  refine h12.push hc (pc := pc + 6) [0x02] (by decide)
    (nextAt_trie (by rcases site with rfl | rfl <;> decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    2 (c + 15) rfl (by omega) fun _ h15 => ?_
  refine h15.binLow hc (pc := pc + 8) (op := .signextend) rfl
    (nextAt_trie (by rcases site with rfl | rfl <;> decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    (U256.signextend 2 tick) rfl (c + 20) (by omega) fun _ h20 => ?_
  refine h20.push0 hc (pc := pc + 9) (by decide)
    (nextAt_trie (by rcases site with rfl | rfl <;> decide +kernel)) push0
    (by omega) (by simp only [List.length_cons]; omega) (c + 22) (by omega) fun _ h22 => ?_
  refine h22.mstore hc (pc := pc + 10)
    (nextAt_trie (by rcases site with rfl | rfl <;> decide +kernel)) (k := 3)
    (by
      change Gas.veryLow + (calculateMemoryGasCost
        (memorySizeAfterAccesses m.size [(0, 32)]) - calculateMemoryGasCost m.size) = 3
      rw [paid]; decide) (by omega) (c + 25) (by omega) fun _ h25 => ?_
  refine h25.bin hc (pc := pc + 11) (op := .add) rfl
    (nextAt_trie (by rcases site with rfl | rfl <;> decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (base + 4) rfl
    (c + 28) (by omega) fun _ h28 => ?_
  refine h28.push hc (pc := pc + 12) [0x20] (by decide)
    (nextAt_trie (by rcases site with rfl | rfl <;> decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x20 (c + 31) rfl (by omega) fun _ h31 => ?_
  refine h31.mstore hc (pc := pc + 14)
    (nextAt_trie (by rcases site with rfl | rfl <;> decide +kernel)) (k := 3)
    (by
      change Gas.veryLow + (calculateMemoryGasCost
        (memorySizeAfterAccesses first.size [(32, 32)]) - calculateMemoryGasCost first.size) = 3
      rw [firstPaid]; decide) (by omega) (c + 34) (by omega) fun _ h34 => ?_
  refine h34.push0 hc (pc := pc + 15) (by decide)
    (nextAt_trie (by rcases site with rfl | rfl <;> decide +kernel)) push0
    (by omega) (by simp only [List.length_cons]; omega) (c + 36) (by omega) fun _ h36 => ?_
  refine h36.push hc (pc := pc + 16) [0x02] (by decide)
    (nextAt_trie (by rcases site with rfl | rfl <;> decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    2 (c + 39) rfl (by omega) fun _ h39 => ?_
  refine h39.push hc (pc := pc + 18) [0x40] (by decide)
    (nextAt_trie (by rcases site with rfl | rfl <;> decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x40 (c + 42) rfl (by omega) fun _ h42 => ?_
  refine h42.dup hc (pc := pc + 20) 2 (v := 0) rfl
    (nextAt_trie (by rcases site with rfl | rfl <;> decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 45) (by omega) fun _ h45 => ?_
  refine h45.keccak hc (pc := pc + 21)
    (nextAt_trie (by rcases site with rfl | rfl <;> decide +kernel))
    hashInside (k := 42) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    key hash (c + 87) (by omega) fun _ h87 => ?_
  refine h87.dup hc (pc := pc + 22) 2 (v := 0) rfl
    (nextAt_trie (by rcases site with rfl | rfl <;> decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 90) (by omega) fun _ h90 => ?_
  exact h90.dup hc (pc := pc + 23) 1 (v := key) rfl
    (nextAt_trie (by rcases site with rfl | rfl <;> decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 93) (by omega) k

private theorem clearTick_hashAndStoreFromZero {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {G pc : Nat} {base tick ret : U256} {S : List U256} {P : Frame.Running → Prop}
    (R : Req ctx) (site : pc = 0x1a23 ∨ pc = 0x19f7)
    (h : Sh W s (tick :: ret :: S) m G 0) (paid : m.size = 864) (baseWord : m.wordAt 0x80 = base)
    (dest : jumpdestOk code ret.toNat = true) (gas : 66416 ≤ G) (room : S.length + 8 < 1024)
    (k : ∀ t G', G ≤ G' → G' ≤ G + 66300 →
      Sh (clearTickWorld W ctx.recipient (tickSlot base tick))
        t S (insideScratch m base tick) G' 66416 →
      Reach ⟨ret.toNat, ctx, t⟩ P) :
    Reach ⟨pc, ctx, s⟩ P := by
  have storeSite : pc + 24 = 0x1a3b ∨ pc + 24 = 0x1a0f := by
    rcases site with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  refine clearTick_hash R site h paid baseWord (by omega) room fun _ hashed => ?_
  refine clearTick_threeStores R storeSite hashed dest (by omega) room fun t G' lower upper ready => ?_
  exact k t G' lower upper ready

private theorem clearTick_hashAndStore {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {G c pc : Nat} {base tick ret : U256} {S : List U256} {P : Frame.Running → Prop}
    (R : Req ctx) (site : pc = 0x1a23 ∨ pc = 0x19f7)
    (h : Sh W s (tick :: ret :: S) m G c) (paid : m.size = 864) (baseWord : m.wordAt 0x80 = base)
    (dest : jumpdestOk code ret.toNat = true) (gas : c + 66416 ≤ G) (room : S.length + 8 < 1024)
    (k : ∀ t G', G ≤ G' → G' ≤ G + 66300 →
      Sh (clearTickWorld W ctx.recipient (tickSlot base tick))
        t S (insideScratch m base tick) G' (c + 66416) →
      Reach ⟨ret.toNat, ctx, t⟩ P) :
    Reach ⟨pc, ctx, s⟩ P := by
  have fresh := h.regas (G' := G - c) (c' := 0) (Nat.zero_le _) (Nat.sub_zero _).symm
  refine clearTick_hashAndStoreFromZero R site fresh paid baseWord dest (by omega) room
    fun t G' lower upper stored => ?_
  exact k t (G' + c) (by omega) (by omega)
    (stored.regas (G' := G' + c) (c' := c + 66416) (by omega) (by omega))

private theorem clearTicks_lower {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {G c : Nat} {base lo up d : U256} {S : List U256} {P : Frame.Running → Prop}
    (R : Req ctx) (h : Sh W s (0x280 :: lo :: up :: d :: 0 :: S) m G c)
    (paid : m.size = 864) (baseWord : m.wordAt 0x80 = base)
    (widthWord : S[9]? = some (0x40 : U256)) (room : S.length + 16 < 1024)
    (gas : c + (if m.wordAt 0x280 = 0 then 26 else 66461) ≤ G)
    (k : ∀ t G', G ≤ G' → G' ≤ G + 66300 →
      Sh (if m.wordAt 0x280 = 0 then W else clearTickWorld W ctx.recipient (tickSlot base lo))
        t (0x280 :: 0x40 :: lo :: up :: d :: 0 :: S)
        (if m.wordAt 0x280 = 0 then m else insideScratch m base lo)
        G' (c + (if m.wordAt 0x280 = 0 then 26 else 66461)) →
      Reach ⟨0x19e5, ctx, t⟩ P) :
    Reach ⟨0x19dc, ctx, s⟩ P := by
  have hc := R.code
  have inside : memorySizeAfterAccess m.size 0x280 32 = m.size := by rw [paid]; decide
  have testGas : c + 26 ≤ G := by
    by_cases clear : m.wordAt 0x280 = 0
    · simp only [ite_eq_left clear] at gas
      exact gas
    · simp only [ite_eq_right clear] at gas
      omega
  refine h.jumpdest hc (pc := 0x19dc) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 1) (by omega) fun _ h1 => ?_
  refine h1.dup hc (pc := 0x19dd) 0 (v := 0x280) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 4) (by omega) fun _ h4 => ?_
  refine h4.dup hc (pc := 0x19de) 15 (v := 0x40) (by exact widthWord)
    (nextAt_trie (by decide +kernel)) (by omega) (by simp only [List.length_cons]; omega)
    (c + 7) (by omega) fun _ h7 => ?_
  refine h7.swap hc (pc := 0x19df) 1 (S' := 0x280 :: 0x280 :: 0x40 :: lo :: up :: d :: 0 :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 10) (by omega) fun _ h10 => ?_
  refine h10.mload hc (pc := 0x19e0) (nextAt_trie (by decide +kernel)) inside (by omega)
    (by simp only [List.length_cons]; omega) (m.wordAt 0x280) rfl
    (c + 13) (by omega) fun _ h13 => ?_
  refine h13.push hc (pc := 0x19e1) [0x1a, 0x1e] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x1a1e (c + 16) rfl (by omega) fun _ h16 => ?_
  by_cases clear : m.wordAt 0x280 = 0
  · simp only [ite_eq_left clear] at k
    exact (h16.snd_eq clear).jumpi_fall hc (pc := 0x19e4) (jumpAt_trie (by decide +kernel))
      (by omega) (c + 26) (by omega) fun t ready => k t G (Nat.le_refl _) (by omega) ready
  · simp only [ite_eq_right clear] at gas k
    refine h16.jumpi_taken hc (pc := 0x19e4) (jumpAt_trie (by decide +kernel)) clear
      (by decide +kernel) (by omega) 0x1a1e (c + 26) rfl (by omega) fun _ h26 => ?_
    refine h26.jumpdest hc (pc := 0x1a1e) (jumpAt_trie (by decide +kernel)) (by omega)
      (c + 27) (by omega) fun _ h27 => ?_
    refine h27.push hc (pc := 0x1a1f) [0x1a, 0x45] (by decide)
      (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
      0x1a45 (c + 30) rfl (by omega) fun _ h30 => ?_
    refine h30.dup hc (pc := 0x1a22) 3 (v := lo) rfl
      (nextAt_trie (by decide +kernel)) (by omega) (by simp only [List.length_cons]; omega)
      (c + 33) (by omega) fun _ h33 => ?_
    refine clearTick_hashAndStore (pc := 0x1a23) R (.inl rfl) h33 paid baseWord
      (by decide +kernel) (by omega) (by simp only [List.length_cons]; omega)
      fun _ G' lower upper returned => ?_
    have h66449 := returned.regas (G' := G') (c' := c + 66449) (by omega) (by omega)
    refine h66449.jumpdest hc (pc := 0x1a45) (jumpAt_trie (by decide +kernel)) (by omega)
      (c + 66450) (by omega) fun _ h66450 => ?_
    refine h66450.push hc (pc := 0x1a46) [0x19, 0xe5] (by decide)
      (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
      0x19e5 (c + 66453) rfl (by omega) fun _ h66453 => ?_
    exact h66453.jump hc (pc := 0x1a49) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
      (by omega) 0x19e5 (c + 66461) rfl (by omega) fun t ready => k t G' lower upper ready

private theorem clearTicks_upper {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {G c : Nat} {base lo up d flag : U256} {S : List U256} {P : Frame.Running → Prop}
    (R : Req ctx) (h : Sh W s (0x280 :: 0x40 :: lo :: up :: d :: 0 :: S) m G c)
    (paid : m.size = 864) (baseWord : m.wordAt 0x80 = base)
    (flagWord : m.wordAt 0x2c0 = flag) (room : S.length + 16 < 1024)
    (gas : c + (if flag = 0 then 20 else 66455) ≤ G)
    (k : ∀ t G', G ≤ G' → G' ≤ G + 66300 →
      Sh (if flag = 0 then W else clearTickWorld W ctx.recipient (tickSlot base up))
        t (lo :: up :: d :: 0 :: S) (if flag = 0 then m else insideScratch m base up)
        G' (c + (if flag = 0 then 20 else 66455)) →
      Reach ⟨0x19ec, ctx, t⟩ P) :
    Reach ⟨0x19e5, ctx, s⟩ P := by
  have hc := R.code
  have inside : memorySizeAfterAccess m.size 0x2c0 32 = m.size := by rw [paid]; decide
  have testGas : c + 20 ≤ G := by
    by_cases clear : flag = 0
    · simp only [ite_eq_left clear] at gas
      exact gas
    · simp only [ite_eq_right clear] at gas
      omega
  refine h.jumpdest hc (pc := 0x19e5) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 1) (by omega) fun _ h1 => ?_
  refine h1.bin hc (pc := 0x19e6) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0x2c0 (by decide +kernel)
    (c + 4) (by omega) fun _ h4 => ?_
  refine h4.mload hc (pc := 0x19e7) (nextAt_trie (by decide +kernel)) inside (by omega)
    (by simp only [List.length_cons]; omega) flag flagWord (c + 7) (by omega) fun _ h7 => ?_
  refine h7.push hc (pc := 0x19e8) [0x19, 0xf2] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x19f2 (c + 10) rfl (by omega) fun _ h10 => ?_
  by_cases clear : flag = 0
  · simp only [ite_eq_left clear] at k
    exact (h10.snd_eq clear).jumpi_fall hc (pc := 0x19eb) (jumpAt_trie (by decide +kernel))
      (by omega) (c + 20) (by omega) fun t ready => k t G (Nat.le_refl _) (by omega) ready
  · simp only [ite_eq_right clear] at gas k
    refine h10.jumpi_taken hc (pc := 0x19eb) (jumpAt_trie (by decide +kernel)) clear
      (by decide +kernel) (by omega) 0x19f2 (c + 20) rfl (by omega) fun _ h20 => ?_
    refine h20.jumpdest hc (pc := 0x19f2) (jumpAt_trie (by decide +kernel)) (by omega)
      (c + 21) (by omega) fun _ h21 => ?_
    refine h21.push hc (pc := 0x19f3) [0x1a, 0x19] (by decide)
      (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
      0x1a19 (c + 24) rfl (by omega) fun _ h24 => ?_
    refine h24.dup hc (pc := 0x19f6) 2 (v := up) rfl
      (nextAt_trie (by decide +kernel)) (by omega) (by simp only [List.length_cons]; omega)
      (c + 27) (by omega) fun _ h27 => ?_
    refine clearTick_hashAndStore (pc := 0x19f7) R (.inr rfl) h27 paid baseWord
      (by decide +kernel) (by omega) (by simp only [List.length_cons]; omega)
      fun _ G' lower upper returned => ?_
    have h66443 := returned.regas (G' := G') (c' := c + 66443) (by omega) (by omega)
    refine h66443.jumpdest hc (pc := 0x1a19) (jumpAt_trie (by decide +kernel)) (by omega)
      (c + 66444) (by omega) fun _ h66444 => ?_
    refine h66444.push hc (pc := 0x1a1a) [0x19, 0xec] (by decide)
      (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
      0x19ec (c + 66447) rfl (by omega) fun _ h66447 => ?_
    exact h66447.jump hc (pc := 0x1a1d) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
      (by omega) 0x19ec (c + 66455) rfl (by omega) fun t ready => k t G' lower upper ready

/-- From the negative-delta arm, clear the ticks whose flip flags are set.
The upper clear works on the lower result world, including when their slot
ranges overlap. The scratch writes keep the flag and pool records intact. -/
theorem clearTicks_walk {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {G c : Nat} {base lo up d : U256} {S : List U256} {P : Frame.Running → Prop}
    (R : Req ctx) (h : Sh W s (0x280 :: lo :: up :: d :: 0 :: S) m G c)
    (paid : m.size = 864) (baseWord : m.wordAt 0x80 = base)
    (widthWord : S[9]? = some (0x40 : U256)) (selectorWord : S[10]? = some (0x5a6bcfda : U256))
    (room : S.length + 16 < 1024)
    (gas : c + (if m.wordAt 0x280 = 0 then 26 else 66461) +
      (if m.wordAt 0x2c0 = 0 then 20 else 66455) + 15 ≤ G)
    (k :
      let lower := m.wordAt 0x280
      let upper := m.wordAt 0x2c0
      let W1 := if lower = 0 then W else clearTickWorld W ctx.recipient (tickSlot base lo)
      let m1 := if lower = 0 then m else insideScratch m base lo
      let W2 := if upper = 0 then W1 else clearTickWorld W1 ctx.recipient (tickSlot base up)
      let m2 := if upper = 0 then m1 else insideScratch m1 base up
      ∀ t G', G ≤ G' → G' ≤ G + 132600 →
        Sh W2 t (0x5a6bcfda :: lo :: up :: d :: 0 :: S) m2 G'
          (c + (if lower = 0 then 26 else 66461) + (if upper = 0 then 20 else 66455) + 15) →
        Reach ⟨0x1794, ctx, t⟩ P) :
    Reach ⟨0x19dc, ctx, s⟩ P := by
  have hc := R.code
  let m1 := if m.wordAt 0x280 = 0 then m else insideScratch m base lo
  let lowerCost := if m.wordAt 0x280 = 0 then 26 else 66461
  let upperCost := if m.wordAt 0x2c0 = 0 then 20 else 66455
  change c + lowerCost + upperCost + 15 ≤ G at gas
  have paid1 : m1.size = 864 := by
    by_cases clear : m.wordAt 0x280 = 0
    · simpa only [m1, ite_eq_left clear] using paid
    · simpa only [m1, ite_eq_right clear] using clearTick_scratchSize paid base lo
  have preserve (i : Nat) (outside : 64 ≤ i) : m1.wordAt i = m.wordAt i := by
    by_cases clear : m.wordAt 0x280 = 0
    · simp only [m1, ite_eq_left clear]
    · simp only [m1, ite_eq_right clear]
      exact insideScratch_wordAt m base lo i outside
  have base1 : m1.wordAt 0x80 = base := (preserve 0x80 (by decide)).trans baseWord
  have upper1 : m1.wordAt 0x2c0 = m.wordAt 0x2c0 := preserve 0x2c0 (by decide)
  have lowerBudget : c + lowerCost ≤ G := by omega
  refine clearTicks_lower R h paid baseWord widthWord room lowerBudget
    fun _ G1 lower1 upper1Budget ready => ?_
  have upperBudget : c + lowerCost + upperCost ≤ G1 := by omega
  refine clearTicks_upper R ready paid1 base1 upper1 room upperBudget
    fun _ G2 lower2 upper2Budget upperReady => ?_
  have h1Budget : c + lowerCost + upperCost + 1 ≤ G2 := by omega
  refine upperReady.jumpdest hc (pc := 0x19ec) (jumpAt_trie (by decide +kernel)) h1Budget
    (c + lowerCost + upperCost + 1) (by omega) fun _ h1 => ?_
  refine h1.dup hc (pc := 0x19ed) 14 (v := 0x5a6bcfda) (by exact selectorWord)
    (nextAt_trie (by decide +kernel)) (by omega) (by simp only [List.length_cons]; omega)
    (c + lowerCost + upperCost + 4) (by omega) fun _ h4 => ?_
  refine h4.push hc (pc := 0x19ee) [0x17, 0x94] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x1794 (c + lowerCost + upperCost + 7) rfl (by omega) fun _ h7 => ?_
  exact h7.jump hc (pc := 0x19f1) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x1794 (c + lowerCost + upperCost + 15) rfl (by omega) fun t done =>
      k t G2 (lower1.trans lower2) (by omega) done

/-! ### The tick clears, priced by what the walk knows

Each of a cleared tick's three words is written zero (`clearTickWorld`), so no write sets a clear
word and each costs at most `5000` (`Sh.sstore_nz`, the cold surcharge and the reset price) in
place of `22100`: a tick's clear costs `15161` (lower) and `15155` (upper) in place of `66461` and
`66455`. The lemmas below are the clear walk's, re-priced. -/

private theorem clearTick_threeStoresFromZeroPriced {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {G pc : Nat} {key ret : U256} {S : List U256} {P : Frame.Running → Prop}
    (R : Req ctx) (site : pc = 0x1a3b ∨ pc = 0x1a0f)
    (h : Sh W s (key :: 0 :: key :: 2 :: 0 :: ret :: S) m G 0)
    (dest : jumpdestOk code ret.toNat = true) (gas : 15023 ≤ G) (room : S.length + 8 < 1024)
    (k : ∀ t G', G ≤ G' → G' ≤ G + 15000 →
      Sh (clearTickWorld W ctx.recipient key) t S m G' 15023 →
      Reach ⟨ret.toNat, ctx, t⟩ P) :
    Reach ⟨pc, ctx, s⟩ P := by
  have hc := R.code
  refine h.sstore_nz hc (pc := pc) (nextAt_trie (by rcases site with rfl | rfl <;> decide +kernel))
    R.fork R.notStatic (fun hz => hz.2 rfl) (by omega) 5000 (by omega)
    fun _ G1 lower1 upper1 h22100 => ?_
  refine h22100.dup hc (pc := pc + 1) 2 (v := 0) rfl
    (nextAt_trie (by rcases site with rfl | rfl <;> decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 5003 (by omega) fun _ h22103 => ?_
  refine h22103.push hc (pc := pc + 2) [0x01] (by decide)
    (nextAt_trie (by rcases site with rfl | rfl <;> decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    1 5006 rfl (by omega) fun _ h22106 => ?_
  refine h22106.dup hc (pc := pc + 4) 2 (v := key) rfl
    (nextAt_trie (by rcases site with rfl | rfl <;> decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 5009 (by omega) fun _ h22109 => ?_
  refine h22109.bin hc (pc := pc + 5) (op := .add) rfl
    (nextAt_trie (by rcases site with rfl | rfl <;> decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (key + 1) rfl
    5012 (by omega) fun _ h22112 => ?_
  refine h22112.sstore_nz hc (pc := pc + 6)
    (nextAt_trie (by rcases site with rfl | rfl <;> decide +kernel))
    R.fork R.notStatic (fun hz => hz.2 rfl) (by omega) 10012 (by omega)
    fun _ G2 lower2 upper2 h44212 => ?_
  refine h44212.bin hc (pc := pc + 7) (op := .add) rfl
    (nextAt_trie (by rcases site with rfl | rfl <;> decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (key + 2) rfl
    10015 (by omega) fun _ h44215 => ?_
  refine h44215.sstore_nz hc (pc := pc + 8)
    (nextAt_trie (by rcases site with rfl | rfl <;> decide +kernel))
    R.fork R.notStatic (fun hz => hz.2 rfl) (by omega) 15015 (by omega)
    fun _ G3 lower3 upper3 h66315 => ?_
  exact h66315.jump hc (pc := pc + 9)
    (jumpAt_trie (by rcases site with rfl | rfl <;> decide +kernel)) dest
    (by omega) ret.toNat 15023 rfl (by omega) fun t ready =>
      k t G3 (lower1.trans (lower2.trans lower3)) (by omega) ready

private theorem clearTick_threeStoresPriced {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {G c pc : Nat} {key ret : U256} {S : List U256} {P : Frame.Running → Prop}
    (R : Req ctx) (site : pc = 0x1a3b ∨ pc = 0x1a0f)
    (h : Sh W s (key :: 0 :: key :: 2 :: 0 :: ret :: S) m G c)
    (dest : jumpdestOk code ret.toNat = true) (gas : c + 15023 ≤ G) (room : S.length + 8 < 1024)
    (k : ∀ t G', G ≤ G' → G' ≤ G + 15000 →
      Sh (clearTickWorld W ctx.recipient key) t S m G' (c + 15023) →
      Reach ⟨ret.toNat, ctx, t⟩ P) :
    Reach ⟨pc, ctx, s⟩ P := by
  have fresh := h.regas (G' := G - c) (c' := 0) (Nat.zero_le _) (Nat.sub_zero _).symm
  refine clearTick_threeStoresFromZeroPriced R site fresh dest (by omega) room fun t G' lower upper stored => ?_
  exact k t (G' + c) (by omega) (by omega)
    (stored.regas (G' := G' + c) (c' := c + 15023) (by omega) (by omega))

private theorem clearTick_hashAndStoreFromZeroPriced {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {G pc : Nat} {base tick ret : U256} {S : List U256} {P : Frame.Running → Prop}
    (R : Req ctx) (site : pc = 0x1a23 ∨ pc = 0x19f7)
    (h : Sh W s (tick :: ret :: S) m G 0) (paid : m.size = 864) (baseWord : m.wordAt 0x80 = base)
    (dest : jumpdestOk code ret.toNat = true) (gas : 15116 ≤ G) (room : S.length + 8 < 1024)
    (k : ∀ t G', G ≤ G' → G' ≤ G + 15000 →
      Sh (clearTickWorld W ctx.recipient (tickSlot base tick))
        t S (insideScratch m base tick) G' 15116 →
      Reach ⟨ret.toNat, ctx, t⟩ P) :
    Reach ⟨pc, ctx, s⟩ P := by
  have storeSite : pc + 24 = 0x1a3b ∨ pc + 24 = 0x1a0f := by
    rcases site with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  refine clearTick_hash R site h paid baseWord (by omega) room fun _ hashed => ?_
  refine clearTick_threeStoresPriced R storeSite hashed dest (by omega) room fun t G' lower upper ready => ?_
  exact k t G' lower upper ready

private theorem clearTick_hashAndStorePriced {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {G c pc : Nat} {base tick ret : U256} {S : List U256} {P : Frame.Running → Prop}
    (R : Req ctx) (site : pc = 0x1a23 ∨ pc = 0x19f7)
    (h : Sh W s (tick :: ret :: S) m G c) (paid : m.size = 864) (baseWord : m.wordAt 0x80 = base)
    (dest : jumpdestOk code ret.toNat = true) (gas : c + 15116 ≤ G) (room : S.length + 8 < 1024)
    (k : ∀ t G', G ≤ G' → G' ≤ G + 15000 →
      Sh (clearTickWorld W ctx.recipient (tickSlot base tick))
        t S (insideScratch m base tick) G' (c + 15116) →
      Reach ⟨ret.toNat, ctx, t⟩ P) :
    Reach ⟨pc, ctx, s⟩ P := by
  have fresh := h.regas (G' := G - c) (c' := 0) (Nat.zero_le _) (Nat.sub_zero _).symm
  refine clearTick_hashAndStoreFromZeroPriced R site fresh paid baseWord dest (by omega) room
    fun t G' lower upper stored => ?_
  exact k t (G' + c) (by omega) (by omega)
    (stored.regas (G' := G' + c) (c' := c + 15116) (by omega) (by omega))

private theorem clearTicks_lowerPriced {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {G c : Nat} {base lo up d : U256} {S : List U256} {P : Frame.Running → Prop}
    (R : Req ctx) (h : Sh W s (0x280 :: lo :: up :: d :: 0 :: S) m G c)
    (paid : m.size = 864) (baseWord : m.wordAt 0x80 = base)
    (widthWord : S[9]? = some (0x40 : U256)) (room : S.length + 16 < 1024)
    (gas : c + (if m.wordAt 0x280 = 0 then 26 else 15161) ≤ G)
    (k : ∀ t G', G ≤ G' → G' ≤ G + 15000 →
      Sh (if m.wordAt 0x280 = 0 then W else clearTickWorld W ctx.recipient (tickSlot base lo))
        t (0x280 :: 0x40 :: lo :: up :: d :: 0 :: S)
        (if m.wordAt 0x280 = 0 then m else insideScratch m base lo)
        G' (c + (if m.wordAt 0x280 = 0 then 26 else 15161)) →
      Reach ⟨0x19e5, ctx, t⟩ P) :
    Reach ⟨0x19dc, ctx, s⟩ P := by
  have hc := R.code
  have inside : memorySizeAfterAccess m.size 0x280 32 = m.size := by rw [paid]; decide
  have testGas : c + 26 ≤ G := by
    by_cases clear : m.wordAt 0x280 = 0
    · simp only [ite_eq_left clear] at gas
      exact gas
    · simp only [ite_eq_right clear] at gas
      omega
  refine h.jumpdest hc (pc := 0x19dc) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 1) (by omega) fun _ h1 => ?_
  refine h1.dup hc (pc := 0x19dd) 0 (v := 0x280) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 4) (by omega) fun _ h4 => ?_
  refine h4.dup hc (pc := 0x19de) 15 (v := 0x40) (by exact widthWord)
    (nextAt_trie (by decide +kernel)) (by omega) (by simp only [List.length_cons]; omega)
    (c + 7) (by omega) fun _ h7 => ?_
  refine h7.swap hc (pc := 0x19df) 1 (S' := 0x280 :: 0x280 :: 0x40 :: lo :: up :: d :: 0 :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 10) (by omega) fun _ h10 => ?_
  refine h10.mload hc (pc := 0x19e0) (nextAt_trie (by decide +kernel)) inside (by omega)
    (by simp only [List.length_cons]; omega) (m.wordAt 0x280) rfl
    (c + 13) (by omega) fun _ h13 => ?_
  refine h13.push hc (pc := 0x19e1) [0x1a, 0x1e] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x1a1e (c + 16) rfl (by omega) fun _ h16 => ?_
  by_cases clear : m.wordAt 0x280 = 0
  · simp only [ite_eq_left clear] at k
    exact (h16.snd_eq clear).jumpi_fall hc (pc := 0x19e4) (jumpAt_trie (by decide +kernel))
      (by omega) (c + 26) (by omega) fun t ready => k t G (Nat.le_refl _) (by omega) ready
  · simp only [ite_eq_right clear] at gas k
    refine h16.jumpi_taken hc (pc := 0x19e4) (jumpAt_trie (by decide +kernel)) clear
      (by decide +kernel) (by omega) 0x1a1e (c + 26) rfl (by omega) fun _ h26 => ?_
    refine h26.jumpdest hc (pc := 0x1a1e) (jumpAt_trie (by decide +kernel)) (by omega)
      (c + 27) (by omega) fun _ h27 => ?_
    refine h27.push hc (pc := 0x1a1f) [0x1a, 0x45] (by decide)
      (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
      0x1a45 (c + 30) rfl (by omega) fun _ h30 => ?_
    refine h30.dup hc (pc := 0x1a22) 3 (v := lo) rfl
      (nextAt_trie (by decide +kernel)) (by omega) (by simp only [List.length_cons]; omega)
      (c + 33) (by omega) fun _ h33 => ?_
    refine clearTick_hashAndStorePriced (pc := 0x1a23) R (.inl rfl) h33 paid baseWord
      (by decide +kernel) (by omega) (by simp only [List.length_cons]; omega)
      fun _ G' lower upper returned => ?_
    have h66449 := returned.regas (G' := G') (c' := c + 15149) (by omega) (by omega)
    refine h66449.jumpdest hc (pc := 0x1a45) (jumpAt_trie (by decide +kernel)) (by omega)
      (c + 15150) (by omega) fun _ h66450 => ?_
    refine h66450.push hc (pc := 0x1a46) [0x19, 0xe5] (by decide)
      (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
      0x19e5 (c + 15153) rfl (by omega) fun _ h66453 => ?_
    exact h66453.jump hc (pc := 0x1a49) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
      (by omega) 0x19e5 (c + 15161) rfl (by omega) fun t ready => k t G' lower upper ready

private theorem clearTicks_upperPriced {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {G c : Nat} {base lo up d flag : U256} {S : List U256} {P : Frame.Running → Prop}
    (R : Req ctx) (h : Sh W s (0x280 :: 0x40 :: lo :: up :: d :: 0 :: S) m G c)
    (paid : m.size = 864) (baseWord : m.wordAt 0x80 = base)
    (flagWord : m.wordAt 0x2c0 = flag) (room : S.length + 16 < 1024)
    (gas : c + (if flag = 0 then 20 else 15155) ≤ G)
    (k : ∀ t G', G ≤ G' → G' ≤ G + 15000 →
      Sh (if flag = 0 then W else clearTickWorld W ctx.recipient (tickSlot base up))
        t (lo :: up :: d :: 0 :: S) (if flag = 0 then m else insideScratch m base up)
        G' (c + (if flag = 0 then 20 else 15155)) →
      Reach ⟨0x19ec, ctx, t⟩ P) :
    Reach ⟨0x19e5, ctx, s⟩ P := by
  have hc := R.code
  have inside : memorySizeAfterAccess m.size 0x2c0 32 = m.size := by rw [paid]; decide
  have testGas : c + 20 ≤ G := by
    by_cases clear : flag = 0
    · simp only [ite_eq_left clear] at gas
      exact gas
    · simp only [ite_eq_right clear] at gas
      omega
  refine h.jumpdest hc (pc := 0x19e5) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 1) (by omega) fun _ h1 => ?_
  refine h1.bin hc (pc := 0x19e6) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0x2c0 (by decide +kernel)
    (c + 4) (by omega) fun _ h4 => ?_
  refine h4.mload hc (pc := 0x19e7) (nextAt_trie (by decide +kernel)) inside (by omega)
    (by simp only [List.length_cons]; omega) flag flagWord (c + 7) (by omega) fun _ h7 => ?_
  refine h7.push hc (pc := 0x19e8) [0x19, 0xf2] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x19f2 (c + 10) rfl (by omega) fun _ h10 => ?_
  by_cases clear : flag = 0
  · simp only [ite_eq_left clear] at k
    exact (h10.snd_eq clear).jumpi_fall hc (pc := 0x19eb) (jumpAt_trie (by decide +kernel))
      (by omega) (c + 20) (by omega) fun t ready => k t G (Nat.le_refl _) (by omega) ready
  · simp only [ite_eq_right clear] at gas k
    refine h10.jumpi_taken hc (pc := 0x19eb) (jumpAt_trie (by decide +kernel)) clear
      (by decide +kernel) (by omega) 0x19f2 (c + 20) rfl (by omega) fun _ h20 => ?_
    refine h20.jumpdest hc (pc := 0x19f2) (jumpAt_trie (by decide +kernel)) (by omega)
      (c + 21) (by omega) fun _ h21 => ?_
    refine h21.push hc (pc := 0x19f3) [0x1a, 0x19] (by decide)
      (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
      0x1a19 (c + 24) rfl (by omega) fun _ h24 => ?_
    refine h24.dup hc (pc := 0x19f6) 2 (v := up) rfl
      (nextAt_trie (by decide +kernel)) (by omega) (by simp only [List.length_cons]; omega)
      (c + 27) (by omega) fun _ h27 => ?_
    refine clearTick_hashAndStorePriced (pc := 0x19f7) R (.inr rfl) h27 paid baseWord
      (by decide +kernel) (by omega) (by simp only [List.length_cons]; omega)
      fun _ G' lower upper returned => ?_
    have h66443 := returned.regas (G' := G') (c' := c + 15143) (by omega) (by omega)
    refine h66443.jumpdest hc (pc := 0x1a19) (jumpAt_trie (by decide +kernel)) (by omega)
      (c + 15144) (by omega) fun _ h66444 => ?_
    refine h66444.push hc (pc := 0x1a1a) [0x19, 0xec] (by decide)
      (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
      0x19ec (c + 15147) rfl (by omega) fun _ h66447 => ?_
    exact h66447.jump hc (pc := 0x1a1d) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
      (by omega) 0x19ec (c + 15155) rfl (by omega) fun t ready => k t G' lower upper ready

/-- **The conditional tick clears, priced**: `clearTicks_walk` with each zeroing write priced
`5000` (`Sh.sstore_nz`: the new word is zero), so `15161` for the lower tick and `15155` for the
upper in place of `66461` and `66455`. -/
theorem clearTicks_walkPriced {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {G c : Nat} {base lo up d : U256} {S : List U256} {P : Frame.Running → Prop}
    (R : Req ctx) (h : Sh W s (0x280 :: lo :: up :: d :: 0 :: S) m G c)
    (paid : m.size = 864) (baseWord : m.wordAt 0x80 = base)
    (widthWord : S[9]? = some (0x40 : U256)) (selectorWord : S[10]? = some (0x5a6bcfda : U256))
    (room : S.length + 16 < 1024)
    (gas : c + (if m.wordAt 0x280 = 0 then 26 else 15161) +
      (if m.wordAt 0x2c0 = 0 then 20 else 15155) + 15 ≤ G)
    (k :
      let lower := m.wordAt 0x280
      let upper := m.wordAt 0x2c0
      let W1 := if lower = 0 then W else clearTickWorld W ctx.recipient (tickSlot base lo)
      let m1 := if lower = 0 then m else insideScratch m base lo
      let W2 := if upper = 0 then W1 else clearTickWorld W1 ctx.recipient (tickSlot base up)
      let m2 := if upper = 0 then m1 else insideScratch m1 base up
      ∀ t G', G ≤ G' → G' ≤ G + 30000 →
        Sh W2 t (0x5a6bcfda :: lo :: up :: d :: 0 :: S) m2 G'
          (c + (if lower = 0 then 26 else 15161) + (if upper = 0 then 20 else 15155) + 15) →
        Reach ⟨0x1794, ctx, t⟩ P) :
    Reach ⟨0x19dc, ctx, s⟩ P := by
  have hc := R.code
  let m1 := if m.wordAt 0x280 = 0 then m else insideScratch m base lo
  let lowerCost := if m.wordAt 0x280 = 0 then 26 else 15161
  let upperCost := if m.wordAt 0x2c0 = 0 then 20 else 15155
  change c + lowerCost + upperCost + 15 ≤ G at gas
  have paid1 : m1.size = 864 := by
    by_cases clear : m.wordAt 0x280 = 0
    · simpa only [m1, ite_eq_left clear] using paid
    · simpa only [m1, ite_eq_right clear] using clearTick_scratchSize paid base lo
  have preserve (i : Nat) (outside : 64 ≤ i) : m1.wordAt i = m.wordAt i := by
    by_cases clear : m.wordAt 0x280 = 0
    · simp only [m1, ite_eq_left clear]
    · simp only [m1, ite_eq_right clear]
      exact insideScratch_wordAt m base lo i outside
  have base1 : m1.wordAt 0x80 = base := (preserve 0x80 (by decide)).trans baseWord
  have upper1 : m1.wordAt 0x2c0 = m.wordAt 0x2c0 := preserve 0x2c0 (by decide)
  have lowerBudget : c + lowerCost ≤ G := by omega
  refine clearTicks_lowerPriced R h paid baseWord widthWord room lowerBudget
    fun _ G1 lower1 upper1Budget ready => ?_
  have upperBudget : c + lowerCost + upperCost ≤ G1 := by omega
  refine clearTicks_upperPriced R ready paid1 base1 upper1 room upperBudget
    fun _ G2 lower2 upper2Budget upperReady => ?_
  have h1Budget : c + lowerCost + upperCost + 1 ≤ G2 := by omega
  refine upperReady.jumpdest hc (pc := 0x19ec) (jumpAt_trie (by decide +kernel)) h1Budget
    (c + lowerCost + upperCost + 1) (by omega) fun _ h1 => ?_
  refine h1.dup hc (pc := 0x19ed) 14 (v := 0x5a6bcfda) (by exact selectorWord)
    (nextAt_trie (by decide +kernel)) (by omega) (by simp only [List.length_cons]; omega)
    (c + lowerCost + upperCost + 4) (by omega) fun _ h4 => ?_
  refine h4.push hc (pc := 0x19ee) [0x17, 0x94] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x1794 (c + lowerCost + upperCost + 7) rfl (by omega) fun _ h7 => ?_
  exact h7.jump hc (pc := 0x19f1) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x1794 (c + lowerCost + upperCost + 15) rfl (by omega) fun t done =>
      k t G2 (lower1.trans lower2) (by omega) done

/-- The two conditional tick clears retain the paid memory and every word outside
their two-word hashing scratch space. -/
theorem clearTicks_memory_keeps {m : Memory} (base lo up : U256) (paid : m.size = 864) :
    let m1 := if m.wordAt 0x280 = 0 then m else insideScratch m base lo
    let m2 := if m.wordAt 0x2c0 = 0 then m1 else insideScratch m1 base up
    m2.size = 864 ∧ ∀ i : Nat, 64 ≤ i → m2.wordAt i = m.wordAt i := by
  intro m1 m2
  have first : m1.size = 864 ∧ ∀ i : Nat, 64 ≤ i → m1.wordAt i = m.wordAt i := by
    by_cases lower : m.wordAt 0x280 = 0
    · have same : m1 = m := ite_eq_left lower
      rw [same]
      exact ⟨paid, fun _ _ => rfl⟩
    · simp only [m1, ite_eq_right lower]
      exact ⟨clearTick_scratchSize paid base lo, insideScratch_wordAt m base lo⟩
  by_cases upper : m.wordAt 0x2c0 = 0
  · simpa only [m2, ite_eq_left upper] using first
  · have other : (insideScratch m1 base up).size = 864 ∧
        ∀ i : Nat, 64 ≤ i → (insideScratch m1 base up).wordAt i = m.wordAt i :=
      ⟨clearTick_scratchSize first.1 base up, fun i room =>
        (insideScratch_wordAt m1 base up i room).trans (first.2 i room)⟩
    simpa only [m2, ite_eq_right upper] using other

end Blanc.Lift.UniswapV4.PoolManager.GasModify

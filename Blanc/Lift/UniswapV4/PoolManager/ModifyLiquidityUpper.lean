import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityTicks

/-!
# The deployed `modifyLiquidity` upper-tick update and bitmap flips

From `UpperTickGrossAt` (the upper tick's checked gross liquidity, computed in the world the
lower-tick store left):
* the upper tick's outside fee-growth initialization (when it was empty and at or below the stored
  tick), its checked int128 net subtraction and its packed store;
* the per-tick liquidity cap on an addition;
* the bitmap flips of the ticks that flipped,
up to the shared fee-growth-inside computation at `t_165a_c17`.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits Blanc.Chain

/-- `Pool.tickSpacingToMaxLiquidityPerTick` as the deployed code computes it from the spacing
word: `type(uint128).max / numTicks`, where `numTicks` counts the usable ticks. -/
def liquidityCapWord (spacing : U256) : U256 :=
  let sp := (Bytes.toU256 [2]).signextend spacing
  let minTick := Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 242, 118, 24]
  (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255] /
    ((Bytes.toU256 [13, 137, 232]).sdiv sp - (minTick.sdiv sp - (minTick.smod sp).sltCheck (Bytes.toU256 [])) +
      Bytes.toU256 [1])).and
    (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255])

theorem memory_byteEq_exists {a b : Memory} (h : a.ByteEq b) : ∃ c, a.ByteEq c ∧ c = b := ⟨b, h, rfl⟩

private theorem signextend15_self {d : U256} (valid : Blanc.CL.InI 128 d.toInt) :
    (Bytes.toU256 [15]).signextend d = d := by
  apply U256.toInt_inj
  rw [toInt_sx15, bmod_eq_self (k := 128) (by decide) valid.1 valid.2]

/-- From the upper tick's net subtraction to the join before the bitmap flips: the checked
int128 net, the packed upper store, the two temporary record words, and on an addition the
per-tick cap on both gross results. -/
private theorem upper_net_store {F m nd : Frame.Run.Node} {G : Prop} {ctx : CallContext} {W : World} {M : Memory}
    {uP gU uS flipU off len up d lo pid : U256} {r : Nat}
    (hs : SFunc.RunSpine cert nd t_1bdc_c27 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = [uP, gU, uS, flipU, 0, Nat.toU256 0x140, pid, Nat.toU256 (r + 0xc0), off, len, up, d, lo,
      Nat.toU256 0xa0, Nat.toU256 r, Nat.toU256 0x5a6bcfda])
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W) (valid : Blanc.CL.InI 128 d.toInt)
    (rlo : 0x1c0 ≤ r) (rfit : r + 0x140 < 2 ^ 64)
    (k : ∀ nx (netU : U256), SFunc.RunSpine cert nx t_1c58_c28 none → nx.start.context = ctx →
      nx.start.state.stack = [0, Nat.toU256 0x140, pid, Nat.toU256 (r + 0xc0), off, len, up, d, lo,
        Nat.toU256 0xa0, Nat.toU256 r, Nat.toU256 0x5a6bcfda] →
      nx.start.state.memory.ByteEq ((M.write (r + 0x120) (gU.and mask128W).toBytes).write (r + 0x100) flipU.toBytes) →
      netU.toInt = (uP.arithmeticShiftRight 128).toInt - d.toInt → Blanc.CL.InI 128 netU.toInt →
      LiquidityStoreSite F uS ((gU.and mask128W).or (netU <<< 128)) →
      sget nx.start.state.world ctx.recipient uS = (gU.and mask128W).or (netU <<< 128) →
      WorldKeeps ctx.recipient [uS] W nx.start.state.world →
      (0 ≤ d.toInt → ((M.wordAt (r + 0xe0)).and mask128W).toNat ≤ (liquidityCapWord (M.wordAt (r + 0x80))).toNat ∧
        (gU.and mask128W).toNat ≤ (liquidityCapWord (M.wordAt (r + 0x80))).toNat) →
      SwapInputWalk F m G nx none) :
    SwapInputWalk F m G nd none := by
  dsimp only [t_1bdc_c27] at hs
  step_spine_all
  try norm_stack hst
  have oldRange : Blanc.CL.InI 128 (uP.arithmeticShiftRight 128).toInt := toInt_sar128_bounds uP
  rw [show (Bytes.toU256 [128]).toNat = 128 by decide, signextend15_self valid, signextend15_self oldRange] at hst
  let netU := uP.arithmeticShiftRight 128 - d
  have diff : netU.toInt = (uP.arithmeticShiftRight 128).toInt - d.toInt := by
    unfold netU
    rw [U256.toInt_sub]
    exact bmod_eq_self (k := 256) (by decide) (by obtain ⟨al, ah⟩ := oldRange; obtain ⟨bl, bh⟩ := valid; omega)
      (by obtain ⟨al, ah⟩ := oldRange; obtain ⟨bl, bh⟩ := valid; omega)
  refine cpsStep_branch hs hc hst hm hw ?_ (fun _ _ run _ _ _ _ => swapInput_reject run (by decide +kernel))
  intro nx guard hs hc hst hm hw
  obtain ⟨below, above⟩ := u256_or_eq_zero_iff.mp guard
  have hmax := U256.sgtCheck_eq_zero_iff.mp above
  have hmin := U256.sltCheck_eq_zero_iff.mp below
  change ¬ (2^127 - 1 : Int) < netU.toInt at hmax
  change ¬ netU.toInt < -(2 : Int)^127 at hmin
  have fits : Blanc.CL.InI 128 netU.toInt := by constructor <;> omega
  dsimp only [t_1c25_c27] at hs
  step_spine_all
  try norm_stack hst
  refine liquidity_store_withSite (ks := [uS]) hs hc hst hm hw (List.mem_singleton_self _) ?_
  intro nx hs hc hst hm site stored keeps
  rw [show (Bytes.toU256 [128]).toNat = 128 by decide] at site stored
  generalize hw : nx.start.state.world = W1 at stored keeps
  step_spine_all
  rw [signextend15_self valid] at hst
  obtain ⟨N, hm, hN⟩ := memory_byteEq_exists hm
  have hN' : N = (M.write (r + 0x120) (gU.and mask128W).toBytes).write (r + 0x100) flipU.toBytes := by
    rw [hN, show (Nat.toU256 (r + 0xc0) + Bytes.toU256 [96]).toNat = r + 0x120 from toU256_off (c := 96) rfl (by omega) (by omega),
      show (Nat.toU256 (r + 0xc0) + Bytes.toU256 [64]).toNat = r + 0x100 from toU256_off (c := 64) rfl (by omega) (by omega)]
  have spacing : N.wordAt (Nat.toU256 r + Bytes.toU256 [128]).toNat = M.wordAt (r + 0x80) := by
    rw [hN', show (Nat.toU256 r + Bytes.toU256 [128]).toNat = r + 0x80 from toU256_off (c := 128) rfl rfl (by omega)]
    iterate 2 rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega))]
  have lowerGross : N.wordAt (Nat.toU256 (r + 0xc0) + Bytes.toU256 [32]).toNat = M.wordAt (r + 0xe0) := by
    rw [hN', show (Nat.toU256 (r + 0xc0) + Bytes.toU256 [32]).toNat = r + 0xe0 from toU256_off (c := 32) rfl (by omega) (by omega)]
    iterate 2 rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega))]
  have upperGross : N.wordAt (Nat.toU256 (r + 0xc0) + Bytes.toU256 [96]).toNat = gU.and mask128W := by
    rw [hN', show (Nat.toU256 (r + 0xc0) + Bytes.toU256 [96]).toNat = r + 0x120 from toU256_off (c := 96) rfl (by omega) (by omega)]
    rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by rw [U256.length_toBytes]))]
    exact Memory.wordAt_write_self _ _ _
  have final {n : Frame.Run.Node} (cap : 0 ≤ d.toInt → ((M.wordAt (r + 0xe0)).and mask128W).toNat ≤
        (liquidityCapWord (M.wordAt (r + 0x80))).toNat ∧ (gU.and mask128W).toNat ≤ (liquidityCapWord (M.wordAt (r + 0x80))).toNat)
      (hs : SFunc.RunSpine cert n t_1c58_c28 none) (hc : n.start.context = ctx)
      (hst : n.start.state.stack = [0, Nat.toU256 0x140, pid, Nat.toU256 (r + 0xc0), off, len, up, d, lo,
        Nat.toU256 0xa0, Nat.toU256 r, Nat.toU256 0x5a6bcfda])
      (hm : n.start.state.memory.ByteEq N) (hw : n.start.state.world = W1) :
      SwapInputWalk F m G n none := by
    rw [hN'] at hm
    rw [← hw] at stored keeps
    exact k n netU hs hc hst hm diff fits site stored keeps cap
  apply cpsStep_branch hs hc hst hm hw
  · intro nx negative hs hc hst hm hw
    refine final ?_ hs hc hst hm hw
    intro nonneg
    exfalso
    apply U256.eqCheck_eq_zero_iff.mp negative
    rw [sltCheck_eq, ite_eq_right (by rw [show (Bytes.toU256 []).toInt = 0 by decide]; omega)]
  · intro nx _ hs hc hst hm hw
    dsimp only [t_1ca1_c27] at hs
    step_spine_all
    try norm_stack hst
    rw [spacing, lowerGross] at hst
    refine cpsStep_branch hs hc hst hm hw ?_ (fun _ _ run _ _ _ _ => swapInput_reject run (by decide +kernel))
    intro nx lowerCap hs hc hst hm hw
    dsimp only [t_1d20_c27] at hs
    step_spine_all
    rw [upperGross] at hst
    refine cpsStep_branchTo hs hc hst hm hw (fun _ _ run _ _ _ _ => swapInput_reject run (by decide +kernel)) ?_
    intro nx g upperCap found hs hc hst hm hw
    obtain rfl : g = t_1c58_c28 := Option.some.inj (found.symm.trans rfl)
    refine final (fun _ => ⟨?_, ?_⟩) hs hc hst hm hw
    · have h := U256.gtCheck_eq_zero_iff.mp lowerCap
      rw [U256.lt_iff_toNat_lt_toNat] at h
      exact Nat.le_of_not_lt h
    · have h := U256.gtCheck_eq_zero_iff.mp (U256.eqCheck_ne_zero_iff.mp upperCap)
      rw [U256.lt_iff_toNat_lt_toNat] at h
      have twice : ((gU.and mask128W).and mask128W).toNat = (gU.and mask128W).toNat := by
        rw [toNat_and_mask128, toNat_and_mask128, Nat.mod_mod]
      change ¬ (liquidityCapWord (M.wordAt (r + 0x80))).toNat < ((gU.and mask128W).and mask128W).toNat at h
      rw [twice] at h
      exact Nat.le_of_not_lt h

/-- Enter a checked internal function on a quiet walk; the callee's walk resumes the caller. -/
theorem liquidity_enterCall {F m nd : Frame.Run.Node} {G : Prop} {i : Nat} {g f : SFunc}
    (found : cert.prog[i]? = some g) (hs : SFunc.RunSpine cert nd (.callNext i f) none)
    (k : ∀ nx d ek, nd.parentNext = some nx → PopBurn [d] nd.start.state nx.start.state →
      SFunc.RunSpine cert nx g ek → (∀ mid, ek = some mid → SFunc.RunSpine cert mid f none) →
      SwapInputWalk F m G nx ek) : SwapInputWalk F m G nd none := by
  intro pre
  have quiet : OpQuiet nd.start.getOp = true := by
    change OpQuiet (nd.start.context.code.getOp nd.start.pc) = true
    cases hs with
    | callHalt _ _ hop _ _ _ | callRet _ _ _ hop _ _ _ _ _ => rw [hop]; rfl
  refine BeforeBoundary.enterCall found hs ?_
  intro nx d ek hn pb subrun resume
  exact k nx d ek hn pb subrun resume (pre.trans (.step hn quiet))

/-- `TickBitmap.compress` of an aligned tick, as `flipTick` computes it: `int24` tick over spacing. -/
def flipCompressed (tick spacing : U256) : U256 :=
  ((Bytes.toU256 [2]).signextend tick).sdiv ((Bytes.toU256 [2]).signextend spacing)

/-- `flipTick`'s word position: the compressed tick shifted right (arithmetically) by 8. -/
def flipWordPos (tick spacing : U256) : U256 := (flipCompressed tick spacing).arithmeticShiftRight 8

/-- `flipTick`'s mask: one bit at the compressed tick's low byte. -/
def flipMask (tick spacing : U256) : U256 :=
  Bytes.toU256 [1] <<< ((flipCompressed tick spacing).and (Bytes.toU256 [255])).toNat

/-- **`P` is hashed on the frame's quiet prefix**: some node `a` reached from `F` through no call
and no finish hashes `P` before every later call and finish of its spine. -/
def HashedOnPrefix (F : Frame.Run.Node) (P : Bytes) : Prop :=
  ∃ a, QuietPrefix F a ∧ SpineHist (NodeOb.hashedBefore P) [] a

/-- A byte string hashed on the frame's quiet prefix is in the segment from the frame's start to
any call or finish of its spine. -/
theorem HashedOnPrefix.mem_segPreN {F m : Frame.Run.Node} {P : Bytes} (h : HashedOnPrefix F P)
    (member : m ∈ Frame.Run.spine F.run) (bound : (IsCallNode m || IsFinishNode m) = true) :
    P ∈ V4.Proof.segPreN F m := by
  obtain ⟨a, pre, trace⟩ := h
  exact observedHash_mem_segment trace (pre.suffix.subset (spine_self_mem a)) (pre.boundary member bound) bound

/-- `c170` (`flipTick`) on a walk: the tick is aligned to the spacing, the bitmap word at the
compressed tick's position is flipped at its bit, and nothing else in storage moves. -/
theorem flipTick_walk {F m nd : Frame.Run.Node} {G : Prop} {ek : Option Frame.Run.Node} {ctx : CallContext}
    {W : World} {M : Memory} {base tick spacing ret : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_410c_c170 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = (base + 5) :: tick :: spacing :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx → mid.start.state.stack = rest →
      mid.start.state.memory.ByteEq ((M.write 0 (flipWordPos tick spacing).toBytes).write 32 (base + 5).toBytes) →
      ((Bytes.toU256 [2]).signextend tick).smod ((Bytes.toU256 [2]).signextend spacing) = 0 →
      let slot := tickBitmapSlot base (flipWordPos tick spacing)
      sget mid.start.state.world ctx.recipient slot = (sget W ctx.recipient slot).xor (flipMask tick spacing) →
      WorldKeeps ctx.recipient [slot] W mid.start.state.world →
      HashedOnPrefix F ((flipWordPos tick spacing).toBytes ++ (base + 5).toBytes) → SwapInputWalk F m G mid ek) :
    SwapInputWalk F m G nd ek := by
  dsimp only [t_410c_c170] at hs
  step_spine_all
  try norm_stack hst
  apply cpsStep_branch hs hc hst hm hw
  · intro nx aligned hs hc hst hm hw
    have trace : SpineHist (NodeOb.hashedBefore ((flipWordPos tick spacing).toBytes ++ (base + 5).toBytes)) [] nx := by
      apply finishSwapReadTrace (endN := ek)
      have hs := hs
      have hc := hc
      have hst := hst
      have hm := hm
      dsimp only [t_411e_c170] at hs
      step_h_all
      exact seenSwapReadHash (List.mem_append_right _ (List.mem_singleton.mpr
        (by rw [scratch_pair_bytes (Memory.ByteEq.refl _) (Memory.ByteEq.refl _)]; rfl)))
    intro pre
    have hashed : HashedOnPrefix F ((flipWordPos tick spacing).toBytes ++ (base + 5).toBytes) := ⟨nx, pre, trace⟩
    clear trace
    revert pre
    change SwapInputWalk F m G nx ek
    dsimp only [t_411e_c170] at hs
    step_spine_all
    try norm_stack hst
    have digest : keccakBytes (((M.write (Bytes.toU256 []).toNat (flipWordPos tick spacing).toBytes).write
        (Bytes.toU256 [32]).toNat (base + 5).toBytes).read (Bytes.toU256 []).toNat (Bytes.toU256 [64]).toNat).1 =
        tickBitmapSlot base (flipWordPos tick spacing) := by
      rw [scratch_pair_bytes (Memory.ByteEq.refl _) (Memory.ByteEq.refl _)]
      rfl
    change _ = keccakBytes (((M.write (Bytes.toU256 []).toNat (flipWordPos tick spacing).toBytes).write
        (Bytes.toU256 [32]).toNat (base + 5).toBytes).read (Bytes.toU256 []).toNat (Bytes.toU256 [64]).toNat).1 ::
      (sget W ctx.recipient (keccakBytes (((M.write (Bytes.toU256 []).toNat (flipWordPos tick spacing).toBytes).write
        (Bytes.toU256 [32]).toNat (base + 5).toBytes).read (Bytes.toU256 []).toNat (Bytes.toU256 [64]).toNat).1)).xor
        (flipMask tick spacing) :: ret :: rest at hst
    rw [digest] at hst
    change Memory.ByteEq _ ((M.write 0 (flipWordPos tick spacing).toBytes).write 32 (base + 5).toBytes) at hm
    refine liquidity_store (ks := [tickBitmapSlot base (flipWordPos tick spacing)]) hs hc hst hm hw
      (List.mem_singleton_self _) ?_
    intro nx hs hc hst hm stored keeps
    have hw := rfl (a := nx.start.state.world)
    exact cpsStep_ret hs hc hst hm hw (fun mid he cx st mem w => by
      rw [← w] at stored keeps
      exact k mid he cx st mem aligned stored keeps hashed)
  · intro nx _ hs _ _ _ _
    dsimp only [t_413a_c170] at hs
    cases ek with
    | none => exact swapInput_reject hs (by decide +kernel)
    | some _ => exact (hs.false_of_alwaysHalts (by decide)).elim

/-- A conditional `flipTick` from `W` to `W'`: nothing moves on a zero flag; otherwise the tick is
aligned and only its bitmap word moves, by its bit. -/
def FlipAt (a : Address) (flag base tick spacing : U256) (W W' : World) : Prop :=
  (flag = 0 → W' = W) ∧
    (flag ≠ 0 → ((Bytes.toU256 [2]).signextend tick).smod ((Bytes.toU256 [2]).signextend spacing) = 0 ∧
      sget W' a (tickBitmapSlot base (flipWordPos tick spacing)) =
        (sget W a (tickBitmapSlot base (flipWordPos tick spacing))).xor (flipMask tick spacing) ∧
      WorldKeeps a [tickBitmapSlot base (flipWordPos tick spacing)] W W')

private theorem liquidity_scratch_agree {N : Memory} {hi : Nat} (a b : U256) :
    ((N.write 0 a.toBytes).write 32 b.toBytes).AgreeOn 0x40 hi N :=
  (Memory.agreeOn_write_of_lt _ _ _ 32 _ (by rw [U256.length_toBytes])).trans
    (Memory.agreeOn_write_of_lt _ _ _ 0 _ (by rw [U256.length_toBytes]; decide))

/-- The two conditional bitmap flips after the tick updates, up to the shared
fee-growth-inside computation. -/
private theorem liquidity_flips {F m nd : Frame.Run.Node} {G : Prop} {ctx : CallContext} {W : World} {N : Memory}
    {pid off len up d lo : U256} {r : Nat}
    (hs : SFunc.RunSpine cert nd t_1c58_c28 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = [0, Nat.toU256 0x140, pid, Nat.toU256 (r + 0xc0), off, len, up, d, lo,
        Nat.toU256 0xa0, Nat.toU256 r, Nat.toU256 0x5a6bcfda])
    (hm : nd.start.state.memory.ByteEq N) (hw : nd.start.state.world = W)
    (rlo : 0x1c0 ≤ r) (rfit : r + 0x140 < 2 ^ 64)
    (k : ∀ nx Wl, SFunc.RunSpine cert nx t_165a_c17 none → nx.start.context = ctx →
      nx.start.state.stack = [0, Nat.toU256 0x140, pid, Nat.toU256 (r + 0xc0), off, len, up, d, lo,
        Nat.toU256 0xa0, Nat.toU256 r, Nat.toU256 0x5a6bcfda] →
      nx.start.state.memory.AgreeOn 0x40 (r + 0x140) N →
      FlipAt ctx.recipient (N.wordAt (r + 0xc0)) (N.wordAt 0x80) lo ((Bytes.toU256 [2]).signextend (N.wordAt (r + 0x80))) W Wl →
      FlipAt ctx.recipient (N.wordAt (r + 0x100)) (N.wordAt 0x80) up ((Bytes.toU256 [2]).signextend (N.wordAt (r + 0x80))) Wl
        nx.start.state.world →
      (N.wordAt (r + 0xc0) ≠ 0 → HashedOnPrefix F
        ((flipWordPos lo ((Bytes.toU256 [2]).signextend (N.wordAt (r + 0x80)))).toBytes ++ (N.wordAt 0x80 + 5).toBytes)) →
      (N.wordAt (r + 0x100) ≠ 0 → HashedOnPrefix F
        ((flipWordPos up ((Bytes.toU256 [2]).signextend (N.wordAt (r + 0x80)))).toBytes ++ (N.wordAt 0x80 + 5).toBytes)) →
      SwapInputWalk F m G nx none) :
    SwapInputWalk F m G nd none := by
  have spacingAt {N' : Memory} (agree : N'.AgreeOn 0x40 (r + 0x140) N) :
      N'.wordAt (Nat.toU256 r + Bytes.toU256 [128]).toNat = N.wordAt (r + 0x80) := by
    rw [show (Nat.toU256 r + Bytes.toU256 [128]).toNat = r + 0x80 from toU256_off (c := 128) rfl rfl (by omega)]
    exact Memory.wordAt_eq_of_agreeOn_off agree (by omega) (by omega)
  have baseAt {N' : Memory} (agree : N'.AgreeOn 0x40 (r + 0x140) N) :
      N'.wordAt (Bytes.toU256 [128]).toNat = N.wordAt 0x80 := by
    rw [show (Bytes.toU256 [128]).toNat = 0x80 by decide]
    exact Memory.wordAt_eq_of_agreeOn_off agree (by omega) (by omega)
  have upperStage {n : Frame.Run.Node} {Wl : World} {N' : Memory} (hs : SFunc.RunSpine cert n t_1c5f_c29 none)
      (hc : n.start.context = ctx)
      (hst : n.start.state.stack = [0, Nat.toU256 0x140, pid, Nat.toU256 (r + 0xc0), off, len, up, d, lo,
        Nat.toU256 0xa0, Nat.toU256 r, Nat.toU256 0x5a6bcfda])
      (hm : n.start.state.memory.ByteEq N') (agree : N'.AgreeOn 0x40 (r + 0x140) N) (hw : n.start.state.world = Wl)
      (lowerFlip : FlipAt ctx.recipient (N.wordAt (r + 0xc0)) (N.wordAt 0x80) lo
        ((Bytes.toU256 [2]).signextend (N.wordAt (r + 0x80))) W Wl)
      (lowerHashed : N.wordAt (r + 0xc0) ≠ 0 → HashedOnPrefix F
        ((flipWordPos lo ((Bytes.toU256 [2]).signextend (N.wordAt (r + 0x80)))).toBytes ++ (N.wordAt 0x80 + 5).toBytes)) :
      SwapInputWalk F m G n none := by
    dsimp only [t_1c5f_c29] at hs
    step_spine_all
    rw [show (Nat.toU256 (r + 0xc0) + Bytes.toU256 [64]).toNat = r + 0x100 from toU256_off (c := 64) rfl (by omega) (by omega),
      Memory.wordAt_eq_of_agreeOn_off (i := r + 0x100) agree (by omega) (by omega)] at hst
    refine cpsStep_branchTo hs hc hst hm hw ?_ ?_
    · intro nx flagged hs hc hst hm hw
      step_spine_all
      rw [spacingAt agree, baseAt agree] at hst
      refine liquidity_enterCall rfl hs ?_
      intro nx dest ek hn pb subrun resume
      have stack := pb.stack_eq
      rw [hst, List.singleton_append] at stack
      refine flipTick_walk subrun ((Blanc.Lift.parentNext_context hn).1.trans hc) (List.cons.inj stack).2.symm
        (fun j => (congrArg (fun m => m.byteAt j) pb.memory_eq).trans (hm j)) (pb.world_eq.trans hw) ?_
      intro mid he cx st mem aligned _ stored keeps hashed
      change SwapInputWalk F m G mid none
      have hs := resume mid he
      have hw := rfl (a := mid.start.state.world)
      dsimp only [t_1c80_c29] at hs
      have hc := cx
      have hst := st
      have hm := mem
      step_spine_all
      refine cpsStep_jump (f := t_165a_c17) rfl hs hc hst hm hw ?_
      intro nx run cx st mem w
      rw [← w] at stored keeps
      have flag : N.wordAt (r + 0x100) ≠ 0 := U256.eqCheck_eq_zero_iff.mp flagged
      exact k nx Wl run cx st (Memory.agreeOn_of_byteEq_left mem ((liquidity_scratch_agree _ _).trans agree)) lowerFlip
        ⟨fun h => absurd h flag, fun _ => ⟨aligned, stored, keeps⟩⟩ lowerHashed (fun _ => hashed)
    · intro nx g zero found hs hc hst hm hw
      obtain rfl : g = t_165a_c17 := Option.some.inj (found.symm.trans rfl)
      have flag : N.wordAt (r + 0x100) = 0 := U256.eqCheck_ne_zero_iff.mp zero
      exact k nx Wl hs hc hst (Memory.agreeOn_of_byteEq_left hm agree) lowerFlip
        ⟨fun _ => hw, fun h => absurd flag h⟩ lowerHashed (fun h => absurd flag h)
  dsimp only [t_1c58_c28] at hs
  step_spine_all
  rw [show (Nat.toU256 (r + 0xc0)).toNat = r + 0xc0 from U256.toNat_toU256_of_lt (by omega)] at hst
  apply cpsStep_branch hs hc hst hm hw
  · intro nx zero hs hc hst hm hw
    exact upperStage hs hc hst hm (Memory.agreeOn_of_byteEq (Memory.ByteEq.refl N)) hw
      ⟨fun _ => rfl, fun h => absurd zero h⟩ (fun h => absurd zero h)
  · intro nx flagged hs hc hst hm hw
    dsimp only [t_1c85_c28] at hs
    step_spine_all
    rw [spacingAt (Memory.agreeOn_of_byteEq (Memory.ByteEq.refl N)),
      baseAt (Memory.agreeOn_of_byteEq (Memory.ByteEq.refl N))] at hst
    refine liquidity_enterCall rfl hs ?_
    intro nx dest ek hn pb subrun resume
    have stack := pb.stack_eq
    rw [hst, List.singleton_append] at stack
    refine flipTick_walk subrun ((Blanc.Lift.parentNext_context hn).1.trans hc) (List.cons.inj stack).2.symm
      (fun j => (congrArg (fun m => m.byteAt j) pb.memory_eq).trans (hm j)) (pb.world_eq.trans hw) ?_
    intro mid he cx st mem aligned _ stored keeps hashed
    change SwapInputWalk F m G mid none
    have hs := resume mid he
    have hw := rfl (a := mid.start.state.world)
    dsimp only [t_1c9c_c28] at hs
    have hc := cx
    have hst := st
    have hm := mem
    step_spine_all
    refine cpsStep_jump (f := t_1c5f_c29) rfl hs hc hst hm hw ?_
    intro nx run cx st mem w
    exact upperStage run cx st mem (liquidity_scratch_agree _ _) w ⟨fun h => absurd h flagged, fun _ => ⟨aligned, stored, keeps⟩⟩
      (fun _ => hashed)

/-- The upper tick's outside fee-growth initialization from `W` to `W'`: when the tick held no
gross liquidity and lies at or below the stored tick, its two outside words receive the pool's two
global growths; otherwise nothing moves. -/
def UpperOutsideAt (pool : V4.PoolKey) (p : ModifyLiquidityParams) (W W' : World) : Prop :=
  let slot := keccakBytes (V4.tickPre pool p.tickUpper.toInt)
  ((sget W V4.manager slot).and mask128W = 0 ∧ p.tickUpper.toInt ≤ V4.tick W pool →
      WorldKeeps V4.manager [slot + 1, slot + 2] W W' ∧
      sget W' V4.manager (slot + 1) = sget W V4.manager (liftBase pool + 1) ∧
      (slot + 1 ≠ liftBase pool + 2 → sget W' V4.manager (slot + 2) = sget W V4.manager (liftBase pool + 2))) ∧
    (¬ ((sget W V4.manager slot).and mask128W = 0 ∧ p.tickUpper.toInt ≤ V4.tick W pool) → W' = W)

/-- On a nonzero change, the state at the shared fee-growth-inside computation (`t_165a_c17`):
from the upper tick's gross result in `nU`'s world, the upper tick's outside initialization (to
`Wi`), its checked net subtraction and packed store (to `W2`), the cap on an addition, and the
two conditional bitmap flips (to `W3`, then to `nd`'s world). -/
structure TicksWrittenAt (F nU nd : Frame.Run.Node) (pool : V4.PoolKey) (p : ModifyLiquidityParams)
    (gross net grossU netU off len : U256) (Wi W2 W3 : World) : Prop where
  upper : UpperTickGrossAt F nU pool p gross net grossU off len
  path : QuietPrefix F nd
  run : SFunc.RunSpine cert nd t_165a_c17 none
  context : nd.start.context = F.start.context
  stack : nd.start.state.stack = [0, Nat.toU256 0x140, keccakBytes pool.idPre, Nat.toU256 0x280, off, len,
    p.tickUpper, p.liquidityDelta, p.tickLower, Nat.toU256 0xa0, Nat.toU256 0x1c0, Nat.toU256 0x5a6bcfda]
  outside : UpperOutsideAt pool p nU.start.state.world Wi
  netSub : netU.toInt = (V4.tickInfo nU.start.state.world pool p.tickUpper.toInt).liquidityNet - p.liquidityDelta.toInt
  netFits : Blanc.CL.InI 128 netU.toInt
  storeSite : LiquidityStoreSite F (keccakBytes (V4.tickPre pool p.tickUpper.toInt))
    ((grossU.and mask128W).or (netU <<< 128))
  stored : sget W2 V4.manager (keccakBytes (V4.tickPre pool p.tickUpper.toInt)) = (grossU.and mask128W).or (netU <<< 128)
  storeKeeps : WorldKeeps V4.manager [keccakBytes (V4.tickPre pool p.tickUpper.toInt)] Wi W2
  cap : 0 ≤ p.liquidityDelta.toInt →
    (gross.and mask128W).toNat ≤ (liquidityCapWord (nU.start.state.memory.wordAt 0x240)).toNat ∧
      (grossU.and mask128W).toNat ≤ (liquidityCapWord (nU.start.state.memory.wordAt 0x240)).toNat
  lowerFlip : FlipAt V4.manager (liquidityFlipWord (sget F.start.state.world V4.manager
      (keccakBytes (V4.tickPre pool p.tickLower.toInt))) gross) (liftBase pool) p.tickLower
    ((Bytes.toU256 [2]).signextend (nU.start.state.memory.wordAt 0x240)) W2 W3
  upperFlip : FlipAt V4.manager (liquidityFlipWord (sget nU.start.state.world V4.manager
      (keccakBytes (V4.tickPre pool p.tickUpper.toInt))) grossU) (liftBase pool) p.tickUpper
    ((Bytes.toU256 [2]).signextend (nU.start.state.memory.wordAt 0x240)) W3 nd.start.state.world
  memory : nd.start.state.memory.AgreeOn 0x40 0x300 ((nU.start.state.memory.write 0x2e0
    (grossU.and mask128W).toBytes).write 0x2c0 (liquidityFlipWord (sget nU.start.state.world V4.manager
      (keccakBytes (V4.tickPre pool p.tickUpper.toInt))) grossU).toBytes)
  free : nd.start.state.memory.wordAt 0x40 = Nat.toU256 0x300
  lowerHashed : liquidityFlipWord (sget F.start.state.world V4.manager
      (keccakBytes (V4.tickPre pool p.tickLower.toInt))) gross ≠ 0 → HashedOnPrefix F
    ((flipWordPos p.tickLower ((Bytes.toU256 [2]).signextend (nU.start.state.memory.wordAt 0x240))).toBytes ++
      (liftBase pool + 5).toBytes)
  upperHashed : liquidityFlipWord (sget nU.start.state.world V4.manager
      (keccakBytes (V4.tickPre pool p.tickUpper.toInt))) grossU ≠ 0 → HashedOnPrefix F
    ((flipWordPos p.tickUpper ((Bytes.toU256 [2]).signextend (nU.start.state.memory.wordAt 0x240))).toBytes ++
      (liftBase pool + 5).toBytes)

/-- `TicksWrittenAt` for a record at base `r`. -/
structure TicksWrittenAtB (F nU nd : Frame.Run.Node) (pool : V4.PoolKey) (p : ModifyLiquidityParams) (r : Nat)
    (gross net grossU netU off len : U256) (Wi W2 W3 : World) : Prop where
  upper : UpperTickGrossAtB F nU pool p r gross net grossU off len
  path : QuietPrefix F nd
  run : SFunc.RunSpine cert nd t_165a_c17 none
  context : nd.start.context = F.start.context
  stack : nd.start.state.stack = [0, Nat.toU256 0x140, keccakBytes pool.idPre, Nat.toU256 (r + 0xc0), off, len,
    p.tickUpper, p.liquidityDelta, p.tickLower, Nat.toU256 0xa0, Nat.toU256 r, Nat.toU256 0x5a6bcfda]
  outside : UpperOutsideAt pool p nU.start.state.world Wi
  netSub : netU.toInt = (V4.tickInfo nU.start.state.world pool p.tickUpper.toInt).liquidityNet - p.liquidityDelta.toInt
  netFits : Blanc.CL.InI 128 netU.toInt
  storeSite : LiquidityStoreSite F (keccakBytes (V4.tickPre pool p.tickUpper.toInt))
    ((grossU.and mask128W).or (netU <<< 128))
  stored : sget W2 V4.manager (keccakBytes (V4.tickPre pool p.tickUpper.toInt)) = (grossU.and mask128W).or (netU <<< 128)
  storeKeeps : WorldKeeps V4.manager [keccakBytes (V4.tickPre pool p.tickUpper.toInt)] Wi W2
  cap : 0 ≤ p.liquidityDelta.toInt →
    (gross.and mask128W).toNat ≤ (liquidityCapWord (nU.start.state.memory.wordAt (r + 0x80))).toNat ∧
      (grossU.and mask128W).toNat ≤ (liquidityCapWord (nU.start.state.memory.wordAt (r + 0x80))).toNat
  lowerFlip : FlipAt V4.manager (liquidityFlipWord (sget F.start.state.world V4.manager
      (keccakBytes (V4.tickPre pool p.tickLower.toInt))) gross) (liftBase pool) p.tickLower
    ((Bytes.toU256 [2]).signextend (nU.start.state.memory.wordAt (r + 0x80))) W2 W3
  upperFlip : FlipAt V4.manager (liquidityFlipWord (sget nU.start.state.world V4.manager
      (keccakBytes (V4.tickPre pool p.tickUpper.toInt))) grossU) (liftBase pool) p.tickUpper
    ((Bytes.toU256 [2]).signextend (nU.start.state.memory.wordAt (r + 0x80))) W3 nd.start.state.world
  memory : nd.start.state.memory.AgreeOn 0x40 (r + 0x140) ((nU.start.state.memory.write (r + 0x120)
    (grossU.and mask128W).toBytes).write (r + 0x100) (liquidityFlipWord (sget nU.start.state.world V4.manager
      (keccakBytes (V4.tickPre pool p.tickUpper.toInt))) grossU).toBytes)
  free : nd.start.state.memory.wordAt 0x40 = Nat.toU256 (r + 0xc0 + 0x80)
  lowerHashed : liquidityFlipWord (sget F.start.state.world V4.manager
      (keccakBytes (V4.tickPre pool p.tickLower.toInt))) gross ≠ 0 → HashedOnPrefix F
    ((flipWordPos p.tickLower ((Bytes.toU256 [2]).signextend (nU.start.state.memory.wordAt (r + 0x80)))).toBytes ++
      (liftBase pool + 5).toBytes)
  upperHashed : liquidityFlipWord (sget nU.start.state.world V4.manager
      (keccakBytes (V4.tickPre pool p.tickUpper.toInt))) grossU ≠ 0 → HashedOnPrefix F
    ((flipWordPos p.tickUpper ((Bytes.toU256 [2]).signextend (nU.start.state.memory.wordAt (r + 0x80)))).toBytes ++
      (liftBase pool + 5).toBytes)

theorem TicksWrittenAtB.toOld {F nU nd : Frame.Run.Node} {pool : V4.PoolKey} {p : ModifyLiquidityParams}
    {gross net grossU netU off len : U256} {Wi W2 W3 : World}
    (h : TicksWrittenAtB F nU nd pool p 0x1c0 gross net grossU netU off len Wi W2 W3) :
    TicksWrittenAt F nU nd pool p gross net grossU netU off len Wi W2 W3 :=
  ⟨h.upper.toOld, h.path, h.run, h.context, h.stack, h.outside, h.netSub, h.netFits, h.storeSite, h.stored, h.storeKeeps, h.cap,
    h.lowerFlip, h.upperFlip, h.memory, h.free, h.lowerHashed, h.upperHashed⟩

/-- From the upper tick's gross result at a record base `r`, a nonzero liquidity change reaches the shared
fee-growth-inside computation with both ticks written and the flipped ticks' bitmap words flipped. -/
theorem UpperTickGrossAtB.ticksWritten {F m nU : Frame.Run.Node} {r : Nat} {gross net grossU off len : U256}
    (atU : UpperTickGrossAtB F nU (V4.Proof.frameKey F) (liquidityInputParams F.start.context.calldata) r gross net grossU
      off len)
    (manager : F.start.context.recipient = V4.manager)
    (member : m ∈ Frame.Run.spine F.run) (bound : (IsCallNode m || IsFinishNode m) = true) :
    let key := V4.Proof.frameKey F
    let p := liquidityInputParams F.start.context.calldata
    ∃ nd netU Wi W2 W3, TicksWrittenAtB F nU nd key p r gross net grossU netU off len Wi W2 W3 := by
  intro key p
  let G := ∃ nd netU Wi W2 W3, TicksWrittenAtB F nU nd key p r gross net grossU netU off len Wi W2 W3
  have rlo := atU.positionMemory.low
  have rfit := atU.fits
  let M := nU.start.state.memory
  let W1 := nU.start.state.world
  have base : M.wordAt 0x80 = liftBase key := atU.positionMemory.base
  have joinAt {n : Frame.Run.Node} {Wi : World} (hs : SFunc.RunSpine cert n t_1bdc_c27 none)
      (hc : n.start.context = F.start.context)
      (hst : n.start.state.stack = [sget W1 V4.manager (keccakBytes (V4.tickPre key p.tickUpper.toInt)), grossU,
        keccakBytes (V4.tickPre key p.tickUpper.toInt),
        liquidityFlipWord (sget W1 V4.manager (keccakBytes (V4.tickPre key p.tickUpper.toInt))) grossU, 0,
        Nat.toU256 0x140, keccakBytes key.idPre, Nat.toU256 (r + 0xc0), off, len, p.tickUpper, p.liquidityDelta, p.tickLower,
        Nat.toU256 0xa0, Nat.toU256 r, Nat.toU256 0x5a6bcfda])
      (hm : n.start.state.memory.ByteEq M) (hw : n.start.state.world = Wi) (outside : UpperOutsideAt key p W1 Wi) :
      SwapInputWalk F m G n none := by
    refine upper_net_store hs hc hst hm hw atU.amountFits rlo (by omega) ?_
    intro nx netU run cx st mem netSub fits site stored keeps cap
    rw [manager] at stored keeps
    refine liquidity_flips run cx st mem rfl rlo (by omega) ?_
    intro nd Wl run cx st agree lowerFlip upperFlip lowerHashed upperHashed pre _ _ _
    rw [manager] at lowerFlip upperFlip
    let flipU := liquidityFlipWord (sget W1 V4.manager (keccakBytes (V4.tickPre key p.tickUpper.toInt))) grossU
    have far : ∀ i, i + 32 ≤ (r + 0x100) → ((M.write (r + 0x120) (grossU.and mask128W).toBytes).write (r + 0x100) flipU.toBytes).wordAt i =
        M.wordAt i := fun i hi => by
      rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr hi), Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega))]
    have flagU : ((M.write (r + 0x120) (grossU.and mask128W).toBytes).write (r + 0x100) flipU.toBytes).wordAt (r + 0x100) = flipU :=
      Memory.wordAt_write_self _ _ _
    rw [far (r + 0xc0) (by omega), far 128 (by omega), far (r + 0x80) (by omega), base, atU.flipLower] at lowerFlip
    rw [flagU, far 128 (by omega), far (r + 0x80) (by omega), base] at upperFlip
    rw [far (r + 0xc0) (by omega), far 128 (by omega), far (r + 0x80) (by omega), base, atU.flipLower] at lowerHashed
    rw [flagU, far 128 (by omega), far (r + 0x80) (by omega), base] at upperHashed
    have oldNet := liquidityTick_net W1 key p.tickUpper
    unfold liquidityTickKey at oldNet
    rw [oldNet] at netSub
    rw [atU.grossLower] at cap
    have twice : ((gross.and mask128W).and mask128W).toNat = (gross.and mask128W).toNat := by
      rw [toNat_and_mask128, toNat_and_mask128, Nat.mod_mod]
    rw [twice] at cap
    refine ⟨nd, netU, Wi, nx.start.state.world, Wl, atU, pre, run, cx, st, outside,
      netSub, fits, site, stored, keeps, cap, lowerFlip, upperFlip, agree, ?_, lowerHashed, upperHashed⟩
    rw [Memory.wordAt_eq_of_agreeOn_off agree (by omega) (by omega)]
    iterate 2 rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega))]
    exact atU.free
  have hs := atU.run
  have hc := atU.lower.context
  have hst := atU.stack
  have hm := Memory.ByteEq.refl M
  have hw : nU.start.state.world = W1 := rfl
  refine (?_ : SwapInputWalk F m G nU none) atU.lower.path atU.lower.path.suffix
    (atU.lower.path.boundary member bound) bound
  dsimp only [t_1bbc_c26] at hs
  step_spine_all
  try norm_stack hst
  apply cpsStep_branch hs hc hst hm hw
  · intro nx inited hs hc hst hm hw
    exact joinAt hs hc hst hm hw ⟨fun h => absurd h.1 (U256.eqCheck_eq_zero_iff.mp inited), fun _ => rfl⟩
  · intro nx empty hs hc hst hm hw
    have emptyA := U256.eqCheck_ne_zero_iff.mp empty
    dsimp only [t_1dc1_c26] at hs
    step_spine_all
    rw [show (Bytes.toU256 [128]).toNat = 0x80 by decide, base, manager,
      show (Bytes.toU256 [160]).toNat = 160 by decide] at hst
    have tickWord : ((Bytes.toU256 [2]).signextend ((W1.state.get V4.manager).storage.get (liftBase key) >>> 160)).toInt =
        V4.tick W1 key := by
      rw [tick_eq]
      rfl
    refine cpsStep_branchTo hs hc hst hm hw ?_ ?_
    · intro nx below hs hc hst hm hw
      have tickLe : p.tickUpper.toInt ≤ V4.tick W1 key := by
        rw [sgtCheck_eq] at below
        split at below
        · exact absurd below (by decide)
        next notLt =>
          rw [← tickWord]
          exact Int.not_lt.mp notLt
      dsimp only [t_1dd2_c26] at hs
      step_spine_all
      rw [show (Bytes.toU256 [128]).toNat = 0x80 by decide, base, show Bytes.toU256 [1] = (1 : U256) by decide] at hst
      let uS := keccakBytes (V4.tickPre key p.tickUpper.toInt)
      refine liquidity_store (ks := [uS + 1]) hs hc hst hm hw (List.mem_singleton_self _) ?_
      intro nx hs hc hst hm first keepsA
      generalize hwa : nx.start.state.world = Wa at first keepsA
      have hw := hwa
      step_spine_all
      rw [show (Bytes.toU256 [128]).toNat = 0x80 by decide, base, show Bytes.toU256 [2] = (2 : U256) by decide] at hst
      refine liquidity_store (ks := [uS + 2]) hs hc hst hm hw (List.mem_singleton_self _) ?_
      intro nx hs hc hst hm second keepsB
      generalize hwb : nx.start.state.world = Wb at second keepsB
      have hw := hwb
      step_spine_all
      refine cpsStep_jump (f := t_1bdc_c27) rfl hs hc hst hm hw ?_
      intro n run cx st mem w
      rw [manager] at first keepsA second keepsB
      have ne12 : uS + 1 ≠ uS + 2 := fun h => by
        have e := congrArg U256.toNat h
        rw [U256.toNat_add, U256.toNat_add, show (1 : U256).toNat = 1 by decide,
          show (2 : U256).toNat = 2 by decide] at e
        have := U256.toNat_lt uS
        unfold Nat.lowBits at e
        omega
      refine joinAt run cx st mem w ⟨fun _ => ⟨?_, ?_, ?_⟩, fun h => absurd ⟨emptyA, tickLe⟩ h⟩
      · refine ⟨keepsB.transient.trans keepsA.transient, fun a h => (keepsB.others a h).trans (keepsA.others a h),
          fun j hj => (keepsB.storage j (fun h => hj (List.mem_cons_of_mem _ h))).trans
            (keepsA.storage j (fun h => hj ?_))⟩
        rw [List.mem_singleton.mp h]
        exact List.mem_cons_self ..
      · exact (keepsB.storage _ (fun h => ne12 (List.mem_singleton.mp h))).trans first
      · intro hne
        exact second.trans (keepsA.storage _ (fun h => hne (List.mem_singleton.mp h).symm))
    · intro nx g above found hs hc hst hm hw
      obtain rfl : g = t_1bdc_c27 := Option.some.inj (found.symm.trans rfl)
      have tickGt : V4.tick W1 key < p.tickUpper.toInt := by
        rw [sgtCheck_eq] at above
        split at above
        · rwa [← tickWord]
        · exact absurd rfl above
      exact joinAt hs hc hst hm hw ⟨fun h => absurd h.2 (Int.not_le.mpr tickGt), fun _ => rfl⟩

/-- A public nonzero liquidity change that skips the before hook reaches the shared
fee-growth-inside computation with both ticks written and the flipped ticks' bitmap words flipped. -/
theorem manager_modifyLiquidity_ticks_written {F m : Frame.Run.Node}
    (frame : V4.Proof.ManagerFrame F) (finish : Frame.rawFinished F.exit = true) (sized : V4.Proof.FrameSized F)
    (entry : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda)
    (member : m ∈ Frame.Run.spine F.run) (bound : (IsCallNode m || IsFinishNode m) = true)
    (skip : (V4.Proof.frameKey F).hooks = F.start.context.caller ∨ (calldataWord F.start.context.calldata 132).and
      (liquidityBeforeFlag (liquidityInputParams F.start.context.calldata).liquidityDelta) = 0)
    (change : (liquidityInputParams F.start.context.calldata).liquidityDelta ≠ 0) :
    let key := V4.Proof.frameKey F
    let p := liquidityInputParams F.start.context.calldata
    V4.tickPre key p.tickLower.toInt ∈ V4.Proof.segPreN F m ∧ V4.tickPre key p.tickUpper.toInt ∈ V4.Proof.segPreN F m ∧
      ∃ nU nd gross net grossU netU off len Wi W2 W3,
        TicksWrittenAt F nU nd key p gross net grossU netU off len Wi W2 W3 := by
  obtain ⟨_, off, len, B⟩ := manager_modifyLiquidity_body frame finish sized entry member bound skip
  obtain ⟨lowerSeen, nd, gross, atGross⟩ := B.lowerGross member bound change
  obtain ⟨upperSeen, nU, net, grossU, atU⟩ := atGross.upperGross B.manager B.low B.order B.high member bound
  obtain ⟨nd, netU, Wi, W2, W3, tw⟩ := atU.ticksWritten B.manager member bound
  exact ⟨lowerSeen, upperSeen, nU, nd, gross, net, grossU, netU, off, len, Wi, W2, W3, tw.toOld⟩

end Blanc.Lift.UniswapV4.PoolManager

import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityEntry

/-!
# The deployed `modifyLiquidity` tick updates

From the position branch of `ModifyLiquidityEntry`:
* `manager_modifyLiquidity_tick_lookup`: the lower-tick (and, for a zero change, upper-tick) hash
  and lookup chosen by the signed liquidity delta (`liquidityTickStart`);
* `manager_modifyLiquidity_lower_gross`: the lower tick's gross-liquidity update (`LowerTickGrossAt`);
* `manager_modifyLiquidity_nonzero_ticks`: for a nonzero change, the packed lower-tick store
  (`LowerTickWriteAt`) and then the upper-tick read; the walk of the upper tick's update
  continues from this theorem's continuation;
* `manager_modifyLiquidity_lower_write`, `manager_modifyLiquidity_tick_preimages`: corollaries.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits Blanc.Chain

/-- The deployed tick lookup chosen by the signed liquidity delta. -/
abbrev liquidityTickStart (zero : Bool) := bif zero then t_165a_c17 else t_1b25_c16

/-- Both position branches hash the lower tick. A zero change also hashes the upper
tick immediately, before reading the current pool price. -/
private theorem liquidity_tick_hash {nd : Frame.Run.Node} {ctx : CallContext} {M : Memory} {zero : Bool}
    {u params pid buf off len upper amount lower key record sel : U256} {rest : List U256} {pool : V4.PoolKey} {p : Bytes}
    (hs : SFunc.RunSpine cert nd (liquidityTickStart zero) none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = u :: params :: pid :: buf :: off :: len :: upper :: amount :: lower :: key :: record :: sel :: rest)
    (hm : nd.start.state.memory.ByteEq M) (base : M.wordAt 128 = liftBase pool)
    (lo : -(2 : Int)^23 ≤ lower.toInt) (order : lower.toInt < upper.toInt) (hi : upper.toInt < 2^23)
    (which : p = V4.tickPre pool lower.toInt ∨ (zero = true ∧ p = V4.tickPre pool upper.toInt)) :
    SpineHist (NodeOb.hashedBefore p) [] nd := by
  have pair (word : U256) (lo : -(2 : Int)^23 ≤ word.toInt) (hi : word.toInt < 2^23) :
      V4.tickPre pool word.toInt = ((Bytes.toU256 [2]).signextend word).toBytes ++ (M.wordAt 128 + 4).toBytes := by
    have signed : (Bytes.toU256 [2]).signextend word = wordOfInt word.toInt := by
      conv_lhs => rw [eq_wordOfInt (x := word) rfl]
      exact signextend_two_wordOfInt lo hi
    rw [← tickPreAt_liftBase, tickPreAt, mapPre, wordOf_toNat, signed, base]
  apply SpineSegH.spineHist (Q := fun _ _ => False)
  cases zero <;> dsimp only [liquidityTickStart, cond, t_165a_c17, t_1b25_c16] at hs <;> step_h_nom_all
  all_goals
    refine cpsH_mstore_opaque hs hc hst hm fun nx m1 hs hc hst hm hm1 => ?_
    step_h_nom_all
    refine cpsH_mstore_opaque hs hc hst hm fun nx m2 hs hc hst hm hm2 => ?_
    step_h_nom_all
    apply cpsH_keccak256 hs hc hst hm
    intro nx hs hc hst hm
    rcases which with rfl | ⟨flag, rfl⟩
    · apply SpineSegH.hashedBefore_of_mem
      rw [scratch_pair_bytes hm1 hm2]
      exact List.mem_singleton.mpr (pair lower lo (by omega))
    try exact (Bool.false_ne_true flag).elim
  step_h_nom_all
  refine cpsH_mstore_opaque hs hc hst hm fun nx m3 hs hc hst hm hm3 => ?_
  step_h_nom_all
  refine cpsH_mstore_opaque hs hc hst hm fun nx m4 hs hc hst hm hm4 => ?_
  step_h_nom_all
  apply cpsH_keccak256 hs hc hst hm
  intro nx hs hc hst hm
  apply SpineSegH.hashedBefore_of_mem
  rw [scratch_pair_bytes hm3 hm4]
  apply List.mem_append_right
  exact List.mem_singleton.mpr (pair upper (by omega) hi)

private theorem liquidity_tick_lookup {F m nd : Frame.Run.Node} {G : Prop} {ctx : CallContext} {W : World}
    {M : Memory} {pool : V4.PoolKey} {off len pid upper amount lower sel : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_1630_c16 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = Nat.toU256 0x140 :: pid :: 0 :: off :: len :: upper :: amount :: lower ::
      Nat.toU256 0xa0 :: Nat.toU256 0x1c0 :: sel :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (free : M.wordAt 64 = Nat.toU256 0x280) (base : M.wordAt 128 = liftBase pool)
    (low : -(2 : Int)^23 ≤ lower.toInt) (order : lower.toInt < upper.toInt) (high : upper.toInt < 2^23)
    (k : ∀ nx zero N, SFunc.RunSpine cert nx (liquidityTickStart zero) none → nx.start.context = ctx →
      nx.start.state.stack = 0 :: Nat.toU256 0x140 :: pid :: Nat.toU256 0x280 :: off :: len :: upper :: amount :: lower ::
        Nat.toU256 0xa0 :: Nat.toU256 0x1c0 :: sel :: rest → nx.start.state.memory.ByteEq N → nx.start.state.world = W →
      (zero = true ↔ U256.signextend 15 amount = 0) → N.wordAt 128 = liftBase pool → N.AgreeOn 0x80 0x280 M →
      N.wordAt 64 = Nat.toU256 0x300 → V4.tickPre pool lower.toInt ∈ V4.Proof.segPreN F m →
      (zero = true → V4.tickPre pool upper.toInt ∈ V4.Proof.segPreN F m) →
      SwapInputWalk F m G nx none) : SwapInputWalk F m G nd none := by
  dsimp only [t_1630_c16] at hs
  step_spine_all
  try norm_stack hst
  rw [show (Bytes.toU256 [64]).toNat = 64 by decide, free] at hst
  refine WithQuietPrefix.readCall (g := t_2dda_c143) swapDecoder_closed rfl (by decide +kernel)
    swapDecoder_world (by decide +kernel) hs hc hst hm hw
    (fun _ _ run cx st mem _ => (c143_spec (P := fun _ => True) run cx st mem).2 _ rfl) ?_
  intro nx hs hc result hw
  obtain ⟨hst, hm, _, _⟩ := result
  dsimp only [t_163c_c16] at hs
  step_spine_all
  let N := ((((M.write 64 (Nat.toU256 0x300).toBytes).write 0x280 (0 : U256).toBytes).write 0x2a0
    (0 : U256).toBytes).write 0x2c0 (0 : U256).toBytes).write 0x2e0 (0 : U256).toBytes
  change nx.start.state.memory.ByteEq N at hm
  have slot : N.wordAt 128 = liftBase pool := by
    unfold N
    iterate 4 rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by decide))]
    rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by rw [U256.length_toBytes]; decide)), base]
  have keep : N.AgreeOn 0x80 0x280 M := by
    unfold N
    iterate 4 refine (Memory.agreeOn_write_of_ge _ _ _ _ _ (by decide)).trans ?_
    exact Memory.agreeOn_write_of_lt _ _ _ _ _ (by rw [U256.length_toBytes]; decide)
  have fp : N.wordAt 64 = Nat.toU256 0x300 := by
    unfold N
    iterate 4 rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by decide))]
    exact Memory.wordAt_write_self _ _ _
  have next {n : Frame.Run.Node} (zero : Bool) (sign : zero = true ↔ U256.signextend 15 amount = 0)
      (run : SFunc.RunSpine cert n (liquidityTickStart zero) none) (cx : n.start.context = ctx)
      (st : n.start.state.stack = 0 :: Nat.toU256 0x140 :: pid :: Nat.toU256 0x280 :: off :: len ::
        upper :: amount :: lower :: Nat.toU256 0xa0 :: Nat.toU256 0x1c0 :: sel :: rest)
      (mem : n.start.state.memory.ByteEq N) (w : n.start.state.world = W) : SwapInputWalk F m G n none := by
    intro pre loc ahead boundary
    have observed (p : Bytes) (which : p = V4.tickPre pool lower.toInt ∨ (zero = true ∧ p = V4.tickPre pool upper.toInt)) :
        p ∈ V4.Proof.segPreN F m :=
      observedHash_mem_segment (liquidity_tick_hash (zero := zero) run cx st mem slot low order high which)
        (pre.suffix.subset (spine_self_mem n)) ahead boundary
    exact k n zero N run cx st mem w sign slot keep fp (observed _ (.inl rfl))
      (fun hz => observed _ (.inr ⟨hz, rfl⟩)) pre loc ahead boundary
  exact cpsStep_branch hs hc hst hm hw
    (fun _ sign => next true (iff_of_true rfl sign))
    (fun _ sign => next false (iff_of_false (by decide) sign))

/-- The lower tick hash belongs to the actual segment on both paths. A zero change
also observes the upper tick hash. Allocation preserves the six position fields. -/
theorem manager_modifyLiquidity_tick_lookup {F m : Frame.Run.Node}
    (frame : V4.Proof.ManagerFrame F) (finish : Frame.rawFinished F.exit = true) (sized : V4.Proof.FrameSized F)
    (entry : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda)
    (member : m ∈ Frame.Run.spine F.run) (bound : (IsCallNode m || IsFinishNode m) = true)
    (skip : (V4.Proof.frameKey F).hooks = F.start.context.caller ∨ (calldataWord F.start.context.calldata 132).and
      (liquidityBeforeFlag (liquidityInputParams F.start.context.calldata).liquidityDelta) = 0) :
    let ctx := F.start.context
    let key := V4.Proof.frameKey F
    let p := liquidityInputParams ctx.calldata
    key.idPre ∈ V4.Proof.segPreN F m ∧ V4.poolPre key ∈ V4.Proof.segPreN F m ∧
      V4.tickPre key p.tickLower.toInt ∈ V4.Proof.segPreN F m ∧
      (p.liquidityDelta = 0 → V4.tickPre key p.tickUpper.toInt ∈ V4.Proof.segPreN F m) ∧
      ∃ nx zero len off keyMem, (zero = true ↔ p.liquidityDelta = 0) ∧
        QuietPrefix F nx ∧ SFunc.RunSpine cert nx (liquidityTickStart zero) none ∧ nx.start.context = ctx ∧
        nx.start.state.world = F.start.state.world ∧ len.toNat < 2^64 ∧
        nx.start.state.stack = [0, Nat.toU256 0x140, keccakBytes key.idPre, Nat.toU256 0x280, off, len,
          p.tickUpper, p.liquidityDelta, p.tickLower, Nat.toU256 0xa0, Nat.toU256 0x1c0, Nat.toU256 0x5a6bcfda] ∧
        SwapInputKey ctx.calldata keyMem ∧ nx.start.state.memory.AgreeOn 0x80 0x280
          (positionInputMemory (liquidityPoolMemory keyMem ctx.calldata) (Nat.toU256 0x1c0) ctx.caller
            p.tickLower p.tickUpper p.liquidityDelta (calldataWord ctx.calldata 100) p.salt) ∧
        nx.start.state.memory.wordAt 0x40 = Nat.toU256 0x300 := by
  intro ctx key p
  obtain ⟨hash, mapping, _, cast, low, order, high, nd, len, off, keyMem, pre, run, cx, world, small, stack, decoded, mem⟩ :=
    manager_modifyLiquidity_position_withoutBefore frame finish sized entry member bound skip
  let M := positionInputMemory (liquidityPoolMemory keyMem ctx.calldata) (Nat.toU256 0x1c0) ctx.caller
    p.tickLower p.tickUpper p.liquidityDelta (calldataWord ctx.calldata 100) p.salt
  have free : M.wordAt 64 = Nat.toU256 0x280 := by
    unfold M positionInputMemory
    iterate 6 rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by decide))]
    exact Memory.wordAt_write_self _ _ _
  have base : M.wordAt 128 = liftBase key := by
    unfold M positionInputMemory
    iterate 6 rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by decide))]
    rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by rw [U256.length_toBytes]; decide))]
    exact Memory.wordAt_write_self _ _ _
  have valid := (Blanc.CL.toInt128_some cast).2
  have sign : U256.signextend 15 p.liquidityDelta = p.liquidityDelta := by
    apply U256.toInt_inj
    change ((Bytes.toU256 [15]).signextend p.liquidityDelta).toInt = _
    rw [toInt_sx15, bmod_eq_self (k := 128) (by decide) valid.1 valid.2]
  refine ⟨hash, mapping, ?_⟩
  refine liquidity_tick_lookup (F := F) (m := m) run cx stack mem world free base (by omega) order (by omega)
    ?_ pre pre.suffix (pre.boundary member bound) bound
  intro nx zero N run cx stack mem world choice _ keep fp observed upperSeen pre _ _ _
  rw [sign] at choice
  exact ⟨observed, fun h => upperSeen (choice.mpr h), nx, zero, len, off, keyMem, choice, pre, run, cx, world, small, stack, decoded,
    Memory.agreeOn_of_byteEq_left mem keep, (Memory.wordAt_eq_of_byteEq mem _).trans fp⟩

def liquidityTickKey (pool : V4.PoolKey) (tick : U256) : U256 :=
  keccakBytes (V4.tickPre pool tick.toInt)

theorem liquidityTick_gross (W : World) (pool : V4.PoolKey) (tick : U256) :
    (sget W V4.manager (liquidityTickKey pool tick)).toNat % 2^128 =
      (V4.tickInfo W pool tick.toInt).liquidityGross := by
  unfold V4.tickInfo bits sload hashSlot keccakN
  rw [Nat.add_zero, Nat.mod_eq_of_lt (U256.toNat_lt _), toU256_toNat]
  simp only [Nat.pow_zero, Nat.div_one]
  rfl

theorem liquidityTick_net (W : World) (pool : V4.PoolKey) (tick : U256) :
    ((sget W V4.manager (liquidityTickKey pool tick)).arithmeticShiftRight 128).toInt =
      (V4.tickInfo W pool tick.toInt).liquidityNet := by
  dsimp only [V4.tickInfo, sload, hashSlot, keccakN]
  rw [Nat.add_zero, Nat.mod_eq_of_lt (U256.toNat_lt _), toU256_toNat]
  unfold liquidityTickKey keccakBytes sget
  exact (wrapI128_high _).symm

private theorem liquidity_lower_add {F m nd : Frame.Run.Node} {G : Prop} {ctx : CallContext} {W : World}
    {M : Memory} {u params pid buf off len upper amount lower key record sel : U256} {rest : List U256} {pool : V4.PoolKey}
    (hs : SFunc.RunSpine cert nd t_1b25_c16 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = u :: params :: pid :: buf :: off :: len :: upper :: amount :: lower :: key :: record :: sel :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W) (base : M.wordAt 128 = liftBase pool)
    (manager : ctx.recipient = V4.manager) (ltLo : -(2 : Int)^23 ≤ lower.toInt) (ltHi : lower.toInt < 2^23)
    (fits : Blanc.CL.InI 128 amount.toInt)
    (k : ∀ nx (gross : U256), SFunc.RunSpine cert nx t_1b61_c16 none → nx.start.context = ctx →
      let slot := liquidityTickKey pool lower
      let packed := sget W ctx.recipient slot
      nx.start.state.stack = gross :: mask128W :: packed :: Bytes.toU256 [0x1b,0x7e] :: slot ::
        packed.and mask128W :: lower :: (liftBase pool + 4) :: u :: params :: pid :: buf :: off :: len ::
        upper :: amount :: lower :: key :: record :: sel :: rest →
      nx.start.state.memory.ByteEq ((M.write 0 (U256.signextend 2 lower).toBytes).write 32 (liftBase pool + 4).toBytes) →
      nx.start.state.world = W →
      Blanc.CL.LiquidityMath.addDelta (V4.tickInfo W pool lower.toInt).liquidityGross amount.toInt = some gross.toNat →
      SwapInputWalk F m G nx none) : SwapInputWalk F m G nd none := by
  let slot := liquidityTickKey pool lower
  let packed := sget W ctx.recipient slot
  let word := U256.signextend 2 lower
  let N := (M.write 0 word.toBytes).write 32 (liftBase pool + 4).toBytes
  have signed : word = wordOfInt lower.toInt := by
    unfold word
    conv_lhs => rw [eq_wordOfInt (x := lower) rfl]
    exact signextend_two_wordOfInt ltLo ltHi
  have digest : keccakBytes (N.read 0 64).1 = slot := by
    rw [show (N.read 0 64).1 = word.toBytes ++ (liftBase pool + 4).toBytes from
      scratch_pair_bytes (Memory.ByteEq.refl _) (Memory.ByteEq.refl _)]
    unfold slot liquidityTickKey
    rw [← tickPreAt_liftBase, tickPreAt, mapPre, wordOf_toNat, signed]
  dsimp only [t_1b25_c16] at hs
  step_spine_all
  try norm_stack hst
  rw [show (Bytes.toU256 [128]).toNat = 128 by decide, base] at hst hm
  change Memory.ByteEq _ N at hm
  change _ = _ :: (sget W ctx.recipient (keccakBytes (N.read 0 64).1)).and mask128W ::
    (Bytes.toU256 [15]).signextend amount :: _ :: mask128W :: sget W ctx.recipient (keccakBytes (N.read 0 64).1) ::
    _ :: keccakBytes (N.read 0 64).1 :: (sget W ctx.recipient (keccakBytes (N.read 0 64).1)).and mask128W :: _ at hst
  rw [digest] at hst
  refine WithQuietPrefix.readCall (g := t_456e_c161) (entry := fun _ => false) (fun _ _ h _ => by cases h)
    rfl (by decide +kernel) entriesNoWorldWrite_ok (by decide +kernel) hs hc hst hm hw
    (fun _ _ run cx st mem _ => (c161_spec (P := fun _ => True) run cx st mem).2 _ rfl) ?_
  intro nx run cx data world
  obtain ⟨gross, add, stack, mem⟩ := data
  refine k _ gross run cx stack mem world ?_
  rw [toNat_and_mask128, Nat.mod_mod, toInt_sx15, bmod_eq_self (k := 128) (by decide) fits.1 fits.2,
    bmod_eq_self (k := 128) (by decide) fits.1 fits.2] at add
  change Blanc.CL.LiquidityMath.addDelta (packed.toNat % 2^128) amount.toInt = some gross.toNat at add
  unfold packed at add
  rw [manager, liquidityTick_gross] at add
  exact add

/-- The lower tick's packed word and checked gross-liquidity result, at the
instruction that decides whether its outside fee-growth fields need initialization. -/
structure LowerTickGrossAt (F nd : Frame.Run.Node) (pool : V4.PoolKey) (p : ModifyLiquidityParams)
    (gross off len : U256) : Prop where
  path : QuietPrefix F nd
  run : SFunc.RunSpine cert nd t_1b61_c16 none
  context : nd.start.context = F.start.context
  world : nd.start.state.world = F.start.state.world
  add : Blanc.CL.LiquidityMath.addDelta (V4.tickInfo F.start.state.world pool p.tickLower.toInt).liquidityGross
    p.liquidityDelta.toInt = some gross.toNat
  amountFits : Blanc.CL.InI 128 p.liquidityDelta.toInt
  length : len.toNat < 2^64
  stack : let slot := keccakBytes (V4.tickPre pool p.tickLower.toInt)
          let packed := sget F.start.state.world V4.manager slot
          nd.start.state.stack = [gross, mask128W, packed, Bytes.toU256 [0x1b,0x7e], slot,
            packed.and mask128W, p.tickLower, liftBase pool + 4, 0, Nat.toU256 0x140, keccakBytes pool.idPre,
            Nat.toU256 0x280, off, len, p.tickUpper, p.liquidityDelta, p.tickLower, Nat.toU256 0xa0,
            Nat.toU256 0x1c0, Nat.toU256 0x5a6bcfda]
  positionMemory : ∃ keyMem, SwapInputKey F.start.context.calldata keyMem ∧ nd.start.state.memory.AgreeOn 0x80 0x280
    (positionInputMemory (liquidityPoolMemory keyMem F.start.context.calldata) (Nat.toU256 0x1c0) F.start.context.caller
      p.tickLower p.tickUpper p.liquidityDelta (calldataWord F.start.context.calldata 100) p.salt)
  free : nd.start.state.memory.wordAt 0x40 = Nat.toU256 0x300

/-- On a nonzero change that skips the before hook, the deployed code reads the
lower tick's original packed word and computes exactly the model's checked gross liquidity. -/
theorem manager_modifyLiquidity_lower_gross {F m : Frame.Run.Node}
    (frame : V4.Proof.ManagerFrame F) (finish : Frame.rawFinished F.exit = true) (sized : V4.Proof.FrameSized F)
    (entry : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda)
    (member : m ∈ Frame.Run.spine F.run) (bound : (IsCallNode m || IsFinishNode m) = true)
    (skip : (V4.Proof.frameKey F).hooks = F.start.context.caller ∨ (calldataWord F.start.context.calldata 132).and
      (liquidityBeforeFlag (liquidityInputParams F.start.context.calldata).liquidityDelta) = 0)
    (change : (liquidityInputParams F.start.context.calldata).liquidityDelta ≠ 0) :
    let key := V4.Proof.frameKey F
    let p := liquidityInputParams F.start.context.calldata
    V4.tickPre key p.tickLower.toInt ∈ V4.Proof.segPreN F m ∧ ∃ nd gross off len, LowerTickGrossAt F nd key p gross off len := by
  intro key p
  obtain ⟨_, _, observed, _, nd, zero, len, off, keyMem, choice, pre, run, cx, world, small, stack, decoded, kept, fp⟩ :=
    manager_modifyLiquidity_tick_lookup frame finish sized entry member bound skip
  obtain rfl : zero = false := Bool.eq_false_iff.mpr (fun eq => change (choice.mp eq))
  obtain ⟨_, _, _, cast, low, order, high, _⟩ :=
    manager_modifyLiquidity_position_withoutBefore frame finish sized entry member bound skip
  have base : nd.start.state.memory.wordAt 128 = liftBase key := by
    rw [Memory.wordAt_eq_of_agreeOn_off kept (by decide) (by decide)]
    unfold positionInputMemory
    iterate 6 rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by decide))]
    rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by rw [U256.length_toBytes]; decide))]
    exact Memory.wordAt_write_self _ _ _
  have manager := eq_of_beq frame.runsAs
  refine ⟨observed, ?_⟩
  refine liquidity_lower_add (F := F) (m := m) run cx stack (Memory.ByteEq.refl _) world base manager (by omega) (by omega)
    (Blanc.CL.toInt128_some cast).2 ?_ pre pre.suffix (pre.boundary member bound) bound
  intro nx gross run cx slot packed stack mem world add atGross _ _ _
  dsimp only [packed, slot] at stack
  rw [manager] at stack
  refine ⟨nx, gross, off, len, atGross, run, cx, world, add, (Blanc.CL.toInt128_some cast).2, small, stack, ⟨keyMem, decoded, ?_⟩, ?_⟩
  · refine Memory.agreeOn_of_byteEq_left mem (Memory.AgreeOn.trans (Memory.agreeOn_write_of_lt _ _ _ 32 _
      (by rw [U256.length_toBytes]; decide)) ?_)
    exact (Memory.agreeOn_write_of_lt _ _ _ 0 _ (by rw [U256.length_toBytes]; decide)).trans kept
  · rw [Memory.wordAt_eq_of_byteEq mem]
    rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by rw [U256.length_toBytes])),
      Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by rw [U256.length_toBytes]; decide))]
    exact fp

/-- The position update's signed int128 addition on two already sign-extended
operands. A successful return establishes the range of the mathematical sum. -/
private theorem liquidity_net_add {nd mid : Frame.Run.Node} {ctx : CallContext} {M : Memory}
    {a b ret : U256} {rest : List U256} (run : SFunc.RunSpine cert nd t_3d3a_c169 (some mid))
    (cx : nd.start.context = ctx) (stack : nd.start.state.stack = a :: b :: ret :: rest)
    (mem : nd.start.state.memory.ByteEq M) (ha : Blanc.CL.InI 128 a.toInt) (hb : Blanc.CL.InI 128 b.toInt) :
    ∃ net : U256, mid.start.state.stack = net :: rest ∧ mid.start.state.memory.ByteEq M ∧
      net.toInt = a.toInt + b.toInt ∧ Blanc.CL.InI 128 net.toInt := by
  let sum := (Bytes.toU256 [15]).signextend a + (Bytes.toU256 [15]).signextend b
  have total : sum.toInt = a.toInt + b.toInt := by
    unfold sum
    rw [U256.toInt_add, toInt_sx15, toInt_sx15, bmod_eq_self (k := 128) (by decide) ha.1 ha.2,
      bmod_eq_self (k := 128) (by decide) hb.1 hb.2]
    exact bmod_eq_self (k := 256) (by decide) (by obtain ⟨al, ah⟩ := ha; obtain ⟨bl, bh⟩ := hb; omega)
      (by obtain ⟨al, ah⟩ := ha; obtain ⟨bl, bh⟩ := hb; omega)
  have reach : SpineSeg (fun _ => True) (fun n => ∃ net : U256, n.start.state.stack = net :: rest ∧
      n.start.state.memory.ByteEq M ∧ net.toInt = a.toInt + b.toInt ∧ Blanc.CL.InI 128 net.toInt) nd (some mid) := by
    have hs := run
    have hc := cx
    have hst := stack
    have hm := mem
    dsimp only [t_3d3a_c169] at hs
    step_cps_all
    try norm_stack hst
    refine cps_branch hs hc hst hm ?_ (fun _ _ run _ _ _ => (run.false_of_alwaysHalts (by decide)).elim)
    intro nx guard hs hc hst hm
    obtain ⟨above, below⟩ := u256_or_eq_zero_iff.mp guard
    have hmax := U256.sgtCheck_eq_zero_iff.mp above
    have hmin := U256.sltCheck_eq_zero_iff.mp below
    change ¬ (2^127 - 1 : Int) < sum.toInt at hmax
    change ¬ sum.toInt < -(2 : Int)^127 at hmin
    exact cps_ret hs hst hm (fun _ _ _ st mem => ⟨sum, st, mem, total, (by constructor <;> omega)⟩)
  exact reach.2 _ rfl

theorem liquidity_store {F m n : Frame.Run.Node} {G : Prop} {ctx : CallContext} {W : World} {M : Memory}
    {f : SFunc} {slot value : U256} {rest : List U256} {ks : List U256} {endN : Option Frame.Run.Node}
    (hs : SFunc.RunSpine cert n (.next (.plain .sstore) f) endN) (hc : n.start.context = ctx)
    (hst : n.start.state.stack = slot :: value :: rest) (hm : n.start.state.memory.ByteEq M) (hw : n.start.state.world = W)
    (allowed : slot ∈ ks)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx → nx.start.state.stack = rest →
      nx.start.state.memory.ByteEq M → sget nx.start.state.world ctx.recipient slot = value →
      WorldKeeps ctx.recipient ks W nx.start.state.world → SwapInputWalk F m G nx endN) : SwapInputWalk F m G n endN := by
  cases hs with
  | next hop run next _ tail =>
    obtain ⟨stack, mem, tr, wrote, other, accounts, _⟩ := step_sstore_world hst run
    rw [hc] at wrote accounts other
    rw [hw] at accounts other tr
    have step := QuietPrefix.step next (show OpQuiet n.start.getOp = true from
      (show n.start.getOp = some (.next (.plain .sstore)) from hop) ▸ rfl)
    intro pre loc ahead bound
    exact k _ tail ((Blanc.Lift.parentNext_context next).1.trans hc) stack (mem ▸ hm) wrote
      ⟨tr, accounts, fun j hj => other j (fun eq => hj (eq ▸ allowed))⟩
      (pre.trans step) (step.suffix.trans loc) (step.boundary ahead bound) bound

theorem liquidityKeeps_trans {a : Address} {ks : List U256} {W X Y : World}
    (first : WorldKeeps a ks W X) (second : WorldKeeps a ks X Y) : WorldKeeps a ks W Y :=
  ⟨second.transient.trans first.transient, fun j h => (second.others j h).trans (first.others j h),
    fun j h => (second.storage j h).trans (first.storage j h)⟩

theorem WorldKeeps.widen {a : Address} {ks ks' : List U256} {W W' : World} (h : WorldKeeps a ks W W')
    (sub : ∀ k ∈ ks, k ∈ ks') : WorldKeeps a ks' W W' :=
  ⟨h.transient, h.others, fun k hk => h.storage k (fun m => hk (sub k m))⟩

theorem liquidity_slot_ne (s : U256) :
    s ≠ s + 1 ∧ s ≠ s + 2 ∧ s + 1 ≠ s + 2 := by
  have key (i j : Nat) (hi : i < 3) (hj : j < 3) (hij : i ≠ j) (x y : U256) (hx : x.toNat = i) (hy : y.toNat = j) :
      s + x ≠ s + y := fun h => by
    have e := congrArg U256.toNat h
    rw [U256.toNat_add, U256.toNat_add, hx, hy] at e
    have := U256.toNat_lt s
    unfold Nat.lowBits at e
    omega
  have z : s + (0 : U256) = s := U256.add_zero s
  refine ⟨?_, ?_, key 1 2 (by decide) (by decide) (by decide) _ _ (by decide) (by decide)⟩
  · have := key 0 1 (by decide) (by decide) (by decide) 0 (Bytes.toU256 [1]) (by decide) (by decide)
    rwa [z] at this
  · have := key 0 2 (by decide) (by decide) (by decide) 0 (Bytes.toU256 [2]) (by decide) (by decide)
    rwa [z] at this

/-- The lower tick's outside fee-growth initialization from `W` to `W'`: when the tick held no
gross liquidity and lies at or below the stored tick, its two outside words receive the pool's two
global growths; otherwise both keep their values. -/
def LowerOutsideAt (pool : V4.PoolKey) (p : ModifyLiquidityParams) (W W' : World) : Prop :=
  let slot := keccakBytes (V4.tickPre pool p.tickLower.toInt)
  ((sget W V4.manager slot).and mask128W = 0 ∧ p.tickLower.toInt ≤ V4.tick W pool →
      sget W' V4.manager (slot + 1) = sget W V4.manager (liftBase pool + 1) ∧
      (slot + 1 ≠ liftBase pool + 2 → sget W' V4.manager (slot + 2) = sget W V4.manager (liftBase pool + 2))) ∧
    (¬ ((sget W V4.manager slot).and mask128W = 0 ∧ p.tickLower.toInt ≤ V4.tick W pool) →
      sget W' V4.manager (slot + 1) = sget W V4.manager (slot + 1) ∧
      sget W' V4.manager (slot + 2) = sget W V4.manager (slot + 2))

/-- A later store to the tick's packed word alone keeps the outside initialization. -/
theorem LowerOutsideAt.keep {pool : V4.PoolKey} {p : ModifyLiquidityParams} {W0 W W' : World}
    (h : LowerOutsideAt pool p W0 W)
    (k : WorldKeeps V4.manager [keccakBytes (V4.tickPre pool p.tickLower.toInt)] W W') :
    LowerOutsideAt pool p W0 W' := by
  obtain ⟨ne1, ne2, _⟩ := liquidity_slot_ne (keccakBytes (V4.tickPre pool p.tickLower.toInt))
  have k1 := k.storage _ (fun m => ne1 (List.mem_singleton.mp m).symm)
  have k2 := k.storage _ (fun m => ne2 (List.mem_singleton.mp m).symm)
  refine ⟨fun c => ?_, fun c => ?_⟩
  · obtain ⟨a, b⟩ := h.1 c
    exact ⟨k1.trans a, fun hne => k2.trans (b hne)⟩
  · obtain ⟨a, b⟩ := h.2 c
    exact ⟨k1.trans a, k2.trans b⟩

/-- The first lower-tick store records the checked gross and signed net values.
The tick's two outside-growth words are the only additional locations that may
have been initialized before this store. -/
structure LowerTickWriteAt (F n : Frame.Run.Node) (pool : V4.PoolKey) (p : ModifyLiquidityParams)
    (gross net : U256) : Prop where
  path : QuietPrefix F n
  context : n.start.context = F.start.context
  grossAdd : Blanc.CL.LiquidityMath.addDelta (V4.tickInfo F.start.state.world pool p.tickLower.toInt).liquidityGross
    p.liquidityDelta.toInt = some gross.toNat
  netAdd : net.toInt = (V4.tickInfo F.start.state.world pool p.tickLower.toInt).liquidityNet + p.liquidityDelta.toInt
  netFits : Blanc.CL.InI 128 net.toInt
  stored : sget n.start.state.world V4.manager (keccakBytes (V4.tickPre pool p.tickLower.toInt)) =
    ((gross.and mask128W).or (net <<< 128))
  keeps : let slot := keccakBytes (V4.tickPre pool p.tickLower.toInt)
          WorldKeeps V4.manager [slot, slot + 1, slot + 2] F.start.state.world n.start.state.world
  outside : LowerOutsideAt pool p F.start.state.world n.start.state.world

/-- Decoding the written word gives the pool-model change in each liquidity field. -/
theorem LowerTickWriteAt.values {F n : Frame.Run.Node} {pool : V4.PoolKey} {p : ModifyLiquidityParams}
    {gross net : U256} (h : LowerTickWriteAt F n pool p gross net) :
    let before := V4.tickInfo F.start.state.world pool p.tickLower.toInt
    let afterTick := V4.tickInfo n.start.state.world pool p.tickLower.toInt
    (afterTick.liquidityGross : Int) = before.liquidityGross + p.liquidityDelta.toInt ∧
      afterTick.liquidityNet = before.liquidityNet + p.liquidityDelta.toInt := by
  obtain ⟨sum, small⟩ := Blanc.CL.LiquidityMath.addDelta_eq h.grossAdd
  let w := (gross.and mask128W).or (net <<< 128)
  have shift : (net <<< 128).toNat = (net.toNat % 2^128) <<< 128 := by
    rw [U256.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    omega
  have packed : w.toNat = net.toNat % 2^128 * 2^128 + gross.toNat := by
    unfold w
    rw [U256.toNat_or, toNat_and_mask128, Nat.mod_eq_of_lt small, shift, Nat.or_comm,
      ← Nat.shiftLeft_add_eq_or_of_lt small, Nat.shiftLeft_eq]
  have low : w.toNat % 2^128 = gross.toNat := by rw [packed]; omega
  have hi : bits w.toNat 128 128 = net.toNat % 2^128 := by unfold bits; rw [packed]; omega
  have signed : (w.arithmeticShiftRight 128).toInt = net.toInt := by
    rw [← wrapI128_high, hi, wrapI_eq_bmod (by decide), Int.natCast_mod]
    rw [Int.emod_bmod, bmod_toNat_eq net (by decide)]
    exact bmod_eq_self (k := 128) (by decide) h.netFits.1 h.netFits.2
  have word : sget n.start.state.world V4.manager (liquidityTickKey pool p.tickLower) = w := h.stored
  dsimp only
  rw [← liquidityTick_gross n.start.state.world, ← liquidityTick_net n.start.state.world, word, low, signed]
  exact ⟨sum, h.netAdd⟩

private theorem lowerTick_net_store {F m nd : Frame.Run.Node} {G : Prop} {ctx : CallContext} {W : World}
    {M : Memory} {slot packed gross delta : U256} {rest : List U256} {ks : List U256} {pool : V4.PoolKey}
    {x flip u params pid buf off len upper : U256}
    (hs : SFunc.RunSpine cert nd t_1b70_c26 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: packed :: Bytes.toU256 [0x1b,0x7e] :: slot :: gross.and mask128W :: flip ::
      (liftBase pool + 4) :: u :: params :: pid :: buf :: off :: len :: upper :: delta :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (upperLo : -(2 : Int)^23 ≤ upper.toInt) (upperHi : upper.toInt < 2^23) (valid : Blanc.CL.InI 128 delta.toInt) (allowed : slot ∈ ks)
    (k : ∀ nx (net grossU : U256), SFunc.RunSpine cert nx t_1bbc_c26 none → nx.start.context = ctx →
      let upSlot := liquidityTickKey pool upper
      let upPacked := sget nx.start.state.world ctx.recipient upSlot
      nx.start.state.stack = grossU :: upPacked.and mask128W :: upSlot :: upPacked :: u :: params :: pid :: buf ::
        off :: len :: upper :: delta :: rest →
      nx.start.state.memory.ByteEq ((((M.write (buf + 32).toNat (gross.and mask128W).toBytes).write buf.toNat
        flip.toBytes).write 0 (U256.signextend 2 upper).toBytes).write 32 (liftBase pool + 4).toBytes) →
      net.toInt = (packed.arithmeticShiftRight 128).toInt + delta.toInt → Blanc.CL.InI 128 net.toInt →
      sget nx.start.state.world ctx.recipient slot = ((gross.and mask128W).or (net <<< 128)) →
      WorldKeeps ctx.recipient ks W nx.start.state.world → V4.tickPre pool upper.toInt ∈ V4.Proof.segPreN F m →
      Blanc.CL.LiquidityMath.addDelta (upPacked.toNat % 2^128) delta.toInt = some grossU.toNat →
      SwapInputWalk F m G nx none) : SwapInputWalk F m G nd none := by
  dsimp only [t_1b70_c26] at hs
  step_spine_all
  try norm_stack hst
  let old := packed.arithmeticShiftRight 128
  have oldRange : Blanc.CL.InI 128 old.toInt := toInt_sar128_bounds packed
  have sign : (Bytes.toU256 [15]).signextend delta = delta := by
    apply U256.toInt_inj
    rw [toInt_sx15, bmod_eq_self (k := 128) (by decide) valid.1 valid.2]
  rw [sign] at hst
  refine WithQuietPrefix.readCall (g := t_3d3a_c169) (entry := fun _ => false) (fun _ _ h _ => by cases h)
    rfl (by decide +kernel) entriesNoWorldWrite_ok (by decide +kernel) hs hc hst hm hw
    (fun _ _ body cx st mem _ => liquidity_net_add body cx st mem oldRange valid) ?_
  intro nx hs hc result hw
  obtain ⟨net, hst, hm, addition, fits⟩ := result
  dsimp only [t_1b7e_c26] at hs
  step_spine_all
  try norm_stack hst
  refine liquidity_store (F := F) (m := m) (G := G) hs hc hst hm hw allowed ?_
  intro nx run cx stack mem stored keeps pre loc ahead boundary
  have hash : SpineHist (NodeOb.hashedBefore (V4.tickPre pool upper.toInt)) [] nx := by
    have hs := run
    have hc := cx
    have hst := stack
    have hm := mem
    apply SpineSegH.spineHist (Q := fun _ _ => False)
    step_h_nom_all
    refine cpsH_mstore_opaque hs hc hst hm fun nx m1 hs hc hst hm _ => ?_
    step_h_nom_all
    refine cpsH_mstore_opaque hs hc hst hm fun nx m2 hs hc hst hm _ => ?_
    step_h_nom_all
    refine cpsH_mstore_opaque hs hc hst hm fun nx m3 hs hc hst hm first => ?_
    step_h_nom_all
    refine cpsH_mstore_opaque hs hc hst hm fun nx m4 hs hc hst hm second => ?_
    step_h_nom_all
    apply cpsH_keccak256 hs hc hst hm
    intro nx hs hc hst hm
    apply SpineSegH.hashedBefore_of_mem
    rw [scratch_pair_bytes first second]
    apply List.mem_singleton.mpr
    have signed : (Bytes.toU256 [2]).signextend upper = wordOfInt upper.toInt := by
      conv_lhs => rw [eq_wordOfInt (x := upper) rfl]
      exact signextend_two_wordOfInt upperLo upperHi
    rw [← tickPreAt_liftBase, tickPreAt, mapPre, wordOf_toNat, signed]
  have seen := observedHash_mem_segment hash (pre.suffix.subset (spine_self_mem nx)) ahead boundary
  refine (?_ : SwapInputWalk F m G nx none) pre loc ahead boundary
  have hs := run
  have hc := cx
  have hst := stack
  have hm := mem
  generalize hw : nx.start.state.world = W1 at stored keeps
  step_spine_all
  try norm_stack hst
  let N := (((M.write (buf + 32).toNat (gross.and mask128W).toBytes).write buf.toNat
    flip.toBytes).write 0 (U256.signextend 2 upper).toBytes).write 32 (liftBase pool + 4).toBytes
  have digest : keccakBytes (N.read 0 64).1 = liquidityTickKey pool upper := by
    have signed : U256.signextend 2 upper = wordOfInt upper.toInt := by
      conv_lhs => rw [eq_wordOfInt (x := upper) rfl]
      exact signextend_two_wordOfInt upperLo upperHi
    rw [show (N.read 0 64).1 = (U256.signextend 2 upper).toBytes ++ (liftBase pool + 4).toBytes from
      scratch_pair_bytes (Memory.ByteEq.refl _) (Memory.ByteEq.refl _)]
    unfold liquidityTickKey
    rw [← tickPreAt_liftBase, tickPreAt, mapPre, wordOf_toNat, signed]
  change Memory.ByteEq _ N at hm
  change _ = _ :: (sget W1 ctx.recipient (keccakBytes (N.read 0 64).1)).and mask128W ::
    (Bytes.toU256 [15]).signextend delta :: _ :: (sget W1 ctx.recipient (keccakBytes (N.read 0 64).1)).and mask128W ::
    keccakBytes (N.read 0 64).1 :: sget W1 ctx.recipient (keccakBytes (N.read 0 64).1) :: _ at hst
  rw [digest, sign] at hst
  refine WithQuietPrefix.readCall (g := t_456e_c161) (entry := fun _ => false) (fun _ _ h _ => by cases h)
    rfl (by decide +kernel) entriesNoWorldWrite_ok (by decide +kernel) hs hc hst hm hw
    (fun _ _ run cx st mem _ => (c161_spec (P := fun _ => True) run cx st mem).2 _ rfl) ?_
  intro nx' run' cx' data world'
  obtain ⟨grossU, add, stack', mem'⟩ := data
  subst world'
  refine k nx' net grossU run' cx' ?_ mem' addition fits ?_ ?_ seen ?_
  · exact stack'
  · exact stored
  · exact keeps
  · rwa [toNat_and_mask128, Nat.mod_mod, bmod_eq_self (k := 128) (by decide) valid.1 valid.2] at add

/-- The lower tick's flip flag: one exactly when the gross liquidity crosses zero. -/
def liquidityFlipWord (before after : U256) : U256 :=
  (((after.and mask128W).eqCheck 0).eqCheck ((before.and mask128W).eqCheck 0)).eqCheck 0

/-- After the packed lower-tick store, the deployed code reads the upper tick from the
written world and computes its checked gross liquidity; the lower tick's flip flag and gross
result sit in the temporary record at `0x280`. -/
structure UpperTickGrossAt (F nd : Frame.Run.Node) (pool : V4.PoolKey) (p : ModifyLiquidityParams)
    (gross net grossU off len : U256) : Prop where
  lower : LowerTickWriteAt F nd pool p gross net
  run : SFunc.RunSpine cert nd t_1bbc_c26 none
  add : Blanc.CL.LiquidityMath.addDelta (V4.tickInfo nd.start.state.world pool p.tickUpper.toInt).liquidityGross
    p.liquidityDelta.toInt = some grossU.toNat
  amountFits : Blanc.CL.InI 128 p.liquidityDelta.toInt
  length : len.toNat < 2^64
  stack : let slot := keccakBytes (V4.tickPre pool p.tickUpper.toInt)
          let packed := sget nd.start.state.world V4.manager slot
          nd.start.state.stack = [grossU, packed.and mask128W, slot, packed, 0, Nat.toU256 0x140,
            keccakBytes pool.idPre, Nat.toU256 0x280, off, len, p.tickUpper, p.liquidityDelta, p.tickLower,
            Nat.toU256 0xa0, Nat.toU256 0x1c0, Nat.toU256 0x5a6bcfda]
  flipLower : nd.start.state.memory.wordAt 0x280 = liquidityFlipWord
    (sget F.start.state.world V4.manager (keccakBytes (V4.tickPre pool p.tickLower.toInt))) gross
  grossLower : nd.start.state.memory.wordAt 0x2a0 = gross.and mask128W
  positionMemory : ∃ keyMem, SwapInputKey F.start.context.calldata keyMem ∧ nd.start.state.memory.AgreeOn 0x80 0x280
    (positionInputMemory (liquidityPoolMemory keyMem F.start.context.calldata) (Nat.toU256 0x1c0) F.start.context.caller
      p.tickLower p.tickUpper p.liquidityDelta (calldataWord F.start.context.calldata 100) p.salt)
  free : nd.start.state.memory.wordAt 0x40 = Nat.toU256 0x300

/-- The nonzero path writes the checked lower tick, observes the upper tick's preimage before the
boundary, and computes the upper tick's checked gross liquidity in the written world. -/
theorem manager_modifyLiquidity_upper_gross {F m : Frame.Run.Node}
    (frame : V4.Proof.ManagerFrame F) (finish : Frame.rawFinished F.exit = true) (sized : V4.Proof.FrameSized F)
    (entry : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda)
    (member : m ∈ Frame.Run.spine F.run) (bound : (IsCallNode m || IsFinishNode m) = true)
    (skip : (V4.Proof.frameKey F).hooks = F.start.context.caller ∨ (calldataWord F.start.context.calldata 132).and
      (liquidityBeforeFlag (liquidityInputParams F.start.context.calldata).liquidityDelta) = 0)
    (change : (liquidityInputParams F.start.context.calldata).liquidityDelta ≠ 0) :
    let key := V4.Proof.frameKey F
    let p := liquidityInputParams F.start.context.calldata
    V4.tickPre key p.tickLower.toInt ∈ V4.Proof.segPreN F m ∧ V4.tickPre key p.tickUpper.toInt ∈ V4.Proof.segPreN F m ∧
      ∃ nx gross net grossU off len, UpperTickGrossAt F nx key p gross net grossU off len := by
  intro key p
  obtain ⟨observed, nd, gross, off, len, atGross⟩ := manager_modifyLiquidity_lower_gross frame finish sized entry member bound skip change
  refine ⟨observed, ?_⟩
  obtain ⟨_, _, _, _, low, order, high, _⟩ := manager_modifyLiquidity_position_withoutBefore frame finish sized entry member bound skip
  change -(887272 : Int) ≤ p.tickLower.toInt at low
  change p.tickLower.toInt < p.tickUpper.toInt at order
  change p.tickUpper.toInt ≤ 887272 at high
  let G := V4.tickPre key p.tickUpper.toInt ∈ V4.Proof.segPreN F m ∧
    ∃ nx gross net grossU off len, UpperTickGrossAt F nx key p gross net grossU off len
  have hs := atGross.run
  have hc := atGross.context
  have hst := atGross.stack
  have hw := atGross.world
  have hm := Memory.ByteEq.refl nd.start.state.memory
  let slot := liquidityTickKey key p.tickLower
  let packed := sget F.start.state.world V4.manager slot
  let input := [0, Nat.toU256 0x140, keccakBytes key.idPre, Nat.toU256 0x280, off, len, p.tickUpper,
    p.liquidityDelta, p.tickLower, Nat.toU256 0xa0, Nat.toU256 0x1c0, Nat.toU256 0x5a6bcfda]
  change _ = gross :: mask128W :: packed :: _ :: slot :: packed.and mask128W :: p.tickLower :: (liftBase key + 4) :: input at hst
  let ks := [slot, slot + 1, slot + 2]
  let flip := (((gross.and mask128W).eqCheck 0).eqCheck ((packed.and mask128W).eqCheck 0)).eqCheck 0
  let args := packed :: Bytes.toU256 [0x1b,0x7e] :: slot :: gross.and mask128W :: flip :: (liftBase key + 4) :: input
  have manager := eq_of_beq frame.runsAs
  have oldNet : (packed.arithmeticShiftRight 128).toInt = (V4.tickInfo F.start.state.world key p.tickLower.toInt).liquidityNet :=
    liquidityTick_net F.start.state.world key p.tickLower
  have writeAt {n : Frame.Run.Node} {x : U256} {W : World}
      (hs : SFunc.RunSpine cert n t_1b70_c26 none) (hc : n.start.context = F.start.context)
      (hst : n.start.state.stack = x :: args) (hm : n.start.state.memory.ByteEq nd.start.state.memory)
      (hw : n.start.state.world = W) (prior : WorldKeeps V4.manager ks F.start.state.world W)
      (outside : LowerOutsideAt key p F.start.state.world W) :
      SwapInputWalk F m G n none := by
    refine lowerTick_net_store (pool := key) hs hc hst hm hw (by omega) (by omega) atGross.amountFits
      (ks := [slot]) (List.mem_singleton_self _) ?_
    intro nx net grossU run cx upSlot upPacked stack mem netSum netFits word footprint upperHash add pre _ _ _
    dsimp only [upPacked, upSlot] at stack add
    rw [manager] at word footprint stack add
    rw [oldNet] at netSum
    rw [liquidityTick_gross] at add
    obtain ⟨keyMem, decoded, kept⟩ := atGross.positionMemory
    rw [show (Nat.toU256 640 + 32).toNat = 0x2a0 by decide, show (Nat.toU256 640).toNat = 0x280 by decide] at mem
    have nearby := Memory.agreeOn_of_byteEq (lo := 0x280) (hi := 0x2c0) mem
    refine ⟨upperHash, nx, gross, net, grossU, off, len,
      ⟨⟨pre, cx, atGross.add, netSum, netFits, word,
        liquidityKeeps_trans prior (footprint.widen (fun j h => by
          rw [List.mem_singleton.mp h]; exact List.mem_cons_self ..)), outside.keep footprint⟩, run, add,
        atGross.amountFits, atGross.length, stack, ?_, ?_, ⟨keyMem, decoded, ?_⟩, ?_⟩⟩
    · rw [Memory.wordAt_eq_of_agreeOn_off nearby (by decide) (by decide)]
      iterate 2 rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by rw [U256.length_toBytes]; decide))]
      exact Memory.wordAt_write_self _ _ _
    · rw [Memory.wordAt_eq_of_agreeOn_off nearby (by decide) (by decide)]
      iterate 2 rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by rw [U256.length_toBytes]; decide))]
      rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by rw [U256.length_toBytes]))]
      exact Memory.wordAt_write_self _ _ _
    · refine Memory.agreeOn_of_byteEq_left mem (Memory.AgreeOn.trans (Memory.agreeOn_write_of_lt _ _ _ 32 _
        (by rw [U256.length_toBytes]; decide)) ?_)
      refine (Memory.agreeOn_write_of_lt _ _ _ 0 _ (by rw [U256.length_toBytes]; decide)).trans ?_
      refine (Memory.agreeOn_write_of_ge _ _ _ _ _ (by decide)).trans ?_
      refine (Memory.agreeOn_write_of_ge _ _ _ _ _ (by decide)).trans ?_
      exact kept
    · rw [Memory.wordAt_eq_of_byteEq mem]
      rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by rw [U256.length_toBytes])),
        Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by rw [U256.length_toBytes]; decide))]
      iterate 2 rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by decide))]
      exact atGross.free
  have joinAt {n : Frame.Run.Node} {W : World}
      (hs : SFunc.RunSpine cert n t_1dff_c30 none) (hc : n.start.context = F.start.context)
      (hst : n.start.state.stack = args) (hm : n.start.state.memory.ByteEq nd.start.state.memory)
      (hw : n.start.state.world = W) (prior : WorldKeeps V4.manager ks F.start.state.world W)
      (outside : LowerOutsideAt key p F.start.state.world W) :
      SwapInputWalk F m G n none := by
    dsimp only [t_1dff_c30] at hs
    step_spine_all
    exact cpsStep_jump (f := t_1b70_c26) rfl hs hc hst hm hw
      (fun _ r c s mem w => writeAt r c s mem w prior outside)
  have base : nd.start.state.memory.wordAt 0x80 = liftBase key := by
    obtain ⟨keyMem, _, kept⟩ := atGross.positionMemory
    rw [Memory.wordAt_eq_of_agreeOn_off kept (by decide) (by decide)]
    unfold positionInputMemory
    iterate 6 rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by decide))]
    rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by rw [U256.length_toBytes]; decide))]
    exact Memory.wordAt_write_self _ _ _
  have tickWord : ((Bytes.toU256 [2]).signextend ((F.start.state.world.state.get V4.manager).storage.get
      (liftBase key) >>> (Bytes.toU256 [160]).toNat)).toInt = V4.tick F.start.state.world key := by
    rw [tick_eq]
    rfl
  have unmoved (c : ¬ ((packed.and mask128W = 0) ∧ p.tickLower.toInt ≤ V4.tick F.start.state.world key)) :
      LowerOutsideAt key p F.start.state.world F.start.state.world :=
    ⟨fun h => absurd h c, fun _ => ⟨rfl, rfl⟩⟩
  have go : SwapInputWalk F m G nd none := by
    dsimp only [t_1b61_c16] at hs
    step_spine_all
    try norm_stack hst
    apply cpsStep_branch hs hc hst hm hw
    · intro nx noInit hs hc hst hm hw
      exact writeAt hs hc hst hm hw (.refl ..) (unmoved fun h => U256.eqCheck_eq_zero_iff.mp noInit h.1)
    · intro nx init hs hc hst hm hw
      have empty : packed.and mask128W = 0 := U256.eqCheck_ne_zero_iff.mp init
      dsimp only [t_1dee_c16] at hs
      step_spine_all
      apply cpsStep_branch hs hc hst hm hw
      · intro nx above hs hc hst hm hw
        refine joinAt hs hc hst hm hw (.refl ..) (unmoved fun h => ?_)
        rw [manager, show (Bytes.toU256 [128]).toNat = 0x80 by decide, base] at above
        have lt := U256.sltCheck_ne_zero_iff.mp (U256.eqCheck_eq_zero_iff.mp above)
        rw [tickWord] at lt
        exact absurd h.2 (Int.not_le.mpr lt)
      · intro nx below hs hc hst hm hw
        have notLt : ¬ V4.tick F.start.state.world key < p.tickLower.toInt := by
          rw [manager, show (Bytes.toU256 [128]).toNat = 0x80 by decide, base] at below
          rw [← tickWord]
          exact fun h => (U256.sltCheck_ne_zero_iff.mpr h) (U256.eqCheck_ne_zero_iff.mp below)
        dsimp only [t_1e05_c16] at hs
        step_spine_all
        rw [show (Bytes.toU256 [128]).toNat = 0x80 by decide, base, show Bytes.toU256 [1] = (1 : U256) by decide] at hst
        refine liquidity_store (ks := [slot + 1]) hs hc hst hm hw (List.mem_singleton_self _) ?_
        intro nx hs hc hst hm first keepsA
        generalize hwa : nx.start.state.world = Wa at first keepsA
        have hw := hwa
        step_spine_all
        rw [show (Bytes.toU256 [128]).toNat = 0x80 by decide, base, show Bytes.toU256 [2] = (2 : U256) by decide] at hst
        refine liquidity_store (ks := [slot + 2]) hs hc hst hm hw (List.mem_singleton_self _) ?_
        intro nx hs hc hst hm second keepsB
        generalize hwb : nx.start.state.world = Wb at second keepsB
        have hw := hwb
        step_spine_all
        rw [manager] at first second keepsA keepsB
        obtain ⟨_, _, ne12⟩ := liquidity_slot_ne slot
        have prior : WorldKeeps V4.manager ks F.start.state.world Wb :=
          liquidityKeeps_trans
            (keepsA.widen fun j h => by
              rw [List.mem_singleton.mp h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
            (keepsB.widen fun j h => by
              rw [List.mem_singleton.mp h]
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
        have outside : LowerOutsideAt key p F.start.state.world Wb :=
          ⟨fun _ => ⟨(keepsB.storage _ (fun h => ne12 (List.mem_singleton.mp h))).trans first,
              fun hne => second.trans (keepsA.storage _ (fun h => hne (List.mem_singleton.mp h).symm))⟩,
            fun c => absurd ⟨empty, Int.not_lt.mp notLt⟩ c⟩
        exact cpsStep_jump (f := t_1dff_c30) rfl hs hc hst hm hw
          (fun _ r c s mem w => joinAt r c s mem w prior outside)
  exact go atGross.path atGross.path.suffix (atGross.path.boundary member bound) bound

/-- The nonzero path writes the checked lower tick and observes the upper tick's preimage before the boundary. -/
theorem manager_modifyLiquidity_nonzero_ticks {F m : Frame.Run.Node}
    (frame : V4.Proof.ManagerFrame F) (finish : Frame.rawFinished F.exit = true) (sized : V4.Proof.FrameSized F)
    (entry : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda)
    (member : m ∈ Frame.Run.spine F.run) (bound : (IsCallNode m || IsFinishNode m) = true)
    (skip : (V4.Proof.frameKey F).hooks = F.start.context.caller ∨ (calldataWord F.start.context.calldata 132).and
      (liquidityBeforeFlag (liquidityInputParams F.start.context.calldata).liquidityDelta) = 0)
    (change : (liquidityInputParams F.start.context.calldata).liquidityDelta ≠ 0) :
    let key := V4.Proof.frameKey F
    let p := liquidityInputParams F.start.context.calldata
    V4.tickPre key p.tickLower.toInt ∈ V4.Proof.segPreN F m ∧ V4.tickPre key p.tickUpper.toInt ∈ V4.Proof.segPreN F m ∧
      ∃ nx gross net, LowerTickWriteAt F nx key p gross net := by
  obtain ⟨lower, upper, nx, gross, net, _, _, _, atU⟩ :=
    manager_modifyLiquidity_upper_gross frame finish sized entry member bound skip change
  exact ⟨lower, upper, nx, gross, net, atU.lower⟩

/-- A public nonzero update writes the packed lower tick with the checked gross and net liquidity. -/
theorem manager_modifyLiquidity_lower_write {F m : Frame.Run.Node}
    (frame : V4.Proof.ManagerFrame F) (finish : Frame.rawFinished F.exit = true) (sized : V4.Proof.FrameSized F)
    (entry : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda)
    (member : m ∈ Frame.Run.spine F.run) (bound : (IsCallNode m || IsFinishNode m) = true)
    (skip : (V4.Proof.frameKey F).hooks = F.start.context.caller ∨ (calldataWord F.start.context.calldata 132).and
      (liquidityBeforeFlag (liquidityInputParams F.start.context.calldata).liquidityDelta) = 0)
    (change : (liquidityInputParams F.start.context.calldata).liquidityDelta ≠ 0) :
    let key := V4.Proof.frameKey F
    let p := liquidityInputParams F.start.context.calldata
    V4.tickPre key p.tickLower.toInt ∈ V4.Proof.segPreN F m ∧ ∃ nx gross net, LowerTickWriteAt F nx key p gross net := by
  obtain ⟨lower, _, written⟩ := manager_modifyLiquidity_nonzero_ticks frame finish sized entry member bound skip change
  exact ⟨lower, written⟩

/-- The public position body observes both tick preimages for every liquidity delta. -/
theorem manager_modifyLiquidity_tick_preimages {F m : Frame.Run.Node}
    (frame : V4.Proof.ManagerFrame F) (finish : Frame.rawFinished F.exit = true) (sized : V4.Proof.FrameSized F)
    (entry : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda)
    (member : m ∈ Frame.Run.spine F.run) (bound : (IsCallNode m || IsFinishNode m) = true)
    (skip : (V4.Proof.frameKey F).hooks = F.start.context.caller ∨ (calldataWord F.start.context.calldata 132).and
      (liquidityBeforeFlag (liquidityInputParams F.start.context.calldata).liquidityDelta) = 0) :
    let key := V4.Proof.frameKey F
    let p := liquidityInputParams F.start.context.calldata
    V4.tickPre key p.tickLower.toInt ∈ V4.Proof.segPreN F m ∧
      V4.tickPre key p.tickUpper.toInt ∈ V4.Proof.segPreN F m := by
  by_cases zero : (liquidityInputParams F.start.context.calldata).liquidityDelta = 0
  · obtain ⟨_, _, lower, upper, _⟩ := manager_modifyLiquidity_tick_lookup frame finish sized entry member bound skip
    exact ⟨lower, upper zero⟩
  · obtain ⟨lower, upper, _⟩ := manager_modifyLiquidity_nonzero_ticks frame finish sized entry member bound skip zero
    exact ⟨lower, upper⟩

end Blanc.Lift.UniswapV4.PoolManager

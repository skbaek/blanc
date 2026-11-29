import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityInside

/-!
# The deployed `modifyLiquidity` position record

From the position record node `t_16aa_c18` (after the fee growth inside the range): the
deployed code packs `Position.calculatePositionKey` at the free pointer, hashes it with the
pool's position mapping slot, reads the position's liquidity, and either rejects a zero change
on an empty position or writes the checked liquidity update, up to the fee-owed computation at
`t_173e_c19`.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits Blanc.Chain

/-- The high 128 bits of a word, kept by the packed position-liquidity store. -/
abbrev highMask128W : U256 :=
  Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The position liquidity step from `W` to `W'` at `slot`: a zero change needs a nonempty
position and moves nothing; a nonzero change stores the checked `addDelta` result in the low
128 bits of the position word, keeping everything else. `liq` is the new liquidity; the code
continues with the old one on the stack. -/
def PositionLiquidityAt (a : Address) (slot d liq : U256) (W W' : World) : Prop :=
  let old := sget W a slot
  (d = 0 → old.and mask128W ≠ 0 ∧ liq = old.and mask128W ∧ W' = W) ∧
  (d ≠ 0 → Blanc.CL.LiquidityMath.addDelta (old.toNat % 2 ^ 128) d.toInt = some liq.toNat ∧
    sget W' a slot = (old.and highMask128W).or (liq.and mask128W) ∧ WorldKeeps a [slot] W W')

/-- The position record node hashes the packed position key and the position's mapping pair
before any later call or finish. -/
theorem liquidity_position_hash {nd : Frame.Run.Node} {ctx : CallContext} {M : Memory}
    {d pid off len up in0 lo in1 base salt : U256} {owner : Address} {P : Bytes}
    (hs : SFunc.RunSpine cert nd t_16aa_c18 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = [Nat.toU256 0x1c0, d, 0, Nat.toU256 0x140, pid, Nat.toU256 0x280, off, len, up,
        in0, lo, Nat.toU256 0xa0, in1, Nat.toU256 0x5a6bcfda])
    (hm : nd.start.state.memory.ByteEq M)
    (free : M.wordAt 0x40 = Nat.toU256 0x300) (hb : M.wordAt 0x80 = base)
    (ho : M.wordAt 0x1c0 = owner.toU256) (hsalt : M.wordAt 0x260 = salt)
    (which : P = positionKeyBytes owner lo up salt ∨
      P = (positionKey owner lo up salt).toBytes ++ (base + 6).toBytes) :
    SpineHist (NodeOb.hashedBefore P) [] nd := by
  apply SpineSegH.spineHist (Q := fun _ _ => False)
  dsimp only [t_16aa_c18] at hs
  step_h_all
  clear hs
  apply SpineSegH.hashedBefore_of_mem
  have hand_mask160 : ∀ a : U256,
      a.and (Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]) = a &&& Nat.toU256 (2 ^ 160 - 1) := by
    intro a
    rw [show Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] = Nat.toU256 (2 ^ 160 - 1) by decide]
    rfl
  rw [show (Bytes.toU256 [64]).toNat = 0x40 by decide, free,
    show (Nat.toU256 448 + Bytes.toU256 [160]).toNat = 0x260 by decide, hsalt,
    show (Nat.toU256 448).toNat = 0x1c0 by decide, ho, hand_mask160,
    show (Nat.toU256 0x300 + Bytes.toU256 [38]).toNat = 0x300 + 0x26 by decide,
    show (Nat.toU256 0x300 + Bytes.toU256 [6]).toNat = 0x300 + 0x06 by decide,
    show (Nat.toU256 0x300 + Bytes.toU256 [3]).toNat = 0x300 + 0x03 by decide,
    show (Nat.toU256 0x300 + Bytes.toU256 [12]).toNat = 0x300 + 0x0c by decide,
    show (Nat.toU256 0x300).toNat = 0x300 by decide,
    show (Bytes.toU256 [58]).toNat = 0x3a by decide, Memory.read_positionKeyBytes_eq]
  rw [show (Bytes.toU256 []).toNat = 0 by decide, show (Bytes.toU256 [32]).toNat = 32 by decide,
    show (Bytes.toU256 [128]).toNat = 128 by decide]
  rcases which with rfl | rfl
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
  · refine List.mem_append_right _ (List.mem_singleton.mpr ?_)
    symm
    apply Memory.read_two_words_eq
    · rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by decide)), Memory.wordAt_write_self]
      rfl
    · rw [Memory.wordAt_write_self, Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by rw [U256.length_toBytes]; decide))]
      iterate 7 rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by decide))]
      rw [hb]
      rfl

/-- From the position record node to the fee-owed computation: the position key and slot, the
liquidity read, the zero-change rejection, and the checked liquidity store. -/
theorem liquidity_position_walk {F m nd : Frame.Run.Node} {G : Prop} {ctx : CallContext} {W : World} {M : Memory}
    {d pid off len up in0 lo in1 base salt : U256} {owner : Address}
    (hs : SFunc.RunSpine cert nd t_16aa_c18 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = [Nat.toU256 0x1c0, d, 0, Nat.toU256 0x140, pid, Nat.toU256 0x280, off, len, up,
        in0, lo, Nat.toU256 0xa0, in1, Nat.toU256 0x5a6bcfda])
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (free : M.wordAt 0x40 = Nat.toU256 0x300) (hb : M.wordAt 0x80 = base)
    (ho : M.wordAt 0x1c0 = owner.toU256) (hsalt : M.wordAt 0x260 = salt) (valid : Blanc.CL.InI 128 d.toInt)
    (k : ∀ nx liq, SFunc.RunSpine cert nx t_173e_c19 none → nx.start.context = ctx →
      nx.start.state.stack = [(sget W ctx.recipient (positionSlot base owner lo up salt)).and mask128W, in1, positionSlot base owner lo up salt, Bytes.toU256 [0x17, 0x69],
        Bytes.toU256 [0x17, 0x6f], in0, up, d, 0, Nat.toU256 0x140, pid, Nat.toU256 0x280, off, len,
        Bytes.toU256 [0x18, 0x4e], Bytes.toU256 [0x18, 0x60], lo, Nat.toU256 0xa0, Bytes.toU256 [0x40],
        Nat.toU256 0x5a6bcfda] →
      nx.start.state.memory.AgreeOn 0x40 0x300 M →
      PositionLiquidityAt ctx.recipient (positionSlot base owner lo up salt) d liq W nx.start.state.world →
      HashedOnPrefix F (positionKeyBytes owner lo up salt) →
      HashedOnPrefix F ((positionKey owner lo up salt).toBytes ++ (base + 6).toBytes) →
      SwapInputWalk F m G nx none) :
    SwapInputWalk F m G nd none := by
  intro pre
  have keyHashed : HashedOnPrefix F (positionKeyBytes owner lo up salt) :=
    ⟨nd, pre, liquidity_position_hash hs hc hst hm free hb ho hsalt (.inl rfl)⟩
  have slotHashed : HashedOnPrefix F ((positionKey owner lo up salt).toBytes ++ (base + 6).toBytes) :=
    ⟨nd, pre, liquidity_position_hash hs hc hst hm free hb ho hsalt (.inr rfl)⟩
  revert pre
  change SwapInputWalk F m G nd none
  have sign : (Bytes.toU256 [15]).signextend d = d := by
    apply U256.toInt_inj
    rw [toInt_sx15, bmod_eq_self (k := 128) (by decide) valid.1 valid.2]
  have hand_mask160 : ∀ a : U256,
      a.and (Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]) = a &&& Nat.toU256 (2 ^ 160 - 1) := by
    intro a
    rw [show Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] = Nat.toU256 (2 ^ 160 - 1) by decide]
    rfl
  dsimp only [t_16aa_c18] at hs
  iterate 15 step_spine
  rw [show (Bytes.toU256 [64]).toNat = 0x40 by decide, free, show (Nat.toU256 448 + Bytes.toU256 [160]).toNat = 0x260 by decide,
    hsalt, show (Nat.toU256 448).toNat = 0x1c0 by decide, ho, hand_mask160] at hst
  iterate 14 step_spine
  rw [show (Nat.toU256 0x300 + Bytes.toU256 [38]).toNat = 0x300 + 0x26 by decide,
    show (Nat.toU256 0x300 + Bytes.toU256 [6]).toNat = 0x300 + 0x06 by decide,
    show (Nat.toU256 0x300 + Bytes.toU256 [3]).toNat = 0x300 + 0x03 by decide,
    show (Nat.toU256 0x300).toNat = 0x300 by decide] at hm
  norm_stack hst
  obtain ⟨N, hm, hN⟩ := memory_byteEq_exists hm
  have key : keccakBytes (N.read (Nat.toU256 0x300 + Bytes.toU256 [12]).toNat (Bytes.toU256 [58]).toNat).1 =
      positionKey owner lo up salt := by
    rw [hN, show (Nat.toU256 0x300 + Bytes.toU256 [12]).toNat = 0x300 + 0x0c by decide,
      show (Bytes.toU256 [58]).toNat = 0x3a by decide, Memory.read_positionKeyBytes_eq, positionKey]
  have nBase : N.wordAt 0x80 = base := by
    rw [hN]
    iterate 4 rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by decide))]
    exact hb
  iterate 6 step_spine
  rw [key] at hst
  iterate 14 step_spine
  obtain ⟨N2, hm, hN2⟩ := memory_byteEq_exists hm
  have n2Base : N2.wordAt (Bytes.toU256 [128]).toNat = base := by
    rw [hN2, show (Bytes.toU256 [128]).toNat = 0x80 by decide,
      Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by rw [U256.length_toBytes]; decide))]
    iterate 3 rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by decide))]
    exact nBase
  have n2Key : N2.wordAt 0 = positionKey owner lo up salt := by
    rw [hN2, show (Bytes.toU256 []).toNat = 0 by decide]
    exact Memory.wordAt_write_self _ _ _
  iterate 6 step_spine
  rw [n2Base] at hm
  obtain ⟨N3, hm, hN3⟩ := memory_byteEq_exists hm
  have slot : keccakBytes (N3.read (Bytes.toU256 []).toNat (Bytes.toU256 [64]).toNat).1 =
      positionSlot base owner lo up salt := by
    rw [positionSlot, show (Bytes.toU256 []).toNat = 0 by decide, show (Bytes.toU256 [64]).toNat = 64 by decide]
    refine congrArg keccakBytes (Memory.read_two_words_eq _ 0 ?_ ?_)
    · rw [hN3, show (Bytes.toU256 [32]).toNat = 32 by decide,
        Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by decide)), n2Key]
    · rw [hN3, show (Bytes.toU256 [32]).toNat = 0 + 32 by decide, Memory.wordAt_write_self]
      rfl
  iterate 3 step_spine
  rw [slot] at hst
  have agree : N3.AgreeOn 0x40 0x300 M := by
    rw [hN3]
    refine (Memory.agreeOn_write_of_lt _ _ _ _ _ (by rw [U256.length_toBytes]; decide)).trans ?_
    rw [hN2]
    refine (Memory.agreeOn_write_of_lt _ _ _ _ _ (by rw [U256.length_toBytes]; decide)).trans ?_
    iterate 3 refine (Memory.agreeOn_write_of_ge _ _ _ _ _ (by decide)).trans ?_
    rw [hN]
    iterate 3 refine (Memory.agreeOn_write_of_ge _ _ _ _ _ (by decide)).trans ?_
    exact Memory.agreeOn_write_of_ge _ _ _ _ _ (by decide)
  step_spine_all
  apply cpsStep_branch hs hc hst hm hw
  · intro nx noChange hs hc hst hm hw
    dsimp only [t_1726_c18] at hs
    step_spine_all
    refine cpsStep_branch hs hc hst hm hw ?_ ?_
    · intro nx live hs hc hst hm hw
      dsimp only [t_172c_c18] at hs
      iterate 9 step_spine
      norm_stack hst
      have zero : d = 0 := by
        have h := U256.eqCheck_eq_zero_iff.mp noChange
        rw [sign] at h
        exact U256.eqCheck_ne_zero_iff.mp (Ne.symm h)
      refine k nx _ hs hc hst (Memory.agreeOn_of_byteEq_left hm agree) ⟨fun _ => ⟨?_, rfl, hw⟩, fun ne => absurd zero ne⟩
        keyHashed slotHashed
      exact U256.eqCheck_eq_zero_iff.mp live
    · intro nx _ hs _ _ _ _
      exact swapInput_reject hs (by decide +kernel)
  · intro nx change hs hc hst hm hw
    dsimp only [t_1a72_c18] at hs
    step_spine_all
    rw [sign] at hst
    refine WithQuietPrefix.readCall (g := t_456e_c161) (entry := fun _ => false) (fun _ _ h _ => by cases h)
      rfl (by decide +kernel) entriesNoWorldWrite_ok (by decide +kernel) hs hc hst hm hw
      (fun _ _ run cx st mem _ => (c161_spec (P := fun _ => True) run cx st mem).2 _ rfl) ?_
    intro nx hs hc data hw
    obtain ⟨liq, add, hst, hm⟩ := data
    dsimp only [t_1aa2_c18] at hs
    step_spine_all
    have nonzero : d ≠ 0 := by
      intro zero
      apply change
      rw [sign, zero]
      decide
    rw [toNat_and_mask128, Nat.mod_mod, bmod_eq_self (k := 128) (by decide) valid.1 valid.2] at add
    refine liquidity_store (ks := [positionSlot base owner lo up salt]) hs hc hst hm hw (List.mem_singleton_self _) ?_
    intro nx hs hc hst hm stored keeps
    have hw := rfl (a := nx.start.state.world)
    step_spine_all
    refine cpsStep_jump (f := t_173e_c19) rfl hs hc hst hm hw ?_
    intro n run cx st mem w
    rw [← w] at stored keeps
    norm_stack st
    exact k n liq run cx st (Memory.agreeOn_of_byteEq_left mem agree)
      ⟨fun z => absurd z nonzero, fun _ => ⟨add, stored, keeps⟩⟩ keyHashed slotHashed

/-- The position record words decoded at the shared entry: the pool storage base, the owner,
and the salt. -/
theorem InsideEntryAt.words {F nd : Frame.Run.Node} {pool : V4.PoolKey} {p : ModifyLiquidityParams} {off len : U256}
    (h : InsideEntryAt F nd pool p off len) (key : pool = V4.Proof.frameKey F) :
    nd.start.state.memory.wordAt 0x80 = liftBase pool ∧
      nd.start.state.memory.wordAt 0x1c0 = F.start.context.caller.toU256 ∧
      nd.start.state.memory.wordAt 0x260 = p.salt := by
  subst key
  obtain ⟨keyMem, _, kept⟩ := h.positionMemory
  refine ⟨?_, ?_, ?_⟩ <;> rw [Memory.wordAt_eq_of_agreeOn_off kept (by decide) (by decide)] <;> unfold positionInputMemory
  · iterate 6 rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by decide))]
    rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by rw [U256.length_toBytes]; decide))]
    exact Memory.wordAt_write_self _ _ _
  · iterate 5 rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by decide))]
    rw [show (Nat.toU256 0x1c0).toNat = 0x1c0 by decide]
    exact Memory.wordAt_write_self _ _ _
  · rw [show (Nat.toU256 0x1c0 + Bytes.toU256 [0xa0]).toNat = 0x260 by decide]
    exact Memory.wordAt_write_self _ _ _

/-- At the fee-owed computation `t_173e_c19`: from the shared entry `ne`, the fee growth inside
the range on both sides, the position slot, the old liquidity on the stack, and the position
liquidity step to `nd`'s world. -/
structure PositionRecordAt (F ne nd : Frame.Run.Node) (pool : V4.PoolKey) (p : ModifyLiquidityParams)
    (off len liq : U256) : Prop where
  entry : InsideEntryAt F ne pool p off len
  path : QuietPrefix F nd
  run : SFunc.RunSpine cert nd t_173e_c19 none
  context : nd.start.context = F.start.context
  stack : let W := ne.start.state.world
          let slot := positionSlot (liftBase pool) F.start.context.caller p.tickLower p.tickUpper p.salt
          nd.start.state.stack = [(sget W V4.manager slot).and mask128W,
            insideWord W V4.manager (liftBase pool) p.tickLower p.tickUpper (Bytes.toU256 [2]), slot,
            Bytes.toU256 [0x17, 0x69], Bytes.toU256 [0x17, 0x6f],
            insideWord W V4.manager (liftBase pool) p.tickLower p.tickUpper (Bytes.toU256 [1]), p.tickUpper,
            p.liquidityDelta, 0, Nat.toU256 0x140, keccakBytes pool.idPre, Nat.toU256 0x280, off, len,
            Bytes.toU256 [0x18, 0x4e], Bytes.toU256 [0x18, 0x60], p.tickLower, Nat.toU256 0xa0, Bytes.toU256 [0x40],
            Nat.toU256 0x5a6bcfda]
  memory : nd.start.state.memory.AgreeOn 0x40 0x300 ne.start.state.memory
  liquidity : PositionLiquidityAt V4.manager
    (positionSlot (liftBase pool) F.start.context.caller p.tickLower p.tickUpper p.salt) p.liquidityDelta liq
    ne.start.state.world nd.start.state.world
  keyHashed : HashedOnPrefix F (positionKeyBytes F.start.context.caller p.tickLower p.tickUpper p.salt)
  slotHashed : HashedOnPrefix F ((positionKey F.start.context.caller p.tickLower p.tickUpper p.salt).toBytes ++
    (liftBase pool + 6).toBytes)

/-- From the shared entry, both tick-side fee growths and the position liquidity step reach the
fee-owed computation. -/
theorem InsideEntryAt.position {F m ne : Frame.Run.Node} {pool : V4.PoolKey} {p : ModifyLiquidityParams}
    {off len : U256} (h : InsideEntryAt F ne pool p off len) (key : pool = V4.Proof.frameKey F)
    (manager : F.start.context.recipient = V4.manager) (fits : Blanc.CL.InI 128 p.liquidityDelta.toInt)
    (member : m ∈ Frame.Run.spine F.run) (bound : (IsCallNode m || IsFinishNode m) = true) :
    ∃ nd liq, PositionRecordAt F ne nd pool p off len liq := by
  obtain ⟨base, owner, salt⟩ := h.words key
  let M := ne.start.state.memory
  refine (?_ : SwapInputWalk F m _ ne none) h.path h.path.suffix (h.path.boundary member bound) bound
  refine liquidity_inside_walk h.run h.context h.stack (Memory.ByteEq.refl M) rfl base ?_
  intro nx run cx st agree w
  have word {i : Nat} (lo : 0x40 ≤ i) (hi : i + 32 ≤ 2 ^ 64) : nx.start.state.memory.wordAt i = M.wordAt i :=
    Memory.wordAt_eq_of_agreeOn_off agree lo hi
  refine liquidity_position_walk run cx st (Memory.ByteEq.refl _) rfl ((word (by decide) (by decide)).trans h.free)
    ((word (by decide) (by decide)).trans base) ((word (by decide) (by decide)).trans owner)
    ((word (by decide) (by decide)).trans salt) fits ?_
  intro nd liq run' cx' st' mem' step keyHashed slotHashed pre _ _ _
  rw [manager, w] at st' step
  exact ⟨nd, liq, h, pre, run', cx', st', mem'.trans (Memory.agreeOn_mono agree (by decide) (by decide)), step,
    keyHashed, slotHashed⟩

/-- A public liquidity change that skips the before hook reaches the fee-owed computation with
the position record read and its liquidity step taken. On a nonzero change the entry world is the
one after both tick writes and bitmap flips; on a zero change it is the original world. -/
theorem manager_modifyLiquidity_position {F m : Frame.Run.Node}
    (frame : V4.Proof.ManagerFrame F) (finish : Frame.rawFinished F.exit = true) (sized : V4.Proof.FrameSized F)
    (entry : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda)
    (member : m ∈ Frame.Run.spine F.run) (bound : (IsCallNode m || IsFinishNode m) = true)
    (skip : (V4.Proof.frameKey F).hooks = F.start.context.caller ∨ (calldataWord F.start.context.calldata 132).and
      (liquidityBeforeFlag (liquidityInputParams F.start.context.calldata).liquidityDelta) = 0) :
    let key := V4.Proof.frameKey F
    let p := liquidityInputParams F.start.context.calldata
    ∃ ne nd off len liq, PositionRecordAt F ne nd key p off len liq ∧
      (p.liquidityDelta = 0 → ne.start.state.world = F.start.state.world) ∧
      (p.liquidityDelta ≠ 0 → ∃ nU gross net grossU netU Wi W2 W3,
        TicksWrittenAt F nU ne key p gross net grossU netU off len Wi W2 W3) := by
  intro key p
  obtain ⟨_, _, _, cast, _⟩ := manager_modifyLiquidity_position_withoutBefore frame finish sized entry member bound skip
  have fits := (Blanc.CL.toInt128_some cast).2
  have manager := eq_of_beq frame.runsAs
  by_cases zero : p.liquidityDelta = 0
  · obtain ⟨ne, off, len, at0, world⟩ := manager_modifyLiquidity_zero_entry frame finish sized entry member bound skip zero
    obtain ⟨nd, liq, rec⟩ := at0.position rfl manager fits member bound
    exact ⟨ne, nd, off, len, liq, rec, fun _ => world, fun h => absurd zero h⟩
  · obtain ⟨_, _, nU, ne, gross, net, grossU, netU, off, len, Wi, W2, W3, written⟩ :=
      manager_modifyLiquidity_ticks_written frame finish sized entry member bound skip zero
    obtain ⟨nd, liq, rec⟩ := written.entry.position rfl manager fits member bound
    exact ⟨ne, nd, off, len, liq, rec, fun h => absurd h zero,
      fun _ => ⟨nU, gross, net, grossU, netU, Wi, W2, W3, written⟩⟩

end Blanc.Lift.UniswapV4.PoolManager

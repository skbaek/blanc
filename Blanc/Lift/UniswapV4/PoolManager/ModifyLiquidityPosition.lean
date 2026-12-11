import Blanc.Lift.GasWalkPriced
import Blanc.Lift.UniswapV4.PoolManager.GasModifyKit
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
    {d pid off len up in0 lo in1 base salt : U256} {owner : Address} {P : Bytes} {r : Nat}
    (hs : SFunc.RunSpine cert nd t_16aa_c18 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = [Nat.toU256 r, d, 0, Nat.toU256 0x140, pid, Nat.toU256 (r + 0xc0), off, len, up,
        in0, lo, Nat.toU256 0xa0, in1, Nat.toU256 0x5a6bcfda])
    (hm : nd.start.state.memory.ByteEq M)
    (free : M.wordAt 0x40 = Nat.toU256 (r + 0xc0 + 0x80)) (rlo : 0x1c0 ≤ r) (rfit : r + 0xc0 + 0x80 < 2 ^ 64) (hb : M.wordAt 0x80 = base)
    (ho : M.wordAt r = owner.toU256) (hsalt : M.wordAt (r + 0xa0) = salt)
    (which : P = positionKeyBytes owner lo up salt ∨
      P = (positionKey owner lo up salt).toBytes ++ (base + 6).toBytes) :
    SpineHist (NodeOb.hashedBefore P) [] nd := by
  have e0 : (Nat.toU256 (r + 0xc0 + 0x80)).toNat = r + 0xc0 + 0x80 := U256.toNat_toU256_of_lt (by omega)
  have e32 : (Nat.toU256 (r + 0xc0 + 0x80) + Bytes.toU256 [32]).toNat = r + 0xc0 + 0x80 + 32 := toU256_off (c := 32) rfl rfl (by omega)
  have e64 : (Nat.toU256 (r + 0xc0 + 0x80) + Bytes.toU256 [64]).toNat = r + 0xc0 + 0x80 + 64 := toU256_off (c := 64) rfl rfl (by omega)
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
    show (Nat.toU256 r + Bytes.toU256 [160]).toNat = r + 0xa0 from toU256_off (c := 160) rfl rfl (by omega), hsalt,
    show (Nat.toU256 r).toNat = r from U256.toNat_toU256_of_lt (by omega), ho, hand_mask160,
    show (Nat.toU256 (r + 0xc0 + 0x80) + Bytes.toU256 [38]).toNat = r + 0xc0 + 0x80 + 0x26 from toU256_off (c := 38) rfl rfl (by omega),
    show (Nat.toU256 (r + 0xc0 + 0x80) + Bytes.toU256 [6]).toNat = r + 0xc0 + 0x80 + 0x06 from toU256_off (c := 6) rfl rfl (by omega),
    show (Nat.toU256 (r + 0xc0 + 0x80) + Bytes.toU256 [3]).toNat = r + 0xc0 + 0x80 + 0x03 from toU256_off (c := 3) rfl rfl (by omega),
    show (Nat.toU256 (r + 0xc0 + 0x80) + Bytes.toU256 [12]).toNat = r + 0xc0 + 0x80 + 0x0c from toU256_off (c := 12) rfl rfl (by omega),
    show (Nat.toU256 (r + 0xc0 + 0x80)).toNat = r + 0xc0 + 0x80 from U256.toNat_toU256_of_lt (by omega),
    show (Bytes.toU256 [58]).toNat = 0x3a by decide, Memory.read_positionKeyBytes_eq]
  rw [show (Bytes.toU256 []).toNat = 0 by decide, show (Bytes.toU256 [32]).toNat = 32 by decide,
    show (Bytes.toU256 [128]).toNat = 128 by decide]
  rcases which with rfl | rfl
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
  · refine List.mem_append_right _ (List.mem_singleton.mpr ?_)
    symm
    apply Memory.read_two_words_eq
    · rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)), Memory.wordAt_write_self]
      rfl
    · rw [Memory.wordAt_write_self, Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by rw [U256.length_toBytes]; decide))]
      iterate 7 rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega))]
      rw [hb]
      rfl

/-- From the position record node to the fee-owed computation: the position key and slot, the
liquidity read, the zero-change rejection, and the checked liquidity store. -/
theorem liquidity_position_walk {F m nd : Frame.Run.Node} {G : Prop} {ctx : CallContext} {W : World} {M : Memory}
    {d pid off len up in0 lo in1 base salt : U256} {owner : Address} {r : Nat}
    (hs : SFunc.RunSpine cert nd t_16aa_c18 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = [Nat.toU256 r, d, 0, Nat.toU256 0x140, pid, Nat.toU256 (r + 0xc0), off, len, up,
        in0, lo, Nat.toU256 0xa0, in1, Nat.toU256 0x5a6bcfda])
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (free : M.wordAt 0x40 = Nat.toU256 (r + 0xc0 + 0x80)) (rlo : 0x1c0 ≤ r) (rfit : r + 0xc0 + 0x80 < 2 ^ 64) (hb : M.wordAt 0x80 = base)
    (ho : M.wordAt r = owner.toU256) (hsalt : M.wordAt (r + 0xa0) = salt) (valid : Blanc.CL.InI 128 d.toInt)
    (k : ∀ nx liq, SFunc.RunSpine cert nx t_173e_c19 none → nx.start.context = ctx →
      nx.start.state.stack = [(sget W ctx.recipient (positionSlot base owner lo up salt)).and mask128W, in1, positionSlot base owner lo up salt, Bytes.toU256 [0x17, 0x69],
        Bytes.toU256 [0x17, 0x6f], in0, up, d, 0, Nat.toU256 0x140, pid, Nat.toU256 (r + 0xc0), off, len,
        Bytes.toU256 [0x18, 0x4e], Bytes.toU256 [0x18, 0x60], lo, Nat.toU256 0xa0, Bytes.toU256 [0x40],
        Nat.toU256 0x5a6bcfda] →
      nx.start.state.memory.AgreeOn 0x40 (r + 0xc0 + 0x80) M →
      PositionLiquidityAt ctx.recipient (positionSlot base owner lo up salt) d liq W nx.start.state.world →
      HashedOnPrefix F (positionKeyBytes owner lo up salt) →
      HashedOnPrefix F ((positionKey owner lo up salt).toBytes ++ (base + 6).toBytes) →
      SwapInputWalk F m G nx none) :
    SwapInputWalk F m G nd none := by
  have e0 : (Nat.toU256 (r + 0xc0 + 0x80)).toNat = r + 0xc0 + 0x80 := U256.toNat_toU256_of_lt (by omega)
  have e32 : (Nat.toU256 (r + 0xc0 + 0x80) + Bytes.toU256 [32]).toNat = r + 0xc0 + 0x80 + 32 := toU256_off (c := 32) rfl rfl (by omega)
  have e64 : (Nat.toU256 (r + 0xc0 + 0x80) + Bytes.toU256 [64]).toNat = r + 0xc0 + 0x80 + 64 := toU256_off (c := 64) rfl rfl (by omega)
  intro pre
  have keyHashed : HashedOnPrefix F (positionKeyBytes owner lo up salt) :=
    ⟨nd, pre, liquidity_position_hash hs hc hst hm free rlo rfit hb ho hsalt (.inl rfl)⟩
  have slotHashed : HashedOnPrefix F ((positionKey owner lo up salt).toBytes ++ (base + 6).toBytes) :=
    ⟨nd, pre, liquidity_position_hash hs hc hst hm free rlo rfit hb ho hsalt (.inr rfl)⟩
  revert pre
  change SwapInputWalk F m G nd none
  have sign : (Bytes.toU256 [15]).signextend d = d := by
    apply U256.toInt_inj
    rw [toInt_sx15, bmod_eq_self (k := 128) (by omega) valid.1 valid.2]
  have hand_mask160 : ∀ a : U256,
      a.and (Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]) = a &&& Nat.toU256 (2 ^ 160 - 1) := by
    intro a
    rw [show Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] = Nat.toU256 (2 ^ 160 - 1) by decide]
    rfl
  dsimp only [t_16aa_c18] at hs
  iterate 15 step_spine
  rw [show (Bytes.toU256 [64]).toNat = 0x40 by decide, free, show (Nat.toU256 r + Bytes.toU256 [160]).toNat = r + 0xa0 from toU256_off (c := 160) rfl rfl (by omega),
    hsalt, show (Nat.toU256 r).toNat = r from U256.toNat_toU256_of_lt (by omega), ho, hand_mask160] at hst
  iterate 14 step_spine
  rw [show (Nat.toU256 (r + 0xc0 + 0x80) + Bytes.toU256 [38]).toNat = r + 0xc0 + 0x80 + 0x26 from toU256_off (c := 38) rfl rfl (by omega),
    show (Nat.toU256 (r + 0xc0 + 0x80) + Bytes.toU256 [6]).toNat = r + 0xc0 + 0x80 + 0x06 from toU256_off (c := 6) rfl rfl (by omega),
    show (Nat.toU256 (r + 0xc0 + 0x80) + Bytes.toU256 [3]).toNat = r + 0xc0 + 0x80 + 0x03 from toU256_off (c := 3) rfl rfl (by omega),
    show (Nat.toU256 (r + 0xc0 + 0x80)).toNat = r + 0xc0 + 0x80 from U256.toNat_toU256_of_lt (by omega)] at hm
  norm_stack hst
  obtain ⟨N, hm, hN⟩ := memory_byteEq_exists hm
  have key : keccakBytes (N.read (Nat.toU256 (r + 0xc0 + 0x80) + Bytes.toU256 [12]).toNat (Bytes.toU256 [58]).toNat).1 =
      positionKey owner lo up salt := by
    rw [hN, show (Nat.toU256 (r + 0xc0 + 0x80) + Bytes.toU256 [12]).toNat = r + 0xc0 + 0x80 + 0x0c from toU256_off (c := 12) rfl rfl (by omega),
      show (Bytes.toU256 [58]).toNat = 0x3a by decide, Memory.read_positionKeyBytes_eq, positionKey]
  have nBase : N.wordAt 0x80 = base := by
    rw [hN]
    iterate 4 rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega))]
    exact hb
  iterate 6 step_spine
  rw [key] at hst
  iterate 14 step_spine
  obtain ⟨N2, hm, hN2⟩ := memory_byteEq_exists hm
  have n2Base : N2.wordAt (Bytes.toU256 [128]).toNat = base := by
    rw [hN2, show (Bytes.toU256 [128]).toNat = 0x80 by decide,
      Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by rw [U256.length_toBytes]; decide))]
    iterate 3 rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega))]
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
        Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega)), n2Key]
    · rw [hN3, show (Bytes.toU256 [32]).toNat = 0 + 32 by decide, Memory.wordAt_write_self]
      rfl
  iterate 3 step_spine
  rw [slot] at hst
  have agree : N3.AgreeOn 0x40 (r + 0xc0 + 0x80) M := by
    rw [hN3]
    refine (Memory.agreeOn_write_of_lt _ _ _ _ _ (by rw [U256.length_toBytes]; decide)).trans ?_
    rw [hN2]
    refine (Memory.agreeOn_write_of_lt _ _ _ _ _ (by rw [U256.length_toBytes]; decide)).trans ?_
    iterate 3 refine (Memory.agreeOn_write_of_ge _ _ _ _ _ (by omega)).trans ?_
    rw [hN]
    iterate 3 refine (Memory.agreeOn_write_of_ge _ _ _ _ _ (by omega)).trans ?_
    exact Memory.agreeOn_write_of_ge _ _ _ _ _ (by omega)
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
    rw [toNat_and_mask128, Nat.mod_mod, bmod_eq_self (k := 128) (by omega) valid.1 valid.2] at add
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
  refine liquidity_position_walk (r := 0x1c0) run cx st (Memory.ByteEq.refl _) rfl
    ((word (by decide) (by decide)).trans h.free) (by decide) (by decide)
    ((word (by decide) (by decide)).trans base) ((word (by decide) (by decide)).trans owner)
    ((word (by decide) (by decide)).trans salt) fits ?_
  intro nd liq run' cx' st' mem' step keyHashed slotHashed pre _ _ _
  rw [manager, w] at st' step
  exact ⟨nd, liq, h, pre, run', cx', st', mem'.trans (Memory.agreeOn_mono agree (by decide) (by decide)), step,
    keyHashed, slotHashed⟩

/-- `PositionRecordAt` for a record at base `r`. -/
structure PositionRecordAtB (F ne nd : Frame.Run.Node) (pool : V4.PoolKey) (p : ModifyLiquidityParams) (r : Nat)
    (off len liq : U256) : Prop where
  entry : InsideEntryAtB F ne pool p r off len
  path : QuietPrefix F nd
  run : SFunc.RunSpine cert nd t_173e_c19 none
  context : nd.start.context = F.start.context
  stack : let W := ne.start.state.world
          let slot := positionSlot (liftBase pool) F.start.context.caller p.tickLower p.tickUpper p.salt
          nd.start.state.stack = [(sget W V4.manager slot).and mask128W,
            insideWord W V4.manager (liftBase pool) p.tickLower p.tickUpper (Bytes.toU256 [2]), slot,
            Bytes.toU256 [0x17, 0x69], Bytes.toU256 [0x17, 0x6f],
            insideWord W V4.manager (liftBase pool) p.tickLower p.tickUpper (Bytes.toU256 [1]), p.tickUpper,
            p.liquidityDelta, 0, Nat.toU256 0x140, keccakBytes pool.idPre, Nat.toU256 (r + 0xc0), off, len,
            Bytes.toU256 [0x18, 0x4e], Bytes.toU256 [0x18, 0x60], p.tickLower, Nat.toU256 0xa0, Bytes.toU256 [0x40],
            Nat.toU256 0x5a6bcfda]
  memory : nd.start.state.memory.AgreeOn 0x40 (r + 0xc0 + 0x80) ne.start.state.memory
  liquidity : PositionLiquidityAt V4.manager
    (positionSlot (liftBase pool) F.start.context.caller p.tickLower p.tickUpper p.salt) p.liquidityDelta liq
    ne.start.state.world nd.start.state.world
  keyHashed : HashedOnPrefix F (positionKeyBytes F.start.context.caller p.tickLower p.tickUpper p.salt)
  slotHashed : HashedOnPrefix F ((positionKey F.start.context.caller p.tickLower p.tickUpper p.salt).toBytes ++
    (liftBase pool + 6).toBytes)

theorem PositionRecordAtB.toOld {F ne nd : Frame.Run.Node} {pool : V4.PoolKey} {p : ModifyLiquidityParams}
    {off len liq : U256} (h : PositionRecordAtB F ne nd pool p 0x1c0 off len liq) :
    PositionRecordAt F ne nd pool p off len liq :=
  ⟨h.entry.toOld, h.path, h.run, h.context, h.stack, h.memory, h.liquidity, h.keyHashed, h.slotHashed⟩

/-- From the shared entry at a record base `r`, both tick-side fee growths and the position
liquidity step reach the fee-owed computation. -/
theorem InsideEntryAtB.position {F m ne : Frame.Run.Node} {p : ModifyLiquidityParams} {r : Nat}
    {off len : U256} (h : InsideEntryAtB F ne (V4.Proof.frameKey F) p r off len)
    (manager : F.start.context.recipient = V4.manager) (fits : Blanc.CL.InI 128 p.liquidityDelta.toInt)
    (member : m ∈ Frame.Run.spine F.run) (bound : (IsCallNode m || IsFinishNode m) = true) :
    ∃ nd liq, PositionRecordAtB F ne nd (V4.Proof.frameKey F) p r off len liq := by
  have base := h.positionMemory.base
  obtain ⟨owner, salt, _⟩ := h.positionMemory.fields
  have rlo := h.positionMemory.low
  have rfit := h.fits
  let M := ne.start.state.memory
  refine (?_ : SwapInputWalk F m _ ne none) h.path h.path.suffix (h.path.boundary member bound) bound
  refine liquidity_inside_walk h.run h.context h.stack (Memory.ByteEq.refl M) rfl base ?_
  intro nx run cx st agree w
  have word {i : Nat} (lo : 0x40 ≤ i) (hi : i + 32 ≤ 2 ^ 64) : nx.start.state.memory.wordAt i = M.wordAt i :=
    Memory.wordAt_eq_of_agreeOn_off agree lo hi
  refine liquidity_position_walk run cx st (Memory.ByteEq.refl _) rfl ((word (by decide) (by omega)).trans h.free)
    rlo rfit ((word (by decide) (by decide)).trans base) ((word (by omega) (by omega)).trans owner)
    ((word (by omega) (by omega)).trans salt) fits ?_
  intro nd liq run' cx' st' mem' step keyHashed slotHashed pre _ _ _
  rw [manager, w] at st' step
  exact ⟨nd, liq, h, pre, run', cx', st', mem'.trans (Memory.agreeOn_mono agree (by decide) (by omega)), step,
    keyHashed, slotHashed⟩

/-- From the body node at a record base `r`, the fee-owed computation with the position record read
and its liquidity step taken. On a nonzero change the entry world is the one after both tick writes
and bitmap flips; on a zero change it is the start node's world. -/
theorem LiquidityBodyAt.position {F m n0 : Frame.Run.Node} {r : Nat} {off len : U256}
    (B : LiquidityBodyAt F n0 r off len)
    (member : m ∈ Frame.Run.spine F.run) (bound : (IsCallNode m || IsFinishNode m) = true) :
    let key := V4.Proof.frameKey F
    let p := liquidityInputParams F.start.context.calldata
    ∃ ne nd liq, PositionRecordAtB F ne nd key p r off len liq ∧
      (p.liquidityDelta = 0 → ne.start.state.world = F.start.state.world) ∧
      (p.liquidityDelta ≠ 0 → ∃ nU gross net grossU netU Wi W2 W3,
        TicksWrittenAtB F nU ne key p r gross net grossU netU off len Wi W2 W3) := by
  intro key p
  have fits := (Blanc.CL.toInt128_some B.cast).2
  by_cases zero : p.liquidityDelta = 0
  · obtain ⟨ne, at0, world⟩ := B.zeroEntry member bound zero
    obtain ⟨nd, liq, rec⟩ := at0.position B.manager fits member bound
    exact ⟨ne, nd, liq, rec, fun _ => world, fun h => absurd zero h⟩
  · obtain ⟨_, nL, gross, atGross⟩ := B.lowerGross member bound zero
    obtain ⟨_, nU, net, grossU, atU⟩ := atGross.upperGross B.manager B.low B.order B.high member bound
    obtain ⟨ne, netU, Wi, W2, W3, written⟩ := atU.ticksWritten B.manager member bound
    obtain ⟨nd, liq, rec⟩ := written.entry.position B.manager fits member bound
    exact ⟨ne, nd, liq, rec, fun h => absurd h zero, fun _ => ⟨nU, gross, net, grossU, netU, Wi, W2, W3, written⟩⟩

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
  obtain ⟨_, off, len, B⟩ := manager_modifyLiquidity_body frame finish sized entry member bound skip
  obtain ⟨ne, nd, liq, rec, zero, written⟩ := B.position member bound
  refine ⟨ne, nd, off, len, liq, rec.toOld, zero, fun change => ?_⟩
  obtain ⟨nU, gross, net, grossU, netU, Wi, W2, W3, tw⟩ := written change
  exact ⟨nU, gross, net, grossU, netU, Wi, W2, W3, tw.toOld⟩

end Blanc.Lift.UniswapV4.PoolManager

namespace Blanc.Lift.UniswapV4.PoolManager.GasModify

open Jaune Blanc.Lift
open Blanc.Lift.UniswapV4.PoolManager.GasUnlock (nextAt_trie jumpAt_trie)

variable {ctx : CallContext} {P : Frame.Running → Prop} {W : World}

/-- The caller stack immediately after the position slot SLOAD at `0x1718`. -/
def positionLoadedStack (old slot up d pid tp off len in0 lo in1 : U256) : List U256 :=
  [old, mask128W, up, d, 0, 0x140, pid, tp, off, len, slot, in0, lo, 0xa0, in1, 0x5a6bcfda]

private def positionBranchStack (old slot up d pid tp off len in0 lo in1 : U256) : List U256 :=
  [in0, up, d, 0, 0x140, pid, tp, off, len, slot, old.and mask128W, lo, 0xa0, in1, 0x5a6bcfda]

/-- The fee computation uses the old masked liquidity on both branches. -/
def positionFeeStack (old slot up d pid tp off len in0 lo in1 : U256) : List U256 :=
  [old.and mask128W, in1, slot, 0x1769, 0x176f, in0, up, d, 0, 0x140, pid, tp, off, len,
    0x184e, 0x1860, lo, 0xa0, 0x40, 0x5a6bcfda]

/-- The deployed addDelta masks its old-liquidity operand and adds the sign-extended delta. -/
def positionLiquiditySum (old d : U256) : U256 :=
  ((old.and mask128W).and mask128W) + d

/-- Pack the updated low half with the existing high half of the position word. -/
def positionLiquidityStoreWord (old new : U256) : U256 :=
  (old.and highMask128W).or (new.and mask128W)

/-- **A stored liquidity word a removal fits under is not zero**: with `d` negative and the
checked sum `positionLiquiditySum old d` within 128 bits, `old ≠ 0`. -/
theorem word_ne_zero_of_neg_fits {old d : U256}
    (neg : U256.eqCheck (U256.sltCheck d 0) 0 = 0)
    (fits : positionLiquiditySum old d >>> (128 : Nat) = 0) : old ≠ 0 := by
  rintro rfl
  have hand : ((0 : U256).and mask128W).and mask128W = 0 := by decide
  have hsum : positionLiquiditySum 0 d = d := by
    unfold positionLiquiditySum
    rw [hand]
    apply U256.toNat_inj
    rw [U256.toNat_add, show (0 : U256).toNat = 0 from rfl, Nat.zero_add]
    exact Nat.lowBits_eq_of_lt (U256.toNat_lt d)
  rw [hsum] at fits
  have small : d.toNat < 2 ^ 128 := by
    have h := congrArg U256.toNat fits
    rw [U256.toNat_shiftRight, show (0 : U256).toNat = 0 from rfl, Nat.shiftRight_eq_div_pow] at h
    exact (Nat.div_eq_zero_iff_lt (by positivity)).1 h
  have slt : U256.sltCheck d 0 ≠ 0 := by
    intro hz
    rw [hz] at neg
    exact U256.eqCheck_ne_zero_iff.2 rfl neg
  have hneg := U256.sltCheck_ne_zero_iff.1 slt
  have hd : d.toInt = d.toNat := by
    unfold U256.toInt
    rw [if_pos (by omega)]
  have h0 : (0 : U256).toInt = 0 := by decide
  rw [hd, h0] at hneg
  omega

private theorem positionUpdate_branch {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {G c : Nat} {old slot up d pid tp off len in0 lo in1 : U256}
    {P : Frame.Running → Prop}
    (R : Req ctx) (h : Sh W s (positionLoadedStack old slot up d pid tp off len in0 lo in1) m G c)
    (sign : U256.signextend 0xf d = d) (gas : c + 38 ≤ G)
    (k : ∀ t, Sh W t (positionBranchStack old slot up d pid tp off len in0 lo in1) m G (c + 38) →
      Reach ⟨if d = 0 then 0x1726 else 0x1a72, ctx, t⟩ P) :
    Reach ⟨0x1719, ctx, s⟩ P := by
  have hc := R.code
  have push0 := (forks_opcodes _ R.fork).1
  refine h.bin hc (pc := 0x1719) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 14 < 1024; decide) (old.and mask128W) rfl
    (c + 3) (by omega) fun _ h3 => ?_
  refine h3.swap hc (pc := 0x171a) 9
    (S' := positionBranchStack old slot up d pid tp off len in0 lo in1)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 6) (by omega) fun _ h6 => ?_
  refine h6.dup hc (pc := 0x171b) 2 (v := d) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 15 < 1024; decide) (c + 9) (by omega) fun _ h9 => ?_
  refine h9.push hc (pc := 0x171c) [0x0f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 16 < 1024; decide) 0xf (c + 12) rfl (by omega) fun _ h12 => ?_
  refine h12.binLow hc (pc := 0x171e) (op := .signextend) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 15 < 1024; decide) d sign (c + 17) (by omega) fun _ h17 => ?_
  refine h17.un hc (pc := 0x171f) (op := .iszero) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 15 < 1024; decide) (U256.eqCheck d 0) rfl
    (c + 20) (by omega) fun _ h20 => ?_
  refine h20.push0 hc (pc := 0x1720) (by decide) (nextAt_trie (by decide +kernel)) push0
    (by omega) (by change 16 < 1024; decide) (c + 22) (by omega) fun _ h22 => ?_
  refine h22.bin hc (pc := 0x1721) (op := .eq) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 15 < 1024; decide) (U256.eqCheck 0 (U256.eqCheck d 0)) rfl
    (c + 25) (by omega) fun _ h25 => ?_
  refine h25.push hc (pc := 0x1722) [0x1a, 0x72] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 16 < 1024; decide) 0x1a72 (c + 28) rfl (by omega) fun _ h28 => ?_
  by_cases zero : d = 0
  · simp only [ite_eq_left zero] at k
    have fall : U256.eqCheck 0 (U256.eqCheck d 0) = 0 := by rw [zero]; decide
    exact (h28.snd_eq fall).jumpi_fall hc (pc := 0x1725) (jumpAt_trie (by decide +kernel))
      (by omega) (c + 38) (by omega) k
  · simp only [ite_eq_right zero] at k
    have taken : U256.eqCheck 0 (U256.eqCheck d 0) ≠ 0 := by
      rw [U256.eqCheck_eq_zero_iff.mpr zero]; decide
    exact h28.jumpi_taken hc (pc := 0x1725) (jumpAt_trie (by decide +kernel)) taken (by decide +kernel)
      (by omega) 0x1a72 (c + 38) rfl (by omega) k

private theorem positionUpdate_zeroGuard {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {G c : Nat} {old slot up d pid tp off len in0 lo in1 : U256}
    {P : Frame.Running → Prop}
    (hc : ctx.code = code)
    (h : Sh W s (positionBranchStack old slot up d pid tp off len in0 lo in1) m G c)
    (live : old.and mask128W ≠ 0) (gas : c + 19 ≤ G)
    (k : ∀ t, Sh W t (positionBranchStack old slot up d pid tp off len in0 lo in1) m G (c + 19) →
      Reach ⟨0x172c, ctx, t⟩ P) :
    Reach ⟨0x1726, ctx, s⟩ P := by
  refine h.dup hc (pc := 0x1726) 10 (v := old.and mask128W) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 15 < 1024; decide) (c + 3) (by omega) fun _ h3 => ?_
  refine h3.un hc (pc := 0x1727) (op := .iszero) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 15 < 1024; decide) 0 (U256.eqCheck_eq_zero_iff.mpr live)
    (c + 6) (by omega) fun _ h6 => ?_
  refine h6.push hc (pc := 0x1728) [0x1a, 0x4a] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 16 < 1024; decide) 0x1a4a (c + 9) rfl (by omega) fun _ h9 => ?_
  exact h9.jumpi_fall hc (pc := 0x172b) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 19) (by omega) k

/-- The two branches contain the same position-to-fee stack permutation. -/
private theorem positionUpdate_reorder {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {G c pc : Nat} {old slot up d pid tp off len in0 lo in1 : U256}
    {P : Frame.Running → Prop}
    (hc : ctx.code = code) (entry : pc = 0x172c ∨ pc = 0x1a73)
    (h : Sh W s (positionBranchStack old slot up d pid tp off len in0 lo in1) m G c)
    (gas : c + 27 ≤ G)
    (k : ∀ t, Sh W t (positionFeeStack old slot up d pid tp off len in0 lo in1) m G (c + 27) →
      Reach ⟨pc + 18, ctx, t⟩ P) :
    Reach ⟨pc, ctx, s⟩ P := by
  refine h.push hc (pc := pc) [0x17, 0x6f] (by decide)
    (nextAt_trie (by rcases entry with rfl | rfl <;> decide +kernel))
    (by decide) (by omega) (by change 15 < 1024; decide) 0x176f (c + 3) rfl (by omega) fun _ h3 => ?_
  refine h3.push hc (pc := pc + 3) [0x17, 0x69] (by decide)
    (nextAt_trie (by rcases entry with rfl | rfl <;> decide +kernel))
    (by decide) (by omega) (by change 16 < 1024; decide) 0x1769 (c + 6) rfl (by omega) fun _ h6 => ?_
  refine h6.push hc (pc := pc + 6) [0x40] (by decide)
    (nextAt_trie (by rcases entry with rfl | rfl <;> decide +kernel))
    (by decide) (by omega) (by change 17 < 1024; decide) 0x40 (c + 9) rfl (by omega) fun _ h9 => ?_
  refine h9.swap hc (pc := pc + 8) 15 rfl
    (nextAt_trie (by rcases entry with rfl | rfl <;> decide +kernel))
    (by omega) (c + 12) (by omega) fun _ h12 => ?_
  refine h12.swap hc (pc := pc + 9) 11 rfl
    (nextAt_trie (by rcases entry with rfl | rfl <;> decide +kernel))
    (by omega) (c + 15) (by omega) fun _ h15 => ?_
  refine h15.push hc (pc := pc + 10) [0x18, 0x4e] (by decide)
    (nextAt_trie (by rcases entry with rfl | rfl <;> decide +kernel))
    (by decide) (by omega) (by change 18 < 1024; decide) 0x184e (c + 18) rfl (by omega) fun _ h18 => ?_
  refine h18.swap hc (pc := pc + 13) 12 rfl
    (nextAt_trie (by rcases entry with rfl | rfl <;> decide +kernel))
    (by omega) (c + 21) (by omega) fun _ h21 => ?_
  refine h21.push hc (pc := pc + 14) [0x18, 0x60] (by decide)
    (nextAt_trie (by rcases entry with rfl | rfl <;> decide +kernel))
    (by decide) (by omega) (by change 19 < 1024; decide) 0x1860 (c + 24) rfl (by omega) fun _ h24 => ?_
  exact h24.swap hc (pc := pc + 17) 14
    (S' := positionFeeStack old slot up d pid tp off len in0 lo in1) rfl
    (nextAt_trie (by rcases entry with rfl | rfl <;> decide +kernel))
    (by omega) (c + 27) (by omega) k

private theorem positionUpdate_openAdd {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {G c : Nat} {old slot up d pid tp off len in0 lo in1 : U256}
    {P : Frame.Running → Prop}
    (hc : ctx.code = code)
    (h : Sh W s (positionFeeStack old slot up d pid tp off len in0 lo in1) m G c)
    (sign : U256.signextend 0xf d = d) (gas : c + 31 ≤ G)
    (k : ∀ t, Sh W t (old.and mask128W :: d :: 0x1aa2 :: mask128W ::
          positionFeeStack old slot up d pid tp off len in0 lo in1) m G (c + 31) →
      Reach ⟨0x456e, ctx, t⟩ P) :
    Reach ⟨0x1a85, ctx, s⟩ P := by
  refine h.push hc (pc := 0x1a85)
    [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]
    (by decide) (nextAt_trie (by decide +kernel)) (by decide) (by omega)
    (by change 20 < 1024; decide) mask128W (c + 3) rfl (by omega) fun _ h3 => ?_
  refine h3.push hc (pc := 0x1a96) [0x1a, 0xa2] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 21 < 1024; decide) 0x1aa2 (c + 6) rfl (by omega) fun _ h6 => ?_
  refine h6.dup hc (pc := 0x1a99) 9 (v := d) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 22 < 1024; decide) (c + 9) (by omega) fun _ h9 => ?_
  refine h9.push hc (pc := 0x1a9a) [0x0f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 23 < 1024; decide) 0xf (c + 12) rfl (by omega) fun _ h12 => ?_
  refine h12.binLow hc (pc := 0x1a9c) (op := .signextend) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 22 < 1024; decide) d sign (c + 17) (by omega) fun _ h17 => ?_
  refine h17.dup hc (pc := 0x1a9d) 3 (v := old.and mask128W) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 23 < 1024; decide) (c + 20) (by omega) fun _ h20 => ?_
  refine h20.push hc (pc := 0x1a9e) [0x45, 0x6e] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 24 < 1024; decide) 0x456e (c + 23) rfl (by omega) fun _ h23 => ?_
  exact h23.jump hc (pc := 0x1aa1) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x456e (c + 31) rfl (by omega) k

/-- The deployed checked liquidity addition from its entry through the supplied return PC. -/
private theorem positionUpdate_addDelta {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {G c : Nat} {liquidity d ret : U256} {S : List U256}
    {P : Frame.Running → Prop}
    (R : Req ctx) (h : Sh W s (liquidity :: d :: ret :: S) m G c)
    (sign : U256.signextend 0xf d = d)
    (fits : ((liquidity.and mask128W) + d) >>> (128 : Nat) = 0)
    (dest : jumpdestOk code ret.toNat = true)
    (gas : c + 60 ≤ G) (room : S.length + 6 < 1024)
    (k : ∀ t, Sh W t (((liquidity.and mask128W) + d) :: S) m G (c + 60) →
      Reach ⟨ret.toNat, ctx, t⟩ P) :
    Reach ⟨0x456e, ctx, s⟩ P := by
  have hc := R.code
  let sum := (liquidity.and mask128W) + d
  refine h.jumpdest hc (pc := 0x456e) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 1) (by omega) fun _ h1 => ?_
  refine h1.swap hc (pc := 0x456f) 0 (S' := d :: liquidity :: ret :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 4) (by omega) fun _ h4 => ?_
  refine h4.push hc (pc := 0x4570)
    [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]
    (by decide) (nextAt_trie (by decide +kernel)) (by decide) (by omega)
    (by simp only [List.length_cons]; omega) mask128W (c + 7) rfl (by omega) fun _ h7 => ?_
  refine h7.swap hc (pc := 0x4581) 0 (S' := d :: mask128W :: liquidity :: ret :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 10) (by omega) fun _ h10 => ?_
  refine h10.push hc (pc := 0x4582) [0x0f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega) 0xf
    (c + 13) rfl (by omega) fun _ h13 => ?_
  refine h13.binLow hc (pc := 0x4584) (op := .signextend) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) d sign (c + 18) (by omega) fun _ h18 => ?_
  refine h18.swap hc (pc := 0x4585) 1 (S' := liquidity :: mask128W :: d :: ret :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 21) (by omega) fun _ h21 => ?_
  refine h21.bin hc (pc := 0x4586) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (liquidity.and mask128W) rfl
    (c + 24) (by omega) fun _ h24 => ?_
  refine h24.bin hc (pc := 0x4587) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) sum rfl (c + 27) (by omega) fun _ h27 => ?_
  refine h27.swap hc (pc := 0x4588) 0 (S' := ret :: sum :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (c + 30) (by omega) fun _ h30 => ?_
  refine h30.dup hc (pc := 0x4589) 1 (v := sum) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 33) (by omega) fun _ h33 => ?_
  refine h33.push hc (pc := 0x458a) [0x80] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega) 0x80
    (c + 36) rfl (by omega) fun _ h36 => ?_
  refine h36.shrv hc (pc := 0x458c) (nextAt_trie (by decide +kernel)) (forks_opcodes _ R.fork).2
    (by omega) (by simp only [List.length_cons]; omega) 0 fits (c + 39) (by omega) fun _ h39 => ?_
  refine h39.push hc (pc := 0x458d) [0x45, 0x92] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega) 0x4592
    (c + 42) rfl (by omega) fun _ h42 => ?_
  refine h42.jumpi_fall hc (pc := 0x4590) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 52) (by omega) fun _ h52 => ?_
  exact h52.jump hc (pc := 0x4591) (jumpAt_trie (by decide +kernel)) dest
    (by omega) ret.toNat (c + 60) rfl (by omega) k

/-- Pack the principal and load the active-liquidity word before calling checked addDelta. -/
private theorem principal_inside_open_toRead
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {a0 a1 d : U256} {S : List U256} {P : Frame.Running → Prop}
    (R : Req ctx)
    (h : Sh W s (a1 :: a0 :: d :: S) m G c)
    (paid : m.size = 864) (sign : U256.signextend 0xf d = d)
    (gas : c + 57 ≤ G) (room : S.length + 6 < 1024) :
    let key := poolLiquiditySlot (m.wordAt 0x80)
    let principal := (a0 <<< (128 : Nat)).or (mask128W.and a1)
    (∀ t, Sh W t (key :: mask128W :: d :: 0x197c :: mask128W :: key :: principal :: S) m G (c + 57) →
      Reach ⟨0x1976, ctx, t⟩ P) →
    Reach ⟨0x193d, ctx, s⟩ P := by
  intro key principal k
  have hc := R.code
  let base := m.wordAt 0x80
  let lo := mask128W.and a1
  let hi := a0 <<< U256.toNat 0x80
  have baseLoad : Bytes.toU256 (Array.sliceD m.data (U256.toNat 0x80) 32 0) = base := by
    change Bytes.toU256 (Array.sliceD m.data 0x80 32 0) = m.wordAt 0x80
    rw [← read_fst]; rfl
  refine h.jumpdest hc (pc := 0x193d) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 1) (by omega) fun _ h1 => ?_
  refine h1.push hc (pc := 0x193e)
    [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change S.length + 3 < 1024; omega) mask128W
    (c + 4) rfl (by omega) fun _ h4 => ?_
  refine h4.bin hc (pc := 0x194f) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 2 < 1024; omega) lo rfl
    (c + 7) (by omega) fun _ h7 => ?_
  refine h7.swap hc (pc := 0x1950) 0 (S' := a0 :: lo :: d :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega)
    (c + 10) (by omega) fun _ h10 => ?_
  refine h10.push hc (pc := 0x1951) [0x80] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change S.length + 3 < 1024; omega) 0x80
    (c + 13) rfl (by omega) fun _ h13 => ?_
  refine h13.shl hc (pc := 0x1953) (nextAt_trie (by decide +kernel)) (forks_opcodes _ R.fork).2
    (by omega) (by change S.length + 2 < 1024; omega) hi rfl
    (c + 16) (by omega) fun _ h16 => ?_
  refine h16.bin hc (pc := 0x1954) (op := .or) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 1 < 1024; omega) principal rfl
    (c + 19) (by omega) fun _ h19 => ?_
  refine h19.swap hc (pc := 0x1955) 0 (S' := d :: principal :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega)
    (c + 22) (by omega) fun _ h22 => ?_
  refine h22.push hc (pc := 0x1956)
    [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change S.length + 2 < 1024; omega) mask128W
    (c + 25) rfl (by omega) fun _ h25 => ?_
  refine h25.push hc (pc := 0x1967) [0x19, 0x7c] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change S.length + 3 < 1024; omega) 0x197c
    (c + 28) rfl (by omega) fun _ h28 => ?_
  refine h28.push hc (pc := 0x196a) [0x03] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change S.length + 4 < 1024; omega) 0x03
    (c + 31) rfl (by omega) fun _ h31 => ?_
  refine h31.push hc (pc := 0x196c) [0x80] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change S.length + 5 < 1024; omega) 0x80
    (c + 34) rfl (by omega) fun _ h34 => ?_
  refine h34.mload hc (pc := 0x196e) (nextAt_trie (by decide +kernel))
    (by change memorySizeAfterAccess m.size 0x80 32 = m.size; rw [paid]; decide)
    (by omega) (by change S.length + 5 < 1024; omega) base baseLoad
    (c + 37) (by omega) fun _ h37 => ?_
  refine h37.bin hc (pc := 0x196f) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 4 < 1024; omega) key rfl
    (c + 40) (by omega) fun _ h40 => ?_
  refine h40.swap hc (pc := 0x1970) 2 (S' := d :: 0x197c :: mask128W :: key :: principal :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega)
    (c + 43) (by omega) fun _ h43 => ?_
  refine h43.push hc (pc := 0x1971) [0x0f] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change S.length + 5 < 1024; omega) 0x0f
    (c + 46) rfl (by omega) fun _ h46 => ?_
  refine h46.binLow hc (pc := 0x1973) (op := .signextend) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 4 < 1024; omega) d sign
    (c + 51) (by omega) fun _ h51 => ?_
  refine h51.dup hc (pc := 0x1974) 2 (v := mask128W) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 5 < 1024; omega)
    (c + 54) (by omega) fun _ h54 => ?_
  refine h54.dup hc (pc := 0x1975) 4 (v := key) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 6 < 1024; omega)
    (c + 57) (by omega) fun _ h57 => ?_
  exact k _ h57

private theorem principal_inside_open_active
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {a0 a1 d : U256} {S : List U256} {P : Frame.Running → Prop}
    (R : Req ctx)
    (h : Sh W s (a1 :: a0 :: d :: S) m G c)
    (paid : m.size = 864) (sign : U256.signextend 0xf d = d)
    (gas : c + 2171 ≤ G) (room : S.length + 6 < 1024) :
    let key := poolLiquiditySlot (m.wordAt 0x80)
    let principal := (a0 <<< (128 : Nat)).or (mask128W.and a1)
    (∀ t G', G ≤ G' → G' ≤ G + 2000 →
      Sh W t ((sget W ctx key).and mask128W :: d :: 0x197c :: mask128W ::
        key :: principal :: S) m G' (c + 2171) →
      Reach ⟨0x456e, ctx, t⟩ P) →
    Reach ⟨0x193d, ctx, s⟩ P := by
  intro key principal k
  have hc := R.code
  let old := sget W ctx key
  refine principal_inside_open_toRead R h paid sign (by omega) room fun _ h57 => ?_
  refine h57.sload hc (pc := 0x1976) (nextAt_trie (by decide +kernel)) R.fork (by omega) (by change S.length + 6 < 1024; omega)
    (c + 2157) (by omega) fun _ G1 lower1 upper1 h2157 => ?_
  refine h2157.bin hc (pc := 0x1977) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 5 < 1024; omega) (old.and mask128W) rfl
    (c + 2160) (by omega) fun _ h2160 => ?_
  refine h2160.push hc (pc := 0x1978) [0x45, 0x6e] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change S.length + 6 < 1024; omega) 0x456e
    (c + 2163) rfl (by omega) fun _ h2163 => ?_
  exact h2163.jump hc (pc := 0x197b) (jumpAt_trie (by decide +kernel)) (by decide +kernel) (by omega) 0x456e
    (c + 2171) rfl (by omega) fun t ready =>
    k t G1 lower1 upper1 ready

/-- `principal_inside_open_active`, handing on the warmth of the pool's active-liquidity slot
read at `0x1976`. -/
private theorem principal_inside_open_active_mark
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {a0 a1 d : U256} {S : List U256} {P : Frame.Running → Prop}
    (R : Req ctx)
    (h : Sh W s (a1 :: a0 :: d :: S) m G c)
    (paid : m.size = 864) (sign : U256.signextend 0xf d = d)
    (gas : c + 2171 ≤ G) (room : S.length + 6 < 1024) :
    let key := poolLiquiditySlot (m.wordAt 0x80)
    let principal := (a0 <<< (128 : Nat)).or (mask128W.and a1)
    (∀ t G', G ≤ G' → G' ≤ G + 2000 →
      Sh W t ((sget W ctx key).and mask128W :: d :: 0x197c :: mask128W ::
        key :: principal :: S) m G' (c + 2171) →
      (ctx.recipient, key) ∈ t.accessedStorageKeys →
      Reach ⟨0x456e, ctx, t⟩ P) →
    Reach ⟨0x193d, ctx, s⟩ P := by
  intro key principal k
  have hc := R.code
  let old := sget W ctx key
  refine principal_inside_open_toRead R h paid sign (by omega) room fun _ h57 => ?_
  refine h57.sload_mark hc (pc := 0x1976) (nextAt_trie (by decide +kernel)) R.fork (by omega) (by change S.length + 6 < 1024; omega)
    (c + 2157) (by omega) fun _ G1 lower1 upper1 h2157 hot => ?_
  refine Sh.warm (pc' := 0x456e) (R := fun t => Sh W t (old.and mask128W :: d :: 0x197c :: mask128W ::
      key :: principal :: S) m G1 (c + 2171)) hot ?_ fun t ready warm => k t G1 lower1 upper1 ready warm
  intro P' kw
  refine h2157.bin hc (pc := 0x1977) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 5 < 1024; omega) (old.and mask128W) rfl
    (c + 2160) (by omega) fun _ h2160 => ?_
  refine h2160.push hc (pc := 0x1978) [0x45, 0x6e] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change S.length + 6 < 1024; omega) 0x456e
    (c + 2163) rfl (by omega) fun _ h2163 => ?_
  exact h2163.jump hc (pc := 0x197b) (jumpAt_trie (by decide +kernel)) (by decide +kernel) (by omega) 0x456e
    (c + 2171) rfl (by omega) kw

/-- Read the same active-liquidity slot again, retain its high half, and store the new low half. -/
private theorem principal_inside_store_active
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {new key principal : U256} {S : List U256} {P : Frame.Running → Prop}
    (R : Req ctx)
    (h : Sh W s (new :: mask128W :: key :: principal :: S) m G c)
    (gas : c + 24230 ≤ G) (room : S.length + 4 < 1024)
    (k : ∀ t G', G ≤ G' → G' ≤ G + 24100 →
      Sh (sstoreWorld W ctx.recipient key
          (positionLiquidityStoreWord (sget W ctx key) new))
        t (principal :: S) m G' (c + 24230) →
      Reach ⟨0x18f6, ctx, t⟩ P) :
    Reach ⟨0x197c, ctx, s⟩ P := by
  have hc := R.code
  let old := sget W ctx key
  let stored := positionLiquidityStoreWord old new
  refine h.jumpdest hc (pc := 0x197c) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 1) (by omega) fun _ h1 => ?_
  refine h1.bin hc (pc := 0x197d) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 2 < 1024; omega) (new.and mask128W) rfl
    (c + 4) (by omega) fun _ h4 => ?_
  refine h4.push hc (pc := 0x197e)
    [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change S.length + 3 < 1024; omega) highMask128W
    (c + 7) rfl (by omega) fun _ h7 => ?_
  refine h7.dup hc (pc := 0x199f) 2 (v := key) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 4 < 1024; omega)
    (c + 10) (by omega) fun _ h10 => ?_
  refine h10.sload hc (pc := 0x19a0) (nextAt_trie (by decide +kernel)) R.fork (by omega) (by change S.length + 4 < 1024; omega)
    (c + 2110) (by omega) fun _ G1 lower1 upper1 h2110 => ?_
  refine h2110.bin hc (pc := 0x19a1) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 3 < 1024; omega) (old.and highMask128W) rfl
    (c + 2113) (by omega) fun _ h2113 => ?_
  refine h2113.bin hc (pc := 0x19a2) (op := .or) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 2 < 1024; omega) stored rfl
    (c + 2116) (by omega) fun _ h2116 => ?_
  refine h2116.swap hc (pc := 0x19a3) 0 (S' := key :: stored :: principal :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega)
    (c + 2119) (by omega) fun _ h2119 => ?_
  refine h2119.sstore hc (pc := 0x19a4) (nextAt_trie (by decide +kernel)) R.fork R.notStatic (by omega)
    (c + 24219) (by omega) fun _ G2 lower2 upper2 h24219 => ?_
  refine h24219.push hc (pc := 0x19a5) [0x18, 0xf6] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change S.length + 1 < 1024; omega) 0x18f6
    (c + 24222) rfl (by omega) fun _ h24222 => ?_
  exact h24222.jump hc (pc := 0x19a8) (jumpAt_trie (by decide +kernel)) (by decide +kernel) (by omega) 0x18f6
    (c + 24230) rfl (by omega) fun t ready =>
    k t G2 (lower1.trans lower2) (by omega) ready

/-- `principal_inside_store_active` with the active-liquidity word nonzero (an in-range removal
fits under it) and its slot already read in the frame (at `0x1976`): the re-read costs `100` and
the write at most `2900`, so `3030` gas in place of `24230`. -/
private theorem principal_inside_store_active_priced
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {new key principal : U256} {S : List U256} {P : Frame.Running → Prop}
    (R : Req ctx)
    (h : Sh W s (new :: mask128W :: key :: principal :: S) m G c)
    (held : sget W ctx key ≠ 0)
    (hot : (ctx.recipient, key) ∈ s.accessedStorageKeys)
    (gas : c + 3030 ≤ G) (room : S.length + 4 < 1024)
    (k : ∀ t G', G ≤ G' → G' ≤ G + 2900 →
      Sh (sstoreWorld W ctx.recipient key
          (positionLiquidityStoreWord (sget W ctx key) new))
        t (principal :: S) m G' (c + 3030) →
      Reach ⟨0x18f6, ctx, t⟩ P) :
    Reach ⟨0x197c, ctx, s⟩ P := by
  have hc := R.code
  let old := sget W ctx key
  let stored := positionLiquidityStoreWord old new
  refine Sh.warm (pc' := 0x19a4) (R := fun t => Sh W t (key :: stored :: principal :: S) m G (c + 119))
    hot ?_ ?_
  · intro P' kw
    refine Sh.warm (pc' := 0x19a0) (R := fun t => Sh W t (key :: highMask128W :: new.and mask128W ::
        key :: principal :: S) m G (c + 10)) hot ?_ ?_
    · intro P'' kw'
      refine h.jumpdest hc (pc := 0x197c) (jumpAt_trie (by decide +kernel)) (by omega)
        (c + 1) (by omega) fun _ h1 => ?_
      refine h1.bin hc (pc := 0x197d) (op := .and) rfl (nextAt_trie (by decide +kernel))
        (by omega) (by change S.length + 2 < 1024; omega) (new.and mask128W) rfl
        (c + 4) (by omega) fun _ h4 => ?_
      refine h4.push hc (pc := 0x197e)
        [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide)
        (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change S.length + 3 < 1024; omega) highMask128W
        (c + 7) rfl (by omega) fun _ h7 => ?_
      exact h7.dup hc (pc := 0x199f) 2 (v := key) rfl
        (nextAt_trie (by decide +kernel)) (by omega) (by change S.length + 4 < 1024; omega)
        (c + 10) (by omega) kw'
    · intro _ h10 hot10
      refine h10.sload_warm hc (pc := 0x19a0) (nextAt_trie (by decide +kernel)) R.fork hot10 (by omega)
        (by change S.length + 4 < 1024; omega) (c + 110) (by omega) fun _ h110 => ?_
      refine h110.bin hc (pc := 0x19a1) (op := .and) rfl (nextAt_trie (by decide +kernel))
        (by omega) (by change S.length + 3 < 1024; omega) (old.and highMask128W) rfl
        (c + 113) (by omega) fun _ h113 => ?_
      refine h113.bin hc (pc := 0x19a2) (op := .or) rfl (nextAt_trie (by decide +kernel))
        (by omega) (by change S.length + 2 < 1024; omega) stored rfl
        (c + 116) (by omega) fun _ h116 => ?_
      exact h116.swap hc (pc := 0x19a3) 0 (S' := key :: stored :: principal :: S) rfl
        (nextAt_trie (by decide +kernel)) (by omega)
        (c + 119) (by omega) kw
  intro _ h119 hot119
  refine h119.sstore_warm_nz hc (pc := 0x19a4) (nextAt_trie (by decide +kernel)) R.fork R.notStatic
    hot119 (fun hz => held hz.1) (by omega)
    (c + 3019) (by omega) fun _ G2 lower2 upper2 h3019 => ?_
  refine h3019.push hc (pc := 0x19a5) [0x18, 0xf6] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change S.length + 1 < 1024; omega) 0x18f6
    (c + 3022) rfl (by omega) fun _ h3022 => ?_
  exact h3022.jump hc (pc := 0x19a8) (jumpAt_trie (by decide +kernel)) (by decide +kernel) (by omega) 0x18f6
    (c + 3030) rfl (by omega) fun t ready =>
    k t G2 lower2 (by omega) ready

/-- Finish the in-range principal calculation at the common packing continuation. Both
storage reads use the same active-liquidity key, and the checked low half is stored with
the high half of the second read. -/
theorem principal_inside_active_store
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {a0 a1 d : U256} {S : List U256} {P : Frame.Running → Prop}
    (R : Req ctx)
    (h : Sh W s (a1 :: a0 :: d :: S) m G c)
    (paid : m.size = 864) (sign : U256.signextend 0xf d = d)
    (gas : c + 26461 ≤ G) (room : S.length + 9 < 1024) :
    let key := poolLiquiditySlot (m.wordAt 0x80)
    let old := sget W ctx key
    let new := positionLiquiditySum old d
    let principal := (a0 <<< (128 : Nat)).or (mask128W.and a1)
    new >>> (128 : Nat) = 0 →
    (∀ t G', G ≤ G' → G' ≤ G + 26100 →
      Sh (sstoreWorld W ctx.recipient key (positionLiquidityStoreWord old new))
        t (principal :: S) m G' (c + 26461) → Reach ⟨0x18f6, ctx, t⟩ P) →
    Reach ⟨0x193d, ctx, s⟩ P := by
  intro key old new principal fits k
  have cleanOld : (old.and mask128W).toNat < 2 ^ 128 := by
    rw [toNat_and_mask128]
    exact Nat.mod_lt _ (by decide)
  have maskAgain : (old.and mask128W).and mask128W = old.and mask128W :=
    and_mask128_of_lt cleanOld
  have sumEq : (old.and mask128W).and mask128W + d = new := by
    change (old.and mask128W).and mask128W + d = positionLiquiditySum old d
    simp only [positionLiquiditySum, maskAgain]
  have addFits : ((old.and mask128W).and mask128W + d) >>> (128 : Nat) = 0 := by
    rw [sumEq]
    exact fits
  refine principal_inside_open_active R h paid sign (by omega) (by omega)
    fun t G1 lower1 upper1 ready => ?_
  change Sh W t (old.and mask128W :: d :: 0x197c :: mask128W :: key :: principal :: S)
    m G1 (c + 2171) at ready
  refine positionUpdate_addDelta (liquidity := old.and mask128W) (d := d) (ret := 0x197c)
    R ready sign addFits (by decide +kernel) (by omega)
    (by change S.length + 3 + 6 < 1024; omega) fun t added => ?_
  have storeReady : Sh W t (new :: mask128W :: key :: principal :: S) m G1 (c + 2231) :=
    (added.top_eq sumEq).regas (G' := G1) (c' := c + 2231) (by omega) (by omega)
  refine principal_inside_store_active R storeReady (by omega) (by omega)
    fun t G2 lower2 upper2 packed => ?_
  exact k t G2 (lower1.trans lower2) (by omega)
    (packed.regas (G' := G2) (c' := c + 26461) (by omega) (by omega))

/-- **The in-range principal with the pool's active liquidity written, priced**:
`principal_inside_active_store` for a removal (`d` negative), whose new liquidity fitting makes
the stored word nonzero. The slot is read at `0x1976` and again at `0x19a0` before its write at
`0x19a4`, with no call between: the re-read costs `100` and the write at most `2900`, so `5261`
gas in place of `26461`. -/
theorem principal_inside_active_store_priced
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {a0 a1 d : U256} {S : List U256} {P : Frame.Running → Prop}
    (R : Req ctx)
    (h : Sh W s (a1 :: a0 :: d :: S) m G c)
    (paid : m.size = 864) (sign : U256.signextend 0xf d = d)
    (neg : U256.eqCheck (U256.sltCheck d 0) 0 = 0)
    (gas : c + 5261 ≤ G) (room : S.length + 9 < 1024) :
    let key := poolLiquiditySlot (m.wordAt 0x80)
    let old := sget W ctx key
    let new := positionLiquiditySum old d
    let principal := (a0 <<< (128 : Nat)).or (mask128W.and a1)
    new >>> (128 : Nat) = 0 →
    (∀ t G', G ≤ G' → G' ≤ G + 4900 →
      Sh (sstoreWorld W ctx.recipient key (positionLiquidityStoreWord old new))
        t (principal :: S) m G' (c + 5261) → Reach ⟨0x18f6, ctx, t⟩ P) →
    Reach ⟨0x193d, ctx, s⟩ P := by
  intro key old new principal fits k
  have cleanOld : (old.and mask128W).toNat < 2 ^ 128 := by
    rw [toNat_and_mask128]
    exact Nat.mod_lt _ (by decide)
  have maskAgain : (old.and mask128W).and mask128W = old.and mask128W :=
    and_mask128_of_lt cleanOld
  have sumEq : (old.and mask128W).and mask128W + d = new := by
    change (old.and mask128W).and mask128W + d = positionLiquiditySum old d
    simp only [positionLiquiditySum, maskAgain]
  have addFits : ((old.and mask128W).and mask128W + d) >>> (128 : Nat) = 0 := by
    rw [sumEq]
    exact fits
  refine principal_inside_open_active_mark R h paid sign (by omega) (by omega)
    fun t G1 lower1 upper1 ready hot => ?_
  change Sh W t (old.and mask128W :: d :: 0x197c :: mask128W :: key :: principal :: S)
    m G1 (c + 2171) at ready
  refine Sh.warm (pc' := 0x197c) (R := fun t => Sh W t (((old.and mask128W).and mask128W + d) ::
      mask128W :: key :: principal :: S) m G1 (c + 2171 + 60)) hot
    (fun kw => positionUpdate_addDelta (liquidity := old.and mask128W) (d := d) (ret := 0x197c)
      R ready sign addFits (by decide +kernel) (by omega)
      (by change S.length + 3 + 6 < 1024; omega) kw) fun t added hot => ?_
  have storeReady : Sh W t (new :: mask128W :: key :: principal :: S) m G1 (c + 2231) :=
    (added.top_eq sumEq).regas (G' := G1) (c' := c + 2231) (by omega) (by omega)
  refine principal_inside_store_active_priced R storeReady
    (word_ne_zero_of_neg_fits neg fits) hot (by omega) (by omega)
    fun t G2 lower2 upper2 packed => ?_
  exact k t G2 (lower1.trans lower2) (by omega)
    (packed.regas (G' := G2) (c' := c + 5261) (by omega) (by omega))

private theorem positionUpdate_store {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {G c : Nat} {new slot up d pid tp off len in0 lo in1 : U256}
    {P : Frame.Running → Prop}
    (R : Req ctx)
    (h : Sh W s (new :: mask128W :: positionFeeStack (sget W ctx slot) slot up d pid tp off len in0 lo in1) m G c)
    (gas : c + 24230 ≤ G)
    (k : ∀ t G', G ≤ G' → G' ≤ G + 24100 →
      Sh (sstoreWorld W ctx.recipient slot (positionLiquidityStoreWord (sget W ctx slot) new))
        t (positionFeeStack (sget W ctx slot) slot up d pid tp off len in0 lo in1) m G' (c + 24230) →
      Reach ⟨0x173e, ctx, t⟩ P) :
    Reach ⟨0x1aa2, ctx, s⟩ P := by
  have hc := R.code
  let old := sget W ctx slot
  refine h.jumpdest hc (pc := 0x1aa2) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 1) (by omega) fun _ h1 => ?_
  refine h1.bin hc (pc := 0x1aa3) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 20 < 1024; decide) (new.and mask128W) rfl
    (c + 4) (by omega) fun _ h4 => ?_
  refine h4.push hc (pc := 0x1aa4)
    [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    (by decide) (nextAt_trie (by decide +kernel)) (by decide) (by omega)
    (by change 21 < 1024; decide) highMask128W (c + 7) rfl (by omega) fun _ h7 => ?_
  refine h7.dup hc (pc := 0x1ac5) 4 (v := slot) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 22 < 1024; decide) (c + 10) (by omega) fun _ h10 => ?_
  refine h10.sload hc (pc := 0x1ac6) (nextAt_trie (by decide +kernel)) R.fork
    (by omega) (by change 22 < 1024; decide) (c + 2110) (by omega)
    fun _ G1 lower1 upper1 h2110 => ?_
  refine h2110.bin hc (pc := 0x1ac7) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 21 < 1024; decide) (old.and highMask128W) rfl
    (c + 2113) (by omega) fun _ h2113 => ?_
  refine h2113.bin hc (pc := 0x1ac8) (op := .or) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 20 < 1024; decide) (positionLiquidityStoreWord old new) rfl
    (c + 2116) (by omega) fun _ h2116 => ?_
  refine h2116.dup hc (pc := 0x1ac9) 3 (v := slot) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 21 < 1024; decide) (c + 2119) (by omega) fun _ h2119 => ?_
  refine h2119.sstore hc (pc := 0x1aca) (nextAt_trie (by decide +kernel)) R.fork R.notStatic
    (by omega) (c + 24219) (by omega) fun _ G2 lower2 upper2 h24219 => ?_
  refine h24219.push hc (pc := 0x1acb) [0x17, 0x3e] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 20 < 1024; decide) 0x173e
    (c + 24222) rfl (by omega) fun _ h24222 => ?_
  exact h24222.jump hc (pc := 0x1ace) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x173e (c + 24230) rfl (by omega) fun t ready =>
      k t G2 (lower1.trans lower2) (by omega) ready

/-- `positionUpdate_store` with the position word's slot warm (it was read at `0x1718`) and
the word nonzero (a removal from a position with liquidity): the read at `0x1ac6` costs `100`
(`Sh.sload_warm`) and the write at `0x1aca` at most `2900` (`Sh.sstore_warm_nz`), so `3030` gas
in place of `24230`. -/
private theorem positionUpdate_store_warm {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {G c : Nat} {new slot up d pid tp off len in0 lo in1 : U256}
    {P : Frame.Running → Prop}
    (R : Req ctx)
    (h : Sh W s (new :: mask128W :: positionFeeStack (sget W ctx slot) slot up d pid tp off len in0 lo in1) m G c)
    (hot : (ctx.recipient, slot) ∈ s.accessedStorageKeys)
    (held : sget W ctx slot ≠ 0)
    (gas : c + 3030 ≤ G)
    (k : ∀ t G', G ≤ G' → G' ≤ G + 2900 →
      Sh (sstoreWorld W ctx.recipient slot (positionLiquidityStoreWord (sget W ctx slot) new))
        t (positionFeeStack (sget W ctx slot) slot up d pid tp off len in0 lo in1) m G' (c + 3030) →
      Reach ⟨0x173e, ctx, t⟩ P) :
    Reach ⟨0x1aa2, ctx, s⟩ P := by
  have hc := R.code
  let old := sget W ctx slot
  refine Sh.warm (pc' := 0x1ac6) (R := fun t => Sh W t (slot :: highMask128W :: new.and mask128W ::
    positionFeeStack old slot up d pid tp off len in0 lo in1) m G (c + 10)) hot ?_ ?_
  · intro P' kw
    refine h.jumpdest hc (pc := 0x1aa2) (jumpAt_trie (by decide +kernel)) (by omega)
      (c + 1) (by omega) fun _ h1 => ?_
    refine h1.bin hc (pc := 0x1aa3) (op := .and) rfl (nextAt_trie (by decide +kernel))
      (by omega) (by change 20 < 1024; decide) (new.and mask128W) rfl
      (c + 4) (by omega) fun _ h4 => ?_
    refine h4.push hc (pc := 0x1aa4)
      [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
      (by decide) (nextAt_trie (by decide +kernel)) (by decide) (by omega)
      (by change 21 < 1024; decide) highMask128W (c + 7) rfl (by omega) fun _ h7 => ?_
    exact h7.dup hc (pc := 0x1ac5) 4 (v := slot) rfl (nextAt_trie (by decide +kernel))
      (by omega) (by change 22 < 1024; decide) (c + 10) (by omega) kw
  intro _ h10 hot10
  refine Sh.warm (pc' := 0x1aca) (R := fun t => Sh W t (slot :: positionLiquidityStoreWord old new ::
    positionFeeStack old slot up d pid tp off len in0 lo in1) m G (c + 119)) hot10 ?_ ?_
  · intro P' kw
    refine h10.sload_warm hc (pc := 0x1ac6) (nextAt_trie (by decide +kernel)) R.fork hot10
      (by omega) (by change 22 < 1024; decide) (c + 110) (by omega) fun _ h110 => ?_
    refine h110.bin hc (pc := 0x1ac7) (op := .and) rfl (nextAt_trie (by decide +kernel))
      (by omega) (by change 21 < 1024; decide) (old.and highMask128W) rfl
      (c + 113) (by omega) fun _ h113 => ?_
    refine h113.bin hc (pc := 0x1ac8) (op := .or) rfl (nextAt_trie (by decide +kernel))
      (by omega) (by change 20 < 1024; decide) (positionLiquidityStoreWord old new) rfl
      (c + 116) (by omega) fun _ h116 => ?_
    exact h116.dup hc (pc := 0x1ac9) 3 (v := slot) rfl (nextAt_trie (by decide +kernel))
      (by omega) (by change 21 < 1024; decide) (c + 119) (by omega) kw
  intro _ h119 hot119
  refine h119.sstore_warm_nz hc (pc := 0x1aca) (nextAt_trie (by decide +kernel)) R.fork R.notStatic
    hot119 (fun hz => held hz.1) (by omega) (c + 3019) (by omega) fun _ G2 lower2 upper2 h3019 => ?_
  refine h3019.push hc (pc := 0x1acb) [0x17, 0x3e] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 20 < 1024; decide) 0x173e
    (c + 3022) rfl (by omega) fun _ h3022 => ?_
  exact h3022.jump hc (pc := 0x1ace) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x173e (c + 3030) rfl (by omega) fun t ready =>
      k t G2 lower2 (by omega) ready

private theorem positionUpdate_storeDest :
    jumpdestOk code (0x1aa2 : U256).toNat = true := by decide +kernel

private theorem positionUpdate_applyFromZero {s : Frame.State} {m : Memory} {G : Nat}
    {slot up d pid tp off len in0 lo in1 : U256} (R : Req ctx)
    (h : Sh W s (positionFeeStack (sget W ctx slot) slot up d pid tp off len in0 lo in1)
      m G 0)
    (sign : U256.signextend 0xf d = d)
    (fits : positionLiquiditySum (sget W ctx slot) d >>> (128 : Nat) = 0)
    (gas : 24321 ≤ G)
    (k : ∀ t G', G ≤ G' → G' ≤ G + 24100 →
      Sh (sstoreWorld W ctx.recipient slot
          (positionLiquidityStoreWord (sget W ctx slot) (positionLiquiditySum (sget W ctx slot) d)))
        t (positionFeeStack (sget W ctx slot) slot up d pid tp off len in0 lo in1)
        m G' (24321) → Reach ⟨0x173e, ctx, t⟩ P) :
    Reach ⟨0x1a85, ctx, s⟩ P := by
  refine positionUpdate_openAdd R.code h sign (by omega) fun _ opened => ?_
  refine positionUpdate_addDelta R opened sign fits positionUpdate_storeDest
    (by omega) (by change 21 + 6 < 1024; decide) fun _ added => ?_
  exact positionUpdate_store R added (by omega) k

private theorem positionUpdate_apply {s : Frame.State} {m : Memory} {G c : Nat}
    {slot up d pid tp off len in0 lo in1 : U256} (R : Req ctx)
    (h : Sh W s (positionFeeStack (sget W ctx slot) slot up d pid tp off len in0 lo in1)
      m G (c + 66))
    (sign : U256.signextend 0xf d = d)
    (fits : positionLiquiditySum (sget W ctx slot) d >>> (128 : Nat) = 0)
    (gas : c + 24387 ≤ G)
    (k : ∀ t G', G ≤ G' → G' ≤ G + 24100 →
      Sh (sstoreWorld W ctx.recipient slot
          (positionLiquidityStoreWord (sget W ctx slot) (positionLiquiditySum (sget W ctx slot) d)))
        t (positionFeeStack (sget W ctx slot) slot up d pid tp off len in0 lo in1)
        m G' (c + 24387) → Reach ⟨0x173e, ctx, t⟩ P) :
    Reach ⟨0x1a85, ctx, s⟩ P := by
  have h0 := h.regas (G' := G - (c + 66)) (c' := 0) (Nat.zero_le _) (Nat.sub_zero _).symm
  refine positionUpdate_applyFromZero R h0 sign fits (by omega) fun t rest lower upper done => ?_
  exact k t (rest + (c + 66)) (by omega) (by omega)
    (done.regas (G' := rest + (c + 66)) (c' := c + 24387) (by omega) (by omega))

private theorem positionUpdate_nonzero {s : Frame.State} {m : Memory} {G c : Nat}
    {slot up d pid tp off len in0 lo in1 : U256} (R : Req ctx)
    (h : Sh W s (positionBranchStack (sget W ctx slot) slot up d pid tp off len in0 lo in1)
      m G (c + 38))
    (sign : U256.signextend 0xf d = d)
    (fits : positionLiquiditySum (sget W ctx slot) d >>> (128 : Nat) = 0)
    (gas : c + 24387 ≤ G)
    (k : ∀ t G', G ≤ G' → G' ≤ G + 24100 →
      Sh (sstoreWorld W ctx.recipient slot
          (positionLiquidityStoreWord (sget W ctx slot) (positionLiquiditySum (sget W ctx slot) d)))
        t (positionFeeStack (sget W ctx slot) slot up d pid tp off len in0 lo in1)
        m G' (c + 24387) → Reach ⟨0x173e, ctx, t⟩ P) :
    Reach ⟨0x1a72, ctx, s⟩ P := by
  refine h.jumpdest R.code (pc := 0x1a72) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 39) (by omega) fun _ h39 => ?_
  refine positionUpdate_reorder (pc := 0x1a73) R.code (.inr rfl) h39 (by omega) fun _ ordered => ?_
  have h66 := ordered.regas (G' := G) (c' := c + 66) (by omega) (by omega)
  exact positionUpdate_apply R h66 sign fits gas k

/-- From the loaded position word to the fee-owed computation. A zero change
checks that the position is nonempty and keeps the world. A nonzero change
checks the new liquidity and writes its low half, keeping the old liquidity
on the stack for the fee computation and preserving memory. -/
theorem positionUpdate_walk {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {G c : Nat} {slot up d pid tp off len in0 lo in1 : U256}
    {P : Frame.Running → Prop}
    (R : Req ctx)
    (h : Sh W s (positionLoadedStack (sget W ctx slot) slot up d pid tp off len in0 lo in1) m G c)
    (sign : U256.signextend 0xf d = d)
    (live : d = 0 → (sget W ctx slot).and mask128W ≠ 0)
    (fits : d ≠ 0 → positionLiquiditySum (sget W ctx slot) d >>> (128 : Nat) = 0)
    (gas : c + (if d = 0 then 84 else 24387) ≤ G)
    (k : ∀ t G', G ≤ G' → G' ≤ G + (if d = 0 then 0 else 24100) →
      Sh (if d = 0 then W else sstoreWorld W ctx.recipient slot
          (positionLiquidityStoreWord (sget W ctx slot) (positionLiquiditySum (sget W ctx slot) d)))
        t (positionFeeStack (sget W ctx slot) slot up d pid tp off len in0 lo in1)
        m G' (c + (if d = 0 then 84 else 24387)) →
      Reach ⟨0x173e, ctx, t⟩ P) :
    Reach ⟨0x1719, ctx, s⟩ P := by
  have branchGas : c + 38 ≤ G := by
    by_cases zero : d = 0
    · simp only [ite_eq_left zero] at gas
      omega
    · simp only [ite_eq_right zero] at gas
      omega
  refine positionUpdate_branch R h sign branchGas fun _ branch => ?_
  by_cases zero : d = 0
  · simp only [ite_eq_left zero] at gas k ⊢
    refine positionUpdate_zeroGuard R.code branch (live zero) (by omega) fun _ checked => ?_
    have h57 := checked.regas (G' := G) (c' := c + 57) (by omega) (by omega)
    refine positionUpdate_reorder (pc := 0x172c) R.code (.inl rfl) h57 (by omega) fun t ordered => ?_
    exact k t G (Nat.le_refl _) (by omega)
      (ordered.regas (G' := G) (c' := c + 84) (by omega) (by omega))
  · simp only [ite_eq_right zero] at gas k ⊢
    exact positionUpdate_nonzero R branch sign (fits zero) gas k

/-- **The position update of a removal, priced by what the walk knows** (pc `0x1719` to
`0x173e`, `3187` gas in place of `24387`): `positionUpdate_walk` for a nonzero change, with the
position word's slot warm (read at `0x1718`, `positionLoad_walk_priced`) and the word nonzero, so
its re-read costs `100` and its write at most `2900`. -/
theorem positionUpdate_walk_priced {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {G c : Nat} {slot up d pid tp off len in0 lo in1 : U256}
    {P : Frame.Running → Prop}
    (R : Req ctx)
    (h : Sh W s (positionLoadedStack (sget W ctx slot) slot up d pid tp off len in0 lo in1) m G c)
    (hot : (ctx.recipient, slot) ∈ s.accessedStorageKeys)
    (sign : U256.signextend 0xf d = d)
    (nonzero : d ≠ 0)
    (held : sget W ctx slot ≠ 0)
    (fits : positionLiquiditySum (sget W ctx slot) d >>> (128 : Nat) = 0)
    (gas : c + 3187 ≤ G)
    (k : ∀ t G', G ≤ G' → G' ≤ G + 2900 →
      Sh (sstoreWorld W ctx.recipient slot
          (positionLiquidityStoreWord (sget W ctx slot) (positionLiquiditySum (sget W ctx slot) d)))
        t (positionFeeStack (sget W ctx slot) slot up d pid tp off len in0 lo in1)
        m G' (c + 3187) →
      Reach ⟨0x173e, ctx, t⟩ P) :
    Reach ⟨0x1719, ctx, s⟩ P := by
  let old := sget W ctx slot
  refine Sh.warm (pc' := 0x1aa2) (R := fun t => Sh W t (positionLiquiditySum old d :: mask128W ::
    positionFeeStack old slot up d pid tp off len in0 lo in1) m G (c + 157)) hot ?_ ?_
  · intro P' kw
    refine positionUpdate_branch R h sign (by omega) fun _ branch => ?_
    rw [ite_eq_right nonzero]
    refine branch.jumpdest R.code (pc := 0x1a72) (jumpAt_trie (by decide +kernel)) (by omega)
      (c + 39) (by omega) fun _ h39 => ?_
    refine positionUpdate_reorder (pc := 0x1a73) R.code (.inr rfl) h39 (by omega) fun _ ordered => ?_
    have h66 := ordered.regas (G' := G) (c' := c + 66) (by omega) (by omega)
    refine positionUpdate_openAdd R.code h66 sign (by omega) fun _ opened => ?_
    refine positionUpdate_addDelta R opened sign fits positionUpdate_storeDest
      (by omega) (by change 21 + 6 < 1024; decide) fun _ added => ?_
    exact kw _ (added.regas (G' := G) (c' := c + 157) (by omega) (by omega))
  intro _ added hot'
  exact positionUpdate_store_warm R added hot' held (by omega) fun t G' lower upper done =>
    k t G' lower upper (done.regas (G' := G') (c' := c + 3187) (by have := done.le; omega) (by omega))

private abbrev ownerMask : U256 := Nat.toU256 (2 ^ 160 - 1)

/-- The 58-byte key is written at the free pointer by four overlapping word stores. -/
def positionKeyMemory (m : Memory) (owner : Address) (lo up salt : U256) : Memory :=
  (((m.write 0x326 salt.toBytes).write 0x306 up.toBytes).write 0x303 lo.toBytes).write
    0x300 owner.toU256.toBytes

/-- After hashing the packed key, the code clears the allocation and builds the mapping preimage
in the first two scratch words. -/
def positionLoadMemory (m : Memory) (key base : U256) : Memory :=
  ((((m.write 0x340 (0 : U256).toBytes).write 0x320 (0 : U256).toBytes).write
    0x300 (0 : U256).toBytes).write 0 key.toBytes).write 32 (base + 6).toBytes

private theorem positionKey_walk {s : Frame.State} {m : Memory} {G c : Nat}
    {up d pid tp off len in0 lo in1 salt : U256} {owner : Address} (R : Req ctx)
    (h : Sh W s [0x1c0, d, 0, 0x140, pid, tp, off, len, up, in0, lo, 0xa0, in1, 0x5a6bcfda] m G c)
    (paid : m.size = 768) (free : m.wordAt 0x40 = 0x300) (ownerWord : m.wordAt 0x1c0 = owner.toU256)
    (saltWord : m.wordAt 0x260 = salt) (gas : c + 150 ≤ G)
    (k : ∀ t, Sh W t [positionKey owner lo up salt, 0, 0x300, d, 0, 0x140, pid, tp, off, len, up,
      in0, lo, 0xa0, in1, 0x5a6bcfda] (positionKeyMemory m owner lo up salt) G (c + 150) →
      Reach ⟨0x16e8, ctx, t⟩ P) :
    Reach ⟨0x16aa, ctx, s⟩ P := by
  have push0On := (forks_opcodes _ R.fork).1
  let key := positionKey owner lo up salt
  let m1 := m.write 0x326 salt.toBytes
  let m2 := m1.write 0x306 up.toBytes
  let m3 := m2.write 0x303 lo.toBytes
  let packedMemory := positionKeyMemory m owner lo up salt
  have m1Size : m1.size = 864 := (size_mstore paid (by decide) 0x326 salt).trans (by decide)
  have m2Size : m2.size = 864 := (size_mstore m1Size (by decide) 0x306 up).trans (by decide)
  have m3Size : m3.size = 864 := (size_mstore m2Size (by decide) 0x303 lo).trans (by decide)
  have packedSize : packedMemory.size = 864 :=
    (size_mstore m3Size (by decide) 0x300 owner.toU256).trans (by decide)
  have keyHash : keccakBytes (Array.sliceD packedMemory.data 0x30c 0x3a 0) = key := by
    rw [← read_fst]
    have packedBytes := Memory.read_positionKeyBytes_eq m 0x300 owner up lo salt
    rw [Address.toU256_and_mask160] at packedBytes
    exact congrArg keccakBytes packedBytes
  refine h.jumpdest R.code (pc := 0x16aa) (jumpAt_trie (by decide +kernel)) (by omega) (c + 1) (by omega) fun _ h1 => ?_
  refine h1.push R.code (pc := 0x16ab) [0xa0] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change 14 < 1024; decide) 0xa0
    (c + 4) rfl (by omega) fun _ h4 => ?_
  refine h4.push R.code (pc := 0x16ad) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change 15 < 1024; decide) ownerMask
    (c + 7) rfl (by omega) fun _ h7 => ?_
  refine h7.dup R.code (pc := 0x16c2) 2 (v := 0x1c0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 16 < 1024; decide) (c + 10) (by omega) fun _ h10 => ?_
  refine h10.mload R.code (pc := 0x16c3) (nextAt_trie (by decide +kernel)) (by rw [paid]; decide)
    (by omega) (by change 16 < 1024; decide) (owner.toU256) (show m.wordAt 0x1c0 = _ from ownerWord) (c + 13) (by omega) fun _ h13 => ?_
  refine h13.bin R.code (pc := 0x16c4) (op := .and) rfl (nextAt_trie (by decide +kernel)) (by omega)
    (by change 15 < 1024; decide) (owner.toU256) (Address.toU256_and_mask160 owner) (c + 16) (by omega) fun _ h16 => ?_
  refine h16.swap R.code (pc := 0x16c5) 1
    (S' := [0x1c0, 0xa0, owner.toU256, d, 0, 0x140, pid, tp, off, len, up, in0, lo, 0xa0, in1, 0x5a6bcfda]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 19) (by omega) fun _ h19 => ?_
  refine h19.bin R.code (pc := 0x16c6) (op := .add) rfl (nextAt_trie (by decide +kernel)) (by omega)
    (by change 14 < 1024; decide) 0x260 rfl (c + 22) (by omega) fun _ h22 => ?_
  refine h22.mload R.code (pc := 0x16c7) (nextAt_trie (by decide +kernel)) (by rw [paid]; decide)
    (by omega) (by change 14 < 1024; decide) salt (show m.wordAt 0x260 = _ from saltWord) (c + 25) (by omega) fun _ h25 => ?_
  refine h25.swap R.code (pc := 0x16c8) 0
    (S' := [owner.toU256, salt, d, 0, 0x140, pid, tp, off, len, up, in0, lo, 0xa0, in1, 0x5a6bcfda]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 28) (by omega) fun _ h28 => ?_
  refine h28.push R.code (pc := 0x16c9) [0x40] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change 15 < 1024; decide) 0x40
    (c + 31) rfl (by omega) fun _ h31 => ?_
  refine h31.mload R.code (pc := 0x16cb) (nextAt_trie (by decide +kernel)) (by rw [paid]; decide)
    (by omega) (by change 15 < 1024; decide) 0x300 (show m.wordAt 0x40 = _ from free) (c + 34) (by omega) fun _ h34 => ?_
  refine h34.swap R.code (pc := 0x16cc) 1
    (S' := [salt, owner.toU256, 0x300, d, 0, 0x140, pid, tp, off, len, up, in0, lo, 0xa0, in1, 0x5a6bcfda]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 37) (by omega) fun _ h37 => ?_
  refine h37.push R.code (pc := 0x16cd) [0x26] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change 16 < 1024; decide) 0x26
    (c + 40) rfl (by omega) fun _ h40 => ?_
  refine h40.dup R.code (pc := 0x16cf) 3 (v := 0x300) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 17 < 1024; decide) (c + 43) (by omega) fun _ h43 => ?_
  refine h43.bin R.code (pc := 0x16d0) (op := .add) rfl (nextAt_trie (by decide +kernel)) (by omega)
    (by change 16 < 1024; decide) 0x326 rfl (c + 46) (by omega) fun _ h46 => ?_
  change Sh W _ [0x326, salt, owner.toU256, 0x300, d, 0, 0x140, pid, tp, off, len, up, in0, lo, 0xa0, in1, 0x5a6bcfda] m G (c + 46) at h46
  refine h46.mstore R.code (pc := 0x16d1) (k := 12) (nextAt_trie (by decide +kernel))
    (by rw [paid]; decide) (by omega) (c + 58) (by omega) fun _ h58 => ?_
  refine h58.dup R.code (pc := 0x16d2) 9 (v := up) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 15 < 1024; decide) (c + 61) (by omega) fun _ h61 => ?_
  refine h61.push R.code (pc := 0x16d3) [0x06] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change 16 < 1024; decide) 0x6
    (c + 64) rfl (by omega) fun _ h64 => ?_
  refine h64.dup R.code (pc := 0x16d5) 3 (v := 0x300) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 17 < 1024; decide) (c + 67) (by omega) fun _ h67 => ?_
  refine h67.bin R.code (pc := 0x16d6) (op := .add) rfl (nextAt_trie (by decide +kernel)) (by omega)
    (by change 16 < 1024; decide) 0x306 rfl (c + 70) (by omega) fun _ h70 => ?_
  change Sh W _ [0x306, up, owner.toU256, 0x300, d, 0, 0x140, pid, tp, off, len, up, in0, lo, 0xa0, in1, 0x5a6bcfda] m1 G (c + 70) at h70
  refine h70.mstore R.code (pc := 0x16d7) (k := 3) (nextAt_trie (by decide +kernel))
    (by rw [m1Size]; decide) (by omega) (c + 73) (by omega) fun _ h73 => ?_
  refine h73.dup R.code (pc := 0x16d8) 11 (v := lo) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 15 < 1024; decide) (c + 76) (by omega) fun _ h76 => ?_
  refine h76.push R.code (pc := 0x16d9) [0x03] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change 16 < 1024; decide) 0x3
    (c + 79) rfl (by omega) fun _ h79 => ?_
  refine h79.dup R.code (pc := 0x16db) 3 (v := 0x300) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 17 < 1024; decide) (c + 82) (by omega) fun _ h82 => ?_
  refine h82.bin R.code (pc := 0x16dc) (op := .add) rfl (nextAt_trie (by decide +kernel)) (by omega)
    (by change 16 < 1024; decide) 0x303 rfl (c + 85) (by omega) fun _ h85 => ?_
  change Sh W _ [0x303, lo, owner.toU256, 0x300, d, 0, 0x140, pid, tp, off, len, up, in0, lo, 0xa0, in1, 0x5a6bcfda] m2 G (c + 85) at h85
  refine h85.mstore R.code (pc := 0x16dd) (k := 3) (nextAt_trie (by decide +kernel))
    (by rw [m2Size]; decide) (by omega) (c + 88) (by omega) fun _ h88 => ?_
  refine h88.dup R.code (pc := 0x16de) 1 (v := 0x300) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 15 < 1024; decide) (c + 91) (by omega) fun _ h91 => ?_
  change Sh W _ [0x300, owner.toU256, 0x300, d, 0, 0x140, pid, tp, off, len, up, in0, lo, 0xa0, in1, 0x5a6bcfda] m3 G (c + 91) at h91
  refine h91.mstore R.code (pc := 0x16df) (k := 3) (nextAt_trie (by decide +kernel))
    (by rw [m3Size]; decide) (by omega) (c + 94) (by omega) fun _ h94 => ?_
  refine h94.push0 R.code (pc := 0x16e0) (by decide) (nextAt_trie (by decide +kernel)) push0On
    (by omega) (by change 14 < 1024; decide) (c + 96) (by omega) fun _ h96 => ?_
  refine h96.push R.code (pc := 0x16e1) [0x3a] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change 15 < 1024; decide) 0x3a
    (c + 99) rfl (by omega) fun _ h99 => ?_
  refine h99.push R.code (pc := 0x16e3) [0x0c] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change 16 < 1024; decide) 0xc
    (c + 102) rfl (by omega) fun _ h102 => ?_
  refine h102.dup R.code (pc := 0x16e5) 3 (v := 0x300) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 17 < 1024; decide) (c + 105) (by omega) fun _ h105 => ?_
  refine h105.bin R.code (pc := 0x16e6) (op := .add) rfl (nextAt_trie (by decide +kernel)) (by omega)
    (by change 16 < 1024; decide) 0x30c rfl (c + 108) (by omega) fun _ h108 => ?_
  change Sh W _ [0x30c, 0x3a, 0, 0x300, d, 0, 0x140, pid, tp, off, len, up, in0, lo, 0xa0, in1, 0x5a6bcfda] packedMemory G (c + 108) at h108
  refine h108.keccak R.code (pc := 0x16e7) (k := 42) (nextAt_trie (by decide +kernel))
    (by rw [packedSize]; decide) (by decide) (by omega) (by change 15 < 1024; decide) key keyHash
    (c + 150) (by omega) fun _ h150 => ?_
  exact k _ h150

/-- The position slot's derivation, up to its read (pc `0x16e8` to `0x1718`, `115` gas). -/
private theorem positionSlot_toRead {s : Frame.State} {m : Memory} {G c : Nat}
    {up d pid tp off len in0 lo in1 key base : U256} (R : Req ctx)
    (h150 : Sh W s [key, 0, 0x300, d, 0, 0x140, pid, tp, off, len, up, in0, lo, 0xa0, in1, 0x5a6bcfda]
      m G (c + 150))
    (packedSize : m.size = 864) (baseWordAtEntry : m.wordAt 0x80 = base) (gas : c + 265 ≤ G)
    (k : ∀ t,
      let slot := keccakTwoWords key (base + 6)
      Sh W t [slot, mask128W, up, d, 0, 0x140, pid, tp, off, len, slot, in0, lo, 0xa0,
        in1, 0x5a6bcfda] (positionLoadMemory m key base) G (c + 265) → Reach ⟨0x1718, ctx, t⟩ P) :
    Reach ⟨0x16e8, ctx, s⟩ P := by
  have push0On := (forks_opcodes _ R.fork).1
  let packedMemory := m
  let m5 := m.write 0x340 (0 : U256).toBytes
  let m6 := m5.write 0x320 (0 : U256).toBytes
  let m7 := m6.write 0x300 (0 : U256).toBytes
  let m8 := m7.write 0 key.toBytes
  let finalMemory := positionLoadMemory m key base
  let slot := keccakTwoWords key (base + 6)
  have m5Size : m5.size = 864 := (size_mstore packedSize (by decide) 0x340 0).trans (by decide)
  have m6Size : m6.size = 864 := (size_mstore m5Size (by decide) 0x320 0).trans (by decide)
  have m7Size : m7.size = 864 := (size_mstore m6Size (by decide) 0x300 0).trans (by decide)
  have m8Size : m8.size = 864 := (size_mstore m7Size (by decide) 0 key).trans (by decide)
  have finalSize : finalMemory.size = 864 := (size_mstore m8Size (by decide) 32 (base + 6)).trans (by decide)
  have baseWord : m8.wordAt 0x80 = base := by
    dsimp only [m8, m7, m6, m5]
    iterate 4 rw [wordAt_mstore_ne _ 0x80 _ _ (by decide)]
    exact baseWordAtEntry
  have slotHash : keccakBytes (Array.sliceD finalMemory.data 0 64 0) = slot :=
    scratch_hash finalMemory key (base + 6)
      ((wordAt_mstore_ne m8 0 32 (base + 6) (by decide)).trans (wordAt_mstore m7 0 key))
      (wordAt_mstore m8 32 (base + 6))
  refine h150.swap R.code (pc := 0x16e8) 1
    (S' := [0x300, 0, key, d, 0, 0x140, pid, tp, off, len, up, in0, lo, 0xa0, in1, 0x5a6bcfda]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 153) (by omega) fun _ h153 => ?_
  refine h153.dup R.code (pc := 0x16e9) 1 (v := 0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 16 < 1024; decide) (c + 156) (by omega) fun _ h156 => ?_
  refine h156.push R.code (pc := 0x16ea) [0x40] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change 17 < 1024; decide) 0x40
    (c + 159) rfl (by omega) fun _ h159 => ?_
  refine h159.dup R.code (pc := 0x16ec) 2 (v := 0x300) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 18 < 1024; decide) (c + 162) (by omega) fun _ h162 => ?_
  refine h162.bin R.code (pc := 0x16ed) (op := .add) rfl (nextAt_trie (by decide +kernel)) (by omega)
    (by change 17 < 1024; decide) 0x340 rfl (c + 165) (by omega) fun _ h165 => ?_
  change Sh W _ [0x340, 0, 0x300, 0, key, d, 0, 0x140, pid, tp, off, len, up, in0, lo, 0xa0, in1, 0x5a6bcfda] packedMemory G (c + 165) at h165
  refine h165.mstore R.code (pc := 0x16ee) (k := 3) (nextAt_trie (by decide +kernel))
    (by rw [packedSize]; decide) (by omega) (c + 168) (by omega) fun _ h168 => ?_
  refine h168.dup R.code (pc := 0x16ef) 1 (v := 0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 16 < 1024; decide) (c + 171) (by omega) fun _ h171 => ?_
  refine h171.push R.code (pc := 0x16f0) [0x20] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change 17 < 1024; decide) 0x20
    (c + 174) rfl (by omega) fun _ h174 => ?_
  refine h174.dup R.code (pc := 0x16f2) 2 (v := 0x300) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 18 < 1024; decide) (c + 177) (by omega) fun _ h177 => ?_
  refine h177.bin R.code (pc := 0x16f3) (op := .add) rfl (nextAt_trie (by decide +kernel)) (by omega)
    (by change 17 < 1024; decide) 0x320 rfl (c + 180) (by omega) fun _ h180 => ?_
  change Sh W _ [0x320, 0, 0x300, 0, key, d, 0, 0x140, pid, tp, off, len, up, in0, lo, 0xa0, in1, 0x5a6bcfda] m5 G (c + 180) at h180
  refine h180.mstore R.code (pc := 0x16f4) (k := 3) (nextAt_trie (by decide +kernel))
    (by rw [m5Size]; decide) (by omega) (c + 183) (by omega) fun _ h183 => ?_
  change Sh W _ [0x300, 0, key, d, 0, 0x140, pid, tp, off, len, up, in0, lo, 0xa0, in1, 0x5a6bcfda] m6 G (c + 183) at h183
  refine h183.mstore R.code (pc := 0x16f5) (k := 3) (nextAt_trie (by decide +kernel))
    (by rw [m6Size]; decide) (by omega) (c + 186) (by omega) fun _ h186 => ?_
  refine h186.push0 R.code (pc := 0x16f6) (by decide) (nextAt_trie (by decide +kernel)) push0On
    (by omega) (by change 14 < 1024; decide) (c + 188) (by omega) fun _ h188 => ?_
  change Sh W _ [0, key, d, 0, 0x140, pid, tp, off, len, up, in0, lo, 0xa0, in1, 0x5a6bcfda] m7 G (c + 188) at h188
  refine h188.mstore R.code (pc := 0x16f7) (k := 3) (nextAt_trie (by decide +kernel))
    (by rw [m7Size]; decide) (by omega) (c + 191) (by omega) fun _ h191 => ?_
  refine h191.push R.code (pc := 0x16f8) [0x06] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change 13 < 1024; decide) 0x6
    (c + 194) rfl (by omega) fun _ h194 => ?_
  refine h194.push R.code (pc := 0x16fa) [0x80] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change 14 < 1024; decide) 0x80
    (c + 197) rfl (by omega) fun _ h197 => ?_
  change Sh W _ [0x80, 0x6, d, 0, 0x140, pid, tp, off, len, up, in0, lo, 0xa0, in1, 0x5a6bcfda] m8 G (c + 197) at h197
  refine h197.mload R.code (pc := 0x16fc) (nextAt_trie (by decide +kernel)) (by rw [m8Size]; decide)
    (by omega) (by change 14 < 1024; decide) base (show m8.wordAt 0x80 = _ from baseWord) (c + 200) (by omega) fun _ h200 => ?_
  refine h200.bin R.code (pc := 0x16fd) (op := .add) rfl (nextAt_trie (by decide +kernel)) (by omega)
    (by change 13 < 1024; decide) (base + 6) rfl (c + 203) (by omega) fun _ h203 => ?_
  refine h203.push R.code (pc := 0x16fe) [0x20] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change 14 < 1024; decide) 0x20
    (c + 206) rfl (by omega) fun _ h206 => ?_
  change Sh W _ [0x20, (base + 6), d, 0, 0x140, pid, tp, off, len, up, in0, lo, 0xa0, in1, 0x5a6bcfda] m8 G (c + 206) at h206
  refine h206.mstore R.code (pc := 0x1700) (k := 3) (nextAt_trie (by decide +kernel))
    (by rw [m8Size]; decide) (by omega) (c + 209) (by omega) fun _ h209 => ?_
  refine h209.push R.code (pc := 0x1701) [0x40] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change 13 < 1024; decide) 0x40
    (c + 212) rfl (by omega) fun _ h212 => ?_
  refine h212.push0 R.code (pc := 0x1703) (by decide) (nextAt_trie (by decide +kernel)) push0On
    (by omega) (by change 14 < 1024; decide) (c + 214) (by omega) fun _ h214 => ?_
  change Sh W _ [0, 0x40, d, 0, 0x140, pid, tp, off, len, up, in0, lo, 0xa0, in1, 0x5a6bcfda] finalMemory G (c + 214) at h214
  refine h214.keccak R.code (pc := 0x1704) (k := 42) (nextAt_trie (by decide +kernel))
    (by rw [finalSize]; decide) (by decide) (by omega) (by change 13 < 1024; decide) slot slotHash
    (c + 256) (by omega) fun _ h256 => ?_
  refine h256.swap R.code (pc := 0x1705) 7
    (S' := [up, d, 0, 0x140, pid, tp, off, len, slot, in0, lo, 0xa0, in1, 0x5a6bcfda]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 259) (by omega) fun _ h259 => ?_
  refine h259.push R.code (pc := 0x1706) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change 14 < 1024; decide) mask128W
    (c + 262) rfl (by omega) fun _ h262 => ?_
  exact h262.dup R.code (pc := 0x1717) 9 (v := slot) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 15 < 1024; decide) (c + 265) (by omega) k

private theorem positionSlot_walk {s : Frame.State} {m : Memory} {G c : Nat}
    {up d pid tp off len in0 lo in1 key base : U256} (R : Req ctx)
    (h150 : Sh W s [key, 0, 0x300, d, 0, 0x140, pid, tp, off, len, up, in0, lo, 0xa0, in1, 0x5a6bcfda]
      m G (c + 150))
    (packedSize : m.size = 864) (baseWordAtEntry : m.wordAt 0x80 = base) (gas : c + 2365 ≤ G)
    (k : ∀ t G', G ≤ G' → G' ≤ G + 2000 →
      let slot := keccakTwoWords key (base + 6)
      Sh W t [(sget W ctx slot), mask128W, up, d, 0, 0x140, pid, tp, off, len, slot, in0, lo, 0xa0,
        in1, 0x5a6bcfda] (positionLoadMemory m key base) G' (c + 2365) → Reach ⟨0x1719, ctx, t⟩ P) :
    Reach ⟨0x16e8, ctx, s⟩ P := by
  refine positionSlot_toRead R h150 packedSize baseWordAtEntry (by omega) fun _ h265 => ?_
  exact h265.sload R.code (pc := 0x1718) (nextAt_trie (by decide +kernel)) R.fork (by omega)
    (by change 15 < 1024; decide) (c + 2365) (by omega) k

/-- `positionSlot_walk`, handing on the position slot's warmth after its read. -/
private theorem positionSlot_walk_priced {s : Frame.State} {m : Memory} {G c : Nat}
    {up d pid tp off len in0 lo in1 key base : U256} (R : Req ctx)
    (h150 : Sh W s [key, 0, 0x300, d, 0, 0x140, pid, tp, off, len, up, in0, lo, 0xa0, in1, 0x5a6bcfda]
      m G (c + 150))
    (packedSize : m.size = 864) (baseWordAtEntry : m.wordAt 0x80 = base) (gas : c + 2365 ≤ G)
    (k : ∀ t G', G ≤ G' → G' ≤ G + 2000 →
      let slot := keccakTwoWords key (base + 6)
      Sh W t [(sget W ctx slot), mask128W, up, d, 0, 0x140, pid, tp, off, len, slot, in0, lo, 0xa0,
        in1, 0x5a6bcfda] (positionLoadMemory m key base) G' (c + 2365) →
      (ctx.recipient, slot) ∈ t.accessedStorageKeys → Reach ⟨0x1719, ctx, t⟩ P) :
    Reach ⟨0x16e8, ctx, s⟩ P := by
  refine positionSlot_toRead R h150 packedSize baseWordAtEntry (by omega) fun _ h265 => ?_
  exact h265.sload_mark R.code (pc := 0x1718) (nextAt_trie (by decide +kernel)) R.fork (by omega)
    (by change 15 < 1024; decide) (c + 2365) (by omega) k

/-- The deployed bytecode packs and hashes the position key, hashes the position mapping slot,
and loads its liquidity word. The gas bound charges the storage read at the cold rate. -/
theorem positionLoad_walk {s : Frame.State} {m : Memory} {G c : Nat}
    {up d pid tp off len in0 lo in1 base salt : U256} {owner : Address} (R : Req ctx)
    (h : Sh W s [0x1c0, d, 0, 0x140, pid, tp, off, len, up, in0, lo, 0xa0, in1, 0x5a6bcfda] m G c)
    (paid : m.size = 768) (free : m.wordAt 0x40 = 0x300) (ownerWord : m.wordAt 0x1c0 = owner.toU256)
    (saltWord : m.wordAt 0x260 = salt) (baseWord : m.wordAt 0x80 = base) (gas : c + 2365 ≤ G)
    (k : ∀ t G', G ≤ G' → G' ≤ G + 2000 →
      let slot := positionSlot base owner lo up salt
      Sh W t [(sget W ctx slot), mask128W, up, d, 0, 0x140, pid, tp, off, len, slot, in0, lo, 0xa0,
        in1, 0x5a6bcfda] (positionLoadMemory (positionKeyMemory m owner lo up salt)
          (positionKey owner lo up salt) base) G' (c + 2365) → Reach ⟨0x1719, ctx, t⟩ P) :
    Reach ⟨0x16aa, ctx, s⟩ P := by
  have m1 := (size_mstore paid (by decide) 0x326 salt).trans
    (by decide : memorySizeAfterAccess 768 0x326 32 = 864)
  have m2 := (size_mstore m1 (by decide) 0x306 up).trans
    (by decide : memorySizeAfterAccess 864 0x306 32 = 864)
  have m3 := (size_mstore m2 (by decide) 0x303 lo).trans
    (by decide : memorySizeAfterAccess 864 0x303 32 = 864)
  have packedSize : (positionKeyMemory m owner lo up salt).size = 864 :=
    (size_mstore m3 (by decide) 0x300 owner.toU256).trans (by decide)
  have packedBase : (positionKeyMemory m owner lo up salt).wordAt 0x80 = base := by
    unfold positionKeyMemory
    iterate 4 rw [wordAt_mstore_ne _ 0x80 _ _ (by decide)]
    exact baseWord
  refine positionKey_walk R h paid free ownerWord saltWord (by omega) fun _ hk => ?_
  exact positionSlot_walk R hk packedSize packedBase gas k

/-- `positionLoad_walk`, handing on the position slot's warmth after its read (`0x1718`), so the
position update re-reads it at the warm price (`positionUpdate_walk_priced`). -/
theorem positionLoad_walk_priced {s : Frame.State} {m : Memory} {G c : Nat}
    {up d pid tp off len in0 lo in1 base salt : U256} {owner : Address} (R : Req ctx)
    (h : Sh W s [0x1c0, d, 0, 0x140, pid, tp, off, len, up, in0, lo, 0xa0, in1, 0x5a6bcfda] m G c)
    (paid : m.size = 768) (free : m.wordAt 0x40 = 0x300) (ownerWord : m.wordAt 0x1c0 = owner.toU256)
    (saltWord : m.wordAt 0x260 = salt) (baseWord : m.wordAt 0x80 = base) (gas : c + 2365 ≤ G)
    (k : ∀ t G', G ≤ G' → G' ≤ G + 2000 →
      let slot := positionSlot base owner lo up salt
      Sh W t [(sget W ctx slot), mask128W, up, d, 0, 0x140, pid, tp, off, len, slot, in0, lo, 0xa0,
        in1, 0x5a6bcfda] (positionLoadMemory (positionKeyMemory m owner lo up salt)
          (positionKey owner lo up salt) base) G' (c + 2365) →
      (ctx.recipient, slot) ∈ t.accessedStorageKeys → Reach ⟨0x1719, ctx, t⟩ P) :
    Reach ⟨0x16aa, ctx, s⟩ P := by
  have m1 := (size_mstore paid (by decide) 0x326 salt).trans
    (by decide : memorySizeAfterAccess 768 0x326 32 = 864)
  have m2 := (size_mstore m1 (by decide) 0x306 up).trans
    (by decide : memorySizeAfterAccess 864 0x306 32 = 864)
  have m3 := (size_mstore m2 (by decide) 0x303 lo).trans
    (by decide : memorySizeAfterAccess 864 0x303 32 = 864)
  have packedSize : (positionKeyMemory m owner lo up salt).size = 864 :=
    (size_mstore m3 (by decide) 0x300 owner.toU256).trans (by decide)
  have packedBase : (positionKeyMemory m owner lo up salt).wordAt 0x80 = base := by
    unfold positionKeyMemory
    iterate 4 rw [wordAt_mstore_ne _ 0x80 _ _ (by decide)]
    exact baseWord
  refine positionKey_walk R h paid free ownerWord saltWord (by omega) fun _ hk => ?_
  exact positionSlot_walk_priced R hk packedSize packedBase gas k

end Blanc.Lift.UniswapV4.PoolManager.GasModify

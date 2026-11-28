import Blanc.Lift.UniswapV4.PoolManager.SwapEntrySlice
import Blanc.Lift.UniswapV4.PoolManager.SwapExit

/-!
# Pool.swap entry on the deployed PoolManager

The internal call at 0x4959 allocates a three-word SwapResult, clears its fields,
reads slot0 and selects the pool's protocol fee for the swap direction.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits Blanc.CL

/-- Memory immediately after the allocator and the three zero stores at 0x4969. -/
def swapResultInit (mem : Memory) (ptr : U256) : Memory :=
  (((mem.write 64 (ptr + Nat.toU256 96).toBytes).write ptr.toNat (0 : U256).toBytes).write
    (ptr + Bytes.toU256 [32]).toNat (0 : U256).toBytes).write
    (ptr + Bytes.toU256 [64]).toNat (0 : U256).toBytes

private abbrev mask12W := Bytes.toU256 [15, 255]

private def directionFeeWord (slot : U256) (forward : Bool) : U256 :=
  (slot >>> (if forward then 184 else 196)).and mask12W

/-- The directional fee read from the packed word agrees with both branches of
ProtocolFeeLibrary on its 24-bit protocol-fee field. -/
theorem directionFeeWord_value (slot : U256) (forward : Bool) :
    (directionFeeWord slot forward).toNat =
      let packed := Blanc.Chain.bits slot.toNat 184 24
      if forward then ProtocolFeeLibrary.getZeroForOneFee packed
      else ProtocolFeeLibrary.getOneForZeroFee packed := by
  have hm : mask12W.toNat = 2^12 - 1 := by decide
  cases forward <;>
    simp only [directionFeeWord, Bool.false_eq_true, ite_false, ite_true, U256.toNat_and,
      U256.toNat_shiftRight, hm, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
      Blanc.Chain.bits, ProtocolFeeLibrary.getZeroForOneFee, ProtocolFeeLibrary.getOneForZeroFee] <;> omega

/-- The `Pool.swap` entry reaches the common fee calculation with the allocator's
exact memory image, the original world, the pool's slot0 and the selected protocol fee. -/
theorem swapEntryPrefix_spec [origin : SpineOrigin] {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {base params ret ptr : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_4959_c154 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = base :: params :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (hf : M.wordAt 64 = ptr)
    (k : ∀ nx, SFunc.RunSpine cert nx t_499a_c84 endN → nx.start.context = ctx →
      let N := swapResultInit M ptr
      let raw := N.wordAt (params + Bytes.toU256 [64]).toNat
      let slot := sget W ctx.recipient base
      nx.start.state.stack = ret :: params :: (ptr + Bytes.toU256 [32]) :: (ptr + Bytes.toU256 [64]) ::
        ptr :: directionFeeWord slot (decide (raw ≠ 0)) :: 0 :: raw.eqCheck 0 :: slot :: base :: ptr :: rest →
      nx.start.state.memory.ByteEq N → nx.start.state.world = W →
      ptr.toNat + 96 < 2 ^ 64 → SpineSegAt P Q nx endN) :
    SpineSegAt P Q nd endN := by
  dsimp only [t_4959_c154] at hs
  step_w_all
  norm_stack hst
  rw [show (Bytes.toU256 [64]).toNat = 64 by decide, hf] at hst
  refine cpsW_callNext nw_ok hs hc hst hm hw
    (fun nx g ek hg hs hc hst hm => by
      rw [show cert.prog[151]? = some t_2df6_c151 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      exact c151_spec hs hc hst hm)
    (fun _ mid _ _ _ _ _ _ hc hpost hw hs => ?_)
  obtain ⟨hst, hm, hlo, hhi⟩ := hpost
  have hb : ptr.toNat + 96 < 2 ^ 64 := by
    rw [toNat_add_toU256 _ (by decide)] at hlo hhi
    have := U256.toNat_lt ptr
    omega
  dsimp only [t_4969_c154] at hs
  step_w_all
  norm_stack hst
  let N := swapResultInit M ptr
  let raw := N.wordAt (params + Bytes.toU256 [64]).toNat
  let slot := sget W ctx.recipient base
  change Memory.ByteEq _ N at hm
  change _ = Bytes.toU256 [86,245] :: (Bytes.toU256 []).eqCheck ((raw.eqCheck 0).eqCheck 0) ::
    params :: (ptr + Bytes.toU256 [32]) :: (ptr + Bytes.toU256 [64]) :: ptr :: ret :: 0 ::
    raw.eqCheck 0 :: slot :: base :: ptr :: rest at hst
  apply cpsW_branch hs hc hst hm hw
  · intro nx hz hs hc hst hm hw
    have hraw : raw ≠ 0 := by
      change (Bytes.toU256 []).eqCheck ((raw.eqCheck 0).eqCheck 0) = 0 at hz
      intro h
      rw [h] at hz
      exact absurd hz (by decide)
    dsimp only [t_4991_c154] at hs
    iterate 6 step_w
    norm_stack hst
    refine k nx hs hc ?_ hm hw hb
    change _ = ret :: params :: _ :: _ :: ptr :: directionFeeWord slot (decide (raw ≠ 0)) :: _
    rw [decide_eq_true hraw]
    simpa only [directionFeeWord, ite_true, show (Bytes.toU256 [184]).toNat = 184 by decide] using hst
  · intro nx hn hs hc hst hm hw
    have hraw : raw = 0 := by
      change (Bytes.toU256 []).eqCheck ((raw.eqCheck 0).eqCheck 0) ≠ 0 at hn
      by_contra h
      rw [iszero_iszero, ite_eq_right h] at hn
      exact absurd (by decide) hn
    dsimp only [t_56f5_c154] at hs
    step_w_all
    norm_stack hst
    apply cpsW_jump hs hc hst hm hw
    intro nx g hg hs hc hst hm hw
    rw [show cert.prog[84]? = some t_499a_c84 from rfl] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    refine k nx hs hc ?_ hm hw hb
    change _ = ret :: params :: _ :: _ :: ptr :: directionFeeWord slot (decide (raw ≠ 0)) :: _
    rw [decide_eq_false (show ¬ raw ≠ 0 from fun h => h hraw)]
    simpa only [directionFeeWord, Bool.false_eq_true, ite_false,
      show (Bytes.toU256 [196]).toNat = 196 by decide] using hst

private abbrev mask24W := Bytes.toU256 [255, 255, 255]
private abbrev millionW := Bytes.toU256 [15, 66, 64]

private theorem mask24_read (x : U256) : (x.and mask24W).toNat = x.toNat % 2^24 := by
  rw [U256.toNat_and, show mask24W.toNat = 2^24 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

private def combinedFeeWord (pf lp : U256) : U256 :=
  let p := pf.and mask12W
  let l := lp.and mask24W
  p + l - (p * l) / millionW

private theorem combinedFee_read (pf lp : U256) : ((combinedFeeWord pf lp).and mask24W).toNat =
    ProtocolFeeLibrary.calculateSwapFee pf.toNat lp.toNat := by
  have hp : (pf.and mask12W).toNat = pf.toNat % 4096 := by
    rw [U256.toNat_and, show mask12W.toNat = 2^12-1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have hpLt := Nat.mod_lt pf.toNat (by decide : 0 < 4096)
  have hlLt := Nat.mod_lt lp.toNat (by decide : 0 < 2^24)
  have hprod : pf.toNat % 4096 * (lp.toNat % 2^24) < 2^256 :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hpLt hlLt) (by decide)
  unfold combinedFeeWord ProtocolFeeLibrary.calculateSwapFee
  rw [mask24_read, toNat_sub_eq_subW, toNat_add_eq_addW, U256.toNat_div (by decide),
    toNat_mul_eq_mulW, hp, mask24_read, show millionW.toNat = 1000000 by decide]
  simp only [addW, mulW, Nat.mod_eq_of_lt hprod, Nat.mod_eq_of_lt (show
    pf.toNat % 4096 + lp.toNat % 2^24 < 2^256 by omega), subW, ProtocolFeeLibrary.pipsDenominator]

/-- The internal fee check returns exactly when the 24-bit LP fee on that
returning path is at most one million. -/
theorem c172_spec {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {P : Frame.Run.Node → Prop}
    {ctx : CallContext} {M : Memory} {lp ret : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_368e_c172 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = lp :: ret :: rest) (hm : nd.start.state.memory.ByteEq M) :
    SpineSeg P (fun mid => (lp.and mask24W).toNat ≤ LPFeeLibrary.maxLPFee ∧
      mid.start.state.stack = rest ∧ mid.start.state.memory.ByteEq M) nd endN := by
  dsimp only [t_368e_c172] at hs
  step_cps_all
  apply cps_branch hs hc hst hm
  · intro nx hz hs hc hst hm
    dsimp only [t_369e_c172] at hs
    step_cps_all
    apply cps_ret hs hst hm
    intro mid _ _ hst hm
    refine ⟨?_, hst, hm⟩
    have hl := U256.gtCheck_eq_zero_iff.mp hz
    rw [U256.lt_iff_toNat_lt_toNat] at hl
    change ¬ millionW.toNat < (mask24W.and lp).toNat at hl
    rw [show mask24W.and lp = lp.and mask24W from U256.and_comm _ _] at hl
    exact Nat.le_of_not_gt hl
  · intro nx _ hs _ _ _
    exact spineSeg_noSStore_alwaysHalts (by decide +kernel) (by decide) hs

/-- At the join after LP fee selection, c84 either forwards the LP fee or
combines the two fees and reaches the exact-output guard at 0x4a07. -/
theorem swapFeeJoin_spec [origin : SpineOrigin] {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {lp price ret params amount zero result pf : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_49fd_c84 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = lp :: price :: ret :: params :: amount :: zero :: result :: pf :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (hpf : pf.toNat < 4096) (hlp : lp.toNat < 2^24)
    (k : ∀ nx feeW, SFunc.RunSpine cert nx t_4a07_c85 endN → nx.start.context = ctx →
      nx.start.state.stack = feeW :: price :: ret :: params :: amount :: zero :: result :: pf :: rest →
      nx.start.state.memory.ByteEq M → nx.start.state.world = W →
      (feeW.and mask24W).toNat =
        (if pf.toNat = 0 then lp.toNat else ProtocolFeeLibrary.calculateSwapFee pf.toNat lp.toNat) →
      SpineSegAt P Q nx endN) :
    SpineSegAt P Q nd endN := by
  dsimp only [t_49fd_c84] at hs
  step_w_all
  have hmask : (pf.and (Bytes.toU256 [255,255])).toNat = pf.toNat := by
    rw [U256.toNat_and, show (Bytes.toU256 [255,255]).toNat = 2^16-1 by decide,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  apply cpsW_branch hs hc hst hm hw
  · intro nx hz hs hc hst hm hw
    have hp0 : pf.toNat = 0 := by rw [← hmask, hz]; rfl
    refine k nx lp hs hc hst hm hw ?_
    rw [ite_eq_left hp0, mask24_read, Nat.mod_eq_of_lt hlp]
  · intro nx hn hs hc hst hm hw
    have hp0 : pf.toNat ≠ 0 := fun e => hn (U256.toNat_inj _ _ (hmask.trans e))
    dsimp only [t_56cb_c84] at hs
    step_w_all
    apply cpsW_jump hs hc hst hm hw
    intro nx g hg hs hc hst hm hw
    rw [show cert.prog[85]? = some t_4a07_c85 from rfl] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    refine k nx (combinedFeeWord pf lp) hs hc hst hm hw ?_
    rw [ite_eq_right hp0, combinedFee_read]


/-- Initial pool values written into the three result words before the first step. -/
def swapResultLoad (mem : Memory) (ptr slot liquidity : U256) : Memory :=
  ((mem.write ptr.toNat (mask160W.and slot).toBytes).write
    (ptr + Bytes.toU256 [32]).toNat (U256.signextend 2 (slot >>> 160)).toBytes).write
    (ptr + Bytes.toU256 [64]).toNat (liquidity.and mask128W).toBytes

private abbrev overrideW := Bytes.toU256 [64,0,0]
private abbrev clearedW := Bytes.toU256 [191,255,255]

private theorem override_guard (x : U256) :
    (Bytes.toU256 []).eqCheck ((((x.and overrideW).eqCheck 0).eqCheck 0)) = 0 ↔
      LPFeeLibrary.isOverride x.toNat = true := by
  rw [iszero_iszero]
  have hval : (x.and overrideW).toNat = x.toNat &&& 0x400000 := by
    rw [U256.toNat_and, show overrideW.toNat = 0x400000 by decide]
  by_cases h : x.and overrideW = 0
  · rw [ite_eq_left h, LPFeeLibrary.isOverride, ← hval, h]
    decide
  · rw [ite_eq_right h, LPFeeLibrary.isOverride, ← hval]
    have hn : (x.and overrideW).toNat ≠ 0 := fun e => h (U256.toNat_inj _ _ e)
    simp only [bne_iff_ne]
    exact ⟨fun _ => hn, fun _ => by decide⟩

/-- The result is populated from pool storage, and the LP fee handed to the
fee calculation agrees with the model's stored-or-validated-override choice. -/
theorem swapLpSelect_spec [origin : SpineOrigin] {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {ret params ptr pf dir slot base : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_499a_c84 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = ret :: params :: (ptr + Bytes.toU256 [32]) ::
      (ptr + Bytes.toU256 [64]) :: ptr :: pf :: 0 :: dir :: slot :: base :: ptr :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ nx lp, SFunc.RunSpine cert nx t_49fd_c84 endN → nx.start.context = ctx →
      let N := swapResultLoad M ptr slot (sget W ctx.recipient (base + 3))
      let o := (N.wordAt (params + Bytes.toU256 [128]).toNat).toNat
      nx.start.state.stack = lp :: mask160W.and slot :: ret :: params :: M.wordAt params.toNat ::
        0 :: ptr :: pf :: 0 :: dir :: slot :: base :: ptr :: rest →
      nx.start.state.memory.ByteEq N → nx.start.state.world = W → lp.toNat < 2^24 →
      (if LPFeeLibrary.isOverride o then LPFeeLibrary.removeOverrideFlagAndValidate o
        else some (Blanc.Chain.bits slot.toNat 208 24)) = some lp.toNat → SpineSegAt P Q nx endN) :
    SpineSegAt P Q nd endN := by
  dsimp only [t_499a_c84] at hs
  step_w_all
  norm_stack hst
  let N := swapResultLoad M ptr slot (sget W ctx.recipient (base + 3))
  let o := N.wordAt (params + Bytes.toU256 [128]).toNat
  change Memory.ByteEq _ N at hm
  change _ = Bytes.toU256 [86,230] :: (Bytes.toU256 []).eqCheck (((o.and overrideW).eqCheck 0).eqCheck 0) ::
    o :: mask160W.and slot :: ret :: params :: M.wordAt params.toNat :: 0 :: ptr :: pf ::
    0 :: dir :: slot :: base :: ptr :: rest at hst
  apply cpsW_branch hs hc hst hm hw
  · intro nx hz hs hc hst hm hw
    have ho := (override_guard o).mp hz
    dsimp only [t_49f0_c84] at hs
    step_w_all
    refine cpsW_callNext nw_ok hs hc hst hm hw
      (fun nx g ek hg hs hc hst hm => by
        rw [show cert.prog[172]? = some t_368e_c172 from rfl] at hg
        obtain ⟨rfl⟩ := Option.some.inj hg
        exact c172_spec hs hc hst hm)
      (fun _ mid _ _ _ _ _ _ hc hpost hw hs => ?_)
    obtain ⟨hfee, hst, hm⟩ := hpost
    let l := clearedW.and o
    have hl : l.toNat = o.toNat &&& 0xBFFFFF := by
      rw [show l = clearedW.and o from rfl, U256.toNat_and,
        show clearedW.toNat = 0xBFFFFF by decide, Nat.land_comm]
    have hb : l.toNat < 2^24 := hl ▸ lt_of_le_of_lt Nat.and_le_right (by decide)
    change (l.and mask24W).toNat ≤ _ at hfee
    rw [mask24_read, Nat.mod_eq_of_lt hb] at hfee
    refine k mid l hs hc hst hm hw hb ?_
    change (if LPFeeLibrary.isOverride o.toNat then _ else _) = _
    rw [ite_eq_left ho]
    change LPFeeLibrary.removeOverrideFlagAndValidate o.toNat = some l.toNat
    rw [LPFeeLibrary.removeOverrideFlagAndValidate, ← hl, ite_eq_left hfee]
  · intro nx hn hs hc hst hm hw
    have ho : LPFeeLibrary.isOverride o.toNat ≠ true := fun e => hn ((override_guard o).mpr e)
    dsimp only [t_56e6_c84] at hs
    step_w_all
    apply cpsW_jump hs hc hst hm hw
    intro nx g hg hs hc hst hm hw
    rw [show cert.prog[175]? = some t_49fd_c84 from rfl] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    let l := mask24W.and (slot >>> 208)
    have hl : l.toNat = Blanc.Chain.bits slot.toNat 208 24 := by
      rw [show l = (slot >>> 208).and mask24W from U256.and_comm _ _, mask24_read,
        U256.toNat_shiftRight, Nat.shiftRight_eq_div_pow, Blanc.Chain.bits]
    refine k nx l hs hc hst hm hw (hl ▸ Nat.mod_lt _ (by decide)) ?_
    change (if LPFeeLibrary.isOverride o.toNat then _ else _) = _
    rw [ite_eq_right ho, hl]


/-- From the deployed Pool.swap entry through fee selection, both the directional
protocol fee and the combined fee agree with swapFees, including override validation. -/
theorem swapEntryFees_spec [origin : SpineOrigin] {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {base params ret ptr : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_4959_c154 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = base :: params :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (hf : M.wordAt 64 = ptr)
    (k : ∀ nx fee pf lp, SFunc.RunSpine cert nx t_4a07_c85 endN → nx.start.context = ctx →
      let init := swapResultInit M ptr
      let raw := init.wordAt (params + Bytes.toU256 [64]).toNat
      let slot := sget W ctx.recipient base
      let N := swapResultLoad init ptr slot (sget W ctx.recipient (base + 3))
      nx.start.state.stack = fee :: mask160W.and slot :: ret :: params :: init.wordAt params.toNat ::
        0 :: ptr :: pf :: 0 :: raw.eqCheck 0 :: slot :: base :: ptr :: rest →
      nx.start.state.memory.ByteEq N → nx.start.state.world = W → ptr.toNat + 96 < 2^64 →
      swapFees (Blanc.Chain.bits slot.toNat 184 24) (decide (raw ≠ 0))
        (Blanc.Chain.bits slot.toNat 208 24) (N.wordAt (params + Bytes.toU256 [128]).toNat).toNat =
        some (pf.toNat, lp, (fee.and mask24W).toNat) → SpineSegAt P Q nx endN) :
    SpineSegAt P Q nd endN := by
  apply swapEntryPrefix_spec hs hc hst hm hw hf
  intro nx hs hc init raw slot hst hm hw hb
  apply swapLpSelect_spec hs hc hst hm hw
  intro nx lp hs hc N o hst hm hw hlp hsel
  let pf := directionFeeWord slot (decide (raw ≠ 0))
  have hp : pf.toNat < 4096 := by
    change (U256.and _ mask12W).toNat < 4096
    rw [U256.toNat_and, show mask12W.toNat = 2^12-1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  apply swapFeeJoin_spec hs hc hst hm hw hp hlp
  intro nx fee hs hc hst hm hw hfee
  refine k nx fee pf lp.toNat hs hc hst hm hw hb ?_
  unfold swapFees
  rw [hsel, ← directionFeeWord_value, hfee]
  rfl

end Blanc.Lift.UniswapV4.PoolManager

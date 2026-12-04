import Blanc.Uniswap.V4.Proof.FeeAccrual
import Blanc.CL.Model.Bitmap
import Blanc.Uniswap.V4.Proof.OwedUpdatePrefix

/-!
# Fee accrual (F11) from the interface: the segment laws (history part E)

Goal `blanc-uniswap-line-v1`, episode mac-uni-hist-e-20261128. Proofs of the statements of
`FeeAccrual.lean` that this unit closes:

* `donate_segment : DonateRefines → DonateSegmentLawStatement`;
* `swap_segment : SwapRefines → SwapKeyHashedStatement → KeyOfPreStatement →
  SwapSegmentLawStatement`, through H11 (`Blanc.CL.swap_inside`): the history's ghost at the
  frame's entry gives `SwapRefines`'s entry antecedent (`viewSane_of_relOn`), and the
  history's ghost at the segment's start (`RelOn`, over preimages holding the statement's seeds)
  gives every premise H11 asks of the raw stored words at the update node (the seeded pool base
  and ticks read through the mask; the bits of the range's two ticks read through the mask too,
  their words' preimages hashed because the model's bitmap word is nonzero there).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

/-! ## Words, worlds and ids -/

theorem sload_lt (a : Address) (w : World) (k : Nat) : sload a w k < 2 ^ 256 := by
  unfold sload; exact U256.toNat_lt _

/-- A pool's view reads only the manager's persistent words. -/
theorem poolView_congr {w w' : World} (h : ∀ k, sload manager w k = sload manager w' k)
    (key : PoolKey) : poolView w key = poolView w' key := by
  unfold poolView Blanc.V4.sqrtPrice Blanc.V4.tick Blanc.V4.protocolFee Blanc.V4.lpFee
    Blanc.V4.liquidity feeGrowthGlobal slot0 bitmapWord tickInfo
  simp only [h]

theorem poolView_tick (w : World) (k : PoolKey) : (poolView w k).tick = Blanc.V4.tick w k := by
  unfold poolView; dsimp only

theorem poolView_liquidity (w : World) (k : PoolKey) :
    (poolView w k).liquidity = Blanc.V4.liquidity w k := by
  unfold poolView; dsimp only

theorem poolView_ticks (w : World) (k : PoolKey) : (poolView w k).ticks = tickInfo w k := by
  unfold poolView; dsimp only

/-- The raw growth inside is the specification's reader on the pool's view. -/
theorem feeGrowthInsideAt_eq (w : World) (key : PoolKey) (i : Fin 2) (lo hi : Int) :
    feeGrowthInsideAt w key i lo hi = Blanc.CL.insideAt (poolView w key) lo hi i := by
  have e : (poolView w key).feeGrowthGlobal i = feeGrowthGlobal w key i := by
    match i with
    | 0 => rfl
    | 1 => rfl
  unfold feeGrowthInsideAt Blanc.CL.insideAt
  rw [e, poolView_tick, poolView_ticks]

theorem feeGrowthInsideAt_congr {w w' : World} (h : ∀ k, sload manager w k = sload manager w' k)
    (key : PoolKey) (i : Fin 2) (lo hi : Int) :
    feeGrowthInsideAt w key i lo hi = feeGrowthInsideAt w' key i lo hi := by
  rw [feeGrowthInsideAt_eq, feeGrowthInsideAt_eq, poolView_congr h]

/-- The pool's words depend on its key only through its id. -/
theorem poolPre_of_id {k k' : PoolKey} (h : k.id = k'.id) : poolPre k = poolPre k' := by
  unfold poolPre; rw [h]

theorem tickPre_of_id {k k' : PoolKey} (h : k.id = k'.id) (t : Int) : tickPre k t = tickPre k' t := by
  unfold tickPre poolBase; rw [poolPre_of_id h]

theorem feeGrowthInsideAt_of_id {k k' : PoolKey} (h : k.id = k'.id) (w : World) (i : Fin 2)
    (lo hi : Int) : feeGrowthInsideAt w k i lo hi = feeGrowthInsideAt w k' i lo hi := by
  unfold feeGrowthInsideAt Blanc.V4.tick slot0 feeGrowthGlobal tickInfo
  rw [tickPre_of_id h, tickPre_of_id h]
  unfold poolBase
  rw [poolPre_of_id h]

theorem donateCredit_of_id {k k' : PoolKey} (h : k.id = k'.id) (w : World) (a b : Nat) (i : Fin 2) :
    Blanc.CL.donateCredit (poolView w k) a b i = Blanc.CL.donateCredit (poolView w k') a b i := by
  have e1 : (poolView w k).liquidity = (poolView w k').liquidity := by
    rw [poolView_liquidity, poolView_liquidity]
    simp only [Blanc.V4.liquidity, poolBase, poolPre_of_id h]
  have e2 : (poolView w k).tick = (poolView w k').tick := by
    rw [poolView_tick, poolView_tick]
    simp only [Blanc.V4.tick, slot0, poolBase, poolPre_of_id h]
  unfold Blanc.CL.donateCredit
  rw [e1, e2]

theorem donateCredit_tick {v : Blanc.CL.PoolView} {a b : Nat} {i : Fin 2} {cr : Blanc.CL.StepCredit}
    (h : Blanc.CL.donateCredit v a b i = some cr) : cr.tick = v.tick := by
  unfold Blanc.CL.donateCredit at h
  by_cases c : v.liquidity = 0 ∨ 2 ^ 127 ≤ a ∨ 2 ^ 127 ≤ b
  · rw [if_pos c] at h; cases h
  · rw [if_neg c] at h; cases h; rfl

/-! ## The donation's update segment -/

theorem donate_segment (hdon : DonateRefines) : DonateSegmentLawStatement := by
  intro F S prev n m u key r hF hrec hfin hst hsz hsel hid hus hse hu hap hfz hlo hhi i
  have hk : key.id = (frameKey F).id := hid.symm
  obtain ⟨cr, hcr, hg, ht, hticks⟩ := hdon F S prev n m u hF hfin hst hsz hsel hus hse hu hap hfz i
  refine ⟨cr, by rw [donateCredit_of_id hk]; exact hcr, ?_⟩
  rw [feeGrowthInsideAt_of_id hk, feeGrowthInsideAt_of_id hk (nodeWorldN n),
    ← feeGrowthInsideAt_congr (Owed.update_prefix_of_recipientOK hF hrec hus hu),
    feeGrowthInsideAt_eq, feeGrowthInsideAt_eq]
  have hcrt := donateCredit_tick hcr
  unfold Blanc.CL.insideAt
  rw [ht, hg, hticks _ (by rw [← tickPre_of_id hk]; exact List.mem_append_left _ hlo),
    hticks _ (by rw [← tickPre_of_id hk]; exact List.mem_append_left _ hhi),
    Blanc.CL.getFeeGrowthInside_add, hcrt]
  rfl

/-! ## The swap's update segment -/

theorem poolView_tickSpacing (w : World) (k : PoolKey) :
    (poolView w k).tickSpacing = (k.tickSpacing : Int) := by
  unfold poolView; dsimp only

theorem poolView_bitmap (w : World) (k : PoolKey) : (poolView w k).bitmap = bitmapWord w k := by
  unfold poolView; dsimp only

theorem poolView_sqrtPrice (w : World) (k : PoolKey) :
    (poolView w k).sqrtPrice = Blanc.V4.sqrtPrice w k := by
  unfold poolView; dsimp only

theorem poolView_protocolFee (w : World) (k : PoolKey) :
    (poolView w k).protocolFee = Blanc.V4.protocolFee w k := by
  unfold poolView; dsimp only

theorem poolView_lpFee (w : World) (k : PoolKey) : (poolView w k).lpFee = Blanc.V4.lpFee w k := by
  unfold poolView; dsimp only

theorem poolStoreOn_view (S : List Bytes) (w : World) (k : PoolKey) :
    (poolStoreOn S w k).view = viewOn S w k := by
  unfold poolStoreOn; dsimp only

/-- The masked view on a seeded pool base reads the stored words. -/
theorem viewOn_base {S : List Bytes} {w : World} {k : PoolKey} (h : poolPre k ∈ S) :
    (viewOn S w k).tick = Blanc.V4.tick w k ∧ (viewOn S w k).sqrtPrice = Blanc.V4.sqrtPrice w k ∧
      (viewOn S w k).liquidity = Blanc.V4.liquidity w k ∧
      (viewOn S w k).protocolFee = Blanc.V4.protocolFee w k ∧ (viewOn S w k).lpFee = Blanc.V4.lpFee w k ∧
      (viewOn S w k).tickSpacing = (k.tickSpacing : Int) := by
  unfold viewOn; dsimp only; rw [if_pos h, if_pos h, if_pos h, if_pos h, if_pos h]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem viewOn_ticks {S : List Bytes} {w : World} {k : PoolKey} {t : Int} (h : tickPre k t ∈ S) :
    (viewOn S w k).ticks t = tickInfo w k t := by
  unfold viewOn; dsimp only; rw [if_pos h]

/-- The fee reader sees the same words through the seeded mask as in the raw world. -/
theorem feeGrowthInsideAt_eq_masked {S : List Bytes} {w : World} {key : PoolKey} (r : TickRange) (i : Fin 2)
    (base : poolPre key ∈ S) (lo : tickPre key r.lo ∈ S) (hi : tickPre key r.hi ∈ S) :
    feeGrowthInsideAt w key i r.lo r.hi = Blanc.CL.insideAt (viewOn S w key) r.lo r.hi i := by
  have global : (viewOn S w key).feeGrowthGlobal i = feeGrowthGlobal w key i := by
    match i with
    | 0 => exact ite_eq_left base
    | 1 => exact ite_eq_left base
  unfold feeGrowthInsideAt Blanc.CL.insideAt
  rw [(viewOn_base base).1, global, viewOn_ticks lo, viewOn_ticks hi]

/-- Equal masked pool views preserve the raw fee-growth reader on a seeded range. -/
theorem feeGrowthInsideAt_of_viewOn_eq {S : List Bytes} {w w' : World} {key : PoolKey} (r : TickRange) (i : Fin 2)
    (view : viewOn S w' key = viewOn S w key)
    (base : poolPre key ∈ S) (lo : tickPre key r.lo ∈ S) (hi : tickPre key r.hi ∈ S) :
    feeGrowthInsideAt w' key i r.lo r.hi = feeGrowthInsideAt w key i r.lo r.hi := by
  rw [feeGrowthInsideAt_eq_masked r i base lo hi, view, ← feeGrowthInsideAt_eq_masked r i base lo hi]

/-- On the range's seeded base and ticks, the raw growth reader is the model's
unwrapped reader reduced to the stored word. -/
theorem feeGrowthInsideAt_of_refines {S : List Bytes} {w : World} {key : PoolKey}
    {s : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW} (r : TickRange) (i : Fin 2)
    (refines : Blanc.CL.Model.Refines (poolStoreOn S w key) s)
    (base : poolPre key ∈ S) (lo : tickPre key r.lo ∈ S) (hi : tickPre key r.hi ∈ S) :
    feeGrowthInsideAt w key i r.lo r.hi = Blanc.CL.wrapU 256 (s.insideU i r.lo r.hi) := by
  rw [feeGrowthInsideAt_eq_masked r i base lo hi]
  exact refines.inside i r.lo.property r.hi.property

/-- Refining the same pool across a segment preserves the range's growth. The
masks may grow across the segment. -/
theorem feeGrowthInsideAt_of_same_pool {S T : List Bytes} {w w' : World} {key : PoolKey}
    {s : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW} (r : TickRange) (i : Fin 2)
    (before : Blanc.CL.Model.Refines (poolStoreOn S w key) s)
    (after : Blanc.CL.Model.Refines (poolStoreOn T w' key) s)
    (subset : ∀ x ∈ S, x ∈ T) (base : poolPre key ∈ S)
    (lo : tickPre key r.lo ∈ S) (hi : tickPre key r.hi ∈ S) :
    feeGrowthInsideAt w' key i r.lo r.hi = feeGrowthInsideAt w key i r.lo r.hi := by
  rw [feeGrowthInsideAt_of_refines r i before base lo hi,
    feeGrowthInsideAt_of_refines r i after (subset _ base) (subset _ lo) (subset _ hi)]

/-- A segment refining a model liquidity change has the F11 frame for all
ranges whose endpoints carry gross liquidity on both sides of the segment. -/
theorem feeGrowthInsideAt_of_modifyLiquidity {S T : List Bytes} {w w' : World} {key : PoolKey}
    {s s' : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW} {k d c} (r : TickRange) (i : Fin 2)
    (step : Blanc.CL.Model.modifyLiquidity s k d = some (s', c))
    (before : Blanc.CL.Model.Refines (poolStoreOn S w key) s)
    (after : Blanc.CL.Model.Refines (poolStoreOn T w' key) s')
    (subset : ∀ x ∈ S, x ∈ T) (base : poolPre key ∈ S)
    (lo : tickPre key r.lo ∈ S) (hi : tickPre key r.hi ∈ S)
    (loBefore : 0 < (tickInfo w key r.lo).liquidityGross)
    (hiBefore : 0 < (tickInfo w key r.hi).liquidityGross)
    (loAfter : 0 < (tickInfo w' key r.lo).liquidityGross)
    (hiAfter : 0 < (tickInfo w' key r.hi).liquidityGross) :
    feeGrowthInsideAt w' key i r.lo r.hi = feeGrowthInsideAt w key i r.lo r.hi := by
  have gross {P : List Bytes} {v : World} {model : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW}
      (h : Blanc.CL.Model.Refines (poolStoreOn P v key) model) (t : TickIndex) (seed : tickPre key t ∈ P) :
      (tickInfo v key t).liquidityGross = (model.ticks t).gross := by
    simpa only [poolStoreOn_view, viewOn_ticks seed] using h.gross t t.property
  rw [feeGrowthInsideAt_of_refines r i before base lo hi,
    feeGrowthInsideAt_of_refines r i after (subset _ base) (subset _ lo) (subset _ hi)]
  exact congrArg (Blanc.CL.wrapU 256) (Blanc.CL.Model.modifyLiquidity_growth_inside step
    ((gross before _ lo) ▸ loBefore) ((gross before _ hi) ▸ hiBefore)
    ((gross after _ (subset _ lo)) ▸ loAfter) ((gross after _ (subset _ hi)) ▸ hiAfter) i)

theorem viewOn_bitmap (S : List Bytes) (w : World) (k : PoolKey) (x : Int) :
    (viewOn S w k).bitmap x = if bitmapPre k x ∈ S then bitmapWord w k x else 0 := by
  unfold viewOn; dsimp only

/-- Two keys with one id, both id preimages hash-separated, are equal. -/
theorem key_eq_of_id (hko : KeyOfPreStatement) {P : List Bytes} (hap : PreApart P) {k k' : PoolKey}
    (h1 : k.idPre ∈ P) (h2 : k'.idPre ∈ P) (hid : k.id = k'.id) : k = k' := by
  have hs : hashSlot k.idPre 0 = hashSlot k'.idPre 0 := by
    unfold PoolKey.id at hid; unfold hashSlot; rw [hid]
  have h0 : (0 : Nat) ∈ slotOffsets :=
    List.mem_append_left _ (List.mem_range.mpr (by norm_num only))
  have e := (hap.1 _ h1 _ h2 0 h0 0 h0 hs).1
  rw [← (hko k).2, ← (hko k').2, e]

/-- The bit of an initialised tick of a model pool is set in any view whose bitmap agrees with
the masked one where the mask lets the word through. -/
theorem bitSet_of_model {s : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW} (wf : Blanc.CL.Model.WellFormed s)
    {S : List Bytes} {w : World} {key : PoolKey}
    (R : Blanc.CL.Model.Refines (poolStoreOn S w key) s) {t : Int} (ht : Blanc.CL.InI 24 t)
    (hg : 0 < (s.ticks t).gross) :
    Blanc.CL.BitSet (bitmapWord w key) s.tickSpacing t := by
  have hal := wf.aligned t hg
  have hsp := wf.spacing
  have hti : Blanc.CL.InI 24 t := ht
  unfold Blanc.CL.InI at hti
  norm_num only at hti
  have e1 := Int.mul_ediv_add_emod t s.tickSpacing
  rw [hal, add_zero] at e1
  generalize hc : t / s.tickSpacing = c at e1
  have hcb : -8388608 ≤ c ∧ c < 8388608 := by
    constructor
    · by_cases hc0 : 0 ≤ c
      · omega
      · nlinarith
    · by_cases hc0 : c ≤ 0
      · omega
      · nlinarith
  have hW : Blanc.CL.InI 16 (c / 256) := by unfold Blanc.CL.InI; norm_num only; omega
  have hj : ((c % 256).toNat) < 256 := by omega
  have hb := (Blanc.CL.Model.bitmapWord_spec s (c / 256)).2 _ hj
  have hidx : (c / 256 * 256 + ((c % 256).toNat : Int)) * s.tickSpacing = t := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num only))]
    rw [← e1, Int.mul_comm s.tickSpacing c]
    congr 1
    omega
  rw [hidx, decide_eq_true hg] at hb
  have hm := R.bitmap (c / 256) hW
  rw [poolStoreOn_view, viewOn_bitmap] at hm
  have hmem : bitmapPre key (c / 256) ∈ S := by
    by_contra hn
    rw [if_neg hn] at hm
    rw [← hm, Nat.zero_testBit] at hb
    exact Bool.false_ne_true hb
  rw [if_pos hmem] at hm
  refine ⟨hal, ?_⟩
  rw [hc, hm]
  exact hb

/-- The paid side of the effective parameters is the calldata's. -/
theorem swapParams_zeroForOne {cd : Bytes} {k : PoolKey} {b : Option (Except Fault Frame.Result)} {q : Blanc.CL.SwapParams}
    (h : swapParams cd k b = some q) : Blanc.CL.paidSide q.zeroForOne = paidOf cd := by
  have hz : q.zeroForOne = decide (calldataWord cd 5 ≠ 0) := by
    rcases b with _ | reply
    · unfold swapParams at h
      rw [Option.some.injEq] at h
      rw [← h]
    · unfold swapParams at h
      dsimp only at h
      rcases hr : replyBytes? reply with _ | out
      · rw [hr] at h; cases h
      · rw [hr] at h
        dsimp only at h
        obtain ⟨a, -, he⟩ := Option.map_eq_some_iff.mp h
        rw [← he]
  rw [hz]
  unfold Blanc.CL.paidSide paidOf
  by_cases hx : calldataWord cd 5 ≠ 0
  · rw [decide_eq_true hx, if_pos rfl, if_pos hx]
  · rw [decide_eq_false hx, if_neg Bool.false_ne_true, if_neg hx]

/-- Views agreeing on the readers' words agree on the growth inside. -/
theorem insideAt_of_agree {S : List Bytes} {key : PoolKey} {v v' : Blanc.CL.PoolView}
    (h : ViewAgreesOn S key v v') {lo hi : Int}
    (hloIn : Blanc.CL.InI 24 lo) (hhiIn : Blanc.CL.InI 24 hi)
    (hlo : tickPre key lo ∈ S) (hhi : tickPre key hi ∈ S)
    (i : Fin 2) : Blanc.CL.insideAt v lo hi i = Blanc.CL.insideAt v' lo hi i := by
  obtain ⟨-, ht, -, g0, g1, hti⟩ := h
  unfold Blanc.CL.insideAt Blanc.CL.PoolView.feeGrowthGlobal
  rw [ht, g0, g1, hti lo hloIn hlo, hti hi hhiIn hhi]

/-- A model pool keeping C2's invariant, refined by the masked store over a seeded pool base, has
sane stored words. -/
theorem viewSane_of_refines {S : List Bytes} {w : World} {key : PoolKey} {s : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW}
    (hp : poolPre key ∈ S) (I : Blanc.CL.Model.Inv s) (R : Blanc.CL.Model.Refines (poolStoreOn S w key) s) :
    ViewSane (poolView w key) := by
  obtain ⟨vT, -, -, vPF, vLF, vS⟩ := viewOn_base (w := w) hp
  have eT := R.tick
  have ePF := R.protocolFee
  have eLF := R.lpFee
  have eS := R.tickSpacing
  rw [poolStoreOn_view] at eT ePF eLF eS
  rw [vT] at eT
  rw [vPF] at ePF
  rw [vLF] at eLF
  rw [vS] at eS
  have h := viewSane_toView I
  unfold ViewSane at h ⊢
  rw [poolView_tickSpacing, poolView_tick, poolView_protocolFee, poolView_lpFee, eS, eT, ePF, eLF]
  exact h

/-- A ghost related to the world over a pool's id and base makes the pool's stored words sane
wherever its stored price is nonzero: the uninitialised branch reads a zero price. -/
theorem viewSane_of_relOn {S : List Bytes} {w : World} {G : Ghost} {key : PoolKey}
    (hk : key.idPre ∈ S) (hp : poolPre key ∈ S) (hrel : RelOn S w G)
    (price : (poolView w key).sqrtPrice ≠ 0) : ViewSane (poolView w key) := by
  rcases hrel key (mem_poolKeysOf_iff.mpr ⟨hk, hp⟩) with ⟨I, R, -⟩ | ⟨hun, -⟩
  · exact viewSane_of_refines hp I R
  · have zero := hun.sqrtPrice
    rw [(viewOn_base (w := w) hp).2.1, ← poolView_sqrtPrice] at zero
    exact absurd zero price

theorem swap_segment (hswap : SwapRefines) (hkey : SwapKeyHashedStatement) (hko : KeyOfPreStatement) : SwapSegmentLawStatement := by
  intro F S S' S₀ prev n m u G G₀ key r hF hrec hfin hst hsz hsel hid hus hse hu hap hfz hkS hloS hhiS
    hkS' hpS' hloS' hhiS' hrel hkS₀ hpS₀ hrel₀ hglo hghi
  have hfk : frameKey F = key :=
    key_eq_of_id hko hap (List.mem_append_left _ (List.mem_append_right _
      (hkey F prev n m hF hfin hst hsz hsel hus hse)))
      (List.mem_append_left _ (List.mem_append_left _ hkS)) hid
  have hw := Owed.update_prefix_of_recipientOK hF hrec hus hu
  rcases hrel key (mem_poolKeysOf_iff.mpr ⟨hkS', hpS'⟩) with ⟨I, R, -⟩ | ⟨hun, -⟩
  swap
  · have h0 : _ = 0 := congrArg Blanc.CL.TickInfo.liquidityGross (hun.ticks r.lo)
    rw [viewOn_ticks hloS'] at h0
    omega
  have wf := I.1
  obtain ⟨vT, vP, vL, -, -, vS⟩ := viewOn_base (w := nodeWorldN n) hpS'
  have eT := R.tick
  have eP := R.sqrtPrice
  have eL := R.liquidity
  have eS := R.tickSpacing
  rw [poolStoreOn_view] at eT eP eL eS
  rw [vT] at eT
  rw [vP] at eP
  rw [vL] at eL
  rw [vS] at eS
  have gLo : 0 < ((G key).ticks r.lo).gross := by
    have := R.gross r.lo r.lo.2
    rw [poolStoreOn_view, viewOn_ticks hloS'] at this
    omega
  have gHi : 0 < ((G key).ticks r.hi).gross := by
    have := R.gross r.hi r.hi.2
    rw [poolStoreOn_view, viewOn_ticks hhiS'] at this
    omega
  have hv : poolView (nodeWorldN u) key = poolView (nodeWorldN n) key := poolView_congr hw key
  have hsane : ViewSane (poolView (nodeWorldN u) (frameKey F)) := by
    rw [hfk, hv]
    exact viewSane_of_refines hpS' I R
  obtain ⟨q, hq, res, hres, hagree, -⟩ :=
    hswap F S prev n m u hF hfin hst hsz hsel hus hse hu hap hfz hsane
      (by rw [hfk]; exact viewSane_of_relOn hkS₀ hpS₀ hrel₀)
  rw [hfk] at hq hres hagree
  refine ⟨q, hq, res, hres, fun i => ?_⟩
  have hpr0 := wf.price
  have htp := wf.tickPrice
  have htr := wf.tickRange
  have H := Blanc.CL.swap_inside _ q res r.lo r.hi hres r.lo_lt_hi
    (by rw [hv, poolView_tickSpacing, eS]; exact wf.spacing.1)
    (by rw [hv, poolView_tickSpacing, eS]; exact wf.spacing.2)
    (fun x => by rw [hv, poolView_bitmap]; exact sload_lt _ _ _)
    (by rw [hv, poolView_bitmap, poolView_tickSpacing, eS]; exact bitSet_of_model wf R r.lo.2 gLo)
    (by rw [hv, poolView_bitmap, poolView_tickSpacing, eS]; exact bitSet_of_model wf R r.hi.2 gHi)
    (by rw [hv, poolView_tick, eT]; exact htr.1)
    (by rw [hv, poolView_tick, eT]; exact htr.2)
    (by rw [hv, poolView_sqrtPrice, eP]; exact hpr0.1)
    (by rw [hv, poolView_sqrtPrice, eP]; exact hpr0.2)
    (by rw [hv, poolView_tick, poolView_sqrtPrice, eT, eP]; exact htp.1)
    (by rw [hv, poolView_tick, poolView_sqrtPrice, eT, eP]; exact htp.2)
    (by rw [hv, poolView_liquidity, eL]; exact wf.activeLt) i
  rw [feeGrowthInsideAt_eq, feeGrowthInsideAt_eq,
    insideAt_of_agree hagree r.lo.2 r.hi.2 (List.mem_append_left _ hloS) (List.mem_append_left _ hhiS), H, hv,
    swapParams_zeroForOne hq]

/-! ## The target, conditional on the interface, the owed facts and the history assembly -/

/-- **F11 from the interface.** The frozen fee-accrual statement from the walk side's three
hypotheses and the frame-size fact, given the owed facts listed in `FeeAccrual.lean` and the
history assembly `FeeHistoryStatement`, which is **not yet proved** (this unit's remaining work):
the segment laws are discharged here. -/
theorem fees_accrue_of_interface (hswap : SwapRefines) (hdon : DonateRefines) (hgrowth : GrowthFrame)
    (hsize : FrameSizedStatement) (hkey : SwapKeyHashedStatement) (hko : KeyOfPreStatement)
    (hmf : KeptManagerFramesStatement) (hghost : GhostAtStatement)
    (hun : UnattributedAtStatement) (hnc : ManagerEntryNotCallStatement)
    (hnf : ManagerEntryNotFinishStatement) (hhist : FeeHistoryStatement) : v4_fees_accrue :=
  hhist (swap_segment hswap hkey hko) (donate_segment hdon) hgrowth hmf hsize hghost hun hko
    hnc hnf

end Blanc.V4.Proof

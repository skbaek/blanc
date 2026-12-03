import Blanc.Uniswap.V4.Proof.ModifyLiquidityJoinRel
import Blanc.Uniswap.V4.Proof.GrowthFramePool
import Blanc.Uniswap.V4.Proof.SegmentStretch
import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityJoinQuiet

/-!
# The growth frame of the deployed `modifyLiquidity`

Every segment of a finished public `modifyLiquidity` frame keeps the fee growth inside every
seeded range whose two ticks carry gross liquidity at both ends of the segment.

* After the delta join nothing is stored (`liquidityJoin_noSStore`), so a segment resumed after
  the after-hook call keeps every word, and the body segment's end reads the join's words
  (`sload_after_quiet`).
* The body, from its start node to the join (`LiquidityJoinAtB`), writes only records of the
  frame's pool (`LiquidityJoinAtB.footprint`), so every other pool keeps its words.
* On the frame's own pool the tick updates refine the model's `updateTicks`
  (`TicksWrittenAtB.refinesOn`), which keeps the outside growths of ticks already carrying
  liquidity (`updateTicks_insideU`); the tail after them writes the position record and the pool
  liquidity, and clears a tick only when its gross liquidity drops to zero (`tail_reads`).

The refinement is taken over the seeds and the segment's 64-byte preimages only
(`mappingPres`): a packed position key (58 bytes) is never newly listed, so the masked store of
the frame's pool over that list is the one over the seeds (`poolStoreOn_extend_records`), and no
statement about the old position records is needed.

The body segment is proved once from any start node with the record at any base
(`modifyLiquidity_body_growth_of_start`): from the entry when the before hook is skipped, and from
the node resuming after an enabled before hook (`modifyLiquidityResumeGrowth`). A frame whose
before hook runs has its entry segment end at the hook call on the entry's world.
`growthFrameAt_modifyCase` is the growth frame of every public `modifyLiquidity` frame.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager Blanc.V4

/-! ## Spine facts -/

/-- A segment node is not a ran call. -/
private theorem segment_not_ran {n m x : Frame.Run.Node} (finish : SegEndN n m) (hx : x ∈ Frame.Run.spine n.run)
    (hm : m ∈ Frame.Run.spine x.run) (ne : x ≠ m) : IsRanCall x = false := by
  cases ran : IsRanCall x
  · rfl
  · rcases finish.2.2.2 x hx hm ne with quiet | ⟨-, done⟩
    · rw [(isRanCall_isCallNode ran).1, Bool.true_or] at quiet; cases quiet
    · rw [(isRanCall_isCallNode ran).2] at done; cases done

/-- **Nonempty code persists along a segment.** -/
theorem segment_code {n m : Frame.Run.Node} (finish : SegEndN n m) {a : Address}
    (code : ((nodeWorldN n).state.get a).code.size ≠ 0) :
    ∀ (i : Nat) (x : Frame.Run.Node), (Frame.Run.spine n.run)[i]? = some x → m ∈ Frame.Run.spine x.run →
      ((nodeWorldN x).state.get a).code = ((nodeWorldN n).state.get a).code := by
  intro i
  induction i with
  | zero =>
    intro x hx _
    rw [Blanc.Chain.spine_zero n.run] at hx
    cases hx
    rfl
  | succ i ih =>
    intro x hx hm
    have lt : i < (Frame.Run.spine n.run).length := by
      have := (List.getElem?_eq_some_iff.mp hx).1
      omega
    have hy : (Frame.Run.spine n.run)[i]? = some (Frame.Run.spine n.run)[i] := List.getElem?_eq_getElem lt
    generalize (Frame.Run.spine n.run)[i] = y at hy
    have next := spine_next n.run i y x hy hx
    have hmy : m ∈ Frame.Run.spine y.run := by
      rw [spine_of_parentNext_some next]; exact List.mem_cons_of_mem _ hm
    have prev := ih y hy hmy
    have ne : y ≠ m := by
      rintro rfl
      obtain ⟨j, hj, at_j⟩ := List.getElem_of_mem hm
      have le := spine_drop_length x.run (by rw [List.getElem?_eq_getElem hj, at_j])
      rw [spine_of_parentNext_some next, List.length_cons] at le
      omega
    have ran := segment_not_ran finish (List.mem_of_getElem? hy) hmy ne
    have step := spine_step_code n.run hy hx ran (by
      change ((nodeWorldN y).state.get a).code.size ≠ 0
      rw [prev]; exact code)
    exact step.trans prev

/-- **A segment's end reads the words of a node of it after which nothing is stored.** -/
theorem sload_after_quiet {n mid m : Frame.Run.Node} (finish : SegEndN n m)
    (code : ((nodeWorldN n).state.get manager).code.size ≠ 0)
    (midIn : mid ∈ Frame.Run.spine n.run) (ahead : m ∈ Frame.Run.spine mid.run)
    (quiet : SpineSStoreP mid (fun _ => False)) {k : Nat} (hk : k < 2 ^ 256) :
    sload manager (nodeWorldN m) k = sload manager (nodeWorldN mid) k := by
  by_cases same : mid = m
  · subst same; rfl
  have finish' : SegEndN mid m := by
    refine ⟨ahead, finish.2.1, fun e => absurd e.symm same, fun x hx hmx ne => ?_⟩
    rcases finish.2.2.2 x (mem_spine_trans midIn hx) hmx ne with q | ⟨rfl, done⟩
    · exact Or.inl q
    · exact Or.inr ⟨spine_mem_antisymm hx midIn, done⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp midIn
  have codeMid : ((nodeWorldN mid).state.get manager).code.size ≠ 0 := by
    rw [segment_code finish code i mid hi ahead]; exact code
  exact segment_sload_eq_of_sstore_ne finish' hk codeMid fun w hw _ store =>
    (quiet w (List.mem_of_mem_take hw) store).elim

/-! ## The mapping preimages of a segment -/

/-- The 64-byte preimages of a list: every mapping record's preimage, and no packed position
key. -/
def mappingPres (L : List Bytes) : List Bytes := L.filter fun x => x.length == 64

theorem mem_mappingPres {L : List Bytes} {x : Bytes} (hx : x ∈ L) (len : x.length = 64) : x ∈ mappingPres L :=
  List.mem_filter.mpr ⟨hx, by rw [len]; rfl⟩

theorem mappingPres_mem {L : List Bytes} {x : Bytes} (hx : x ∈ mappingPres L) : x ∈ L ∧ x.length = 64 := by
  obtain ⟨mem, len⟩ := List.mem_filter.mp hx
  exact ⟨mem, by simpa only [beq_iff_eq] using len⟩

/-- A packed position key has 58 bytes. -/
theorem Pos.keyPre_length (p : Pos) : p.keyPre.length = 58 := by
  simp only [Pos.keyPre, addrWord, wordOf, List.length_append, List.length_drop, U256.length_toBytes]

/-- **A listed pool's masked store extends to new mapping preimages** that are fresh: no packed
position key is newly listed, so a position record newly read through the larger list has a fresh
record preimage. -/
theorem poolStoreOn_extend_records {S S' : List Bytes} {w : World} (hsub : ∀ x ∈ S, x ∈ S')
    (hf : FreshIn S S' w) (records : ∀ x ∈ S', x ∉ S → x.length = 64) (key : PoolKey) :
    poolStoreOn S' w key = poolStoreOn S w key := by
  unfold poolStoreOn
  rw [viewOn_extend hsub hf key]
  congr 1
  funext k
  by_cases h : positionPre (posOf key k) ∈ S ∧ (posOf key k).keyPre ∈ S
  · rw [ite_eq_left h, ite_eq_left (show _ ∧ _ from ⟨hsub _ h.1, hsub _ h.2⟩)]
  rw [ite_eq_right h]
  by_cases h' : positionPre (posOf key k) ∈ S' ∧ (posOf key k).keyPre ∈ S'
  · have keyOld : (posOf key k).keyPre ∈ S := by
      by_contra fresh
      have := records _ h'.2 fresh
      rw [Pos.keyPre_length] at this
      cases this
    have posNew : positionPre (posOf key k) ∉ S := fun old => h ⟨old, keyOld⟩
    have zero : ∀ j < 3, sload manager w (hashSlot (positionPre (posOf key k)) j) = 0 := fun j hj =>
      zero_of_fresh hf h'.1 (by omega) posNew
    rw [ite_eq_left h']
    unfold positionLiquidity positionLast
    rw [zero 0 (by omega), bits_zero]
    rw [show (1 + (0 : Fin 2).val) = 1 from rfl, show (1 + (1 : Fin 2).val) = 2 from rfl,
      zero 1 (by omega), zero 2 (by omega)]
  · rw [ite_eq_right h']

/-! ## The model's tick updates keep the growth inside live ranges -/

/-- The model's tick updates keep the growth inside every range whose two ticks already carry
gross liquidity. -/
theorem _root_.Blanc.CL.Model.updateTicks_insideU {K : Type} [Blanc.CL.Model.PositionKey K] [DecidableEq K]
    {s s1 : Blanc.CL.Model.Pool K} {lo hi d : Int} {flL flU : Bool} (hlh : lo ≠ hi)
    (h : Blanc.CL.Model.updateTicks s lo hi d = some (s1, flL, flU)) {a b : Int}
    (ha : 0 < (s.ticks a).gross) (hb : 0 < (s.ticks b).gross) (i : Fin 2) :
    s1.insideU i a b = s.insideU i a b := by
  obtain ⟨gL, gU, rfl, -⟩ := Blanc.CL.Model.updateTicks_eq hlh h
  have out : ∀ t, 0 < (s.ticks t).gross →
      (Function.update (Function.update s.ticks lo (Blanc.CL.Model.updatedTick s lo d false gL)) hi
        (Blanc.CL.Model.updatedTick s hi d true gU) t).out i = (s.ticks t).out i := by
    intro t before
    by_cases upper : t = hi
    · subst t
      rw [Function.update_self]
      unfold Blanc.CL.Model.updatedTick Blanc.CL.Model.Tick.out
      simp only [Nat.ne_of_gt before, false_and, ite_false]
    · rw [Function.update_of_ne upper]
      by_cases lower : t = lo
      · subst t
        rw [Function.update_self]
        unfold Blanc.CL.Model.updatedTick Blanc.CL.Model.Tick.out
        simp only [Nat.ne_of_gt before, false_and, ite_false]
      · rw [Function.update_of_ne lower]
  unfold Blanc.CL.Model.Pool.insideU
  dsimp only
  rw [out a ha, out b hb]
  rfl

/-! ## The tail after the tick updates -/

section Tail

variable {T : List Bytes} (apart : PreApart (T ++ constantPres)) {key : PoolKey} {caller : Address}
  {p : ModifyLiquidityParams}

include apart in
/-- **What the growth reader reads across the tail**: from the tick updates to the delta join the
stored tick and both global growths are kept, and each listed tick record is kept or cleared. -/
theorem tail_reads {Wne Wnf Wf Wc Wj : World} {liq : U256}
    (base : poolPre key ∈ T) (lowSeen : tickPre key p.tickLower.toInt ∈ T)
    (upSeen : tickPre key p.tickUpper.toInt ∈ T)
    (posSeen : positionPre (toPos key caller p.tickLower p.tickUpper p.salt) ∈ T)
    (ck : Blanc.CL.checkTicks p.tickLower.toInt p.tickUpper.toInt)
    (step : PositionLiquidityAt manager (positionSlot (liftBase key) caller p.tickLower p.tickUpper p.salt)
      p.liquidityDelta liq Wne Wnf)
    (feesKeeps : WorldKeeps manager [positionSlot (liftBase key) caller p.tickLower p.tickUpper p.salt + 1,
      positionSlot (liftBase key) caller p.tickLower p.tickUpper p.salt + 2] Wnf Wf)
    (clears : p.liquidityDelta.toInt < 0 → ∃ flagL flagU Wl, ClearAt manager key flagL p.tickLower Wf Wl ∧
      ClearAt manager key flagU p.tickUpper Wl Wc)
    (kept : ¬ p.liquidityDelta.toInt < 0 → Wc = Wf)
    (amKeeps : WorldKeeps manager [liftBase key + 3] Wc Wj) :
    tick Wj key = tick Wne key ∧ (∀ i, feeGrowthGlobal Wj key i = feeGrowthGlobal Wne key i) ∧
      ∀ t, Blanc.CL.InI 24 t → tickPre key t ∈ T →
        tickInfo Wj key t = default ∨ tickInfo Wj key t = tickInfo Wne key t := by
  obtain ⟨order, lowT, highT⟩ := ck
  have widthL : Blanc.CL.InI 24 p.tickLower.toInt := by unfold Blanc.CL.InI; norm_num only; omega
  have widthU : Blanc.CL.InI 24 p.tickUpper.toInt := by unfold Blanc.CL.InI; norm_num only; omega
  have clearKeeps : WorldKeeps manager
      ([keccakBytes (tickPre key p.tickLower.toInt), keccakBytes (tickPre key p.tickLower.toInt) + 1,
        keccakBytes (tickPre key p.tickLower.toInt) + 2] ++
      [keccakBytes (tickPre key p.tickUpper.toInt), keccakBytes (tickPre key p.tickUpper.toInt) + 1,
        keccakBytes (tickPre key p.tickUpper.toInt) + 2]) Wf Wc := by
    by_cases neg : p.liquidityDelta.toInt < 0
    · obtain ⟨flagL, flagU, Wl, cl, cu⟩ := clears neg
      refine (cl.keeps.widen fun x hx => ?_).append (cu.keeps.widen fun x hx => ?_)
      · by_cases f : flagL = 0
        · rw [ite_eq_left f] at hx; exact absurd hx List.not_mem_nil
        · rw [ite_eq_right f] at hx; exact hx
      · by_cases f : flagU = 0
        · rw [ite_eq_left f] at hx; exact absurd hx List.not_mem_nil
        · rw [ite_eq_right f] at hx; exact hx
    · rw [kept neg]; exact WorldKeeps.refl _ _ _
  have toWc : WorldKeeps manager (tailKeys key caller p) Wne Wc := step.keeps.append (feesKeeps.append clearKeeps)
  have hks := tailKeys_hashed key caller p posSeen lowSeen upSeen
  have hksAm := liquidityKey_hashed key base
  have keptC {y : Bytes} (hy : y ∈ T) {i : Nat} (hi : i < 8) (sep : ∀ x j, TailWrites key caller p x j → x ≠ y ∨ j ≠ i) :
      sload manager Wc (hashSlot y i) = sload manager Wne (hashSlot y i) :=
    sload_kept_of_keeps apart toWc hks hy (mem_slotOffsets hi) sep
  have keptJ {y : Bytes} (hy : y ∈ T) {i : Nat} (hi : i < 8) (sep : y ≠ poolPre key ∨ i ≠ 3) :
      sload manager Wj (hashSlot y i) = sload manager Wc (hashSlot y i) :=
    sload_kept_of_keeps apart amKeeps hksAm hy (mem_slotOffsets hi) fun x j q => by
      obtain ⟨rfl, rfl⟩ := q
      rcases sep with s | s
      · exact Or.inl (Ne.symm s)
      · exact Or.inr (Ne.symm s)
  have baseJ {i : Nat} (hi : i < 8) (h3 : i ≠ 3) :
      sload manager Wj (hashSlot (poolPre key) i) = sload manager Wne (hashSlot (poolPre key) i) := by
    rw [keptJ base hi (Or.inr h3), keptC base hi (tail_sepBase apart base)]
  have toWf : WorldKeeps manager ([positionSlot (liftBase key) caller p.tickLower p.tickUpper p.salt] ++
      [positionSlot (liftBase key) caller p.tickLower p.tickUpper p.salt + 1,
        positionSlot (liftBase key) caller p.tickLower p.tickUpper p.salt + 2]) Wne Wf := step.keeps.append feesKeeps
  have hksF : ∀ x ∈ [positionSlot (liftBase key) caller p.tickLower p.tickUpper p.salt] ++
      [positionSlot (liftBase key) caller p.tickLower p.tickUpper p.salt + 1,
        positionSlot (liftBase key) caller p.tickLower p.tickUpper p.salt + 2],
      HashedBy T (fun y j => y = positionPre (toPos key caller p.tickLower p.tickUpper p.salt) ∧ j < 3) x := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rw [List.mem_singleton.mp hx]
      exact ⟨_, posSeen, 0, mem_slotOffsets (by decide), ⟨rfl, by decide⟩, positionKey0_toNat _ _ _ _ _⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨_, posSeen, 1, mem_slotOffsets (by decide), ⟨rfl, by decide⟩,
          positionKey_toNat _ _ _ _ _ 1 (by decide) rfl⟩
      · rw [List.mem_singleton.mp hx]
        exact ⟨_, posSeen, 2, mem_slotOffsets (by decide), ⟨rfl, by decide⟩,
          positionKey_toNat _ _ _ _ _ 2 (by decide) rfl⟩
  have tF (t : Int) (seen : tickPre key t ∈ T) : tickInfo Wf key t = tickInfo Wne key t := by
    have kept : ∀ j < 8, sload manager Wf (hashSlot (tickPre key t) j) = sload manager Wne (hashSlot (tickPre key t) j) :=
      fun j hj => sload_kept_of_keeps apart toWf hksF seen (mem_slotOffsets hj) fun x j' q => by
        obtain ⟨rfl, -⟩ := q
        exact Or.inl (tickPre_ne_positionPre key t rfl).symm
    unfold tickInfo
    rw [kept 0 (by decide), kept 1 (by decide), kept 2 (by decide)]
  have tJ (t : Int) (seen : tickPre key t ∈ T) : tickInfo Wj key t = tickInfo Wc key t := by
    unfold tickInfo
    rw [keptJ seen (i := 0) (by decide) (Or.inl (tickPre_ne_poolPre apart base t)),
      keptJ seen (i := 1) (by decide) (Or.inl (tickPre_ne_poolPre apart base t)),
      keptJ seen (i := 2) (by decide) (Or.inl (tickPre_ne_poolPre apart base t))]
  refine ⟨?_, fun i => ?_, fun t tw seen => ?_⟩
  · unfold tick slot0 poolBase
    rw [baseJ (by decide) (by decide)]
  · unfold feeGrowthGlobal
    rw [Nat.add_assoc, Blanc.V4.Proof.poolBase_add]
    exact baseJ (by omega) (by omega)
  · rw [tJ t seen]
    by_cases neg : p.liquidityDelta.toInt < 0
    · obtain ⟨_, _, Wl, cl, cu⟩ := clears neg
      rw [cu.tickInfo_of apart upSeen widthU tw seen, cl.tickInfo_of apart lowSeen widthL tw seen, tF t seen]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rw [kept neg, tF t seen]
      exact Or.inr rfl

end Tail

/-! ## The body's growth on the frame's own pool -/

/-- **The growth inside a live range across `modifyLiquidity`'s body**, on the frame's own pool:
from a start node (the entry, or the node resuming after the before hook) to the delta join, with
the record at any base, for any list holding the records the body hashes and any model pool the
masked store at the start refines. -/
theorem _root_.Blanc.Lift.UniswapV4.PoolManager.LiquidityJoinAtB.growth {T : List Bytes}
    (apart : PreApart (T ++ constantPres)) {F ne nf nj : Frame.Run.Node} {p : ModifyLiquidityParams} {rb : Nat}
    {off len liq c0 c1 x y z pd : U256} {Wf Wc : World}
    (J : LiquidityJoinAtB F ne nf nj (frameKey F) p rb off len liq c0 c1 x y z pd Wf Wc)
    (ck : Blanc.CL.checkTicks p.tickLower.toInt p.tickUpper.toInt)
    (base : poolPre (frameKey F) ∈ T) (lowSeen : tickPre (frameKey F) p.tickLower.toInt ∈ T)
    (upSeen : tickPre (frameKey F) p.tickUpper.toInt ∈ T)
    (posSeen : positionPre (toPos (frameKey F) F.start.context.caller p.tickLower p.tickUpper p.salt) ∈ T)
    (bitmaps : p.liquidityDelta ≠ 0 → ∀ nU gross net grossU netU Wi W2 W3,
      TicksWrittenAtB F nU ne (frameKey F) p rb gross net grossU netU off len Wi W2 W3 →
      (lowerFlag F (frameKey F) p gross ≠ 0 →
          bitmapPre (frameKey F) (p.tickLower.toInt / (frameKey F).tickSpacing.val / 256) ∈ T) ∧
        (upperFlag nU (frameKey F) p grossU ≠ 0 →
          bitmapPre (frameKey F) (p.tickUpper.toInt / (frameKey F).tickSpacing.val / 256) ∈ T))
    {s : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW} (wf : Blanc.CL.Model.WellFormed s)
    (R : Blanc.CL.Model.Refines (poolStoreOn T F.start.state.world (frameKey F)) s)
    (r : TickRange) (i : Fin 2) (lo : tickPre (frameKey F) r.lo ∈ T) (hi : tickPre (frameKey F) r.hi ∈ T)
    (loBefore : 0 < (tickInfo F.start.state.world (frameKey F) r.lo).liquidityGross)
    (hiBefore : 0 < (tickInfo F.start.state.world (frameKey F) r.hi).liquidityGross)
    (loAfter : 0 < (tickInfo nj.start.state.world (frameKey F) r.lo).liquidityGross)
    (hiAfter : 0 < (tickInfo nj.start.state.world (frameKey F) r.hi).liquidityGross) :
    feeGrowthInsideAt nj.start.state.world (frameKey F) i r.lo r.hi =
      feeGrowthInsideAt F.start.state.world (frameKey F) i r.lo r.hi := by
  have gross (t : TickIndex) (seed : tickPre (frameKey F) t ∈ T) :
      (tickInfo F.start.state.world (frameKey F) t).liquidityGross = (s.ticks t).gross := by
    simpa only [poolStoreOn_view, viewOn_ticks seed] using R.gross t t.property
  -- the tick updates
  have updated : feeGrowthInsideAt ne.start.state.world (frameKey F) i r.lo r.hi =
      feeGrowthInsideAt F.start.state.world (frameKey F) i r.lo r.hi := by
    by_cases zero : p.liquidityDelta = 0
    · rw [J.zeroWorld zero]
    · obtain ⟨nU, gr, net, grU, netU, Wi, W2, W3, tw, -⟩ := J.written zero
      obtain ⟨clean, spacingWord⟩ := tw.spacing
      obtain ⟨bmL, bmU⟩ := bitmaps zero _ _ _ _ _ _ _ _ tw
      obtain ⟨s1, flL, flU, model, R1, -, -⟩ := tw.refinesOn apart clean spacingWord base lowSeen upSeen ck bmL bmU wf R
      have distinct : p.tickLower.toInt ≠ p.tickUpper.toInt := by unfold Blanc.CL.checkTicks at ck; omega
      rw [feeGrowthInsideAt_of_refines r i R1 base lo hi, feeGrowthInsideAt_of_refines r i R base lo hi,
        Blanc.CL.Model.updateTicks_insideU distinct model ((gross r.lo lo) ▸ loBefore) ((gross r.hi hi) ▸ hiBefore)]
  -- the tail
  obtain ⟨tickEq, globalEq, ticksEq⟩ := tail_reads apart (caller := F.start.context.caller) base lowSeen upSeen posSeen ck
    J.record.liquidity J.fees.2.2.2.2.1 (fun neg => by
      have zero : p.liquidityDelta ≠ 0 := fun h => by
        have := (toInt_eq_zero_iff _).mp h
        omega
      obtain ⟨_, _, _, _, _, _, _, _, _, clr⟩ := J.written zero
      obtain ⟨Wl, cl, cu⟩ := clr neg
      exact ⟨_, _, Wl, cl.worlds, cu.worlds⟩) J.kept J.amounts.keeps
  have tickKept (t : TickIndex) (seen : tickPre (frameKey F) t ∈ T)
      (after : 0 < (tickInfo nj.start.state.world (frameKey F) t).liquidityGross) :
      tickInfo nj.start.state.world (frameKey F) t = tickInfo ne.start.state.world (frameKey F) t := by
    rcases ticksEq t t.property seen with cleared | same
    · rw [cleared] at after
      exact absurd after (Nat.lt_irrefl 0)
    · exact same
  rw [← updated]
  unfold feeGrowthInsideAt
  rw [tickEq, globalEq i, tickKept r.lo lo loAfter, tickKept r.hi hi hiAfter]

/-! ## The body segment from a start node -/

/-- A listed key whose base record is a hashed key's has that key. -/
private theorem key_eq_of_idPre {S L : List Bytes} {key fk : PoolKey} (apart : PreApart (S ++ L ++ constantPres))
    (listed : key.idPre ∈ S) (hashed : fk.idPre ∈ S ++ L) (same : poolPre key = poolPre fk) : key = fk := by
  have ids := poolPre_id_eq same
  refine poolKey_idPre_inj (apart.1 _ (List.mem_append_left _ (List.mem_append_left _ listed)) _
    (List.mem_append_left _ hashed) 0 (mem_slotOffsets (by decide)) 0
    (mem_slotOffsets (by decide)) ?_).1
  unfold hashSlot
  unfold PoolKey.id at ids
  rw [ids]

/-- **The body segment from a start node `R`** (the frame entry, or the node resuming after the
before hook) with the record at any base: from `R` through the delta join to a segment end ahead of
it, the growth inside every live seeded range of every listed pool is kept. The pool's id and base
preimages are listed or hashed in the segment. -/
theorem modifyLiquidity_body_growth_of_start {R ne nf nj m : Frame.Run.Node} {p : ModifyLiquidityParams} {rb : Nat}
    {off len liq c0 c1 x y z pd : U256} {Wf Wc : World} {S : List Bytes} {G : Ghost}
    (J : LiquidityJoinAtB R ne nf nj (frameKey R) p rb off len liq c0 c1 x y z pd Wf Wc)
    (finish : SegEndN R m) (ahead : m ∈ Frame.Run.spine nj.run)
    (code : ((nodeWorldN R).state.get manager).code.size ≠ 0)
    (idSeen : (frameKey R).idPre ∈ S ++ segPreN R m) (baseSeen : poolPre (frameKey R) ∈ S ++ segPreN R m)
    (apart : PreApart (S ++ segPreN R m ++ constantPres)) (fresh : FreshZero S (segPreN R m) (nodeWorldN R))
    (related : RelOn S (nodeWorldN R) G) (key : PoolKey) (rg : TickRange) (side : Fin 2)
    (hk : key ∈ poolKeysOf S) (base : poolPre key ∈ S) (lo : tickPre key rg.lo ∈ S) (hi : tickPre key rg.hi ∈ S)
    (loBefore : 0 < (tickInfo (nodeWorldN R) key rg.lo).liquidityGross)
    (hiBefore : 0 < (tickInfo (nodeWorldN R) key rg.hi).liquidityGross)
    (loAfter : 0 < (tickInfo (nodeWorldN m) key rg.lo).liquidityGross)
    (hiAfter : 0 < (tickInfo (nodeWorldN m) key rg.hi).liquidityGross) :
    feeGrowthInsideAt (nodeWorldN m) key side rg.lo rg.hi = feeGrowthInsideAt (nodeWorldN R) key side rg.lo rg.hi := by
  obtain rfl := J.params
  have member := finish.1
  have bound := finish.2.1
  have njIn : nj ∈ Frame.Run.spine R.run := J.path.suffix.subset (spine_self_mem nj)
  have tailEq {k : Nat} (lt : k < 2 ^ 256) : sload manager (nodeWorldN m) k = sload manager (nodeWorldN nj) k :=
    sload_after_quiet finish code njIn ahead (liquidityJoin_noSStore J.run) lt
  have tailWords : RangeWordsKept S (nodeWorldN nj) (nodeWorldN m) := fun _ _ _ _ _ => tailEq (hashSlot_lt _ _)
  have tickTail (t : Int) : tickInfo (nodeWorldN m) key t = tickInfo (nodeWorldN nj) key t := by
    unfold tickInfo
    rw [tailEq (hashSlot_lt _ _), tailEq (hashSlot_lt _ _), tailEq (hashSlot_lt _ _)]
  rw [tickTail] at loAfter hiAfter
  rw [tailWords.growth side base lo hi]
  -- the list of the seeds and the segment's mapping preimages
  let T := S ++ mappingPres (segPreN R m)
  have seg {b : Bytes} (h : b ∈ segPreN R m) (len : b.length = 64) : b ∈ T :=
    List.mem_append_right _ (mem_mappingPres h len)
  have listedT {b : Bytes} (h : b ∈ S ++ segPreN R m) (len : b.length = 64) : b ∈ T := by
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ h
    · exact seg h len
  have apartT : PreApart (T ++ constantPres) := preApart_sub apart fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_left _ (List.mem_append_left _ hx)
      · exact List.mem_append_left _ (List.mem_append_right _ (mappingPres_mem hx).1)
    · exact List.mem_append_right _ hx
  have baseT : poolPre (frameKey R) ∈ T := listedT baseSeen (by
    simp only [poolPre, mapPre, List.length_append, wordOf, U256.length_toBytes])
  obtain ⟨n0, off', len', B⟩ := J.body
  have low := B.low
  have order := B.order
  have high := B.high
  have ck : Blanc.CL.checkTicks (liquidityInputParams R.start.context.calldata).tickLower.toInt
      (liquidityInputParams R.start.context.calldata).tickUpper.toInt := ⟨B.order, B.low, B.high⟩
  have pow23 : (2 : Int) ^ 23 = 8388608 := by decide
  have tickLen (t : Int) : (tickPre (frameKey R) t).length = 64 := by
    simp only [tickPre, mapPre, List.length_append, wordOf, intWord, U256.length_toBytes]
  have bitmapLen (w : Int) : (bitmapPre (frameKey R) w).length = 64 := by
    simp only [bitmapPre, mapPre, List.length_append, wordOf, intWord, U256.length_toBytes]
  obtain ⟨lowSeg, upZero, -⟩ := B.tickLookup member bound
  have lowT := seg lowSeg (tickLen _)
  have upT : tickPre (frameKey R) (liquidityInputParams R.start.context.calldata).tickUpper.toInt ∈ T := by
    by_cases zero : (liquidityInputParams R.start.context.calldata).liquidityDelta = 0
    · exact seg (upZero zero) (tickLen _)
    · obtain ⟨-, nd, gross, atGross⟩ := B.lowerGross member bound zero
      exact seg (atGross.upperGross B.manager B.low B.order B.high member bound).1 (tickLen _)
  have posT : positionPre (toPos (frameKey R) R.start.context.caller
      (liquidityInputParams R.start.context.calldata).tickLower (liquidityInputParams R.start.context.calldata).tickUpper
      (liquidityInputParams R.start.context.calldata).salt) ∈ T := by
    refine seg ?_ (by simp only [positionPre, mapPre, List.length_append, wordOf, U256.length_toBytes])
    rw [positionPre_toPos_eq]
    exact J.record.slotHashed.mem_segPreN member bound
  have bitmapT (w : U256) (h : w.toBytes ++ (liftBase (frameKey R) + 5).toBytes ∈ segPreN R m) :
      bitmapPre (frameKey R) w.toInt ∈ T := by
    rw [← bitmapPre_word_eq] at h
    exact seg h (bitmapLen _)
  obtain ⟨ks, wk, hks⟩ := J.footprint
  have hks' := hks T baseT lowT upT posT
    (fun _ _ _ _ _ _ _ _ _ tw => ⟨fun f => bitmapT _ ((tw.lowerHashed f).mem_segPreN member bound),
      fun f => bitmapT _ ((tw.upperHashed f).mem_segPreN member bound)⟩)
  have kept {yb : Bytes} (hy : yb ∈ T) {i : Nat} (hi : i < 8)
      (sep : ∀ x j, JoinWrites (frameKey R) R.start.context.caller (liquidityInputParams R.start.context.calldata) x j →
        x ≠ yb ∨ j ≠ i) :
      sload manager (nodeWorldN nj) (hashSlot yb i) = sload manager (nodeWorldN R) (hashSlot yb i) :=
    sload_kept_of_keeps apartT wk hks' hy (mem_slotOffsets hi) sep
  by_cases same : poolPre key = poolPre (frameKey R)
  swap
  · -- another pool keeps every word the growth reader reads
    have poolK : poolPre key ∈ T := List.mem_append_left _ base
    have sepOf {yb : Bytes} (shape : yb = poolPre key ∨ ∃ lane', lane' < 8 ∧ wordAt yb 1 = hashSlot (poolPre key) lane')
        {i : Nat} : ∀ x j, JoinWrites (frameKey R) R.start.context.caller (liquidityInputParams R.start.context.calldata) x j →
          x ≠ yb ∨ j ≠ i :=
      fun _ _ w => Or.inl (JoinWrites.otherPool apartT baseT poolK same w shape)
    exact (RangeReadsKept.of_records (T := S) (fun j hj => kept poolK hj (sepOf (Or.inl rfl)))
      (fun t seen j hj => kept (List.mem_append_left _ seen) hj
        (sepOf (Or.inr ⟨4, by decide, preBase_tickPre key t⟩)))).growth side lo hi
  -- the frame's own pool
  obtain rfl := key_eq_of_idPre apart (mem_poolKeysOf_iff.mp hk).1 idSeen same
  rcases related (frameKey R) hk with ⟨I, Rf, -⟩ | ⟨blank, -⟩
  swap
  · have zero := blank.ticks rg.lo
    rw [viewOn_ticks lo] at zero
    rw [zero] at loBefore
    exact absurd loBefore (Nat.lt_irrefl 0)
  have freshT : FreshIn S T (nodeWorldN R) := by
    intro x hx hold
    rcases List.mem_append.mp hx with hx | hx
    · exact absurd hx hold
    · exact fresh x (mappingPres_mem hx).1 hold
  have R' : Blanc.CL.Model.Refines (poolStoreOn T (nodeWorldN R) (frameKey R)) (G (frameKey R)) := by
    rw [poolStoreOn_extend_records (fun _ h => List.mem_append_left _ h) freshT (fun x hx hold => by
      rcases List.mem_append.mp hx with hx | hx
      · exact absurd hx hold
      · exact (mappingPres_mem hx).2)]
    exact Rf
  have spEq : (frameKey R).tickSpacing.val = (G (frameKey R)).tickSpacing := R'.spacingOn
  have one : 1 ≤ (frameKey R).tickSpacing.val := spEq ▸ I.1.spacing.1
  have most : (frameKey R).tickSpacing.val ≤ 32767 := spEq ▸ I.1.spacing.2
  refine J.growth apartT ck baseT lowT upT posT (fun _ nU _ _ _ _ _ _ _ tw => ?_) I.1 R' rg side
    (List.mem_append_left _ lo) (List.mem_append_left _ hi) loBefore hiBefore loAfter hiAfter
  obtain ⟨clean, spacingWord⟩ := tw.spacing
  have sx : ((Bytes.toU256 [2]).signextend ((Bytes.toU256 [2]).signextend
      (nU.start.state.memory.wordAt (rb + 0x80)))).toInt = (frameKey R).tickSpacing.val := by
    rw [clean, clean]
    exact spacingWord
  refine ⟨fun f => ?_, fun f => ?_⟩
  · rw [← flipWordPos_toInt tw.lowerFlip f sx one most (by rw [pow23]; omega) (by rw [pow23]; omega)]
    exact bitmapT _ ((tw.lowerHashed f).mem_segPreN member bound)
  · rw [← flipWordPos_toInt tw.upperFlip f sx one most (by rw [pow23]; omega) (by rw [pow23]; omega)]
    exact bitmapT _ ((tw.upperHashed f).mem_segPreN member bound)

/-! ## The segments of a frame that skips the before hook -/

/-- **The body segment of a frame that skips the before hook**: from the entry to the after-hook
call or the return, the growth inside every live seeded range of every listed pool is kept. -/
theorem modifyLiquidity_skip_body_growth {F m : Frame.Run.Node} {S : List Bytes} {G : Ghost}
    (frame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true) (sized : FrameSized F)
    (sel : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda)
    (skip : (frameKey F).hooks = F.start.context.caller ∨ (UniswapV4.PoolManager.calldataWord F.start.context.calldata 132).and
      (liquidityBeforeFlag (liquidityInputParams F.start.context.calldata).liquidityDelta) = 0)
    (finish : SegEndN F m) (code : ((nodeWorldN F).state.get manager).code.size ≠ 0)
    (apart : PreApart (S ++ segPreN F m ++ constantPres)) (fresh : FreshZero S (segPreN F m) (nodeWorldN F))
    (related : RelOn S (nodeWorldN F) G) (key : PoolKey) (r : TickRange) (side : Fin 2)
    (hk : key ∈ poolKeysOf S) (base : poolPre key ∈ S) (lo : tickPre key r.lo ∈ S) (hi : tickPre key r.hi ∈ S)
    (loBefore : 0 < (tickInfo (nodeWorldN F) key r.lo).liquidityGross)
    (hiBefore : 0 < (tickInfo (nodeWorldN F) key r.hi).liquidityGross)
    (loAfter : 0 < (tickInfo (nodeWorldN m) key r.lo).liquidityGross)
    (hiAfter : 0 < (tickInfo (nodeWorldN m) key r.hi).liquidityGross) :
    feeGrowthInsideAt (nodeWorldN m) key side r.lo r.hi = feeGrowthInsideAt (nodeWorldN F) key side r.lo r.hi := by
  have member := finish.1
  have bound := finish.2.1
  obtain ⟨_, idSeen, baseSeen, -, -⟩ := manager_modifyLiquidity_before frame finished sized sel member bound
  obtain ⟨ne, nf, nj, off, len, liq, c0, c1, x, y, z, pd, Wf, Wc, J⟩ :=
    manager_modifyLiquidity_join frame finished sized sel member bound skip
  exact modifyLiquidity_body_growth_of_start
    (J.toB (manager_modifyLiquidity_body frame finished sized sel member bound skip))
    finish (J.path.boundary member bound) code (List.mem_append_right _ idSeen) (List.mem_append_right _ baseSeen)
    apart fresh related key r side hk base lo hi loBefore hiBefore loAfter hiAfter

/-! ## Every segment -/

/-- **What the resumed segments of a frame whose before hook runs owe the growth frame**: the
segment after the before-hook call (the position body, to the after-hook call or the return) and
the segment after the after-hook call keep the growth inside every live seeded range. Proved by
`modifyLiquidityResumeGrowth`. -/
def ModifyLiquidityResumeGrowth (F : Frame.Run.Node) : Prop :=
  ∀ (S : List Bytes) (prev : Option Frame.Run.Node) (n m : Frame.Run.Node) (G : Ghost),
    ManagerFrame F → Frame.rawFinished F.exit = true → AllStaticProtectedKept F → FrameSized F →
    (frameKey F).hooks ≠ F.start.context.caller →
    (UniswapV4.PoolManager.calldataWord F.start.context.calldata 132).and
      (liquidityBeforeFlag (liquidityInputParams F.start.context.calldata).liquidityDelta) ≠ 0 →
    SegStartAt F prev n → ¬ (prev = none ∧ n = F) → SegEndN n m →
    PriorFrameHashes F n S → ((nodeWorldN n).state.get manager).code.size ≠ 0 →
    PreApart (S ++ segPreN n m ++ constantPres) → FreshZero S (segPreN n m) (nodeWorldN n) →
    RelOn S (nodeWorldN n) G →
    ∀ (key : PoolKey) (r : TickRange) (side : Fin 2), key ∈ poolKeysOf S → poolPre key ∈ S →
      tickPre key r.lo ∈ S → tickPre key r.hi ∈ S →
      0 < (tickInfo (nodeWorldN n) key r.lo).liquidityGross →
      0 < (tickInfo (nodeWorldN n) key r.hi).liquidityGross →
      0 < (tickInfo (nodeWorldN m) key r.lo).liquidityGross →
      0 < (tickInfo (nodeWorldN m) key r.hi).liquidityGross →
      feeGrowthInsideAt (nodeWorldN m) key side r.lo r.hi = feeGrowthInsideAt (nodeWorldN n) key side r.lo r.hi

/-- **The growth frame of the deployed `modifyLiquidity`**, given the resumed segments of a frame
whose before hook runs (`ModifyLiquidityResumeGrowth`). A frame that skips the before hook has its
body segment (`modifyLiquidity_skip_body_growth`) and, after its after-hook call, a segment past
the delta join, which stores nothing (`liquidityJoin_noSStore`); a frame whose before hook runs has
its entry segment end at the hook call on the entry's world. -/
theorem growthFrameAt_modifyCase_of {F : Frame.Run.Node} (resume : ModifyLiquidityResumeGrowth F)
    (sel : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda) : GrowthFrameAt F := by
  intro S prev n m G frame finished static sized start finish prior code apart fresh related key r side _ hk base
    lo hi loB hiB loA hiA
  have nF : n ∈ Frame.Run.spine F.run := by
    obtain ⟨_, done⟩ := start.exists_done
    exact done.mem
  have mF : m ∈ Frame.Run.spine F.run := mem_spine_trans nF finish.1
  obtain ⟨_, _, _, skipped | ⟨other, enabled, child⟩⟩ :=
    manager_modifyLiquidity_firstChild frame finished sized sel mF finish.2.1
  · obtain ⟨ne, nf, nj, off, len, liq, c0, c1, x, y, z, pd, Wf, Wc, J⟩ :=
      manager_modifyLiquidity_join frame finished sized sel mF finish.2.1 skipped.1
    have quiet := liquidityJoin_noSStore J.run
    -- a segment starting on the join's spine stores nothing
    have late (nNj : n ∈ Frame.Run.spine nj.run) :
        feeGrowthInsideAt (nodeWorldN m) key side r.lo r.hi = feeGrowthInsideAt (nodeWorldN n) key side r.lo r.hi :=
      (RangeWordsKept.of_stores (T := S) finish code fun w hw _ store =>
        (quiet w (spine_mem_spine_trans nNj (List.mem_of_mem_take hw)) store).elim).growth side base lo hi
    rcases start with ⟨rfl, rfl⟩ | ⟨c, rfl, cF, ran, nx⟩ | ⟨rfl, _, done⟩
    · exact modifyLiquidity_skip_body_growth frame finished sized sel skipped.1 finish code apart fresh related key r
        side hk base lo hi loB hiB loA hiA
    · have cNj := J.path.boundary cF (by rw [(isRanCall_isCallNode ran).1, Bool.true_or])
      exact late (spine_mem_spine_trans cNj (by
        rw [spine_of_parentNext_some nx]; exact List.mem_cons_of_mem _ (spine_self_mem _)))
    · exact late (J.path.boundary nF (by rw [isDoneCall_isCall done, Bool.true_or]))
  · by_cases entry : prev = none ∧ n = F
    · obtain ⟨-, rfl⟩ := entry
      obtain ⟨site, sp, _, path, call, atWorld, -⟩ := child
      have ends : site = m := by
        by_contra ne
        rcases finish.2.2.2 site (path.suffix.subset (spine_self_mem site)) (path.boundary finish.1 finish.2.1) ne
          with q | ⟨rfl, _⟩
        · rw [call, Bool.true_or] at q
          cases q
        · rw [managerFrame_entry_not_call frame] at call
          cases call
      subst ends
      have world : nodeWorldN site = nodeWorldN n := atWorld
      rw [world]
    · exact resume S prev n m G frame finished static sized other enabled start entry finish prior code apart fresh
        related key r side hk base lo hi loB hiB loA hiA

/-! ## The resumed segments of a frame whose before hook runs -/

/-- **The resumed segments of a frame whose before hook runs keep the growth inside every live
seeded range.** The segment from the hook's return (or from the hook call, when it finished at
entry, whose resumed node keeps the manager's account) runs the body from the resumed node to the
delta join and on to the after-hook call or the return (`modifyLiquidity_body_growth_of_start`); a
segment starting after a later call starts past the delta join, after which nothing is stored
(`liquidityJoin_noSStore`). -/
theorem modifyLiquidityResumeGrowth {F : Frame.Run.Node}
    (sel : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda) : ModifyLiquidityResumeGrowth F := by
  intro S prev n m G frame finished _ sized other enabled start notNone finish prior code apart fresh related
    key rg side hk base lo hi loB hiB loA hiA
  have nF : n ∈ Frame.Run.spine F.run := by
    obtain ⟨_, done⟩ := start.exists_done
    exact done.mem
  have mF : m ∈ Frame.Run.spine F.run := mem_spine_trans nF finish.1
  obtain ⟨_, _, _, skipped | ⟨_, _, child⟩⟩ :=
    manager_modifyLiquidity_firstChild frame finished sized sel mF finish.2.1
  · exact (skipped.1.elim other enabled).elim
  obtain ⟨site, sp, first, toSite, siteCall, -⟩ := child
  obtain ⟨resumed, next, rcx, n1, x1, y1, len1, off1, keyMem, q1, run1, cx1, w1, small1, st1, decoded, pool1,
      free1⟩ := manager_modifyLiquidity_resume frame finished sized sel other enabled first
  have siteF : site ∈ Frame.Run.spine F.run := toSite.suffix.subset (spine_self_mem site)
  have recipient : F.start.context.recipient = manager := eq_of_beq frame.runsAs
  -- every call of the frame is the before hook's or after its return
  have later {c : Frame.Run.Node} (cF : c ∈ Frame.Run.spine F.run) (call : IsCallNode c = true) :
      c = site ∨ c ∈ Frame.Run.spine resumed.run := by
    obtain ⟨pre, eq, quiet⟩ := id toSite
    rw [← eq, spine_of_parentNext_some next, List.mem_append, List.mem_cons] at cF
    rcases cF with inPre | here | after
    · have q := quiet c inPre
      rw [call, Bool.true_or] at q
      cases q
    · exact Or.inl here
    · exact Or.inr after
  obtain ⟨_, plo, phi, _⟩ := manager_modifyLiquidity_parameters frame finished sized sel
  have ck : frameKey resumed = frameKey F := by unfold frameKey; rw [rcx]
  -- the walk from the resumed node to the delta join
  have joinAt {b : Frame.Run.Node} (bR : b ∈ Frame.Run.spine resumed.run)
      (bb : (IsCallNode b || IsFinishNode b) = true) :
      ∃ ne nf nj r off len liq c0 c1 x y z pd Wf Wc, LiquidityJoinAtB resumed ne nf nj (frameKey resumed)
        (liquidityInputParams resumed.start.context.calldata) r off len liq c0 c1 x y z pd Wf Wc := by
    obtain ⟨n0, off, len, B⟩ := LiquidityBodyAt.ofEntry (F := resumed) (m := b) q1 run1 (cx1.trans rcx.symm) w1
      small1 (by rw [ck]; exact st1) (by rw [rcx]; exact decoded) (by rw [rcx]; exact pool1) free1
      (by rw [rcx]; exact recipient) (by rw [rcx]; exact plo) (by rw [rcx]; exact phi) bR bb
    obtain ⟨ne, nf, nj, liq, c0, c1, x, y, z, pd, Wf, Wc, J⟩ := B.join bR bb
    exact ⟨ne, nf, nj, _, off, len, liq, c0, c1, x, y, z, pd, Wf, Wc, J⟩
  -- the frame's pool is hashed before the hook call
  obtain ⟨_, idSite, baseSite, -, -⟩ :=
    manager_modifyLiquidity_before frame finished sized sel siteF (by rw [siteCall, Bool.true_or])
  -- a segment starting at or after a call past the resumption starts past the delta join
  have late {c : Frame.Run.Node} (cR : c ∈ Frame.Run.spine resumed.run) (cCall : IsCallNode c = true)
      (nC : n ∈ Frame.Run.spine c.run) :
      feeGrowthInsideAt (nodeWorldN m) key side rg.lo rg.hi = feeGrowthInsideAt (nodeWorldN n) key side rg.lo rg.hi := by
    have cBound : (IsCallNode c || IsFinishNode c) = true := by rw [cCall, Bool.true_or]
    obtain ⟨ne, nf, nj, r, off, len, liq, c0, c1, x, y, z, pd, Wf, Wc, J⟩ := joinAt cR cBound
    have nNj : n ∈ Frame.Run.spine nj.run := spine_mem_spine_trans (J.path.boundary cR cBound) nC
    exact (RangeWordsKept.of_stores (T := S) finish code fun w hw _ store =>
      (liquidityJoin_noSStore J.run w (spine_mem_spine_trans nNj (List.mem_of_mem_take hw)) store).elim).growth
        side base lo hi
  -- the body segment from the resumed node
  have body (endR : SegEndN resumed m) (codeR : ((nodeWorldN resumed).state.get manager).code.size ≠ 0)
      (seenS : ∀ x ∈ segPreN F site, x ∈ S) (apartR : PreApart (S ++ segPreN resumed m ++ constantPres))
      (freshR : FreshZero S (segPreN resumed m) (nodeWorldN resumed)) (relR : RelOn S (nodeWorldN resumed) G)
      (loR : 0 < (tickInfo (nodeWorldN resumed) key rg.lo).liquidityGross)
      (hiR : 0 < (tickInfo (nodeWorldN resumed) key rg.hi).liquidityGross) :
      feeGrowthInsideAt (nodeWorldN m) key side rg.lo rg.hi =
        feeGrowthInsideAt (nodeWorldN resumed) key side rg.lo rg.hi := by
    obtain ⟨ne, nf, nj, r, off, len, liq, c0, c1, x, y, z, pd, Wf, Wc, J⟩ := joinAt endR.1 endR.2.1
    exact modifyLiquidity_body_growth_of_start J endR (J.path.boundary endR.1 endR.2.1) codeR
      (List.mem_append_left _ (by rw [ck]; exact seenS _ idSite))
      (List.mem_append_left _ (by rw [ck]; exact seenS _ baseSite))
      apartR freshR relR key rg side hk base lo hi loR hiR loA hiA
  rcases start with ⟨h, h'⟩ | ⟨c, hprev, cF, ran, nextC⟩ | ⟨hprev, _, done⟩
  · exact (notNone ⟨h, h'⟩).elim
  · rcases later cF (isRanCall_isCallNode ran).1 with same | cR
    · rw [same] at nextC
      obtain rfl : n = resumed := Option.some.inj (nextC.symm.trans next)
      exact body finish code (PriorFrameHashes.segPreN_of_call siteF next prior) apart fresh related loB hiB
    · exact late cR (isRanCall_isCallNode ran).1 (by
        rw [spine_of_parentNext_some nextC]
        exact List.mem_cons_of_mem _ (spine_self_mem _))
  · rcases later nF (isDoneCall_isCall done) with same | nR
    · subst same
      have nCall := isDoneCall_isCall done
      have kept := parentNext_done_keeps done next (Or.inr code)
      have words : WordsEq (nodeWorldN n) (nodeWorldN resumed) := WordsEq.of_kept kept
      have resumedN : resumed ∈ Frame.Run.spine n.run := by
        rw [spine_of_parentNext_some next]
        exact List.mem_cons_of_mem _ (spine_self_mem _)
      have mR : m ∈ Frame.Run.spine resumed.run := by
        have mem := finish.1
        rw [spine_of_parentNext_some next, List.mem_cons] at mem
        refine mem.resolve_left (fun e => ?_)
        have notDone := finish.2.2.1 e
        rw [e] at notDone
        rw [notDone] at done
        cases done
      have noneN : hashedAt? (bare n) = none := hashedAt_none_of_callNode nCall
      have seg : segPreN n m = segPreN resumed m := by
        obtain ⟨T, hT⟩ := Keys.spine_split_of_mem mR
        have le : (Frame.Run.spine m.run).length ≤ (Frame.Run.spine resumed.run).length := by
          rw [hT, List.length_append]
          omega
        unfold segPreN segNodes
        rw [spine_of_parentNext_some next, List.length_cons, Nat.succ_sub le, List.take_succ_cons,
          List.filterMap_cons_none (f := fun w => hashedAt? (bare w)) noneN]
      -- the resumed node runs no call
      have resumedQuiet : IsCallNode resumed = false := by
        obtain ⟨pre, eq, quiet⟩ := id q1
        cases pre with
        | nil =>
          have same : n1 = resumed := by
            have a := Blanc.Chain.spine_zero resumed.run
            rw [← eq, List.nil_append, Blanc.Chain.spine_zero] at a
            exact Option.some.inj a
          subst same
          dsimp only [t_1587_c16] at run1
          cases run1 with
          | dest op _ _ _ =>
            cases call : IsCallNode n1 with
            | false => rfl
            | true =>
              obtain ⟨_, hx⟩ := isCallNode_getOp call
              rw [op] at hx
              cases hx
        | cons a rest =>
          have same : a = resumed := by
            have z := Blanc.Chain.spine_zero resumed.run
            rw [← eq, List.cons_append] at z
            exact Option.some.inj z
          subst same
          have q := quiet a List.mem_cons_self
          cases call : IsCallNode a with
          | false => rfl
          | true => rw [call, Bool.true_or] at q; cases q
      have endR : SegEndN resumed m := by
        refine ⟨mR, finish.2.1, fun e => ?_, fun x xR mx ne => ?_⟩
        · rw [e]
          cases d : IsDoneCall resumed with
          | false => rfl
          | true => rw [isDoneCall_isCall d] at resumedQuiet; cases resumedQuiet
        · rcases finish.2.2.2 x (mem_spine_trans resumedN xR) mx ne with q | ⟨e, _⟩
          · exact Or.inl q
          · exact absurd (e ▸ xR) (not_mem_next next)
      have codeR : ((nodeWorldN resumed).state.get manager).code.size ≠ 0 := by
        change ((resumed.start.state.world).state.get manager).code.size ≠ 0
        rw [kept.code]
        exact code
      have freshR : FreshZero S (segPreN resumed m) (nodeWorldN resumed) := fun x hx nS nC j hj => by
        obtain ⟨a, b⟩ := fresh x (seg ▸ hx) nS nC j hj
        exact ⟨(words.1 _).trans a, (words.2 _).trans b⟩
      have tickR (t : Int) : tickInfo (nodeWorldN resumed) key t = tickInfo (nodeWorldN n) key t := by
        unfold tickInfo
        rw [words.1, words.1, words.1]
      have startWords : RangeWordsKept S (nodeWorldN n) (nodeWorldN resumed) := fun _ _ _ _ _ => words.1 _
      rw [← startWords.growth side base lo hi]
      exact body endR codeR (PriorFrameHashes.segPreN_of_doneCall nF nCall prior) (seg ▸ apart) freshR
        (relOn_words words related) (by rw [tickR]; exact loB) (by rw [tickR]; exact hiB)
    · exact late nR (isDoneCall_isCall done) (spine_self_mem n)

/-- **The growth frame of every public `modifyLiquidity` frame.** -/
theorem growthFrameAt_modifyCase :
    ∀ F, managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda → GrowthFrameAt F :=
  fun _ sel => growthFrameAt_modifyCase_of (modifyLiquidityResumeGrowth sel) sel

end Blanc.V4.Proof

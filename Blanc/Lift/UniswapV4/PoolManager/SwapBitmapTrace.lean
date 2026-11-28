import Blanc.Lift.UniswapV4.PoolManager.SwapIterRel
import Blanc.Lift.UniswapV4.PoolManager.SwapKeyHashed

/-! # Bitmap preimages on the swap loop's execution spine -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits Jaune.WordRepresentation Blanc.Chain

theorem seenSwapReadHash {p : Bytes} {H : List Bytes} {nd : Frame.Run.Node}
    {endN : Option Frame.Run.Node} (hp : p ∈ H) :
    SpineSegH (NodeOb.hashedBefore p) (fun post _ => p ∈ post) H nd endN :=
  ⟨H, fun _ => (SpineSegH.hashedBefore_of_mem (Q := fun _ _ => True) (nd := nd) hp).spineHist,
    fun _ _ => hp⟩

theorem finishSwapReadTrace {p : Bytes} {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    (seg : SpineSegH (NodeOb.hashedBefore p) (fun post _ => p ∈ post) [] nd endN) :
    SpineHist (NodeOb.hashedBefore p) [] nd := by
  obtain ⟨H, trace, post⟩ := seg
  exact trace fun mid he => (SpineSegH.hashedBefore_of_mem (Q := fun _ _ => True)
    (nd := mid) (post mid he)).spineHist

/-- The observed preimage belongs to the segment ending at the chosen call or finish even
when the observing instructions start partway through the segment. -/
theorem observedHash_mem_segment {p : Bytes} {n a m : Frame.Run.Node}
    (trace : SpineHist (NodeOb.hashedBefore p) [] a) (ha : a ∈ Frame.Run.spine n.run)
    (hm : m ∈ Frame.Run.spine a.run) (hcf : (IsCallNode m || IsFinishNode m) = true) :
    p ∈ V4.Proof.segPreN n m := by
  obtain ⟨j, hj, hp⟩ := trace.hashed_before_callOrFinish hm hcf
  obtain ⟨pre, he⟩ := Keys.spine_split_of_mem ha
  have hjl := (List.getElem?_eq_some_iff.mp hj).1
  have hlen := spine_drop_length a.run hj
  unfold V4.Proof.segPreN V4.Proof.segNodes
  rw [he, List.length_append, hlen, show pre.length + (Frame.Run.spine a.run).length -
    ((Frame.Run.spine a.run).length - j) + 1 = pre.length + (j + 1) by omega,
    List.take_length_add_append, List.filterMap_append]
  apply List.mem_append_right
  rw [List.take_add_one, List.filterMap_append]
  exact List.mem_append_left _ hp

/-- Each direction hashes the two scratch words for the bitmap position computed from the
actual tick and spacing, before any subsequent external call or frame finish. -/
theorem bitmapSearch_hashedBefore {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {mem : Memory}
    {s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 tw sw : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_4ae1_c89 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: s8 :: s9 :: s10 :: s11 :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hp11 : s11.toNat + 32 < 2 ^ 256) (hp2 : s2.toNat + 32 < 2 ^ 256)
    (hd11 : s9.toNat + 32 ≤ s11.toNat + 32 ∨ s11.toNat + 32 + 32 ≤ s9.toNat)
    (hd2 : s9.toNat + 32 ≤ s2.toNat + 32 ∨ s2.toNat + 32 + 32 ≤ s9.toNat)
    (htw : mem.wordAt (s11.toNat + 32) = tw) (hsw : mem.wordAt (s2.toNat + 32) = sw)
    (hsp : 0 < Blanc.CL.wrapI 24 sw.toNat) :
    SpineHist (NodeOb.hashedBefore (bitmapPreAt s10 (searchPos
      (Blanc.CL.wrapI 24 tw.toNat) (Blanc.CL.wrapI 24 sw.toNat) (decide (s8 = 0))))) [] nd := by
  apply finishSwapReadTrace (endN := endN)
  dsimp only [t_4ae1_c89] at hs
  step_h_nom_all
  refine cpsH_mstore_opaque hs hc hst hm fun nx m1 hs hc hst hm hm1 => ?_
  step_h_nom_all
  have h32 : Bytes.toU256 [32] = Nat.toU256 32 := by decide
  have htw' : m1.wordAt (s11 + Bytes.toU256 [32]).toNat = tw := by
    rw [h32, U256.toNat_add_toU256_of_lt hp11, Memory.wordAt_eq_of_byteEq hm1,
      Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; exact hd11), htw]
  have hsw' : m1.wordAt (s2 + Bytes.toU256 [32]).toNat = sw := by
    rw [h32, U256.toNat_add_toU256_of_lt hp2, Memory.wordAt_eq_of_byteEq hm1,
      Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; exact hd2), hsw]
  rw [htw', hsw'] at hst
  norm_stack hst
  -- the tick, the spacing and the compressed tick
  have hT' : (U256.signextend (Bytes.toU256 [2]) tw).toInt = Blanc.CL.wrapI 24 tw.toNat :=
    toInt_sx2_eq_wrapI tw
  have hS' : (U256.signextend (Bytes.toU256 [2]) sw).toInt = Blanc.CL.wrapI 24 sw.toNat :=
    toInt_sx2_eq_wrapI sw
  have htb := Blanc.CL.wrapI_inI (n := 24) (by decide) (tw.toNat : Int)
  have hsb := Blanc.CL.wrapI_inI (n := 24) (by decide) (sw.toNat : Int)
  unfold Blanc.CL.InI at htb hsb
  norm_num only at htb hsb
  generalize Blanc.CL.wrapI 24 tw.toNat = t at hT' htb ⊢
  generalize Blanc.CL.wrapI 24 sw.toNat = sp at hS' hsb hsp ⊢
  generalize hT : U256.signextend (Bytes.toU256 [2]) tw = T at hst hT'
  generalize hS : U256.signextend (Bytes.toU256 [2]) sw = S at hst hS'
  obtain ⟨hCc, hcb1, hcb2⟩ := toInt_compress (T := T) (S := S) (by rw [hT']; norm_num only; omega)
    (by rw [hT']; norm_num only; omega) (by rw [hS']; exact hsp) (by rw [hS']; norm_num only; omega)
  rw [hT', hS'] at hCc hcb1 hcb2
  generalize hC : T.sdiv S - (T.smod S).sltCheck (Bytes.toU256 []) = C at hst hCc
  rw [← hCc] at hcb1 hcb2
  have hCb : (C.toInt).bmod (2 ^ 24) = C.toInt := bmod_eq_self (k := 24) (by decide) (by norm_num only; omega)
    (by norm_num only; omega)
  have h5 : Bytes.toU256 [5] = 5 := by decide
  as_aux_lemma =>
    apply cpsH_branch hs hc hst hm
    · intro nx hz hs hc hst hm
      have hs8 : s8 = 0 := by
        rw [eqCheck_zero_left] at hz
        by_contra h
        have : s8.eqCheck 0 = 0 := by unfold U256.eqCheck; rw [ite_eq_right h]
        rw [ite_eq_left this] at hz
        exact absurd hz (by decide)
      rw [decide_eq_true hs8]
      dsimp only [t_4b22_c89] at hs
      as_aux_lemma =>
        step_h_nom_all
        refine cpsH_mstore_opaque hs hc hst hm fun nx m2 hs hc hst hm hm2 => ?_
        step_h_nom_all
        refine cpsH_mstore_opaque hs hc hst hm fun nx m3 hs hc hst hm hm3 => ?_
        step_h_nom_all
        have hwp := eq_wordOfInt ((toInt_wordPos C).trans (by rw [hCb, hCc]))
        apply cpsH_keccak256 hs hc hst hm
        intro nx hs hc hst hm
        apply seenSwapReadHash
        rw [scratch_pair_bytes hm2 hm3, h5, hwp, bitmapPreAt, mapPre, wordOf_toNat]
        exact List.mem_singleton_self _
    · intro nx hnz hs hc hst hm
      have hs8 : s8 ≠ 0 := by
        intro h
        apply hnz
        rw [h]
        decide
      rw [decide_eq_false hs8]
      have hc1 : -2 ^ 23 ≤ Blanc.CL.TickBitmap.compress t sp := hCc ▸ hcb1
      have hc2 : Blanc.CL.TickBitmap.compress t sp < 2 ^ 23 := hCc ▸ hcb2
      obtain ⟨-, -, -, e4⟩ := gt_prefix hCc hc1 hc2
      dsimp only [t_5275_c89] at hs
      as_aux_lemma =>
        step_h_nom_all
        refine cpsH_mstore_opaque hs hc hst hm fun nx m2 hs hc hst hm hm2 => ?_
        step_h_nom_all
        refine cpsH_mstore_opaque hs hc hst hm fun nx m3 hs hc hst hm hm3 => ?_
        step_h_nom_all
        have hwp := eq_wordOfInt ((toInt_wordPos (C + Bytes.toU256 [1])).trans (by rw [e4]))
        apply cpsH_keccak256 hs hc hst hm
        intro nx hs hc hst hm
        apply seenSwapReadHash
        rw [scratch_pair_bytes hm2 hm3, h5, hwp, bitmapPreAt, mapPre, wordOf_toNat]
        exact List.mem_singleton_self _

/-- The bitmap hash observed at the start of the loop body, in model coordinates. -/
theorem bitmapBody_trace {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : U256} {rest : List U256}
    {v : Blanc.CL.PoolView} {q : Blanc.CL.SwapParams} {pf sf : Nat}
    {s : Blanc.CL.SwapState} {S : List Bytes}
    (hs : SFunc.RunSpine cert nd t_4ae1_c89 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: s8 :: s9 :: s10 :: s11 :: rest)
    (hm : nd.start.state.memory.ByteEq M)
    (hR : LoopRel S ctx.recipient W M s0 s2 s3 s5 s6 s7 s8 s9 s10 s11 v q pf sf s)
    (hsp : 1 ≤ v.tickSpacing) :
    SpineHist (NodeOb.hashedBefore (bitmapPreAt s10 (stepWordPos v q s))) [] nd := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9⟩ := hR.layout
  have trace := bitmapSearch_hashedBefore hs hc hst hm (by omega) (by omega)
    (by omega) (by omega) rfl rfl (by rw [hR.spacing]; omega)
  have hz : decide (s8 = 0) = q.zeroForOne := by
    cases h : q.zeroForOne
    · exact decide_eq_false fun he => Bool.noConfusion (h.symm.trans (hR.zf.mp he))
    · exact decide_eq_true (hR.zf.mpr h)
  rw [hR.tick, hR.spacing, hz] at trace
  exact trace

/-- A loop body on a concrete segment contributes the bitmap preimage of its model state. -/
theorem bitmapRead_mem_segment {n nd m : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : U256} {rest : List U256}
    {v : Blanc.CL.PoolView} {q : Blanc.CL.SwapParams} {pf sf : Nat}
    {s : Blanc.CL.SwapState} {S : List Bytes}
    (hs : SFunc.RunSpine cert nd t_4ae1_c89 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: s8 :: s9 :: s10 :: s11 :: rest)
    (hm : nd.start.state.memory.ByteEq M)
    (hR : LoopRel S ctx.recipient W M s0 s2 s3 s5 s6 s7 s8 s9 s10 s11 v q pf sf s)
    (hsp : 1 ≤ v.tickSpacing) (ha : nd ∈ Frame.Run.spine n.run)
    (hend : m ∈ Frame.Run.spine nd.run) (hcf : (IsCallNode m || IsFinishNode m) = true) :
    bitmapPreAt s10 (stepWordPos v q s) ∈ V4.Proof.segPreN n m :=
  observedHash_mem_segment (bitmapBody_trace hs hc hst hm hR hsp) ha hend hcf

/-- A hash observed on this lifted execution while its internal caller's return point is fixed. -/
def SwapReadWitness [origin : SpineOrigin] (endN : Option Frame.Run.Node) (p : Bytes) : Prop :=
  ∃ (a : Frame.Run.Node) (f : SFunc), origin.At a ∧ SFunc.RunSpine cert a f endN ∧
    SpineHist (NodeOb.hashedBefore p) [] a

/-- A witnessed read inside a returning internal call occurs in the enclosing segment when
its caller returns before the segment boundary. -/
theorem swapReadWitness_mem_segment {n mid m : Frame.Run.Node} {p : Bytes}
    (hw : @SwapReadWitness ⟨some n⟩ (some mid) p) (hm : m ∈ Frame.Run.spine mid.run)
    (hcf : (IsCallNode m || IsFinishNode m) = true) : p ∈ V4.Proof.segPreN n m := by
  obtain ⟨a, f, ha, run, trace⟩ := hw
  have here : (⟨some a⟩ : SpineOrigin).At a := by
    intro b he
    change some a = some b at he
    cases he
    exact List.suffix_rfl
  have hmid := run.returnAt here a rfl
  exact observedHash_mem_segment trace ((ha n rfl).subset (spine_self_mem a))
    (hmid.subset hm) hcf

end Blanc.Lift.UniswapV4.PoolManager

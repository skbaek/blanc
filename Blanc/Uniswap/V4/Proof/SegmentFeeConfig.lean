import Blanc.Lift.UniswapV4.PoolManager.FeeConfigSpine
import Blanc.Lift.UniswapV4.PoolManager.DispatchCoverage
import Blanc.Uniswap.V4.Proof.SegmentPlainStorage
import Blanc.CL.Model.OpsWF
import Blanc.Uniswap.V4.Proof.SegmentStart
import Blanc.Uniswap.V4.Proof.GrowthFrameWords

/-! Accounting for `setProtocolFee(PoolKey,uint24)` and `updateDynamicLPFee(PoolKey,uint24)`. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager Blanc.V4

private theorem feeConfig_runsAs_recipient {ctx : CallContext} (h : RunsAs manager ctx = true) :
    ctx.recipient = manager := by
  unfold RunsAs at h
  exact beq_iff_eq.mp h

theorem calldataSelector_eq_of_managerSelectorWord {ctx : CallContext} {n : Nat}
    (hn : n < 2 ^ 32) (h : managerSelectorWord ctx = Nat.toU256 n) :
    calldataSelector ctx.calldata = n := by
  have hlt : calldataSelector ctx.calldata < 2 ^ 32 := by
    unfold calldataSelector
    have hlen : ((ctx.calldata ++ List.replicate 4 0).take 4).length = 4 := by
      rw [List.length_take, List.length_append, List.length_replicate, Nat.min_eq_left (by omega)]
    obtain ⟨a, b, c, d, hbytes⟩ := List.length_eq_four.mp hlen
    rw [hbytes]
    change (Bytes.toU256.go 0 0 0 0 [0, 0, 0, 0, a, b, c, d]).toNat < _
    rw [Bytes.toU256_go_eight, UInt64.ofBytes_eq_halves]
    have hw (z : UInt32) : z.toUInt64.toNat = z.toNat := rfl
    simpa only [hw, show UInt32.ofBytes 0 0 0 0 = 0 from rfl, U256.toNat, U128.toNat,
      show (0 : UInt32).toUInt64 <<< 32 = 0 from rfl, UInt64.zero_or, Nat.zero_shiftLeft, Nat.zero_or,
      show (0 : UInt64).toNat = 0 from rfl] using UInt32.toNat_lt (UInt32.ofBytes a b c d)
  have hword : managerSelectorWord ctx = Nat.toU256 (calldataSelector ctx.calldata) :=
    calldataWord_shr_of_selector rfl hlt
  have heq := congrArg U256.toNat (hword.symm.trans h)
  rwa [U256.toNat_toU256_of_lt (by omega), U256.toNat_toU256_of_lt (by omega)] at heq

private theorem feeConfig_finish_parentNext_none {m : Frame.Run.Node}
    (h : IsFinishNode m = true) : m.parentNext = none := by
  rcases m with ⟨r, out, run⟩
  cases run <;> first | rfl | cases h

private theorem feeConfig_finishing_hashes {F m : Frame.Run.Node} {key : PoolKey}
    {kind : FeeWriteKind} {fee : Nat} (hist : SpineHist (feeConfigOb key kind fee) [] F)
    (hm : m ∈ Frame.Run.spine F.run) (hfin : IsFinishNode m = true) :
    key.idPre ∈ segPreN F m ∧ poolPre key ∈ segPreN F m := by
  obtain ⟨j, hj, observed⟩ := hist.mem hm
  dsimp only [feeConfigOb] at observed
  have hEq : ((Frame.Run.spine F.run).take j).filterMap (fun x => hashedAt? (bare x)) =
      [key.idPre, poolPre key] := by
    simpa only [List.nil_append] using observed.2.2.2 hfin
  have hsp : Frame.Run.spine m.run = [m] :=
    spine_of_parentNext_none (feeConfig_finish_parentNext_none hfin)
  have hj_lt : j < (Frame.Run.spine F.run).length := (List.getElem?_eq_some_iff.mp hj).1
  have htake : j ≤ (Frame.Run.spine F.run).length - (Frame.Run.spine m.run).length + 1 := by
    rw [hsp, List.length_singleton]; omega
  have hsub : ∀ z ∈ ((Frame.Run.spine F.run).take j).filterMap (fun x => hashedAt? (bare x)),
      z ∈ segPreN F m := by
    intro z hz
    obtain ⟨x, hx, hxh⟩ := List.mem_filterMap.mp hz
    have hmem : x ∈ (segNodes F m).take j := by
      unfold segNodes
      rw [List.take_take, Nat.min_eq_left htake]
      exact hx
    exact List.mem_filterMap.mpr ⟨x, List.mem_of_mem_take hmem, hxh⟩
  rw [hEq] at hsub
  exact ⟨hsub _ (List.mem_cons_self ..), hsub _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))⟩

private theorem sload_eq_of_slot0_eq {w w' : World} {key : PoolKey}
    (h : (slot0 w' key).toU256 = (slot0 w key).toU256) :
    sload manager w' (poolBase key) = sload manager w (poolBase key) := by
  unfold slot0 at h
  have hlt (w0 : World) : sload manager w0 (poolBase key) < 2 ^ 256 := by
    unfold sload; exact U256.toNat_lt _
  have h' := congrArg U256.toNat h
  rwa [U256.toNat_toU256_of_lt (hlt w'), U256.toNat_toU256_of_lt (hlt w)] at h'

private theorem keccakN_eq_hashSlot (x : Bytes) : keccakN x = hashSlot x 0 := by
  unfold hashSlot keccakN
  rw [Nat.add_zero, Nat.mod_eq_of_lt (U256.toNat_lt _)]

private theorem wordAt_mapPre_fst {a : Bytes} {b : Nat} (ha : a.length = 32) :
    wordAt (mapPre a b) 0 = (Bytes.toU256 a).toNat := by
  unfold mapPre wordOf wordAt
  rw [Nat.mul_zero, List.drop_zero, ← ha, List.take_append_of_le_length (le_refl _), List.take_length]

private theorem wordAt_mapPre_snd {a : Bytes} {b : Nat} (ha : a.length = 32) (hb : b < 2 ^ 256) :
    wordAt (mapPre a b) 1 = b := by
  unfold mapPre wordOf
  rw [wordAt_append_succ ha]
  unfold wordAt
  rw [Nat.mul_zero, List.drop_zero, List.take_of_length_le (le_of_eq (U256.length_toBytes _)),
    U256.toU256_toBytes, U256.toNat_toU256_of_lt hb]

private theorem poolKey_ne_poolBase {P : List Bytes} (apart : PreApart P)
    {k key : PoolKey} (hk_id : k.idPre ∈ P) (hkey_id : key.idPre ∈ P)
    (hk_base : poolPre k ∈ P) (hkey_base : poolPre key ∈ P) (hne : k ≠ key) {j : Nat} (hj : j < 8) :
    hashSlot (poolPre k) j ≠ poolBase key := by
  intro heq
  change hashSlot (poolPre k) j = hashSlot (poolPre key) 0 at heq
  obtain ⟨hbase, _⟩ := apart.1 _ hk_base _ hkey_base j (mem_slotOffsets hj) 0 (mem_slotOffsets (by decide)) heq
  have hid : k.id = key.id := by
    have hword := congrArg (fun x => wordAt x 0) hbase
    unfold poolPre at hword
    rw [wordAt_mapPre_fst (by unfold wordOf; exact U256.length_toBytes _),
      wordAt_mapPre_fst (by unfold wordOf; exact U256.length_toBytes _)] at hword
    have hlt (p : PoolKey) : p.id < 2 ^ 256 := by unfold PoolKey.id; exact U256.toNat_lt _
    simpa only [wordOf, U256.toU256_toBytes, U256.toNat_toU256_of_lt (hlt k),
      U256.toNat_toU256_of_lt (hlt key)] using hword
  have hslot : hashSlot k.idPre 0 = hashSlot key.idPre 0 := by
    unfold PoolKey.id at hid
    unfold hashSlot
    rw [hid]
  have hidPre := (apart.1 _ hk_id _ hkey_id 0 (mem_slotOffsets (by decide)) 0 (mem_slotOffsets (by decide)) hslot).1
  exact hne (by rw [← (keyOfPre_holds k).2, ← (keyOfPre_holds key).2, hidPre])

private theorem poolPre_ne_claimOuterPre {P : List Bytes} (apart : PreApart P)
    {h c : Address} {key : PoolKey} (hinner : claimInnerPre h ∈ P) (houter : claimOuterPre h c ∈ P)
    (hkey : poolPre key ∈ P) : hashSlot (claimOuterPre h c) 0 ≠ poolBase key := by
  intro heq
  change hashSlot (claimOuterPre h c) 0 = hashSlot (poolPre key) 0 at heq
  have hpre := (apart.1 _ houter _ hkey 0 (mem_slotOffsets (by decide)) 0 (mem_slotOffsets (by decide)) heq).1
  have hword := congrArg (fun x => wordAt x 1) hpre
  unfold claimOuterPre poolPre at hword
  rw [wordAt_mapPre_snd (by unfold addrWord; exact U256.length_toBytes _)
      (by unfold keccakN; exact U256.toNat_lt _),
    wordAt_mapPre_snd (by unfold wordOf; exact U256.length_toBytes _) (by decide)] at hword
  rw [keccakN_eq_hashSlot] at hword
  exact absurd hword (apart.2 _ hinner 0 (mem_slotOffsets (by decide)) 6 (by decide))

private theorem poolPre_ne_feesPre {P : List Bytes} (apart : PreApart P)
    {c : Address} {key : PoolKey} (hfees : feesPre c ∈ P) (hkey : poolPre key ∈ P) :
    hashSlot (feesPre c) 0 ≠ poolBase key := by
  intro heq
  change hashSlot (feesPre c) 0 = hashSlot (poolPre key) 0 at heq
  have hpre := (apart.1 _ hfees _ hkey 0 (mem_slotOffsets (by decide)) 0 (mem_slotOffsets (by decide)) heq).1
  have hword := congrArg (fun x => wordAt x 1) hpre
  unfold feesPre poolPre at hword
  rw [wordAt_mapPre_snd (by unfold addrWord; exact U256.length_toBytes _) (by decide),
    wordAt_mapPre_snd (by unfold wordOf; exact U256.length_toBytes _) (by decide)] at hword
  omega

private theorem poolPre_ne_lanePre {P : List Bytes} (apart : PreApart P)
    {x idx : Bytes} {lane : Nat} {k key : PoolKey}
    (hidx : idx.length = 32) (hlane : lane < 8)
    (hx : x = mapPre idx (hashSlot (poolPre k) lane)) (hxP : x ∈ P)
    (hk : poolPre k ∈ P) (hkey : poolPre key ∈ P) :
    ∀ j < 8, hashSlot x j ≠ poolBase key := by
  intro j hj heq
  change hashSlot x j = hashSlot (poolPre key) 0 at heq
  have hpre := (apart.1 _ hxP _ hkey j (mem_slotOffsets hj) 0 (mem_slotOffsets (by decide)) heq).1
  have hword := congrArg (fun z => wordAt z 1) hpre
  rw [hx] at hword
  unfold poolPre at hword
  rw [wordAt_mapPre_snd hidx (hashSlot_lt _ _),
    wordAt_mapPre_snd (by unfold wordOf; exact U256.length_toBytes _) (by decide)] at hword
  exact absurd hword (apart.2 _ hk lane (mem_slotOffsets hlane) 6 (by decide))

private theorem sload_lane_eq {ext : List Bytes} {wF wM : World} {key k : PoolKey}
    (apart : PreApart (ext ++ constantPres)) (hkey_base : poolPre key ∈ ext)
    (hother : ∀ s < 2 ^ 256, s ≠ poolBase key → sload manager wM s = sload manager wF s)
    (x idx : Bytes) (lane : Nat) (hidx : idx.length = 32) (hlane : lane < 8)
    (hx : x = mapPre idx (hashSlot (poolPre k) lane)) (hx_ext : x ∈ ext) (hk_base : poolPre k ∈ ext)
    {j : Nat} (hj : j < 8) :
    sload manager wM (hashSlot x j) = sload manager wF (hashSlot x j) := by
  have hxP : x ∈ ext ++ constantPres := List.mem_append_left _ hx_ext
  have hkP : poolPre k ∈ ext ++ constantPres := List.mem_append_left _ hk_base
  have hkeyP : poolPre key ∈ ext ++ constantPres := List.mem_append_left _ hkey_base
  exact hother _ (hashSlot_lt x j) (poolPre_ne_lanePre apart hidx hlane hx hxP hkP hkeyP j hj)

private theorem pool_rest_fields_eq {ext : List Bytes} {wF wM : World} {key k : PoolKey}
    (apart : PreApart (ext ++ constantPres)) (hkey_base : poolPre key ∈ ext)
    (hother : ∀ s < 2 ^ 256, s ≠ poolBase key → sload manager wM s = sload manager wF s)
    (hk_base : poolPre k ∈ ext)
    (hpool_ne : ∀ j < 8, j ≠ 0 ∨ k ≠ key → hashSlot (poolPre k) j ≠ poolBase key) :
    (viewOn ext wM k).tickSpacing = (viewOn ext wF k).tickSpacing ∧
    (viewOn ext wM k).liquidity = (viewOn ext wF k).liquidity ∧
    (∀ i, (viewOn ext wM k).feeGrowthGlobal i = (viewOn ext wF k).feeGrowthGlobal i) ∧
    (∀ w, (viewOn ext wM k).bitmap w = (viewOn ext wF k).bitmap w) ∧
    (∀ t, (viewOn ext wM k).ticks t = (viewOn ext wF k).ticks t) ∧
    (∀ q, (poolStoreOn ext wM k).positions q = (poolStoreOn ext wF k).positions q) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold viewOn liquidity
    rw [ite_eq_left hk_base, ite_eq_left hk_base, poolBase_add,
      hother _ (hashSlot_lt _ _) (hpool_ne 3 (by decide) (Or.inl (by decide)))]
  · intro i
    unfold viewOn Blanc.CL.PoolView.feeGrowthGlobal feeGrowthGlobal
    dsimp only
    rw [ite_eq_left hk_base]
    split <;> rw [Nat.add_assoc, Blanc.V4.Proof.poolBase_add]
    · exact hother _ (hashSlot_lt _ _) (hpool_ne 1 (by decide) (Or.inl (by decide)))
    · exact hother _ (hashSlot_lt _ _) (hpool_ne 2 (by decide) (Or.inl (by decide)))
  · intro w
    unfold viewOn
    dsimp only
    split <;> rename_i hw
    · unfold bitmapWord
      have hx : bitmapPre k w = mapPre (intWord w) (hashSlot (poolPre k) 5) := by
        unfold bitmapPre; rw [Blanc.V4.Proof.poolBase_add]
      exact sload_lane_eq (ext := ext) (wF := wF) (wM := wM) (key := key) (k := k) (j := 0)
        apart hkey_base hother (bitmapPre k w) (intWord w) 5
        (by unfold intWord wordOf; exact U256.length_toBytes _) (by decide)
        hx hw hk_base (by decide)
    · rfl
  · intro t
    unfold viewOn
    dsimp only
    split <;> rename_i ht
    · have hx : tickPre k t = mapPre (intWord t) (hashSlot (poolPre k) 4) := by
        unfold tickPre; rw [Blanc.V4.Proof.poolBase_add]
      have hl (j : Nat) (hj : j < 8) :
          sload manager wM (hashSlot (tickPre k t) j) = sload manager wF (hashSlot (tickPre k t) j) :=
        sload_lane_eq (ext := ext) (wF := wF) (wM := wM) (key := key) (k := k) (j := j)
          apart hkey_base hother (tickPre k t) (intWord t) 4
          (by unfold intWord wordOf; exact U256.length_toBytes _) (by decide)
          hx ht hk_base hj
      unfold tickInfo
      rw [hl 0 (by decide), hl 1 (by decide), hl 2 (by decide)]
    · rfl
  · intro q
    unfold poolStoreOn
    dsimp only
    split <;> rename_i hq
    · have hx : positionPre (posOf k q) =
          mapPre (wordOf (posOf k q).key32) (hashSlot (poolPre k) 6) := by
        unfold positionPre
        rw [show (posOf k q).key = k from rfl, Blanc.V4.Proof.poolBase_add]
      have hl (j : Nat) (hj : j < 8) :
          sload manager wM (hashSlot (positionPre (posOf k q)) j) =
            sload manager wF (hashSlot (positionPre (posOf k q)) j) :=
        sload_lane_eq (ext := ext) (wF := wF) (wM := wM) (key := key) (k := k) (j := j)
          apart hkey_base hother (positionPre (posOf k q)) (wordOf (posOf k q).key32) 6
          (by unfold wordOf; exact U256.length_toBytes _) (by decide)
          hx hq.1 hk_base hj
      unfold positionLast positionLiquidity
      rw [show 1 + (0 : Fin 2).val = 1 from rfl, show 1 + (1 : Fin 2).val = 2 from rfl,
        hl 0 (by decide), hl 1 (by decide), hl 2 (by decide)]
    · rfl

private theorem slot0FeeUpdated_fields {kind : FeeWriteKind} {fee : Nat} {wF wM : World} {key : PoolKey}
    (hupd : Slot0FeeUpdated kind fee (slot0 wF key).toU256 (slot0 wM key).toU256) :
    sqrtPrice wM key = sqrtPrice wF key ∧
      tick wM key = tick wF key ∧
      (kind = .protocol →
        fee < 2 ^ 24 ∧ fee % 4096 ≤ 1000 ∧ fee / 4096 ≤ 1000 ∧
          protocolFee wM key = fee ∧ lpFee wM key = lpFee wF key) ∧
      (kind = .lp →
        fee ≤ Blanc.CL.LPFeeLibrary.maxLPFee ∧
          protocolFee wM key = protocolFee wF key ∧ lpFee wM key = fee) := by
  have htoNat (w : World) : (slot0 w key).toU256.toNat = slot0 w key :=
    U256.toNat_toU256_of_lt (by unfold slot0 sload; exact U256.toNat_lt _)
  unfold Slot0FeeUpdated at hupd
  rw [htoNat wM, htoNat wF] at hupd
  refine ⟨hupd.1, ?_, hupd.2.2.1, hupd.2.2.2⟩
  unfold tick
  rw [hupd.2.1]

private theorem pool_potential_with_fees {K : Type} [Blanc.CL.Model.PositionKey K]
    (s : Blanc.CL.Model.Pool K) (pf lp : Nat) :
    { s with protocolFee := pf, lpFee := lp }.potential = s.potential := rfl

private theorem refines_with_fees {st st' : Blanc.CL.Model.Store Blanc.CL.Model.V4KeyW}
    {s : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW} {pf lp : Nat}
    (hR : Blanc.CL.Model.Refines st s)
    (hsp : st'.view.sqrtPrice = st.view.sqrtPrice)
    (htick : st'.view.tick = st.view.tick)
    (hpf : st'.view.protocolFee = pf)
    (hlp : st'.view.lpFee = lp)
    (hspacing : st'.view.tickSpacing = st.view.tickSpacing)
    (hliq : st'.view.liquidity = st.view.liquidity)
    (hglob : ∀ i, st'.view.feeGrowthGlobal i = st.view.feeGrowthGlobal i)
    (hbm : ∀ w, st'.view.bitmap w = st.view.bitmap w)
    (htk : ∀ t, st'.view.ticks t = st.view.ticks t)
    (hpos : ∀ k, st'.positions k = st.positions k) :
    Blanc.CL.Model.Refines st' { s with protocolFee := pf, lpFee := lp } where
  sqrtPrice := hsp.trans hR.sqrtPrice
  tick := htick.trans hR.tick
  protocolFee := hpf
  lpFee := hlp
  tickSpacing := hspacing.trans hR.tickSpacing
  liquidity := hliq.trans hR.liquidity
  global := fun i => by rw [hglob i]; exact hR.global i
  gross := fun t ht => by rw [htk t]; exact hR.gross t ht
  net := fun t ht => by rw [htk t]; exact hR.net t ht
  outside := fun t ht i => by rw [htk t]; exact hR.outside t ht i
  bitmap := fun w hw => by rw [hbm w]; exact hR.bitmap w hw
  posLiquidity := fun k => by rw [hpos k]; exact hR.posLiquidity k
  posLast := fun k i => by rw [hpos k]; exact hR.posLast k i

/-- Unified segment accounting rule for both `setProtocolFee` and `updateDynamicLPFee`. -/
theorem feeConfig_segmentRulesAt (kind : FeeWriteKind) {F : Frame.Run.Node}
    (hsel : calldataSelector F.start.context.calldata =
      if kind = .protocol then selSetProtocolFee else selUpdateDynamicLPFee) :
    SegmentRulesAt F := by
  intro S prev n m G frame finished _ size start finish _ _ _ _ _ code apart fresh parse related
  obtain ⟨out, st, raw⟩ := rawFinished_form finished
  have hrec : F.start.context.recipient = manager := feeConfig_runsAs_recipient frame.runsAs
  let key : PoolKey := calldataKey F.start.context.calldata 0
  let fee : Nat := (Blanc.Lift.UniswapV4.PoolManager.calldataWord F.start.context.calldata 0xa4).toNat
  have hist : SpineHist (feeConfigOb key kind fee) [] F := by
    cases kind
    · exact setProtocolFee_spineHist frame.code frame.entered hrec raw trivial
        (by simpa only [↓reduceIte] using hsel)
    · exact updateDynamicLPFee_spineHist frame.code frame.entered hrec raw trivial
        (by simpa only [reduceCtorEq, ↓reduceIte] using hsel)
  have noCall : ∀ w ∈ Frame.Run.spine F.run, IsCallNode w = false := fun w hw =>
    Bool.eq_false_iff.mpr (hist.mem hw).choose_spec.2.2.2.1
  have hstart : prev = none ∧ n = F := segStartDone_of_no_call noCall start
  obtain ⟨hp, hn⟩ := hstart
  subst prev
  subst n
  obtain ⟨_, hrel⟩ := feeConfig_spine_outcome hist hrec code finish.1
  have hdone := finish.2.1
  rw [noCall m finish.1, Bool.false_or] at hdone
  have noSpawn : nodeSpawn m = none := by
    have hnc := noCall m finish.1
    unfold nodeSpawn spawnOf bare IsCallNode at *
    cases hh : m.head <;> first | rfl | (rw [hh] at hnc; cases hnc)
  have htload : ∀ k, tload manager (nodeWorldN m) k = tload manager (nodeWorldN F) k := hrel.1
  rcases hrel.2.2 with hsame | ⟨hnz, hupd⟩
  · have hpersistent : ∀ k < 2 ^ 256,
        sload manager (nodeWorldN m) k = sload manager (nodeWorldN F) k := by
      intro k hk
      by_cases hbase : k = poolBase key
      · rw [hbase]; exact hsame
      · exact hrel.2.1 k hk hbase
    have hwords : AccountingWordsEq (S ++ segPreN F m) (nodeWorldN F) (nodeWorldN m) :=
      ⟨fun x _ _ j hj => hpersistent _ (hashSlot_lt x j), htload⟩
    obtain ⟨rel, hbook⟩ := extend_segment_book_of_words fresh parse related (WordsEq.refl _)
    exact quiet_segment_of_book htload (fun k hk _ => hpersistent k hk)
      (fun k hk _ => hpersistent k hk)
      (fun key' _ h => by unfold sqrtPrice slot0 at h ⊢; rwa [hpersistent (poolBase key') (hashSlot_lt _ _)])
      (hwords.related rel)
      (fun c => (hwords.book_eq _ c).trans (hbook c))
      (fun _ => le_refl 0) (fun _ => by rw [noSpawn]; rfl) (fun _ => by rw [noSpawn]; rfl) fresh
  · have hhashes := feeConfig_finishing_hashes hist finish.1 hdone
    have hkey_id_seg : key.idPre ∈ segPreN F m := hhashes.1
    have hkey_base_seg : poolPre key ∈ segPreN F m := hhashes.2
    have hbase_in_S : poolPre key ∈ S := by
      by_contra hnot
      have hz := (fresh _ hkey_base_seg hnot (not_const (by
        simp only [poolPre, mapPre, wordOf, List.length_append, U256.length_toBytes]))
        0 (mem_slotOffsets (by decide))).1
      apply hnz
      change bits (sload manager (nodeWorldN F) (hashSlot (poolPre key) 0)) 0 160 = 0
      rw [hz]
      exact bits_zero _ _
    let ext := S ++ segPreN F m
    have hkey_id_ext : key.idPre ∈ ext := List.mem_append_right _ hkey_id_seg
    have hkey_base_ext : poolPre key ∈ ext := List.mem_append_left _ hbase_in_S
    have hkey_in_ext : key ∈ poolKeysOf ext := mem_poolKeysOf_iff.mpr ⟨hkey_id_ext, hkey_base_ext⟩
    have hkey_in_S : key ∈ poolKeysOf S := by
      by_contra hnot
      have hvp := (parse.2.1 key hkey_in_ext hnot).sqrtPrice
      apply hnz
      change sqrtPrice (nodeWorldN F) key = 0
      simpa only [viewOn, hbase_in_S, ↓reduceIte] using hvp
    have hkey_id_S : key.idPre ∈ S := (mem_poolKeysOf_iff.mp hkey_in_S).1
    have hinv_ref : Blanc.CL.Model.Inv (G key) ∧
        Blanc.CL.Model.Refines (poolStoreOn S (nodeWorldN F) key) (G key) ∧
        key.currency0.toU256.toNat < key.currency1.toU256.toNat := by
      rcases related key hkey_in_S with hgood | hzero
      · exact hgood
      · exfalso
        apply hnz
        change sqrtPrice (nodeWorldN F) key = 0
        simpa only [viewOn, hbase_in_S, ↓reduceIte] using hzero.1.sqrtPrice
    obtain ⟨hInv, hRef, hord⟩ := hinv_ref
    obtain ⟨hsp_eq, htick_eq, hprot_fields, hlp_fields⟩ := slot0FeeUpdated_fields hupd
    let newPf := if kind = .protocol then protocolFee (nodeWorldN m) key else (G key).protocolFee
    let newLp := if kind = .lp then lpFee (nodeWorldN m) key else (G key).lpFee
    let s' : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW :=
      { G key with protocolFee := newPf, lpFee := newLp }
    have hInv' : Blanc.CL.Model.Inv s' := by
      cases kind with
      | protocol =>
        obtain ⟨h24, hm0, hm1, hpf, _⟩ := hprot_fields rfl
        have hnewPf : newPf = fee := by
          change (if FeeWriteKind.protocol = FeeWriteKind.protocol then protocolFee (nodeWorldN m) key
            else (G key).protocolFee) = fee
          rw [ite_eq_left rfl]
          exact hpf
        have hnewLp : newLp = (G key).lpFee := by simp only [newLp, reduceCtorEq, ↓reduceIte]
        have hstep : Blanc.CL.Model.setProtocolFee (G key) newPf = some s' := by
          unfold Blanc.CL.Model.setProtocolFee
          rw [hnewPf, ite_eq_left ⟨h24, hm0, hm1⟩]
          dsimp only [s']
          rw [hnewPf, hnewLp]
        exact Blanc.CL.Model.setProtocolFee_wellFormed hInv.1 hInv.2 hstep
      | lp =>
        obtain ⟨hmax, _, hlp⟩ := hlp_fields rfl
        have hnewLp : newLp = fee := by
          change (if FeeWriteKind.lp = FeeWriteKind.lp then lpFee (nodeWorldN m) key
            else (G key).lpFee) = fee
          rw [ite_eq_left rfl]
          exact hlp
        have hnewPf : newPf = (G key).protocolFee := by simp only [newPf, reduceCtorEq, ↓reduceIte]
        have hstep : Blanc.CL.Model.setLPFee (G key) newLp = some s' := by
          unfold Blanc.CL.Model.setLPFee
          rw [hnewLp, ite_eq_left hmax]
          dsimp only [s']
          rw [hnewPf, hnewLp]
        exact Blanc.CL.Model.setLPFee_wellFormed hInv.1 hInv.2 hstep
    let G' : Ghost := fun k => if k = key then s' else extendGhost S G k
    have hfreshIn : FreshIn S ext (nodeWorldN F) := fun x hx hn hc j hj =>
      fresh x ((List.mem_append.mp hx).resolve_left hn) hn hc j hj
    have hincl : ∀ x ∈ S, x ∈ ext := fun _ hx => List.mem_append_left _ hx
    have hrest_key := pool_rest_fields_eq apart hkey_base_ext hrel.2.1 hkey_base_ext fun j hj hne => by
      rcases hne with hj0 | hne'
      · intro hslot
        change hashSlot (poolPre key) j = hashSlot (poolPre key) 0 at hslot
        exact hj0 (apart.1 _ (List.mem_append_left _ hkey_base_ext) _
          (List.mem_append_left _ hkey_base_ext) j (mem_slotOffsets hj) 0
          (mem_slotOffsets (by decide)) hslot).2
      · exact absurd rfl hne'
    have hpf_view : (viewOn ext (nodeWorldN m) key).protocolFee = newPf := by
      cases kind
      · simp only [newPf, ↓reduceIte, viewOn, hkey_base_ext]
      · simp only [newPf, reduceCtorEq, ↓reduceIte, viewOn, hkey_base_ext]
        have h := hRef.view.protocolFee
        change (viewOn S (nodeWorldN F) key).protocolFee = (G key).protocolFee at h
        have h0 : protocolFee (nodeWorldN F) key = (G key).protocolFee := by
          simpa only [viewOn, hbase_in_S, ↓reduceIte] using h
        exact (hlp_fields rfl).2.1.trans h0
    have hlp_view : (viewOn ext (nodeWorldN m) key).lpFee = newLp := by
      cases kind
      · simp only [newLp, reduceCtorEq, ↓reduceIte, viewOn, hkey_base_ext]
        have h := hRef.view.lpFee
        change (viewOn S (nodeWorldN F) key).lpFee = (G key).lpFee at h
        have h0 : lpFee (nodeWorldN F) key = (G key).lpFee := by
          simpa only [viewOn, hbase_in_S, ↓reduceIte] using h
        exact (hprot_fields rfl).2.2.2.2.trans h0
      · simp only [newLp, ↓reduceIte, viewOn, hkey_base_ext]
    have hkey_ref' : Blanc.CL.Model.Refines (poolStoreOn ext (nodeWorldN m) key) s' := by
      have hRef_ext : Blanc.CL.Model.Refines (poolStoreOn ext (nodeWorldN F) key) (G key) := by
        rwa [poolStoreOn_extend hincl hfreshIn parse hkey_in_ext]
      exact refines_with_fees hRef_ext
        (by change (viewOn ext (nodeWorldN m) key).sqrtPrice = (viewOn ext (nodeWorldN F) key).sqrtPrice
            unfold viewOn; simp only [hkey_base_ext, ↓reduceIte]; exact hsp_eq)
        (by change (viewOn ext (nodeWorldN m) key).tick = (viewOn ext (nodeWorldN F) key).tick
            unfold viewOn; simp only [hkey_base_ext, ↓reduceIte]; exact htick_eq)
        hpf_view hlp_view
        hrest_key.1 hrest_key.2.1 hrest_key.2.2.1 hrest_key.2.2.2.1
        hrest_key.2.2.2.2.1 hrest_key.2.2.2.2.2
    have hrel_ext : RelOn ext (nodeWorldN m) G' := by
      intro k hk
      by_cases he : k = key
      · subst he
        simp only [G', ↓reduceIte]
        exact Or.inl ⟨hInv', hkey_ref', hord⟩
      · have hG' : G' k = extendGhost S G k := by simp only [G', ite_eq_right he]
        rw [hG']
        obtain ⟨hk_id, hk_base⟩ := mem_poolKeysOf_iff.mp hk
        have hpool_ne (j : Nat) (hj : j < 8) (_ : j ≠ 0 ∨ k ≠ key) :
            hashSlot (poolPre k) j ≠ poolBase key :=
          poolKey_ne_poolBase apart (List.mem_append_left _ hk_id)
            (List.mem_append_left _ hkey_id_ext) (List.mem_append_left _ hk_base)
            (List.mem_append_left _ hkey_base_ext) he hj
        have hrest_k := pool_rest_fields_eq apart hkey_base_ext hrel.2.1 hk_base hpool_ne
        have hslot_k : slot0 (nodeWorldN m) k = slot0 (nodeWorldN F) k :=
          hrel.2.1 _ (hashSlot_lt _ _) (hpool_ne 0 (by decide) (Or.inr he))
        have hview_k : viewOn ext (nodeWorldN m) k = viewOn ext (nodeWorldN F) k := by
          unfold viewOn
          simp only [Blanc.CL.PoolView.mk.injEq, sqrtPrice, tick, protocolFee, lpFee, hslot_k]
          exact ⟨trivial, trivial, trivial, trivial, hrest_k.2.1, hrest_k.2.2.1 0, hrest_k.2.2.1 1,
            trivial, funext hrest_k.2.2.2.1, funext hrest_k.2.2.2.2.1⟩
        have hstore_k : poolStoreOn ext (nodeWorldN m) k = poolStoreOn ext (nodeWorldN F) k := by
          unfold poolStoreOn
          rw [hview_k]
          exact congrArg (Blanc.CL.Model.Store.mk _) (funext hrest_k.2.2.2.2.2)
        rw [hview_k, hstore_k]
        exact relOn_extend hincl hfreshIn parse related k hk
    have hbook_ext : ∀ c, book ext (nodeWorldN m) G' c = book S (nodeWorldN F) G c := by
      intro c
      rw [← book_extend G hincl hfreshIn parse c]
      have hclaim (h : Address) (hh : h ∈ claimHoldersOf ext) :
          (if claimOuterPre h c ∈ ext then (claimBalance (nodeWorldN m) c h : ℚ) else 0) =
            (if claimOuterPre h c ∈ ext then (claimBalance (nodeWorldN F) c h : ℚ) else 0) := by
        split <;> rename_i ho
        · exact congrArg Nat.cast (hrel.2.1 _ (hashSlot_lt _ _) (poolPre_ne_claimOuterPre apart
            (List.mem_append_left _ (mem_claimHoldersOf_iff.mp hh))
            (List.mem_append_left _ ho) (List.mem_append_left _ hkey_base_ext)))
        · rfl
      have hfees :
          (if feesPre c ∈ ext then (protocolFeesAccrued (nodeWorldN m) c : ℚ) else 0) =
            (if feesPre c ∈ ext then (protocolFeesAccrued (nodeWorldN F) c : ℚ) else 0) := by
        split <;> rename_i hf
        · exact congrArg Nat.cast (hrel.2.1 _ (hashSlot_lt _ _) (poolPre_ne_feesPre apart
            (List.mem_append_left _ hf) (List.mem_append_left _ hkey_base_ext)))
        · rfl
      have hpool (k : PoolKey) (_ : k ∈ poolKeysOf ext) :
          (match k.side c with | some i => (G' k).potential i | none => 0) =
            (match k.side c with | some i => (extendGhost S G k).potential i | none => 0) := by
        cases hside : k.side c with
        | none => rfl
        | some i =>
          by_cases he : k = key
          · subst he
            simp only [G', ↓reduceIte, extendGhost, hkey_in_S]
            rw [pool_potential_with_fees]
          · simp only [G', ite_eq_right he]
      have hdelta : ((deltaAccountsOf ext c).map fun a => (delta (nodeWorldN m) a c : ℚ)).sum =
          ((deltaAccountsOf ext c).map fun a => (delta (nodeWorldN F) a c : ℚ)).sum := by
        unfold delta
        simp only [htload]
      have hclaim_sum := congrArg List.sum (List.map_congr_left hclaim)
      have hpool_sum := congrArg List.sum (List.map_congr_left hpool)
      unfold book
      exact congrArg₂ (· + ·)
        (congrArg₂ (· + ·) (congrArg₂ (· + ·) hclaim_sum hfees) hpool_sum) hdelta
    exact quiet_segment_of_book htload
      (fun k hk hna => hrel.2.1 k hk (fun hbase => hna (Or.inr ⟨poolPre key,
        List.mem_append_left _ (List.mem_append_right _ hkey_base_seg), 0,
        mem_slotOffsets (by decide), hbase⟩)))
      (fun k hk hnso => hrel.2.1 k hk (fun hbase => hnso (Or.inr ⟨poolPre key,
        List.mem_append_right _ hkey_base_seg, 0, by decide, hbase,
        StorePreOrigin.pool key.idPre (List.mem_append_right _ hkey_id_seg)⟩)))
      (fun key' _ h => by
        by_cases hb : poolBase key' = poolBase key
        · have e : sqrtPrice (nodeWorldN m) key' = sqrtPrice (nodeWorldN m) key := by
            unfold sqrtPrice slot0; rw [hb]
          have e' : sqrtPrice (nodeWorldN F) key' = sqrtPrice (nodeWorldN F) key := by
            unfold sqrtPrice slot0; rw [hb]
          rw [e]
          rw [e'] at h
          unfold nodeWorldN at h ⊢
          rw [hsp_eq]
          exact h
        · unfold sqrtPrice slot0 nodeWorldN at h ⊢
          rwa [hrel.2.1 (poolBase key') (hashSlot_lt _ _) hb])
      hrel_ext hbook_ext (fun _ => le_refl 0) (fun _ => by rw [noSpawn]; rfl)
      (fun _ => by rw [noSpawn]; rfl) fresh

/-- Accounting for `setProtocolFee(PoolKey,uint24)` (`0x7e87ce7d`). -/
theorem segmentRulesAt_setProtocolFee {F : Frame.Run.Node}
    (selector : managerSelectorWord F.start.context = Nat.toU256 0x7e87ce7d) : SegmentRulesAt F :=
  feeConfig_segmentRulesAt .protocol (by
    rw [calldataSelector_eq_of_managerSelectorWord (by decide) selector, selSetProtocolFee_eq]
    rfl)

/-- Accounting for `updateDynamicLPFee(PoolKey,uint24)` (`0x52759651`). -/
theorem segmentRulesAt_updateDynamicLPFee {F : Frame.Run.Node}
    (selector : managerSelectorWord F.start.context = Nat.toU256 0x52759651) : SegmentRulesAt F :=
  feeConfig_segmentRulesAt .lp (by
    rw [calldataSelector_eq_of_managerSelectorWord (by decide) selector, selUpdateDynamicLPFee_eq]
    rfl)

/-- A pool fee setter rewrites only its pool's base word and keeps the stored tick there, so it
keeps the fee growth inside every listed range of every pool. -/
theorem feeConfig_growthFrameAt (kind : FeeWriteKind) {F : Frame.Run.Node}
    (hsel : calldataSelector F.start.context.calldata =
      if kind = .protocol then selSetProtocolFee else selUpdateDynamicLPFee) : GrowthFrameAt F :=
  growthFrameAt_of_reads fun S prev n m frame finished _ start finish code apart k base => by
    obtain ⟨out, st, raw⟩ := rawFinished_form finished
    have hrec : F.start.context.recipient = manager := feeConfig_runsAs_recipient frame.runsAs
    let key : PoolKey := calldataKey F.start.context.calldata 0
    let fee : Nat := (Blanc.Lift.UniswapV4.PoolManager.calldataWord F.start.context.calldata 0xa4).toNat
    have hist : SpineHist (feeConfigOb key kind fee) [] F := by
      cases kind
      · exact setProtocolFee_spineHist frame.code frame.entered hrec raw trivial
          (by simpa only [↓reduceIte] using hsel)
      · exact updateDynamicLPFee_spineHist frame.code frame.entered hrec raw trivial
          (by simpa only [reduceCtorEq, ↓reduceIte] using hsel)
    have noCall : ∀ w ∈ Frame.Run.spine F.run, IsCallNode w = false := fun w hw =>
      Bool.eq_false_iff.mpr (hist.mem hw).choose_spec.2.2.2.1
    obtain ⟨hp, hn⟩ := segStartDone_of_no_call noCall start
    subst prev
    subst n
    obtain ⟨_, hrel⟩ := feeConfig_spine_outcome hist hrec code finish.1
    have hdone := finish.2.1
    rw [noCall m finish.1, Bool.false_or] at hdone
    have keyBase : poolPre key ∈ S ++ segPreN F m :=
      List.mem_append_right _ (feeConfig_finishing_hashes hist finish.1 hdone).2
    refine .of_pool_record apart keyBase base (fun s hs ne => hrel.2.1 s hs (ne 0 (by decide)))
      fun _ => ⟨?_, fun i => ?_⟩
    · rcases hrel.2.2 with hsame | ⟨_, hupd⟩
      · show tick m.start.state.world key = tick F.start.state.world key
        unfold tick slot0
        rw [hsame]
      · exact (slot0FeeUpdated_fields hupd).2.1
    · unfold feeGrowthGlobal
      rw [Nat.add_assoc, poolBase_add]
      refine hrel.2.1 _ (hashSlot_lt _ _) fun eq => ?_
      have offsets := (apart.1 _ (List.mem_append_left _ keyBase) _ (List.mem_append_left _ keyBase) _
        (mem_slotOffsets (show 1 + i.val < 8 by omega)) _ (mem_slotOffsets (show 0 < 8 by decide)) eq).2
      omega

/-- `setProtocolFee(PoolKey,uint24)` (`0x7e87ce7d`) keeps the growth inside every listed range. -/
theorem growthFrameAt_setProtocolFee {F : Frame.Run.Node}
    (selector : managerSelectorWord F.start.context = Nat.toU256 0x7e87ce7d) : GrowthFrameAt F :=
  feeConfig_growthFrameAt .protocol (by
    rw [calldataSelector_eq_of_managerSelectorWord (by decide) selector, selSetProtocolFee_eq]
    rfl)

/-- `updateDynamicLPFee(PoolKey,uint24)` (`0x52759651`) keeps the growth inside every listed range. -/
theorem growthFrameAt_updateDynamicLPFee {F : Frame.Run.Node}
    (selector : managerSelectorWord F.start.context = Nat.toU256 0x52759651) : GrowthFrameAt F :=
  feeConfig_growthFrameAt .lp (by
    rw [calldataSelector_eq_of_managerSelectorWord (by decide) selector, selUpdateDynamicLPFee_eq]
    rfl)

end Blanc.V4.Proof

import Blanc.Lift.UniswapV4.PoolManager.CollectFeesSpine
import Blanc.Lift.UniswapV4.PoolManager.DispatchCoverage
import Blanc.Lift.UniswapV4.PoolManager.SwapStoreOrigin
import Blanc.Uniswap.V4.Proof.SegmentPlainStorage
import Blanc.Uniswap.V4.Proof.SegmentClaimPermissionTransient
import Blanc.Chain.DoneCallFacts
import Blanc.Uniswap.V4.Proof.SegmentStart
import Blanc.Uniswap.V4.Proof.GrowthFrameWords

/-!
# Segment accounting for `collectProtocolFees(address,Currency,uint256)` (`0x8161b874`)

A finished `PoolManager.collectProtocolFees` frame has two segments:
1. Entry `F` to the single external transfer call `callNode`: hashes `feesPre cur`, decrements
   `protocolFeesAccrued[cur]` by `amt ≤ oldFees`, keeps all transient words and all other
   persistent words, and opens an allowance (`value = amt` for ETH when `cur = 0`, ERC-20
   `transfer(_, amt)` calldata when `cur ≠ 0`) bounded above by `amt`.
2. Return from `callNode` (`IsRanCall`, or `callNode` itself when `IsDoneCall`) to the finishing
   `RETURN` node `m`: preserves all manager persistent and transient words (`PostCallQuiet`, plus
   `parentNext_done_keeps` in the `IsDoneCall` case), hashes nothing, and posts zero hook delta.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager Blanc.V4

private theorem takeD_eq_take_append :
    ∀ (k n : Nat) (xs : List UInt8) (d : UInt8),
      n ≤ k → List.takeD n xs d = (xs ++ List.replicate k d).take n
  | _, 0, _, _, _ => rfl
  | k + 1, n + 1, [], d, hle => by
    simp only [List.takeD, List.nil_append, List.replicate_succ, List.take_succ_cons]
    exact congrArg (d :: ·) (takeD_eq_take_append k n [] d (Nat.le_of_succ_le_succ hle))
  | k + 1, n + 1, x :: xs, d, hle => by
    simp only [List.takeD, List.cons_append, List.take_succ_cons]
    exact congrArg (x :: ·) (takeD_eq_take_append (k + 1) n xs d (Nat.le_of_succ_le hle))

private theorem chain_calldataWord_one_eq (cd : Bytes) :
    Blanc.Chain.calldataWord cd 1 =
      (Blanc.Lift.UniswapV4.PoolManager.calldataWord cd 0x24).toNat := by
  unfold Blanc.Chain.calldataWord Blanc.Lift.UniswapV4.PoolManager.calldataWord List.sliceD
  rw [show 4 + 32 * 1 = 0x24 from rfl, takeD_eq_take_append 32 32 (cd.drop 0x24) 0 (le_refl _)]

private theorem collectFees_selector_lt (cd : Bytes) : calldataSelector cd < 2 ^ 32 := by
  unfold calldataSelector
  have hlen : ((cd ++ List.replicate 4 0).take 4).length = 4 := by
    rw [List.length_take, List.length_append, List.length_replicate, Nat.min_eq_left (by omega)]
  obtain ⟨b0, b1, b2, b3, h4⟩ := List.length_eq_four.mp hlen
  rw [h4]
  change (Bytes.toU256.go 0 0 0 0 [0, 0, 0, 0, b0, b1, b2, b3]).toNat < 2 ^ 32
  rw [Bytes.toU256_go_eight, UInt64.ofBytes_eq_halves]
  dsimp only [U256.toNat, U128.toNat]
  rw [show (UInt32.ofBytes 0 0 0 0).toUInt64 <<< 32 = 0 from rfl,
    UInt64.zero_or, UInt32.toNat_toUInt64,
    show (0 : UInt64).toNat = 0 from rfl,
    Nat.zero_shiftLeft, Nat.zero_or, Nat.zero_shiftLeft, Nat.zero_or, Nat.zero_or]
  exact UInt32.toNat_lt _

private theorem calldataSelector_collectFees {ctx : CallContext}
    (h : managerSelectorWord ctx = Nat.toU256 0x8161b874) :
    calldataSelector ctx.calldata = selCollectProtocolFees := by
  have hword := calldataWord_shr_of_selector rfl (collectFees_selector_lt ctx.calldata)
  have hnat := congrArg U256.toNat (hword.symm.trans h)
  rw [U256.toNat_toU256_of_lt (Nat.lt_trans (collectFees_selector_lt ctx.calldata) (by decide)),
    U256.toNat_toU256_of_lt (by decide)] at hnat
  exact hnat.trans selCollectProtocolFees_eq.symm

private theorem spine_index_len :
    ∀ {r : Frame.Running} {ex : Except Fault Frame.Exit} (t : Frame.Run r (.exit ex))
      {j : Nat} {m : Frame.Run.Node},
      (Frame.Run.spine t)[j]? = some m →
      (Frame.Run.spine t).length = j + (Frame.Run.spine m.run).length
  | _, _, .halt _, 0, _, h => by
    unfold Frame.Run.spine at h
    cases h
    rw [Nat.zero_add]
  | _, _, .halt _, j + 1, _, h => by
    unfold Frame.Run.spine at h
    cases h
  | _, _, .next _ rest, 0, _, h => by
    unfold Frame.Run.spine at h
    cases h
    rw [Nat.zero_add]
  | _, _, .next hs rest, j + 1, _, h => by
    unfold Frame.Run.spine at h
    conv_lhs => unfold Frame.Run.spine
    rw [List.length_cons, spine_index_len rest h]
    omega
  | _, _, .callDone _ _ _ rest, 0, _, h => by
    unfold Frame.Run.spine at h
    cases h
    rw [Nat.zero_add]
  | _, _, .callDone h1 h2 h3 rest, j + 1, _, h => by
    unfold Frame.Run.spine at h
    conv_lhs => unfold Frame.Run.spine
    rw [List.length_cons, spine_index_len rest h]
    omega
  | _, _, .callRan _ _ _ _ rest, 0, _, h => by
    unfold Frame.Run.spine at h
    cases h
    rw [Nat.zero_add]
  | _, _, .callRan h1 h2 h3 h4 rest, j + 1, _, h => by
    unfold Frame.Run.spine at h
    conv_lhs => unfold Frame.Run.spine
    rw [List.length_cons, spine_index_len rest h]
    omega
  | _, _, .callDoneEnd _ _ _, 0, _, h => by
    unfold Frame.Run.spine at h
    cases h
    rw [Nat.zero_add]
  | _, _, .callDoneEnd _ _ _, j + 1, _, h => by
    unfold Frame.Run.spine at h
    cases h
  | _, _, .callRanEnd _ _ _ _, 0, _, h => by
    unfold Frame.Run.spine at h
    cases h
    rw [Nat.zero_add]
  | _, _, .callRanEnd _ _ _ _, j + 1, _, h => by
    unfold Frame.Run.spine at h
    cases h

private theorem parentNext_mem_spine {n nx : Frame.Run.Node} (hpn : n.parentNext = some nx) :
    nx ∈ Frame.Run.spine n.run := by
  rw [spine_of_parentNext_some hpn, List.mem_cons]
  exact Or.inr (spine_self_mem nx)

private theorem finish_parentNext_none {m : Frame.Run.Node} (h : IsFinishNode m = true) :
    m.parentNext = none := by
  rcases m with ⟨r, out, run⟩
  cases run <;> first | rfl | cases h

private theorem spine_chain_order :
    ∀ {r : Frame.Running} {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out))
      {w u : Frame.Run.Node}, w ∈ Frame.Run.spine t → u ∈ Frame.Run.spine t →
      w = u ∨ (∃ nx, w.parentNext = some nx ∧ u ∈ Frame.Run.spine nx.run) ∨
        (∃ nx, u.parentNext = some nx ∧ w ∈ Frame.Run.spine nx.run)
  | _, _, .halt _, _, _, hw, hu => by
    simp only [Frame.Run.spine, List.mem_singleton] at hw hu
    exact Or.inl (hw.trans hu.symm)
  | _, _, .callDoneEnd _ _ _, _, _, hw, hu => by
    simp only [Frame.Run.spine, List.mem_singleton] at hw hu
    exact Or.inl (hw.trans hu.symm)
  | _, _, .callRanEnd _ _ _ _, _, _, hw, hu => by
    simp only [Frame.Run.spine, List.mem_singleton] at hw hu
    exact Or.inl (hw.trans hu.symm)
  | r, out, .next _ rest, w, u, hw, hu => by
    simp only [Frame.Run.spine, List.mem_cons] at hw hu
    rcases hw with rfl | hw
    · rcases hu with rfl | hu
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨⟨⟨_, r.context, _⟩, out, rest⟩, rfl, hu⟩)
    · rcases hu with rfl | hu
      · exact Or.inr (Or.inr ⟨⟨⟨_, r.context, _⟩, out, rest⟩, rfl, hw⟩)
      · exact spine_chain_order rest hw hu
  | r, out, .callDone _ _ _ rest, w, u, hw, hu => by
    simp only [Frame.Run.spine, List.mem_cons] at hw hu
    rcases hw with rfl | hw
    · rcases hu with rfl | hu
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨⟨⟨_, r.context, _⟩, out, rest⟩, rfl, hu⟩)
    · rcases hu with rfl | hu
      · exact Or.inr (Or.inr ⟨⟨⟨_, r.context, _⟩, out, rest⟩, rfl, hw⟩)
      · exact spine_chain_order rest hw hu
  | r, out, .callRan _ _ _ _ rest, w, u, hw, hu => by
    simp only [Frame.Run.spine, List.mem_cons] at hw hu
    rcases hw with rfl | hw
    · rcases hu with rfl | hu
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨⟨⟨_, r.context, _⟩, out, rest⟩, rfl, hu⟩)
    · rcases hu with rfl | hu
      · exact Or.inr (Or.inr ⟨⟨⟨_, r.context, _⟩, out, rest⟩, rfl, hw⟩)
      · exact spine_chain_order rest hw hu

private theorem entry_not_call {F : Frame.Run.Node} {out : Bytes} {st : Frame.State}
    (code : F.start.context.code = managerCode) (entered : F.start.Entered)
    (raw : F.exit = .ok (.finished out st)) : IsCallNode F = false := by
  rcases F with ⟨r, ex, run⟩
  obtain rfl : ex = .ok (.finished out st) := raw
  obtain ⟨f, hf, hsp⟩ := lift_sound_spine cert_check (cert_law _)
    (code.trans code_eq_managerCode.symm) entered.pc (by exact trivial : Stops (.finished out st)) run
  rw [show cert.prog[0]? = some t_0000_c0 from rfl, Option.some.injEq] at hf
  subst f
  cases hsp with
  | next hop _ _ _ _ =>
    cases hc : IsCallNode ⟨r, _, run⟩
    · rfl
    · obtain ⟨m, hm⟩ := isCallNode_getOp hc
      have h0 : r.context.code.getOp r.pc = some (.next (.push [0xa0] (by decide))) := hop
      rw [h0] at hm
      cases hm

private theorem isCallNode_no_hash {w : Frame.Run.Node} (h : IsCallNode w = true) :
    hashedAt? (bare w) = none := by
  obtain ⟨m, hm⟩ := isCallNode_getOp h
  have hn := nodeHash_of_ne (w := w) (by rw [hm]; intro h'; cases h')
  unfold nodeHash at hn
  cases hh : hashedAt? (bare w) with
  | none => rfl
  | some p => rw [hh] at hn; cases hn

private theorem nodeHash_nil_hashedAt {w : Frame.Run.Node} (h : nodeHash w = []) :
    hashedAt? (bare w) = none := by
  unfold nodeHash at h
  cases hh : hashedAt? (bare w) with
  | none => rfl
  | some p => rw [hh] at h; cases h

private theorem wordAt_one_append32 {a b : Bytes} (ha : a.length = 32) (hb : b.length = 32) :
    wordAt (a ++ b) 1 = (Bytes.toU256 b).toNat := by
  unfold wordAt
  rw [Nat.mul_one, List.drop_append, List.drop_of_length_le (le_of_eq ha),
    ha, Nat.sub_self, List.drop_zero, List.nil_append, List.take_of_length_le (le_of_eq hb)]

private theorem feesPre_wordAt_one (c : Address) : wordAt (feesPre c) 1 = 1 := by
  unfold feesPre mapPre addrWord wordOf
  rw [wordAt_one_append32 (U256.length_toBytes _) (U256.length_toBytes _)]
  decide

private theorem feesPre_wordAt_zero (c : Address) :
    wordAddr (wordAt (feesPre c) 0) = c :=
  wordAddr_word0 c (wordOf 1)

theorem feesPre_ne_poolBase_of_apart {P : List Bytes} (apart : PreApart P)
    {cur : Address} {key : PoolKey} (hcur : feesPre cur ∈ P) (hkey : poolPre key ∈ P)
    {j : Nat} (hj : j < 8) :
    hashSlot (poolPre key) j ≠ hashSlot (feesPre cur) 0 := by
  intro eq
  have hpre := (apart.1 _ hkey _ hcur j (mem_slotOffsets hj) 0 (mem_slotOffsets (by decide)) eq).1
  have hw := congrArg (fun x => wordAt x 1) hpre
  rw [feesPre_wordAt_one] at hw
  have hpool1 : wordAt (poolPre key) 1 = 6 := by
    unfold poolPre mapPre wordOf
    rw [wordAt_one_append32 (U256.length_toBytes _) (U256.length_toBytes _)]
    decide
  rw [hpool1] at hw
  cases hw

theorem feesPre_ne_lane_of_apart {P : List Bytes} (apart : PreApart P)
    {cur : Address} {x idx : Bytes} {lane : Nat} {k : PoolKey}
    (hidx : idx.length = 32) (hlane : lane < 8)
    (hx : x = mapPre idx (hashSlot (poolPre k) lane)) (hxP : x ∈ P) (hk : poolPre k ∈ P)
    (hcur : feesPre cur ∈ P) {j : Nat} (hj : j < 8) :
    hashSlot x j ≠ hashSlot (feesPre cur) 0 := by
  intro eq
  have hpre := (apart.1 _ hxP _ hcur j (mem_slotOffsets hj) 0 (mem_slotOffsets (by decide)) eq).1
  have hw := congrArg (fun z => wordAt z 1) hpre
  rw [feesPre_wordAt_one, hx] at hw
  unfold mapPre wordOf at hw
  rw [wordAt_one_append32 hidx (U256.length_toBytes _), U256.toU256_toBytes,
    U256.toNat_toU256_of_lt (hashSlot_lt _ _)] at hw
  exact absurd hw (apart.2 _ hk lane (mem_slotOffsets hlane) 1 (by decide))

private theorem feesPre_ne_claim_of_apart {P : List Bytes} (apart : PreApart P)
    {cur h c : Address} (hinner : claimInnerPre h ∈ P) (houter : claimOuterPre h c ∈ P)
    (hcur : feesPre cur ∈ P) :
    hashSlot (claimOuterPre h c) 0 ≠ hashSlot (feesPre cur) 0 := by
  intro eq
  have hpre := (apart.1 _ houter _ hcur 0 (mem_slotOffsets (by decide)) 0
    (mem_slotOffsets (by decide)) eq).1
  have hw := congrArg (fun z => wordAt z 1) hpre
  rw [feesPre_wordAt_one] at hw
  unfold claimOuterPre mapPre addrWord wordOf at hw
  rw [wordAt_one_append32 (U256.length_toBytes _) (U256.length_toBytes _), U256.toU256_toBytes,
    U256.toNat_toU256_of_lt (by unfold keccakN; exact U256.toNat_lt _)] at hw
  exact absurd hw (by
    rw [← hashSlot_zero_eq_keccakN]
    exact apart.2 _ hinner 0 (mem_slotOffsets (by decide)) 1 (by decide))

private theorem feesPre_ne_other_of_apart {P : List Bytes} (apart : PreApart P)
    {cur c : Address} (hcur : feesPre cur ∈ P) (hc : feesPre c ∈ P) (hne : c ≠ cur) :
    hashSlot (feesPre c) 0 ≠ hashSlot (feesPre cur) 0 := by
  intro eq
  have hpre := (apart.1 _ hc _ hcur 0 (mem_slotOffsets (by decide)) 0
    (mem_slotOffsets (by decide)) eq).1
  have hw := congrArg (fun z => wordAddr (wordAt z 0)) hpre
  rw [feesPre_wordAt_zero, feesPre_wordAt_zero] at hw
  exact hne hw

/-- Modifying only `feesPre cur` preserves every masked pool view `viewOn (S ++ seg) _ key`. -/
theorem collectFees_viewOn_eq {S seg : List Bytes} {wF wM : World} {cur : Address}
    (apart : PreApart (S ++ seg ++ constantPres)) (hcur : feesPre cur ∈ S ++ seg)
    (hother : ∀ k < 2 ^ 256, k ≠ hashSlot (feesPre cur) 0 →
      sload manager wM k = sload manager wF k)
    {key : PoolKey} (hbase : poolPre key ∈ S ++ seg) :
    viewOn (S ++ seg) wM key = viewOn (S ++ seg) wF key := by
  have hcurP : feesPre cur ∈ S ++ seg ++ constantPres := List.mem_append_left _ hcur
  have hpool_eq {j : Nat} (hj : j < 8) :
      sload manager wM (hashSlot (poolPre key) j) =
        sload manager wF (hashSlot (poolPre key) j) :=
    hother _ (hashSlot_lt _ _)
      (feesPre_ne_poolBase_of_apart apart hcurP (List.mem_append_left _ hbase) hj)
  unfold viewOn
  simp only [Blanc.CL.PoolView.mk.injEq, hbase, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial, funext fun w => ?_, funext fun t => ?_⟩
  · unfold sqrtPrice slot0
    rw [show sload manager wM (poolBase key) = sload manager wM (hashSlot (poolPre key) 0) from rfl,
      show sload manager wF (poolBase key) = sload manager wF (hashSlot (poolPre key) 0) from rfl,
      hpool_eq (by decide)]
  · unfold tick slot0
    rw [show sload manager wM (poolBase key) = sload manager wM (hashSlot (poolPre key) 0) from rfl,
      show sload manager wF (poolBase key) = sload manager wF (hashSlot (poolPre key) 0) from rfl,
      hpool_eq (by decide)]
  · unfold protocolFee slot0
    rw [show sload manager wM (poolBase key) = sload manager wM (hashSlot (poolPre key) 0) from rfl,
      show sload manager wF (poolBase key) = sload manager wF (hashSlot (poolPre key) 0) from rfl,
      hpool_eq (by decide)]
  · unfold lpFee slot0
    rw [show sload manager wM (poolBase key) = sload manager wM (hashSlot (poolPre key) 0) from rfl,
      show sload manager wF (poolBase key) = sload manager wF (hashSlot (poolPre key) 0) from rfl,
      hpool_eq (by decide)]
  · unfold liquidity; rw [poolBase_add, hpool_eq (by decide)]
  · unfold feeGrowthGlobal; rw [Nat.add_assoc, poolBase_add, hpool_eq (by decide)]
  · unfold feeGrowthGlobal; rw [Nat.add_assoc, poolBase_add, hpool_eq (by decide)]
  · split <;> rename_i hw
    · unfold bitmapWord
      have hl : bitmapPre key w = mapPre (intWord w) (hashSlot (poolPre key) 5) := by
        unfold bitmapPre; rw [poolBase_add]
      exact hother _ (hashSlot_lt _ _) (feesPre_ne_lane_of_apart apart
        (by unfold intWord wordOf; exact U256.length_toBytes _) (by decide) hl
        (List.mem_append_left _ hw) (List.mem_append_left _ hbase) hcurP (by decide))
    · rfl
  · split <;> rename_i ht
    · have hl : tickPre key t = mapPre (intWord t) (hashSlot (poolPre key) 4) := by
        unfold tickPre; rw [poolBase_add]
      have htk (j : Nat) (hj : j < 8) :
          sload manager wM (hashSlot (tickPre key t) j) =
            sload manager wF (hashSlot (tickPre key t) j) :=
        hother _ (hashSlot_lt _ _) (feesPre_ne_lane_of_apart apart
          (by unfold intWord wordOf; exact U256.length_toBytes _) (by decide) hl
          (List.mem_append_left _ ht) (List.mem_append_left _ hbase) hcurP hj)
      unfold tickInfo
      rw [htk 0 (by decide), htk 1 (by decide), htk 2 (by decide)]
    · rfl

/-- Modifying only `feesPre cur` preserves every masked pool store `poolStoreOn (S ++ seg) _ key`. -/
theorem collectFees_poolStoreOn_eq {S seg : List Bytes} {wF wM : World} {cur : Address}
    (apart : PreApart (S ++ seg ++ constantPres)) (hcur : feesPre cur ∈ S ++ seg)
    (hother : ∀ k < 2 ^ 256, k ≠ hashSlot (feesPre cur) 0 →
      sload manager wM k = sload manager wF k)
    {key : PoolKey} (hbase : poolPre key ∈ S ++ seg) :
    poolStoreOn (S ++ seg) wM key = poolStoreOn (S ++ seg) wF key := by
  have hcurP : feesPre cur ∈ S ++ seg ++ constantPres := List.mem_append_left _ hcur
  unfold poolStoreOn
  rw [collectFees_viewOn_eq apart hcur hother hbase]
  refine congrArg (Blanc.CL.Model.Store.mk _) (funext fun q => ?_)
  split <;> rename_i hq
  · have hl : positionPre (posOf key q) =
        mapPre (wordOf (posOf key q).key32) (hashSlot (poolPre key) 6) := by
      unfold positionPre
      rw [show (posOf key q).key = key from rfl, poolBase_add]
    have hpos (j : Nat) (hj : j < 8) :
        sload manager wM (hashSlot (positionPre (posOf key q)) j) =
          sload manager wF (hashSlot (positionPre (posOf key q)) j) :=
      hother _ (hashSlot_lt _ _) (feesPre_ne_lane_of_apart apart
        (by unfold wordOf; exact U256.length_toBytes _) (by decide) hl
        (List.mem_append_left _ hq.1) (List.mem_append_left _ hbase) hcurP hj)
    unfold positionLast positionLiquidity
    rw [show 1 + (0 : Fin 2).val = 1 from rfl, show 1 + (1 : Fin 2).val = 2 from rfl,
      hpos 0 (by decide), hpos 1 (by decide), hpos 2 (by decide)]
  · rfl

/-- Empty native-transfer calldata and the ERC-20 transfer selector leave no pending hook delta. -/
theorem currency_transfer_pending {ctx : CallContext} {sp : Spawn}
    (plain : sp.child.message.context.calldata = [] ∨ calldataSelector sp.child.message.context.calldata = selTransfer)
    (c : Address) : pendingOf c ctx (some sp) = 0 := by
  unfold pendingOf pendingAmount
  dsimp only
  by_cases hrun : RunsAs manager ctx = false
  · rw [ite_eq_left hrun]
  · rw [ite_eq_right hrun]
    rcases plain with empty | token
    · rw [empty, show calldataSelector ([] : Bytes) = 0 by decide +kernel,
        ite_eq_right (by unfold selAfterSwap; decide +kernel),
        ite_eq_right (by
          rintro (h | h) <;> revert h
          · unfold selAfterAdd; decide +kernel
          · unfold selAfterRemove; decide +kernel)]
    · rw [token, ite_eq_right (by unfold selTransfer selAfterSwap; decide +kernel),
        ite_eq_right (by
          rintro (h | h) <;> revert h
          · unfold selTransfer selAfterAdd; decide +kernel
          · unfold selTransfer selAfterRemove; decide +kernel)]

private theorem collectFees_call_pending_zero {F callNode : Frame.Run.Node} {sp : Spawn}
    (data : CollectFeesSpineData F) (heq : callNode = data.callNode)
    (hsp : nodeSpawn callNode = some sp) :
    ∀ c, pendingOf c F.start.context (nodeSpawn callNode) = 0 := by
  intro c
  subst heq
  obtain ⟨sp', actual, _, _, _, native, token⟩ := data.spawn
  cases Option.some.inj (actual.symm.trans hsp)
  rw [hsp]
  apply currency_transfer_pending
  by_cases zero : (Bytes.toU256 (F.start.context.calldata.sliceD 0x24 32 0)).toAddress = 0
  · exact Or.inl (native zero).2.2
  · exact Or.inr (token zero).2.2.1

/-- A native or ERC-20 transfer opens at most its amount for its own currency. -/
theorem currency_transfer_allowance {ctx : CallContext} {sp : Spawn} {cur dst : Address} {amt : U256}
    (hkind : sp.child.message.kind = .call)
    (h0 : cur = 0 → sp.child.message.context.recipient = dst ∧
      sp.child.message.context.value = amt ∧ sp.child.message.context.calldata = [])
    (hne : cur ≠ 0 → sp.child.message.context.recipient = cur ∧ sp.child.message.context.value = 0 ∧
      calldataSelector sp.child.message.context.calldata = selTransfer ∧
      Blanc.Lift.UniswapV4.PoolManager.calldataWord sp.child.message.context.calldata 0x24 = amt) :
    openedAllow cur ctx (some sp) ≤ amt.toNat ∧ ∀ c, c ≠ cur → openedAllow c ctx (some sp) = 0 := by
  constructor
  · unfold openedAllow
    dsimp only
    by_cases hcur : cur = 0
    · rw [ite_eq_left hcur, (h0 hcur).2.1]
      split
      · exact le_refl _
      · exact Nat.zero_le _
    · rw [ite_eq_right hcur]
      unfold transferAmount?
      simp only [hkind]
      split
      · rw [chain_calldataWord_one_eq, (hne hcur).2.2.2]
        exact le_refl _
      · exact Nat.zero_le _
  · intro c hne_c
    unfold openedAllow
    dsimp only
    by_cases hcur : cur = 0
    · have hc0 : c ≠ 0 := fun hz => hne_c (hz.trans hcur.symm)
      rw [ite_eq_right hc0]
      unfold transferAmount?
      simp only [hkind]
      have hcd := (h0 hcur).2.2
      rw [ite_eq_right (fun h => absurd h.2.2.2.2 (by
        rw [hcd]
        have hz : calldataSelector ([] : Bytes) = 0 := by decide +kernel
        rw [hz]; unfold selTransfer; decide +kernel))]
      rfl
    · by_cases hc0 : c = 0
      · subst hc0
        rw [ite_eq_left rfl, (hne hcur).2.1, U256.toNat_zero]
        split <;> rfl
      · rw [ite_eq_right hc0]
        unfold transferAmount?
        simp only [hkind]
        rw [ite_eq_right (fun h => hne_c (h.2.2.1.symm.trans (hne hcur).1))]
        rfl

private theorem collectFees_openedAllow_le {F callNode : Frame.Run.Node}
    (data : CollectFeesSpineData F) (heq : callNode = data.callNode) :
    let cur := (Bytes.toU256 (F.start.context.calldata.sliceD 0x24 32 0)).toAddress
    let rawAmt := Bytes.toU256 (F.start.context.calldata.sliceD 0x44 32 0)
    let oldFees :=
      (F.start.state.world.state.get F.start.context.recipient).storage.get
        (hashSlot (feesPre cur) 0).toU256
    let amt := if rawAmt = 0 then oldFees else rawAmt
    openedAllow cur F.start.context (nodeSpawn callNode) ≤ amt.toNat ∧
      ∀ c, c ≠ cur → openedAllow c F.start.context (nodeSpawn callNode) = 0 := by
  subst heq
  rcases data.spawn with ⟨sp, hsp, hkind, _, _, h0, hne⟩
  dsimp only
  rw [hsp]
  exact currency_transfer_allowance hkind h0 hne

private theorem doneCall_parentNext {c : Frame.Run.Node} (h : IsDoneCall c = true) :
    ∃ nx, c.parentNext = some nx := by
  rcases c with ⟨r, out, run⟩
  cases run with
  | callDone _ _ _ rest => exact ⟨⟨⟨_, r.context, _⟩, out, rest⟩, rfl⟩
  | halt | next | callRan | callDoneEnd | callRanEnd => cases h

/-- A segment resuming after a call that leaves no pending debt preserves the accounting relation when its parent tail is quiet. -/
theorem quiet_resumed_segment {F site n m : Frame.Run.Node} {prev : Option Frame.Run.Node}
    {S : List Bytes} {G : Ghost}
    (postQuiet : ∀ nx, site.parentNext = some nx → PostCallQuiet nx)
    (hcall : n = site ∧ IsDoneCall site = true ∨
      site.parentNext = some n)
    (finish : SegEndN n m) (code : ((nodeWorldN n).state.get manager).code.size ≠ 0)
    (fresh : FreshZero S (segPreN n m) (nodeWorldN n))
    (parse : ParseZero S (S ++ segPreN n m) (nodeWorldN n))
    (related : RelOn S (nodeWorldN n) G)
    (incoming : ∀ c, 0 ≤ pendingOf c F.start.context (startSpawnN prev)) :
    ∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧
      SessionEffect F S prev n m G G' := by
  obtain ⟨nx, hpn, hm_nx, hw_n_nx⟩ :
      ∃ nx, site.parentNext = some nx ∧ m ∈ Frame.Run.spine nx.run ∧
        WordsEq (nodeWorldN n) (nodeWorldN nx) := by
    rcases hcall with ⟨rfl, hd⟩ | hpn
    · obtain ⟨nx, hpn⟩ := doneCall_parentNext hd
      have hm_or := finish.1
      rw [spine_of_parentNext_some hpn, List.mem_cons] at hm_or
      have hm_nx : m ∈ Frame.Run.spine nx.run :=
        hm_or.resolve_left (fun hm => by
          subst hm
          have hdm := finish.2.2.1 rfl
          rw [hd] at hdm
          cases hdm)
      have hkept := parentNext_done_keeps hd hpn (protected_of_code code)
      refine ⟨nx, hpn, hm_nx, fun k => ?_, fun k => ?_⟩
      · unfold sload nodeWorldN; rw [hkept.storage]
      · unfold tload nodeWorldN; rw [hkept.transient]
    · exact ⟨n, hpn, finish.1, .refl _⟩
  have hpq := postQuiet nx hpn
  have noCall_m : IsCallNode m = false := (hpq m hm_nx).2.2.1
  have hseg_nx : SegEndN nx m := by
    refine ⟨hm_nx, finish.2.1, fun _ => ?_, fun x hx hmx hxne => Or.inl ?_⟩
    · cases hdm : IsDoneCall m
      · rfl
      · exact absurd (isDoneCall_isCall hdm) (by rw [noCall_m]; decide)
    · have hxnc := (hpq x hx).2.2.1
      have hxnf : IsFinishNode x = false := by
        cases hxf : IsFinishNode x
        · rfl
        · exfalso
          have hlast := finish_parentNext_none hxf
          rw [spine_of_parentNext_none hlast, List.mem_singleton] at hmx
          exact hxne hmx.symm
      rw [hxnc, hxnf]; rfl
  have hcode_nx : ((nodeWorldN nx).state.get manager).code.size ≠ 0 := by
    rcases hcall with ⟨rfl, hd⟩ | hpn'
    · exact (parentNext_done_keeps hd hpn (protected_of_code code)).code.symm ▸ code
    · rw [hpn] at hpn'; obtain ⟨rfl⟩ := Option.some.inj hpn'; exact code
  have hw_nx_m : WordsEq (nodeWorldN nx) (nodeWorldN m) := by
    refine ⟨fun k => ?_, fun k => ?_⟩
    · have hk_mod : k % 2 ^ 256 < 2 ^ 256 := Nat.mod_lt k (by decide)
      have hu : Nat.toU256 k = Nat.toU256 (k % 2 ^ 256) :=
        U256.toNat_inj _ _ (by rw [U256.toNat_toU256, U256.toNat_toU256]; exact (Nat.mod_mod k _).symm)
      have hmod (w : World) : sload manager w k = sload manager w (k % 2 ^ 256) := by
        unfold sload; rw [hu]
      rw [hmod (nodeWorldN m), hmod (nodeWorldN nx)]
      exact segment_sload_eq_of_sstore_ne hseg_nx hk_mod hcode_nx
        (fun w hw _ hss _ => False.elim ((hpq w (List.mem_of_mem_take hw)).1 hss))
    · have htr := permission_spine_transient
        (fun w hw => ⟨(hpq w hw).2.2.1, (hpq w hw).2.1⟩) hm_nx
      unfold tload nodeWorldN
      rw [htr]
  have noSpawn : nodeSpawn m = none := by
    unfold nodeSpawn spawnOf bare IsCallNode at *
    cases hh : m.head <;> first | rfl | (rw [hh] at noCall_m; cases noCall_m)
  exact quiet_segment_effect (hw_n_nx.trans hw_nx_m) incoming
    (fun _ => by rw [noSpawn]; rfl) (fun _ => by rw [noSpawn]; rfl) fresh parse related

private theorem postCall_quiet_segment {F n m : Frame.Run.Node} {prev : Option Frame.Run.Node}
    {S : List Bytes} {G : Ghost}
    (data : CollectFeesSpineData F) (hprev : prev = some data.callNode)
    (hcall : n = data.callNode ∧ IsDoneCall data.callNode = true ∨
      data.callNode.parentNext = some n)
    (finish : SegEndN n m) (code : ((nodeWorldN n).state.get manager).code.size ≠ 0)
    (fresh : FreshZero S (segPreN n m) (nodeWorldN n))
    (parse : ParseZero S (S ++ segPreN n m) (nodeWorldN n))
    (related : RelOn S (nodeWorldN n) G) :
    ∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧
      SessionEffect F S prev n m G G' := by
  apply quiet_resumed_segment data.postQuiet hcall finish code fresh parse related
  obtain ⟨sp, hsp, _⟩ := data.spawn
  intro c
  rw [hprev, show startSpawnN (some data.callNode) = nodeSpawn data.callNode from rfl,
    collectFees_call_pending_zero data rfl hsp c]

/-- The entry segment of `collectProtocolFees` ends at its transfer, hashes the currency's
accrued-fee preimage, and writes no other persistent word. -/
private theorem preCall_collectFees_words {F m : Frame.Run.Node} {out : Bytes} {st : Frame.State}
    (frame : ManagerFrame F) (raw : F.exit = .ok (.finished out st))
    (hsel : calldataSelector F.start.context.calldata = selCollectProtocolFees)
    (data : CollectFeesSpineData F) (finish : SegEndN F m) :
    m = data.callNode ∧
      feesPre (Bytes.toU256 (F.start.context.calldata.sliceD 0x24 32 0)).toAddress ∈ segPreN F m ∧
      ∀ k < 2 ^ 256,
        k ≠ hashSlot (feesPre (Bytes.toU256 (F.start.context.calldata.sliceD 0x24 32 0)).toAddress) 0 →
        sload manager (nodeWorldN m) k = sload manager (nodeWorldN F) k := by
  have hm_eq : m = data.callNode := by
    rcases spine_chain_order F.run finish.1 data.callMem with
      heq | ⟨nx, hpn, hmem⟩ | ⟨nx, hpn, hm_nx⟩
    · exact heq
    · exfalso
      cases hc_m : IsCallNode m
      · have hf_m := finish.2.1
        rw [hc_m, Bool.false_or] at hf_m
        rw [finish_parentNext_none hf_m] at hpn
        cases hpn
      · obtain rfl := data.uniqueCall m finish.1 hc_m
        have hpost := data.postQuiet nx hpn data.callNode hmem
        rw [data.isCall] at hpost
        exact absurd hpost.2.2.1 (by decide)
    · exfalso
      have hm_c : m ∈ Frame.Run.spine data.callNode.run := by
        rw [spine_of_parentNext_some hpn, List.mem_cons]
        exact Or.inr hm_nx
      have hne : data.callNode ≠ m := fun heq => by
        subst heq
        have hpost := data.postQuiet nx hpn data.callNode hm_nx
        rw [data.isCall] at hpost
        exact absurd hpost.2.2.1 (by decide)
      have hfor := finish.2.2.2 data.callNode data.callMem hm_c hne
      rw [data.isCall, Bool.true_or] at hfor
      rcases hfor with hfalse | ⟨heqF, _⟩
      · cases hfalse
      · have hic := data.isCall
        rw [heqF, entry_not_call frame.code frame.entered raw] at hic
        cases hic
  subst hm_eq
  have hrec : F.start.context.recipient = manager := beq_iff_eq.mp frame.runsAs
  let cur := (Bytes.toU256 (F.start.context.calldata.sliceD 0x24 32 0)).toAddress
  have hhist := collectFees_spineHist frame.code frame.entered raw trivial hsel
  have hcur_seg : feesPre cur ∈ segPreN F data.callNode := by
    obtain ⟨j, hj, hat⟩ := hhist.mem data.callMem
    have hfee_j := (hat.2.2.1 data.isCall).1
    rw [List.nil_append] at hfee_j
    obtain ⟨w, hw, hwh⟩ := List.mem_filterMap.mp hfee_j
    refine List.mem_filterMap.mpr ⟨w, ?_, hwh⟩
    unfold segNodes
    rw [spine_index_len F.run hj]
    have hsub : (Frame.Run.spine F.run).take j =
        ((Frame.Run.spine F.run).take (j + (Frame.Run.spine data.callNode.run).length -
          (Frame.Run.spine data.callNode.run).length + 1)).take j := by
      rw [Nat.add_sub_cancel, List.take_take, Nat.min_eq_left (Nat.le_succ j)]
    rw [hsub] at hw
    exact List.mem_of_mem_take hw
  refine ⟨rfl, hcur_seg, ?_⟩
  intro k hk hne
  unfold sload nodeWorldN
  rw [← hrec]
  exact congrArg U256.toNat (data.callPersistent.2 k hk hne)

private theorem preCall_collectFees_segment {F m : Frame.Run.Node} {S : List Bytes} {G : Ghost}
    {out : Bytes} {st : Frame.State}
    (frame : ManagerFrame F) (raw : F.exit = .ok (.finished out st))
    (hsel : calldataSelector F.start.context.calldata = selCollectProtocolFees)
    (data : CollectFeesSpineData F)
    (finish : SegEndN F m)
    (_code : ((nodeWorldN F).state.get manager).code.size ≠ 0)
    (apart : PreApart (S ++ segPreN F m ++ constantPres))
    (fresh : FreshZero S (segPreN F m) (nodeWorldN F))
    (parse : ParseZero S (S ++ segPreN F m) (nodeWorldN F))
    (related : RelOn S (nodeWorldN F) G) :
    ∃ G', RelOn (S ++ segPreN F m) (nodeWorldN m) G' ∧
      SessionEffect F S none F m G G' := by
  obtain ⟨hm_eq, hcur_seg, hother_sl⟩ := preCall_collectFees_words frame raw hsel data finish
  subst hm_eq
  have hrec : F.start.context.recipient = manager := beq_iff_eq.mp frame.runsAs
  let cur := (Bytes.toU256 (F.start.context.calldata.sliceD 0x24 32 0)).toAddress
  let ext := S ++ segPreN F data.callNode
  have hcur_ext : feesPre cur ∈ ext := List.mem_append_right _ hcur_seg
  have htr_eq : ∀ k, tload manager (nodeWorldN data.callNode) k = tload manager (nodeWorldN F) k := by
    intro k
    unfold tload nodeWorldN
    rw [data.callTransient]
  obtain ⟨hrel_base, hbook_base⟩ := extend_segment_book_of_words fresh parse related (.refl _)
  have hrel_m : RelOn ext (nodeWorldN data.callNode) (extendGhost S G) := by
    intro key hk
    have hbase := (mem_poolKeysOf_iff.mp hk).2
    rw [collectFees_poolStoreOn_eq apart hcur_ext hother_sl hbase,
      collectFees_viewOn_eq apart hcur_ext hother_sl hbase]
    exact hrel_base key hk
  have hsynced : syncedCurrency (nodeWorldN data.callNode) = syncedCurrency (nodeWorldN F) :=
    congrArg wordAddr (htr_eq _)
  have hlocked : Locked (nodeWorldN data.callNode) ↔ Locked (nodeWorldN F) := by
    unfold Locked; rw [htr_eq]
  have hcount_nd : nonzeroDeltas ext (nodeWorldN data.callNode) = nonzeroDeltas S (nodeWorldN F) := by
    have hseen : nonzeroDeltas ext (nodeWorldN data.callNode) = nonzeroDeltas ext (nodeWorldN F) := by
      unfold nonzeroDeltas; simp only [htr_eq]
    have hf : FreshIn S ext (nodeWorldN F) := fun x hx hn hc j hj =>
      fresh x ((List.mem_append.mp hx).resolve_left hn) hn hc j hj
    exact hseen.trans (nonzeroDeltas_extend (fun _ hx => List.mem_append_left _ hx) hf)
  obtain ⟨sp, hsp, _⟩ := data.spawn
  have hpend := collectFees_call_pending_zero data rfl hsp
  obtain ⟨hallow_le, hallow_ne⟩ := collectFees_openedAllow_le data rfl
  refine ⟨extendGhost S G, hrel_m, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, .kept fun _ _ => htr_eq _⟩
  · intro c
    rw [hpend c]
    have hcredit : 0 ≤ creditStatic F none F (nodeWorldN F) (nodeWorldN data.callNode) c := by
      unfold creditStatic startSpawnN
      rw [hsynced]
      simp only [and_not_self, and_false, ↓reduceIte, add_zero]
      split
      · exact Nat.cast_nonneg _
      · exact le_refl 0
    have hclaim_eq :
        ((claimHoldersOf ext).map fun h =>
            if claimOuterPre h c ∈ ext then (claimBalance (nodeWorldN data.callNode) c h : ℚ) else 0).sum =
          ((claimHoldersOf ext).map fun h =>
            if claimOuterPre h c ∈ ext then (claimBalance (nodeWorldN F) c h : ℚ) else 0).sum := by
      refine congrArg List.sum (List.map_congr_left fun h hh => ?_)
      split <;> rename_i ho
      · unfold claimBalance
        exact congrArg Nat.cast (hother_sl _ (hashSlot_lt _ _)
          (feesPre_ne_claim_of_apart apart
            (List.mem_append_left _ (mem_claimHoldersOf_iff.mp hh))
            (List.mem_append_left _ ho) (List.mem_append_left _ hcur_ext)))
      · rfl
    have hdelta_eq :
        ((deltaAccountsOf ext c).map fun a => (delta (nodeWorldN data.callNode) a c : ℚ)).sum =
          ((deltaAccountsOf ext c).map fun a => (delta (nodeWorldN F) a c : ℚ)).sum := by
      unfold delta; simp only [htr_eq]
    have hfees_le :
        (if feesPre c ∈ ext then (protocolFeesAccrued (nodeWorldN data.callNode) c : ℚ) else 0) +
            (openedAllow c F.start.context (nodeSpawn data.callNode) : ℚ) ≤
          (if feesPre c ∈ ext then (protocolFeesAccrued (nodeWorldN F) c : ℚ) else 0) := by
      by_cases hc : c = cur
      · let rawAmt := Bytes.toU256 (F.start.context.calldata.sliceD 0x44 32 0)
        let oldFees :=
          (F.start.state.world.state.get F.start.context.recipient).storage.get
            (hashSlot (feesPre cur) 0).toU256
        let amt := if rawAmt = 0 then oldFees else rawAmt
        have hold : protocolFeesAccrued (nodeWorldN F) cur = oldFees.toNat := by
          unfold protocolFeesAccrued sload nodeWorldN
          rw [← hrec]
        have hnew : protocolFeesAccrued (nodeWorldN data.callNode) cur = oldFees.toNat - amt.toNat := by
          unfold protocolFeesAccrued sload nodeWorldN
          rw [← hrec, data.callPersistent.1,
            U256.toNat_sub_eq_of_le _ _ (U256.le_iff_toNat_le_toNat.mpr data.amtLe)]
        have hale : amt.toNat ≤ oldFees.toNat := data.amtLe
        have hallow' : openedAllow cur F.start.context (nodeSpawn data.callNode) ≤ amt.toNat := hallow_le
        rw [hc, ite_eq_left hcur_ext, ite_eq_left hcur_ext, hold, hnew]
        have hnat : (oldFees.toNat - amt.toNat) +
            openedAllow cur F.start.context (nodeSpawn data.callNode) ≤ oldFees.toNat := by omega
        exact_mod_cast hnat
      · rw [hallow_ne c hc, Nat.cast_zero, add_zero]
        split <;> rename_i hf
        · exact le_of_eq (congrArg Nat.cast (hother_sl _ (hashSlot_lt _ _)
            (feesPre_ne_other_of_apart apart (List.mem_append_left _ hcur_ext)
              (List.mem_append_left _ hf) hc)))
        · exact le_refl 0
    have hmain : book ext (nodeWorldN data.callNode) (extendGhost S G) c +
          (openedAllow c F.start.context (nodeSpawn data.callNode) : ℚ) ≤
        book ext (nodeWorldN F) (extendGhost S G) c := by
      unfold book
      rw [hclaim_eq, hdelta_eq]
      linarith
    rw [← hbook_base c]
    simp only [pendingOf, Int.cast_zero, startSpawnN, Option.bind, add_zero]
    exact le_trans hmain (le_add_of_nonneg_right hcredit)
  · intro c _ hc
    exact Or.inl ⟨hsynced.symm.trans hc, htr_eq _⟩
  · intro _
    exact ⟨fun _ _ => htr_eq _, htr_eq _⟩
  · intro hu hl
    exact absurd (hlocked.mp hl) hu
  · intro c hnz
    exact absurd (hpend c) hnz
  · unfold deltaCount
    rw [htr_eq, hcount_nd, sub_self, sub_self]
  · intro k hk outside
    exact ⟨hother_sl k hk (fun eq => outside (Or.inr ⟨feesPre cur,
      List.mem_append_left _ hcur_ext, 0, mem_slotOffsets (by decide), eq⟩)), htr_eq k⟩
  · intro k hk hnso
    exact hother_sl k hk (fun eq => hnso (Or.inr ⟨feesPre cur, hcur_ext, 0, by decide, eq,
      StorePreOrigin.mapping cur.toU256 1 .fees⟩))
  · intro key' base h
    have e := hother_sl _ (hashSlot_lt _ _) (feesPre_ne_poolBase_of_apart apart
      (List.mem_append_left _ hcur_ext) (List.mem_append_left _ (List.mem_append_left _ base))
      (j := 0) (by decide))
    unfold sqrtPrice slot0
    rw [show poolBase key' = hashSlot (poolPre key') 0 from rfl, e]
    exact h

/-- Segment accounting rule for `collectProtocolFees(address,Currency,uint256)` (`0x8161b874`). -/
theorem segmentRulesAt_collectProtocolFees {F : Frame.Run.Node}
    (selector : managerSelectorWord F.start.context = Nat.toU256 0x8161b874) :
    SessionRulesAt F := by
  intro S prev n m G frame finished _ _ start finish _ _ _ _ _ code apart fresh parse related
  obtain ⟨out, st, raw⟩ := rawFinished_form finished
  have hsel := calldataSelector_collectFees selector
  have data := collectFees_spineData frame.code frame.entered raw hsel frame.noStateGas
  rcases segStartDone_of_one_call data.uniqueCall start with ⟨rfl, rfl⟩ | ⟨rfl, _, hpn⟩ | ⟨rfl, rfl, hdc⟩
  · exact preCall_collectFees_segment frame raw hsel data finish code apart fresh parse related
  · exact postCall_quiet_segment data rfl (Or.inr hpn) finish code fresh parse related
  · exact postCall_quiet_segment data rfl (Or.inl ⟨rfl, hdc⟩) finish code fresh parse related

/-- `collectProtocolFees` writes one accrued-fee word before its transfer and nothing after it,
so it keeps the fee growth inside every listed range. -/
theorem growthFrameAt_collectProtocolFees {F : Frame.Run.Node}
    (selector : managerSelectorWord F.start.context = Nat.toU256 0x8161b874) : GrowthFrameAt F :=
  growthFrameAt_of_words fun S prev n m frame finished _ start finish code apart => by
    obtain ⟨out, st, raw⟩ := rawFinished_form finished
    have hsel := calldataSelector_collectFees selector
    have data := collectFees_spineData frame.code frame.entered raw hsel frame.noStateGas
    rcases segStartDone_of_one_call data.uniqueCall start with ⟨rfl, rfl⟩ | ⟨rfl, _, hpn⟩ | ⟨rfl, rfl, hdc⟩
    · obtain ⟨rfl, hcur, other⟩ := preCall_collectFees_words frame raw hsel data finish
      intro x seen kind j offset
      have hcurP := List.mem_append_left constantPres (List.mem_append_right S hcur)
      refine other _ (hashSlot_lt _ _) ?_
      cases kind with
      | pool key => exact feesPre_ne_poolBase_of_apart apart hcurP (List.mem_append_left _ seen) offset
      | tick key t base =>
        exact feesPre_ne_lane_of_apart apart (k := key) (lane := 4) (idx := intWord t)
          (by unfold intWord wordOf; exact U256.length_toBytes _) (by decide)
          (by unfold tickPre; rw [Blanc.V4.Proof.poolBase_add]) (List.mem_append_left _ seen)
          (List.mem_append_left _ base) hcurP offset
    · exact .of_resumed hpn (fun w hw => (data.postQuiet _ hpn w hw).1) (Or.inr rfl) finish code
    · obtain ⟨nx, hpn⟩ := doneCall_parentNext hdc
      exact .of_resumed hpn (fun w hw => (data.postQuiet _ hpn w hw).1) (Or.inl ⟨rfl, data.isCall⟩) finish code

end Blanc.V4.Proof

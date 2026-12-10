import Blanc.Uniswap.V4.Proof.WithdrawalExact

/-!
# What a zero-amount removal leaves, word for word

A withdrawal of amount `0` collects the token's fees: the manager's `modifyLiquidity` moves the
position's two fee-growth checkpoints and posts the fees owed, and writes nothing else
(`Lp.ZeroModifyContinuation`, `Lp.ZeroModifyReturns`, `WithdrawalModifyGas.lean`). This module
reads the world that call returns in as `WithdrawalExact.lean` does for a positive amount
(`Lp.RemovedExactly` at `x = 0`), and reads both returned words: each half of `delta` is what the
token is owed, and each half of `fees` is the fees owed.
-/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4
open Blanc.Lift.UniswapV4.PoolManager (intW)
open Blanc.Lift.UniswapV4.PoolManager.GasModify
open Blanc.Lift.UniswapV4.PositionManager.GasCallback

/-- **The world a zero-amount removal returns in, and the two words it returns, read as the
statements read them.** With the walk's conditions for the call (`Lp.ZeroModifyContinuation`) and
its result as the walk computes it (`Lp.ZeroModifyReturns`), when the removal's words are apart:
the call succeeded with two words `delta`, `fees`, in a world where the position is as
`Lp.RemovedExactly` says for the amount `0`; each half of `delta` is what the token is owed, and
each half of `fees` is the fees owed. -/
theorem Lp.ZeroModifyContinuation.exact
    {W : World} {a : Address} {t : U256} {recipient : Address}
    {site : Frame.Running} {access g0 g1 d0 d1 : Nat}
    (apart : Lp.WordsApart W t)
    (sitePacket : site.context.calldata =
      Lp.callbackCalldata t 0 (Lp.currency W t 0) (Lp.currency W t 1) recipient)
    {result : Except Fault Frame.Result} :
    let child := modifyChild site.context (Lp.callbackWorld W a) site.state
      (Lp.vals W a t 0) site.state.machine.gasLeft access
    child.message.context.caller = Posm.addr →
    child.message.context.recipient = manager →
    child.message.context.calldata = Lp.modifyCalldata W t 0 →
    child.checkpoint.world = Lp.callbackWorld W a →
    Lp.ZeroModifyContinuation W a t site access g0 g1 d0 d1 →
    Lp.ZeroModifyReturns W a t site access result →
    ∃ delta fees : U256, ∃ gas meter after sub trail,
      result = .ok (.success (delta.toBytes ++ fees.toBytes) gas meter after sub trail) ∧
      Lp.RemovedExactly W t 0 after ∧
      (∀ i : Fin 2, balanceDeltaPart delta.toNat i = (Lp.owed W t 0 i : Int)) ∧
      ∀ i : Fin 2, balanceDeltaPart fees.toNat i = (Lp.feesOwed W t i : Int) := by
  intro child childCaller childRec childPacket childWorld inputs returns
  unfold Lp.ZeroModifyContinuation at inputs
  unfold Lp.ZeroModifyReturns at returns
  let C := child.message.context
  let V := child.checkpoint.world
  let base := poolSlot C
  let lo := U256.signextend 2 (cw C 0xa4)
  let up := U256.signextend 2 (cw C 0xc4)
  let slot := PoolManager.positionSlot base C.caller lo up (cw C 0x104)
  let liq := (sget V C slot).and PoolManager.mask128W
  let growth0 := PoolManager.insideWord V C.recipient base lo up 1
  let growth1 := PoolManager.insideWord V C.recipient base lo up 2
  let fees := PoolManager.feesDeltaWord
    (feeMulDivWord (growth0 - sget V C (slot + 1)) liq)
    (feeMulDivWord (growth1 - sget V C (slot + 2)) liq)
  let deltaW := PoolManager.feesDeltaWord (fees.arithmeticShiftRight 128)
    (U256.signextend 0xf fees)
  let high := deltaW.arithmeticShiftRight 128
  let low := U256.signextend 0xf deltaW
  let events := modifyEventMemory (freshZeroPositionMemory C)
  let postKey0 := PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xa0)
  let postKey1 := PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xc0)
  let checkpoints := positionCheckpointWorld V C.recipient slot growth0 growth1
  let first := accountDeltaWorld checkpoints C postKey0 high
  let final := accountDeltaWorld first C postKey1 low
  let currency0 := cw site.context 0x224
  let currency1 := cw site.context 0x244
  let key0 := currencyDeltaKey site.context currency0
  let key1 := currencyDeltaKey site.context currency1
  obtain ⟨_, _, fits0, fits1, keys, keyCount0, keyCount1, empty0, empty1, countEmpty, _⟩ :=
    inputs
  obtain ⟨gas, meter, sub, trail, res⟩ := returns
  -- The frame's words, as the statements' position names them.
  have hrec : C.recipient = manager := childRec
  have hVState : V.state = W.state := by
    change V = Lp.callbackWorld W a at childWorld
    rw [childWorld, Lp.callbackWorld_state]
  have hVs : ∀ s : U256, sget V C s = sget W C s := by
    intro s
    unfold sget
    rw [hVState]
  have loEq : lo = intW (Lp.position W t).lo.val := by
    dsimp only [lo]
    rw [Lp.modify_cw W t 0 childPacket 0xa4 5 _ (by decide +kernel) rfl, signextend_intW]
  have upEq : up = intW (Lp.position W t).hi.val := by
    dsimp only [up]
    rw [Lp.modify_cw W t 0 childPacket 0xc4 6 _ (by decide +kernel) rfl, signextend_intW]
  have saltEq : cw C 0x104 = t := Lp.modify_cw W t 0 childPacket 0x104 8 _ (by decide +kernel) rfl
  have hbase : base = PoolManager.liftBase (Lp.poolKey W t) := by
    change keccakTwoWords
      (hash5 (cw C 0x4) (cw C 0x24) (cw C 0x44) (cw C 0x64) (cw C 0x84)) 0x6 = _
    rw [Lp.modify_cw W t 0 childPacket 0x4 0 _ (by decide +kernel) rfl,
      Lp.modify_cw W t 0 childPacket 0x24 1 _ (by decide +kernel) rfl,
      Lp.modify_cw W t 0 childPacket 0x44 2 _ (by decide +kernel) rfl,
      Lp.modify_cw W t 0 childPacket 0x64 3 _ (by decide +kernel) rfl,
      Lp.modify_cw W t 0 childPacket 0x84 4 _ (by decide +kernel) rfl]
    rfl
  have hslot : slot = PoolManager.positionSlot (PoolManager.liftBase (Lp.poolKey W t)) Posm.addr
      (intW (Lp.position W t).lo.val) (intW (Lp.position W t).hi.val) t := by
    change PoolManager.positionSlot base C.caller lo up (cw C 0x104) = _
    rw [hbase, loEq, upEq, saltEq, show C.caller = Posm.addr from childCaller]
  let tl := PoolManager.tickSlot base lo
  let tu := PoolManager.tickSlot base up
  have htl : tl = PoolManager.tickSlot (PoolManager.liftBase (Lp.poolKey W t))
      (intW (Lp.position W t).lo.val) := by
    change PoolManager.tickSlot base lo = _
    rw [hbase, loEq]
  have htu : tu = PoolManager.tickSlot (PoolManager.liftBase (Lp.poolKey W t))
      (intW (Lp.position W t).hi.val) := by
    change PoolManager.tickSlot base up = _
    rw [hbase, upEq]
  let words : List U256 := [base, base + 1, base + 2, base + 3, tl, tl + 1, tl + 2,
    tu, tu + 1, tu + 2, slot, slot + 1, slot + 2]
  have nodup' : words.Nodup := by
    have ewords : words = Lp.recordWords W t := by
      change ([base, base + 1, base + 2, base + 3, tl, tl + 1, tl + 2,
        tu, tu + 1, tu + 2, slot, slot + 1, slot + 2] : List U256) = _
      rw [hslot, htl, htu, hbase]
      rfl
    rw [ewords]
    exact apart.records
  have N : ∀ (i j : Nat) {u v : U256}, words[i]? = some u → words[j]? = some v → i ≠ j →
      u ≠ v := fun i j _ _ hi hj hij => ne_of_nodup nodup' i j hi hj hij
  -- Reading through the call's writes: the two checkpoints, then transient words only.
  have toFinal : ∀ s : U256, sget final C s = sget checkpoints C s := fun s =>
    (sget_accountDeltaWorld first C C postKey1 low s).trans
      (sget_accountDeltaWorld checkpoints C C postKey0 high s)
  have keptI : ∀ (i : Nat) (s : U256), words[i]? = some s → i ≠ 11 ∧ i ≠ 12 →
      sget final C s = sget W C s := by
    intro i s hi hne
    exact (toFinal s).trans ((sget_positionCheckpointWorld_ne V C (N i 11 hi rfl hne.1)
      (N i 12 hi rfl hne.2) growth0 growth1).trans (hVs s))
  have last0 : sget final C (slot + 1) = growth0 :=
    (toFinal _).trans (sget_positionCheckpointWorld_one V C slot growth0 growth1)
  have last1 : sget final C (slot + 2) = growth1 :=
    (toFinal _).trans (sget_positionCheckpointWorld_two V C slot growth0 growth1)
  have in0W : growth0 = PoolManager.insideWord W manager
      (PoolManager.liftBase (Lp.poolKey W t))
      (intW (Lp.position W t).lo.val) (intW (Lp.position W t).hi.val) 1 := by
    have e : growth0 = PoolManager.insideWord W C.recipient base lo up 1 :=
      insideWord_congr (W := W) (W' := V) (ctx := C) (hVs _) (hVs _) (hVs _) (hVs _)
    rw [e, hrec, hbase, loEq, upEq]
  have in1W : growth1 = PoolManager.insideWord W manager
      (PoolManager.liftBase (Lp.poolKey W t))
      (intW (Lp.position W t).lo.val) (intW (Lp.position W t).hi.val) 2 := by
    have e : growth1 = PoolManager.insideWord W C.recipient base lo up 2 :=
      insideWord_congr (W := W) (W' := V) (ctx := C) (hVs _) (hVs _) (hVs _) (hVs _)
    rw [e, hrec, hbase, loEq, upEq]
  -- The statements' readers, as words of the frame's account.
  have hlw : ∀ (w : World) (s : U256), PoolManager.liftWord w s = sget w C s := by
    intro w s
    unfold PoolManager.liftWord sget
    rw [hrec]
  have toPos : PoolManager.toPos (Lp.poolKey W t) Posm.addr (intW (Lp.position W t).lo.val)
      (intW (Lp.position W t).hi.val) t = Lp.position W t :=
    PoolManager.toPos_intW (Lp.position W t)
  have posLiq : ∀ w : World,
      positionLiquidity w (Lp.position W t) = (sget w C slot).toNat % 2 ^ 128 := by
    intro w
    have h := PoolManager.positionLiquidity_eq w (Lp.poolKey W t) Posm.addr
      (intW (Lp.position W t).lo.val) (intW (Lp.position W t).hi.val) t
    rw [toPos] at h
    rw [h, PoolManager.toNat_and_lowMask _ (by decide), hlw, hslot]
    unfold PoolManager.positionWord
    rw [show Nat.toU256 (0 : Fin 3).val = (0 : U256) from rfl, U256.add_zero]
  have posLast : ∀ (w : World) (i : Fin 2), positionLast w (Lp.position W t) i =
      (sget w C (slot + Nat.toU256 (1 + i.val))).toNat := by
    intro w i
    have h := PoolManager.positionLast_eq w (Lp.poolKey W t) Posm.addr
      (intW (Lp.position W t).lo.val) (intW (Lp.position W t).hi.val) t i
    rw [toPos] at h
    rw [h, hlw, hslot]
    rfl
  have grow : ∀ (w : World) (j : Fin 2),
      (PoolManager.insideWord w manager (PoolManager.liftBase (Lp.poolKey W t))
        (intW (Lp.position W t).lo.val) (intW (Lp.position W t).hi.val)
        (Nat.toU256 (1 + j.val))).toNat =
      feeGrowthInsideAt w (Lp.poolKey W t) j (Lp.position W t).lo (Lp.position W t).hi := by
    intro w j
    have h := PoolManager.insideWord_toNat w (Lp.poolKey W t)
      (lo := intW (Lp.position W t).lo.val) (up := intW (Lp.position W t).hi.val) j
      (by rw [PoolManager.tickOf_intW, toInt_intW_tick])
      (by rw [PoolManager.tickOf_intW, toInt_intW_tick])
    rw [PoolManager.tickOf_intW, PoolManager.tickOf_intW] at h
    exact h
  have snap : ∀ i : Fin 2, positionLast final (Lp.position W t) i =
      feeGrowthInsideAt W (Lp.poolKey W t) i (Lp.position W t).lo (Lp.position W t).hi := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [posLast final 0, ← grow W 0]
      exact congrArg U256.toNat (last0.trans in0W)
    · rw [posLast final 1, ← grow W 1]
      exact congrArg U256.toNat (last1.trans in1W)
  have keptGrowth : ∀ i : Fin 2,
      feeGrowthInsideAt final (Lp.poolKey W t) i (Lp.position W t).lo (Lp.position W t).hi =
        feeGrowthInsideAt W (Lp.poolKey W t) i (Lp.position W t).lo (Lp.position W t).hi := by
    have e0 : PoolManager.insideWord final C.recipient base lo up 1 =
        PoolManager.insideWord W C.recipient base lo up 1 :=
      insideWord_congr (W := W) (W' := final) (ctx := C)
        (keptI 0 base rfl (by decide)) (keptI 5 (tl + 1) rfl (by decide))
        (keptI 8 (tu + 1) rfl (by decide)) (keptI 1 (base + 1) rfl (by decide))
    have e1 : PoolManager.insideWord final C.recipient base lo up 2 =
        PoolManager.insideWord W C.recipient base lo up 2 :=
      insideWord_congr (W := W) (W' := final) (ctx := C)
        (keptI 0 base rfl (by decide)) (keptI 6 (tl + 2) rfl (by decide))
        (keptI 9 (tu + 2) rfl (by decide)) (keptI 2 (base + 2) rfl (by decide))
    rw [hrec, hbase, loEq, upEq] at e0 e1
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [← grow final 0, ← grow W 0]
      exact congrArg U256.toNat e0
    · rw [← grow final 1, ← grow W 1]
      exact congrArg U256.toNat e1
  -- The two credits, as the transient words the manager posts.
  have callbackWord0 : currency0 = (Lp.poolKey W t).currency0.toU256 := by
    change Bytes.toU256 (site.context.calldata.sliceD (U256.toNat 0x224) 32 0) = _
    rw [sitePacket]
    exact Lp.callback_word t 0 _ _ recipient 0x224 17 _ (by decide +kernel) rfl
  have callbackWord1 : currency1 = (Lp.poolKey W t).currency1.toU256 := by
    change Bytes.toU256 (site.context.calldata.sliceD (U256.toNat 0x244) 32 0) = _
    rw [sitePacket]
    exact Lp.callback_word t 0 _ _ recipient 0x244 18 _ (by decide +kernel) rfl
  have cur0 : cw C 0x4 = (Lp.poolKey W t).currency0.toU256 :=
    Lp.modify_cw W t 0 childPacket 0x4 0 _ (by decide +kernel) rfl
  have cur1 : cw C 0x24 = (Lp.poolKey W t).currency1.toU256 :=
    Lp.modify_cw W t 0 childPacket 0x24 1 _ (by decide +kernel) rfl
  obtain ⟨_, _, _, _, _, currencyMem0, currencyMem1⟩ := positionFeeMemory_facts V C false
  have event0 : events.wordAt 0xa0 = (Lp.poolKey W t).currency0.toU256 :=
    (modifyEventMemory_wordAt (freshZeroPositionMemory C) 0xa0 (by decide)).trans
      (currencyMem0.trans cur0)
  have event1 : events.wordAt 0xc0 = (Lp.poolKey W t).currency1.toU256 :=
    (modifyEventMemory_wordAt (freshZeroPositionMemory C) 0xc0 (by decide)).trans
      (currencyMem1.trans cur1)
  have payer : C.caller = site.context.recipient := rfl
  have mapped0 : postKey0 = key0 := by
    change PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xa0) = _
    rw [payer, event0, show (Lp.poolKey W t).currency0.toU256 = currency0.and addrMask from by
      rw [callbackWord0, and_mask160_addr]]
    exact PositionManager.GasCallback.takePair_debitSlot site.context currency0
  have mapped1 : postKey1 = key1 := by
    change PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xc0) = _
    rw [payer, event1, show (Lp.poolKey W t).currency1.toU256 = currency1.and addrMask from by
      rw [callbackWord1, and_mask160_addr]]
    exact PositionManager.GasCallback.takePair_debitSlot site.context currency1
  have beforePost (k : U256) : tget checkpoints C k = tget V C k := rfl
  have posted := equalFees_postedWords (key0 := postKey0) (key1 := postKey1) (high := high)
    (low := low) checkpoints C
    (fun eq => keys (mapped0.symm.trans (eq.trans mapped1)))
    (fun eq => keyCount0 (mapped0.symm.trans eq))
    (fun eq => keyCount1 (mapped1.symm.trans eq))
    ((beforePost postKey0).trans ((congrArg (tget V C) mapped0).trans empty0))
    ((beforePost postKey1).trans ((congrArg (tget V C) mapped1).trans empty1))
    ((beforePost _).trans countEmpty)
  have credit0w : tget final C postKey0 = high := posted.1
  have credit1w : tget final C postKey1 = low := posted.2.1
  have hk0 : postKey0 = PoolManager.deltaSlotU256 Posm.addr.toU256
      (Lp.poolKey W t).currency0.toU256 := by
    change PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xa0) = _
    rw [event0, show C.caller = Posm.addr from childCaller]
  have hk1 : postKey1 = PoolManager.deltaSlotU256 Posm.addr.toU256
      (Lp.poolKey W t).currency1.toU256 := by
    change PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xc0) = _
    rw [event1, show C.caller = Posm.addr from childCaller]
  have deltaAt : ∀ (c : Address) (k : U256),
      k = PoolManager.deltaSlotU256 Posm.addr.toU256 c.toU256 →
      Blanc.V4.delta final Posm.addr c = (tget final C k).toInt := by
    intro c k hk
    have ht : tget final C k = (final.transientStorage.getD manager Storage.empty).get k := by
      unfold tget
      rw [hrec]
    unfold Blanc.V4.delta tload
    rw [← Blanc.V4.Proof.deltaSlotU256_eq, ← hk, ht]
    exact wrapI256_word _
  -- The numbers the two words hold.
  have liqN : liq.toNat = Lp.liquidity W t := by
    unfold Lp.liquidity
    rw [posLiq W, ← hVs slot]
    exact PoolManager.toNat_and_mask128 _
  have fee0 : Blanc.CL.feesOwed growth0.toNat (sget V C (slot + 1)).toNat liq.toNat =
      Lp.feesOwed W t 0 := by
    have g : growth0.toNat = feeGrowthInsideAt W (Lp.poolKey W t) 0 (Lp.position W t).lo
        (Lp.position W t).hi := by
      rw [in0W]
      exact grow W 0
    have pl : (sget V C (slot + 1)).toNat = positionLast W (Lp.position W t) 0 := by
      rw [posLast W 0, hVs]
      rfl
    rw [g, pl, liqN]
    rfl
  have fee1 : Blanc.CL.feesOwed growth1.toNat (sget V C (slot + 2)).toNat liq.toNat =
      Lp.feesOwed W t 1 := by
    have g : growth1.toNat = feeGrowthInsideAt W (Lp.poolKey W t) 1 (Lp.position W t).lo
        (Lp.position W t).hi := by
      rw [in1W]
      exact grow W 1
    have pl : (sget V C (slot + 2)).toNat = positionLast W (Lp.position W t) 1 := by
      rw [posLast W 1, hVs]
      rfl
    rw [g, pl, liqN]
    rfl
  obtain ⟨f0Int, f0In⟩ := removalFee_toInt fits0
  obtain ⟨f1Int, f1In⟩ := removalFee_toInt fits1
  have fHigh : (fees.arithmeticShiftRight 128).toInt = (Lp.feesOwed W t 0 : Int) :=
    (packedHigh_toInt _ f0In).trans (f0Int.trans (congrArg (fun n : Nat => (n : Int)) fee0))
  have fLow : (U256.signextend 0xf fees).toInt = (Lp.feesOwed W t 1 : Int) :=
    (packedLow_toInt _ f1In).trans (f1Int.trans (congrArg (fun n : Nat => (n : Int)) fee1))
  have fIn : Blanc.CL.InI 128 (fees.arithmeticShiftRight 128).toInt := by
    have e : (fees.arithmeticShiftRight 128).toInt = _ := packedHigh_toInt _ f0In
    rw [e]
    exact f0In
  have highInt : high.toInt = (Lp.feesOwed W t 0 : Int) := (packedHigh_toInt _ fIn).trans fHigh
  have lowInt : low.toInt = (Lp.feesOwed W t 1 : Int) :=
    (packedLow_toInt _ (inI128_signextend fees)).trans fLow
  have owedZero : ∀ i : Fin 2, (Lp.owed W t 0 i : Int) = (Lp.feesOwed W t i : Int) := by
    intro i
    unfold Lp.owed
    dsimp only
    rw [Blanc.CL.principalDown_zero_liquidity, Nat.zero_add]
  have credit : ∀ i : Fin 2,
      Blanc.V4.delta final Posm.addr (Lp.currency W t i) = (Lp.owed W t 0 i : Int) := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [show Lp.currency W t 0 = (Lp.poolKey W t).currency0 from ite_eq_left rfl,
        deltaAt _ postKey0 hk0, credit0w, owedZero]
      exact highInt
    · rw [show Lp.currency W t 1 = (Lp.poolKey W t).currency1 from ite_eq_right (by decide),
        deltaAt _ postKey1 hk1, credit1w, owedZero]
      exact lowInt
  have liqKept : positionLiquidity final (Lp.position W t) = Lp.liquidity W t - 0 := by
    unfold Lp.liquidity
    rw [posLiq final, posLiq W, keptI 10 slot rfl (by decide), Nat.sub_zero]
  refine ⟨deltaW, fees, gas, meter, final, sub, trail, res,
    ⟨Nat.zero_le _, liqKept, snap, fun _ _ => keptGrowth, credit⟩, ?_, ?_⟩
  · refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [owedZero]
      exact (balanceDeltaPart_word deltaW).1.trans highInt
    · rw [owedZero]
      exact (balanceDeltaPart_word deltaW).2.trans lowInt
  · exact Fin.forall_fin_two.mpr
      ⟨(balanceDeltaPart_word fees).1.trans fHigh, (balanceDeltaPart_word fees).2.trans fLow⟩

end Blanc.V4

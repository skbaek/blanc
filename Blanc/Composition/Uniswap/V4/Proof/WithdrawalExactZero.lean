import Blanc.Composition.Uniswap.V4.Proof.WithdrawalExact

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
statements read them, from the books.** With the walk's book conditions for the call
(`Lp.ZeroModifyBooks`, the first ten of `Lp.ZeroModifyContinuation`; the takes' transfers are not
needed) and its result as the walk computes it (`Lp.ZeroModifyReturns`), when the removal's words
are apart: the call succeeded with two words `delta`, `fees`, in a world where the position is as
`Lp.RemovedExactly` says for the amount `0`; each half of `delta` is what the token is owed, and
each half of `fees` is the fees owed. -/
theorem Lp.ZeroModifyBooks.exact
    {W : World} {a o : Address} {t : U256} {recipient : Address}
    {site : Frame.Running} {access : Nat}
    (apart : Lp.WordsApart W t o)
    (sitePacket : site.context.calldata =
      Lp.callbackCalldata t 0 (Lp.currency W t 0) (Lp.currency W t 1) recipient)
    {result : Except Fault Frame.Result} :
    let child := modifyChild site.context (Lp.callbackWorld W a o) site.state
      (Lp.vals W a t 0) site.state.machine.gasLeft access
    child.message.context.caller = o →
    child.message.context.recipient = manager →
    child.message.context.calldata = Lp.modifyCalldata W t 0 →
    child.checkpoint.world = Lp.callbackWorld W a o →
    Lp.ZeroModifyBooks W a t site access o →
    Lp.ZeroModifyReturns W a t site access result o →
    ∃ delta fees : U256, ∃ gas meter after sub trail,
      result = .ok (.success (delta.toBytes ++ fees.toBytes) gas meter after sub trail) ∧
      Lp.RemovedExactly W t 0 after o ∧
      (∀ i : Fin 2, balanceDeltaPart delta.toNat i = (Lp.owedFor W t o 0 i : Int)) ∧
      ∀ i : Fin 2, balanceDeltaPart fees.toNat i = (Lp.feesFor W t o i : Int) := by
  intro child childCaller childRec childPacket childWorld inputs returns
  unfold Lp.ZeroModifyBooks at inputs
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
  obtain ⟨_, _, fits0, fits1, keys, keyCount0, keyCount1, empty0, empty1, countEmpty⟩ :=
    inputs
  obtain ⟨gas, meter, sub, trail, res⟩ := returns
  -- The frame's words, as the statements' position names them.
  have R : Lp.ModifyWords W t 0 C o := Lp.modifyWords childCaller childRec childPacket
  have hrec : C.recipient = manager := childRec
  have hVState : V.state = W.state := by
    change V = Lp.callbackWorld W a o at childWorld
    rw [childWorld, Lp.callbackWorld_state W a o]
  have hVs : ∀ s : U256, sget V C s = sget W C s := sget_of_state_eq hVState C
  have N := R.ne apart
  -- Reading through the call's writes: the two checkpoints, then transient words only.
  have toFinal : ∀ s : U256, sget final C s = sget checkpoints C s := fun s =>
    (sget_accountDeltaWorld first C C postKey1 low s).trans
      (sget_accountDeltaWorld checkpoints C C postKey0 high s)
  have keptI : ∀ (i : Nat) (s : U256), (Lp.frameWords C)[i]? = some s → i ≠ 11 ∧ i ≠ 12 →
      sget final C s = sget W C s := by
    intro i s hi hne
    exact (toFinal s).trans ((sget_positionCheckpointWorld_ne V C (N i 11 hi rfl hne.1)
      (N i 12 hi rfl hne.2) growth0 growth1).trans (hVs s))
  have last0 : sget final C (slot + 1) = growth0 :=
    (toFinal _).trans (sget_positionCheckpointWorld_one V C slot growth0 growth1)
  have last1 : sget final C (slot + 2) = growth1 :=
    (toFinal _).trans (sget_positionCheckpointWorld_two V C slot growth0 growth1)
  -- The five words the fees are computed from.
  have F : Lp.FeeReads W t (sget V C slot) growth0 growth1 (sget V C (slot + 1))
      (sget V C (slot + 2)) o := R.feeReads_at hVState
  have snap : ∀ i : Fin 2, positionLast final (Lp.positionFor W t o) i =
      feeGrowthInsideAt W (Lp.poolKey W t) i (Lp.position W t).lo (Lp.position W t).hi :=
    F.snapshot R last0 last1
  have keptGrowth : ∀ i : Fin 2,
      feeGrowthInsideAt final (Lp.poolKey W t) i (Lp.position W t).lo (Lp.position W t).hi =
        feeGrowthInsideAt W (Lp.poolKey W t) i (Lp.position W t).lo (Lp.position W t).hi :=
    R.growth_congr fun i s hi h => keptI i s hi (by omega)
  -- The two credits, as the transient words the manager posts.
  have callbackWord0 : currency0 = (Lp.poolKey W t).currency0.toU256 := by
    change Bytes.toU256 (site.context.calldata.sliceD (U256.toNat 0x224) 32 0) = _
    rw [sitePacket]
    exact Lp.callback_word t 0 _ _ recipient 0x224 17 _ (by decide +kernel) rfl
  have callbackWord1 : currency1 = (Lp.poolKey W t).currency1.toU256 := by
    change Bytes.toU256 (site.context.calldata.sliceD (U256.toNat 0x244) 32 0) = _
    rw [sitePacket]
    exact Lp.callback_word t 0 _ _ recipient 0x244 18 _ (by decide +kernel) rfl
  have cur0 : cw C 0x4 = (Lp.poolKey W t).currency0.toU256 := R.currency0
  have cur1 : cw C 0x24 = (Lp.poolKey W t).currency1.toU256 := R.currency1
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
  have hk0 : postKey0 = PoolManager.deltaSlotU256 o.toU256
      (Lp.poolKey W t).currency0.toU256 := by
    change PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xa0) = _
    rw [event0, show C.caller = o from childCaller]
  have hk1 : postKey1 = PoolManager.deltaSlotU256 o.toU256
      (Lp.poolKey W t).currency1.toU256 := by
    change PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xc0) = _
    rw [event1, show C.caller = o from childCaller]
  have deltaAt : ∀ (c : Address) (k : U256),
      k = PoolManager.deltaSlotU256 o.toU256 c.toU256 →
      Blanc.V4.delta final o c = (tget final C k).toInt := by
    intro c k hk
    have ht : tget final C k = (final.transientStorage.getD manager Storage.empty).get k := by
      unfold tget
      rw [hrec]
    unfold Blanc.V4.delta tload
    rw [← Blanc.V4.Proof.deltaSlotU256_eq, ← hk, ht]
    exact wrapI256_word _
  -- The numbers the two words hold.
  obtain ⟨fHigh, fLow, fIn⟩ := F.word (fees := fees) fits0 fits1 rfl
  have highInt : high.toInt = (Lp.feesFor W t o 0 : Int) := (packedHigh_toInt _ fIn).trans fHigh
  have lowInt : low.toInt = (Lp.feesFor W t o 1 : Int) :=
    (packedLow_toInt _ (inI128_signextend fees)).trans fLow
  have owedZero : ∀ i : Fin 2, (Lp.owedFor W t o 0 i : Int) = (Lp.feesFor W t o i : Int) := by
    intro i
    unfold Lp.owedFor Lp.principal
    dsimp only
    rw [Blanc.CL.principalDown_zero_liquidity, Nat.zero_add]
  have credit : ∀ i : Fin 2,
      Blanc.V4.delta final o (Lp.currency W t i) = (Lp.owedFor W t o 0 i : Int) := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [show Lp.currency W t 0 = (Lp.poolKey W t).currency0 from ite_eq_left rfl,
        deltaAt _ postKey0 hk0, credit0w, owedZero]
      exact highInt
    · rw [show Lp.currency W t 1 = (Lp.poolKey W t).currency1 from ite_eq_right (by decide),
        deltaAt _ postKey1 hk1, credit1w, owedZero]
      exact lowInt
  have liqKept : positionLiquidity final (Lp.positionFor W t o) = positionLiquidity W (Lp.positionFor W t o) - 0 := by
    rw [Nat.sub_zero]
    refine (R.liquidity_eq final).trans (Eq.trans ?_ (R.liquidity_eq W).symm)
    rw [keptI 10 (Lp.frameSlot C) rfl (by decide)]
  refine ⟨deltaW, fees, gas, meter, final, sub, trail, res,
    ⟨Nat.zero_le _, liqKept, snap, fun _ _ => keptGrowth, credit⟩, ?_, ?_⟩
  · refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [owedZero]
      exact (balanceDeltaPart_word deltaW).1.trans highInt
    · rw [owedZero]
      exact (balanceDeltaPart_word deltaW).2.trans lowInt
  · exact Fin.forall_fin_two.mpr
      ⟨(balanceDeltaPart_word fees).1.trans fHigh, (balanceDeltaPart_word fees).2.trans fLow⟩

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
  intro _ childCaller childRec childPacket childWorld inputs returns
  exact Lp.ZeroModifyBooks.exact apart sitePacket childCaller childRec childPacket childWorld
    inputs.books returns

end Blanc.V4

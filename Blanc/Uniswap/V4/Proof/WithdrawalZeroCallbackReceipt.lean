import Blanc.Uniswap.V4.Proof.WithdrawalModifyGas
import Blanc.Uniswap.V4.Proof.F7Places

/-! # The fee-only modification receipt for the funded withdrawal callback -/

namespace Blanc.Lift.UniswapV4.PositionManager.GasCallback

open Jaune Blanc.Chain Blanc.Lift
open GasToCall (managerWord)
open PoolManager.GasModify (cw poolSlot sget freshZeroPositionMemory feeMulDivWord modifyEventMemory
  positionCheckpointWorld accountDeltaWorld tget freshZeroPositionCharge accountDeltaGas)
open PoolManager (insideWord mask128W feesDeltaWord positionSlot deltaSlotU256 countSlotU256)

/-- The reached zero-amount modification settles and posts its actual fees into the callback's
credit words. Its own run is call-free. The two reply words coincide, and the resulting receipt
fits the interface shared with the funded nonzero removal path. The two signed posting guards
follow from the empty take slots, so no credit is assumed. -/
theorem callback_zeroModify_settlesWithCreditsKeeps
    {r : Frame.Running} {v : Vals} {before : World} {L acc : Nat}
    (rules : WalkRules r.context.block.fork) (notStatic : r.context.isStatic = false)
    (installed : (before.state.get managerWord.toAddress).code = PoolManager.code)
    (zero : v.x = 0) :
    let child := modifyChild r.context before r.state v L acc
    let C := child.message.context
    let W := child.checkpoint.world
    let base := poolSlot C
    let lo := U256.signextend 2 (cw C 0xa4)
    let up := U256.signextend 2 (cw C 0xc4)
    let slot := positionSlot base C.caller lo up (cw C 0x104)
    let liq := (sget W C slot).and mask128W
    let in0 := insideWord W C.recipient base lo up 1
    let in1 := insideWord W C.recipient base lo up 2
    let fees := feesDeltaWord (feeMulDivWord (in0 - sget W C (slot + 1)) liq)
      (feeMulDivWord (in1 - sget W C (slot + 2)) liq)
    let delta := feesDeltaWord (fees.arithmeticShiftRight 128) (U256.signextend 0xf fees)
    let high := delta.arithmeticShiftRight 128
    let low := U256.signextend 0xf delta
    let m := freshZeroPositionMemory C
    let events := modifyEventMemory m
    let postKey0 := deltaSlotU256 C.caller.toU256 (events.wordAt 0xa0)
    let postKey1 := deltaSlotU256 C.caller.toU256 (events.wordAt 0xc0)
    let checkpoints := positionCheckpointWorld W C.recipient slot in0 in1
    let first := accountDeltaWorld checkpoints C postKey0 high
    let after := accountDeltaWorld first C postKey1 low
    let old0 := tget checkpoints C postKey0
    let old1 := tget first C postKey1
    let charge := freshZeroPositionCharge W C + 52168 + accountDeltaGas old0 high + accountDeltaGas old1 low
    let takeKey0 := currencyDeltaKey r.context (cw r.context 0x224)
    let takeKey1 := currencyDeltaKey r.context (cw r.context 0x244)
    step r = .ok (.spawn child ⟨.call 0x240 64, false⟩ 0x5792) →
    PoolManager.GasModify.Facts W C →
    ((cw C 0x84).and PoolManager.mask160W).and 0x100 = 0 →
    75573 ≤ child.message.gas → liq ≠ 0 →
    (in0 - sget W C (slot + 1)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 →
    (in1 - sget W C (slot + 2)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 →
    cw C 0x4 = U256.and (cw r.context 0x224) 0xffffffffffffffffffffffffffffffffffffffff →
    cw C 0x24 = U256.and (cw r.context 0x244) 0xffffffffffffffffffffffffffffffffffffffff →
    takeKey0 ≠ takeKey1 → takeKey0 ≠ countSlotU256 → takeKey1 ≠ countSlotU256 →
    tget W C takeKey0 = 0 → tget W C takeKey1 = 0 → tget W C countSlotU256 = 0 →
    NegativeModifyCallbackReceipt r child delta fees after charge ∧
      ChildKeeps child (CallView.CallsAre · []) ∧ delta = fees ∧ charge ≤ 75573 := by
  intro child C W base lo up slot liq in0 in1 fees delta high low m events postKey0 postKey1
    checkpoints first after old0 old1 charge takeKey0 takeKey1 spawn facts disabled enough
    live fits0 fits1 matches0 matches1 distinct firstKey secondKey empty0 empty1 emptyCount
  have request : PoolManager.GasModify.Req C :=
    modifyChild_req (ctx := r.context) (W := before) (s := r.state) (v := v) (L := L) (acc := acc)
      rules installed notStatic
  have zeroDelta : U256.signextend 0xf (cw C 0xe4) = 0 := by
    have arg : cw C 0xe4 = 0 - v.x :=
      modifyChild_deltaWord (ctx := r.context) (W := before) (s := r.state) (v := v) (L := L) (acc := acc)
    simpa only [arg, zero, U256.sub_self] using (show U256.signextend 0xf 0 = 0 by decide)
  have notPrecompile : ¬ C.block.rules.isPrecompile managerWord.toAddress :=
    rules.not_precompile (by decide +kernel)
  obtain ⟨_, _, _, _, _, word0, word1⟩ := PoolManager.GasModify.positionFeeMemory_facts W C false
  have mapped0 : postKey0 = takeKey0 :=
    (congrArg (PoolManager.deltaSlotU256 r.context.recipient.toU256)
      ((PoolManager.GasModify.modifyEventMemory_wordAt m 0xa0 (by decide)).trans (word0.trans matches0))).trans
      (takePair_debitSlot r.context _)
  have mapped1 : postKey1 = takeKey1 :=
    (congrArg (PoolManager.deltaSlotU256 r.context.recipient.toU256)
      ((PoolManager.GasModify.modifyEventMemory_wordAt m 0xc0 (by decide)).trans (word1.trans matches1))).trans
      (takePair_debitSlot r.context _)
  have clear0 : old0 = 0 := (congrArg (tget W C) mapped0).trans empty0
  have clear1 : old1 = 0 := by
    have unchanged := (PoolManager.GasModify.equalFees_postedWords (key0 := postKey0) (key1 := postKey1)
      (high := high) (low := 0) checkpoints C
      (fun eq => distinct (mapped0.symm.trans (eq.trans mapped1)))
      (fun eq => firstKey (mapped0.symm.trans eq)) (fun eq => secondKey (mapped1.symm.trans eq))
      clear0 ((congrArg (tget W C) mapped1).trans empty1) emptyCount).2.1
    have unposted : accountDeltaWorld first C postKey1 0 = first := by
      unfold accountDeltaWorld
      exact ite_eq_left (show (0 : U256) = 0 from rfl)
    exact Eq.mp (congrArg (fun w : World => tget w C postKey1 = 0) unposted) unchanged
  have fromEmpty (old lane : U256) (clear : old = 0) : old.sltCheck 0 = (old + lane).sltCheck lane := by
    rw [clear, show (0 : U256) + lane = lane from (U256.add_comm (xs := 0) (ys := lane)).trans (U256.add_zero lane)]
    simp only [WordBits.sltCheck_eq, lt_irrefl, ite_false]
  obtain ⟨_, running, out, G', meter, sub, trail, entered, run, _, lower, upper, _, bounded, settled⟩ :=
    PoolManager.GasModify.modifyZero_successfulCallKeeps (f := child) (a := managerWord.toAddress)
      rfl rfl notPrecompile request facts zeroDelta disabled enough live fits0 fits1
      (fun _ => fromEmpty old0 high clear0) (fun _ => fromEmpty old1 low clear1)
  obtain ⟨credit0, credit1, count⟩ := zeroModify_postedTakePairCredits
    (ctx := r.context) (childCtx := C) (W := W) (m := m) (slot := slot) (in0 := in0) (in1 := in1)
    (delta := delta) rfl (word0.trans matches0) (word1.trans matches1)
    distinct firstKey secondKey empty0 empty1 emptyCount
  refine ⟨?_, run.childKeeps entered, PoolManager.GasModify.feesDeltaWord_roundtrip fees, bounded⟩
  refine ⟨spawn, credit0, credit1, count, running, out, G', meter, sub, trail, entered, run.nonempty,
    settled, lower, ?_, ?_⟩
  · exact upper.trans (Nat.add_le_add_left (by decide : 66200 ≤ 347400) _)
  · exact bounded.trans (by decide)

/-- With equal reply words, both differences the callback checks vanish, so every reply check
of the funded removal path passes. -/
theorem zeroModifyReply_checks {delta fees : U256} (same : delta = fees) :
    let upper := delta.arithmeticShiftRight 128 - fees.arithmeticShiftRight 128
    let lower := U256.signextend 0xf delta - U256.signextend 0xf fees
    let packed := U256.or (upper <<< (128 : Nat)) (U256.and 0xffffffffffffffffffffffffffffffff lower)
    U256.signextend 0xf upper = upper ∧ U256.signextend 0xf lower = lower ∧
      U256.sltCheck (U256.signextend 0xf (packed.arithmeticShiftRight 128)) 0 = 0 ∧
      U256.sltCheck (U256.signextend 0xf (U256.signextend 0xf packed)) 0 = 0 := by
  subst same
  simp only [U256.sub_self]
  decide +kernel

end Blanc.Lift.UniswapV4.PositionManager.GasCallback

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4
open PositionManager.GasCallback
open PositionManager.GasToCall (managerWord)
open PoolManager.GasModify (cw poolSlot sget tget freshZeroPositionMemory feeMulDivWord modifyEventMemory
  positionCheckpointWorld accountDeltaWorld freshZeroPositionCharge accountDeltaGas)

/-- The accounting facts of the actual zero-amount removal: what is owed to the walk, live
liquidity, the two fee products within `int128`, and three distinct, empty transient slots.
These are the leading conditions of `Lp.ZeroModifyContinuation`, without its take transfers. -/
def Lp.ZeroRemovalOwed (W : World) (a : Address) (t : U256) (site : Frame.Running) (access : Nat) :
    Prop :=
  let child := modifyChild site.context (Lp.callbackWorld W a) site.state
    (Lp.vals W a t 0) site.state.machine.gasLeft access
  let C := child.message.context
  let V := child.checkpoint.world
  let base := poolSlot C
  let lo := U256.signextend 2 (cw C 0xa4)
  let hi := U256.signextend 2 (cw C 0xc4)
  let slot := PoolManager.positionSlot base C.caller lo hi (cw C 0x104)
  let liq := (sget V C slot).and PoolManager.mask128W
  let growth0 := PoolManager.insideWord V C.recipient base lo hi 1
  let growth1 := PoolManager.insideWord V C.recipient base lo hi 2
  let key0 := currencyDeltaKey site.context (cw site.context 0x224)
  let key1 := currencyDeltaKey site.context (cw site.context 0x244)
  Lp.ModifyOwed W a t 0 C ∧ liq ≠ 0 ∧
  (growth0 - sget V C (slot + 1)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 ∧
  (growth1 - sget V C (slot + 2)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 ∧
  key0 ≠ key1 ∧ key0 ≠ PoolManager.countSlotU256 ∧ key1 ≠ PoolManager.countSlotU256 ∧
  tget V C key0 = 0 ∧ tget V C key1 = 0 ∧ tget V C PoolManager.countSlotU256 = 0

/-- A zero-amount continuation carries the removal's accounting facts. -/
theorem Lp.ZeroModifyContinuation.owed {W : World} {a : Address} {t : U256} {site : Frame.Running}
    {access g0 g1 d0 d1 : Nat} (h : Lp.ZeroModifyContinuation W a t site access g0 g1 d0 d1) :
    Lp.ZeroRemovalOwed W a t site access :=
  let ⟨owed, live, fits0, fits1, keys, count0, count1, empty0, empty1, emptyCount, _⟩ := h
  ⟨owed, live, fits0, fits1, keys, count0, count1, empty0, empty1, emptyCount⟩

/-- **The fee-only removal's receipt at the funded callback.** At the callback's actual
zero-amount modification CALL, the child settles with the receipt the funded removal path
consumes (`Lp.pair_finishRemoval`): both fee lanes posted at the take keys, the count,
the settlement, and its gas bounds. The child makes no call of its own, its two reply words
coincide (so `zeroModifyReply_checks` supplies the reply checks), and it charges at most
`75573`. Nothing about the takes, the posted credits, or another removal is assumed. -/
theorem Lp.callback_zeroModify_settleQuiet {W : World} {a : Address} {t : U256} {recipient : Address}
    {site : Frame.Running} {access : Nat}
    (hmgr : W.state.getCode manager = managerCode)
    (quiet : Lp.NoRemovalHook (Lp.poolKey W t))
    (siteStatic : site.context.isStatic = false)
    (sitePacket : site.context.calldata =
      Lp.callbackCalldata t 0 (Lp.currency W t 0) (Lp.currency W t 1) recipient)
    (rules : WalkRules site.context.block.fork) :
    let child := modifyChild site.context (Lp.callbackWorld W a) site.state
      (Lp.vals W a t 0) site.state.machine.gasLeft access
    let C := child.message.context
    let V := child.checkpoint.world
    let base := poolSlot C
    let lo := U256.signextend 2 (cw C 0xa4)
    let up := U256.signextend 2 (cw C 0xc4)
    let slot := PoolManager.positionSlot base C.caller lo up (cw C 0x104)
    let liq := (sget V C slot).and PoolManager.mask128W
    let in0 := PoolManager.insideWord V C.recipient base lo up 1
    let in1 := PoolManager.insideWord V C.recipient base lo up 2
    let fees := PoolManager.feesDeltaWord (feeMulDivWord (in0 - sget V C (slot + 1)) liq)
      (feeMulDivWord (in1 - sget V C (slot + 2)) liq)
    let delta := PoolManager.feesDeltaWord (fees.arithmeticShiftRight 128) (U256.signextend 0xf fees)
    let high := delta.arithmeticShiftRight 128
    let low := U256.signextend 0xf delta
    let events := modifyEventMemory (freshZeroPositionMemory C)
    let postKey0 := PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xa0)
    let postKey1 := PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xc0)
    let checkpoints := positionCheckpointWorld V C.recipient slot in0 in1
    let first := accountDeltaWorld checkpoints C postKey0 high
    let after := accountDeltaWorld first C postKey1 low
    let charge := freshZeroPositionCharge V C + 52168 + accountDeltaGas (tget checkpoints C postKey0) high +
      accountDeltaGas (tget first C postKey1) low
    C.caller ≠ (Lp.poolKey W t).hooks → C.recipient = manager → C.calldata = Lp.modifyCalldata W t 0 →
    V = Lp.callbackWorld W a →
    step site = .ok (.spawn child ⟨.call 0x240 64, false⟩ 0x5792) →
    75573 ≤ child.message.gas →
    Lp.ZeroRemovalOwed W a t site access →
    NegativeModifyCallbackReceipt site child delta fees after charge ∧
      ChildKeeps child (CallView.CallsAre · []) ∧ delta = fees ∧ charge ≤ 75573 := by
  intro child C V base lo up slot liq in0 in1 fees delta high low events postKey0 postKey1
    checkpoints first after charge childCaller childRec childPacket childWorld spawn enough owedAll
  obtain ⟨owed, live, fits0, fits1, keys, count0, count1, empty0, empty1, emptyCount⟩ := owedAll
  have installed : ((Lp.callbackWorld W a).state.get managerWord.toAddress).code = PoolManager.code := by
    rw [Lp.callbackWorld_state, managerWord_toAddress, PoolManager.code_eq_managerCode]
    exact hmgr
  have facts : PoolManager.GasModify.Facts V C := by
    rw [childWorld]
    exact Lp.modify_facts W a t 0 childPacket childCaller childRec quiet owed
  have hookWord : cw C 0x84 = (Lp.poolKey W t).hooks.toU256 :=
    Lp.modify_cw W t 0 childPacket 0x84 4 _ (by decide +kernel) rfl
  have disabled : ((cw C 0x84).and PoolManager.mask160W).and 0x100 = 0 := by
    have off := quiet.2
    rw [← toAddress_toU256 (Lp.poolKey W t).hooks] at off
    have clear := (Proof.hookHas_toAddress_iff (Lp.poolKey W t).hooks.toU256 (k := 8) (by decide)).not.mp
      (by rw [off]; decide)
    rw [hookWord, show PoolManager.mask160W = addrMask by decide +kernel, and_mask160_addr]
    exact not_not.mp clear
  have callbackWord0 : cw site.context 0x224 = (Lp.poolKey W t).currency0.toU256 := by
    change Bytes.toU256 (site.context.calldata.sliceD (U256.toNat 0x224) 32 0) = _
    rw [sitePacket]
    exact Lp.callback_word t 0 _ _ recipient 0x224 17 _ (by decide +kernel) rfl
  have callbackWord1 : cw site.context 0x244 = (Lp.poolKey W t).currency1.toU256 := by
    change Bytes.toU256 (site.context.calldata.sliceD (U256.toNat 0x244) 32 0) = _
    rw [sitePacket]
    exact Lp.callback_word t 0 _ _ recipient 0x244 18 _ (by decide +kernel) rfl
  have modWord0 : cw C 0x4 = (cw site.context 0x224).and addrMask := by
    rw [callbackWord0, and_mask160_addr]
    exact Lp.modify_cw W t 0 childPacket 0x4 0 _ (by decide +kernel) rfl
  have modWord1 : cw C 0x24 = (cw site.context 0x244).and addrMask := by
    rw [callbackWord1, and_mask160_addr]
    exact Lp.modify_cw W t 0 childPacket 0x24 1 _ (by decide +kernel) rfl
  exact callback_zeroModify_settlesWithCreditsKeeps (r := site) (v := Lp.vals W a t 0)
    (before := Lp.callbackWorld W a) (L := site.state.machine.gasLeft) (acc := access)
    rules siteStatic installed rfl spawn facts disabled enough live fits0 fits1 modWord0 modWord1
    keys count0 count1 empty0 empty1 emptyCount

end Blanc.V4

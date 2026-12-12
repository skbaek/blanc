import Blanc.Composition.Uniswap.V4.Proof.WithdrawalRemovalCallback
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalZeroCallbackReceipt

/-! # The ETH and token callback of a fee-only collection

The funded removal path `Lp.pair_finishRemoval`, fed at a zero amount by the actual
zero-amount removal's receipt (`Lp.callback_zeroModify_settleQuiet`). -/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4 Headline
open PositionManager.GasCallback
open PositionManager.GasToCall (managerWord)
open PoolManager.GasModify (cw poolSlot sget tget freshZeroPositionMemory feeMulDivWord modifyEventMemory
  positionCheckpointWorld accountDeltaWorld freshZeroPositionCharge accountDeltaGas)

/-- **A fee-only collection pays out through the funded callback, its calls funded rows.** At a
zero amount the removal child settles with its accrued fees posted
(`Lp.callback_zeroModify_settleQuiet`), its two reply words coincide (`zeroModifyReply_checks`),
and it charges at most `75573`; the ETH and token callback then finishes as on the nonzero path,
with the same caller obligations read at the settled world `after`, and its calls are the funded
rows `Lp.pair_finishRemoval` records (`Lp.WithdrawalFundedCalls`). -/
theorem Lp.pair_finishZeroRemovalKept {root : CallMade} {site : Frame.Running} {W : World} {T0 : Nat}
    {a r rword : Address} {t : U256} {access g0 g1 d0 d1 : Nat}
    {B0 B : RuleBook} {seeds listed : List Bytes} {U U0 : Int} {K K0 : Nat} {carry : World → Prop}
    (packet : site.context.calldata =
      Lp.callbackCalldata t 0 (Lp.currency W t 0) (Lp.currency W t 1) rword)
    (token : (Lp.poolKey W t).currency1 = B.token.addr)
    (paid : site.state.memory.size = 992) (notStatic : site.context.isStatic = false)
    (depth : 2 + max d0 d1 ≤ site.context.depthLeft) (siteGas : site.state.machine.gasMeasure < 2 ^ 63)
    (apart : Proof.PreApart (seeds ++ listed ++ constantPres))
    (member0 : deltaPre site.context.recipient (Lp.poolKey W t).currency0 ∈ seeds ++ listed)
    (tokenMember : deltaPre site.context.recipient B.token.addr ∈ seeds ++ listed)
    (pending : 0 ≤ U) (pending0 : 0 ≤ U0) (ours : Lp.Ours root.call.message.context) (admitted : Lp.Admits r)
    (tokenOutside : ∀ ctx : CallContext, ctx.recipient = B.token.addr → ¬ Lp.Ours ctx)
    (firstPays : Lp.FirstPaysOut (Lp.poolKey W t).currency0 B0 B r g0 d0 root.attempt) (tokenPays : TokenPaysOut B r g1 d1 root.attempt)
    (rules : KeepsRulesInside B root.attempt)
    (hmgr : W.state.getCode manager = managerCode) (hook : Lp.NoRemovalHook (Lp.poolKey W t))
    (posted : ∀ w key, carry w → carry (PoolManager.GasUnlock.takePostedWorld w managerWord.toAddress key)) :
    let ctx := site.context
    let v := Lp.vals W a t 0
    let child := modifyChild ctx (Lp.callbackWorld W a) site.state v site.state.machine.gasLeft access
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
    let events := modifyEventMemory (freshZeroPositionMemory C)
    let postKey0 := PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xa0)
    let postKey1 := PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xc0)
    let first := accountDeltaWorld (positionCheckpointWorld V C.recipient slot in0 in1) C postKey0
      (delta.arithmeticShiftRight 128)
    let after := accountDeltaWorld first C postKey1 (U256.signextend 0xf delta)
    let selected := takePairRecipient ctx after (cw ctx 0x264)
    Req ctx v → U256.and 0xff v.info = 0 →
    C.caller = Posm.addr → C.recipient = manager → C.calldata = Lp.modifyCalldata W t 0 →
    V = Lp.callbackWorld W a →
    step site = .ok (.spawn child ⟨.call 0x240 64, false⟩ 0x5792) →
    75573 ≤ child.message.gas → Lp.ZeroRemovalOwed W a t site access →
    841 + 650 + Lp.pairNeed (Lp.poolKey W t).currency0 T0 g0 g1 + 75573 ≤ child.checkpoint.gasLeft + child.message.gas →
    child.checkpoint.gasLeft + child.message.gas + 347400 < 2 ^ 256 →
    Lp.TransferTracked seeds child →
    (∀ b ∈ B.token.reads ++ B.allowanceReads, manager ≠ b ∧ child.checkpoint.world.state.Protected b) →
    TokenState (seeds ++ listed) B.token U child.checkpoint.world K →
    (∀ s, B.allowance child.checkpoint.world manager s = 0) →
    (child.checkpoint.world.state.get B.token.addr).code.size ≠ 0 →
    Lp.FirstAt (Lp.poolKey W t).currency0 B0 (seeds ++ listed) U0 K0 child.checkpoint.world →
    TakePairStage ctx after (cw ctx 0x224) selected → TakePairStage ctx after (cw ctx 0x244) selected →
    Lp.EtherTokenPaymentSites root site 0x280 after seeds B0 B r → Lp.EtherTokenKeepSites site 0x280 after carry →
    PairTariffs site 0x280 (cw ctx 0x224) (cw ctx 0x244) selected after T0 36600 →
    ∃ out, RunKeeps site (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
      (Lp.WithdrawalFundedCallsKept carry (Lp.FirstOK (Lp.poolKey W t).currency0 B0 B (seeds ++ listed) U0 K0
        site.context.recipient) (fun w => TokenState (seeds ++ listed) B.token U w K ∧
        deltaCount w ≤ 1) g0 d0 g1 d1 W a t 0 0 0 rword out.world) ∧
      (out.world.transientStorage.getD managerWord.toAddress .empty).get PoolManager.countSlotU256 = 0 := by
  intro ctx v child C V base lo up slot liq in0 in1 fees delta events postKey0 postKey1 first after
    selected req flag childCaller childRec childPacket childWorld spawn enough owed reserve width
    tracked layout covered zero code firstAt stage0 stage1 sites keeps tariffs
  obtain ⟨receipt, quiet, same, bounded⟩ :=
    Lp.callback_zeroModify_settleQuiet (access := access) hmgr hook notStatic packet req.fork
      (hook.caller_ne childCaller) childRec childPacket childWorld spawn enough owed
  obtain ⟨upperFits, lowerFits, upperOK, lowerOK⟩ := zeroModifyReply_checks same
  exact Lp.pair_finishRemovalKept packet token req.fork siteGas
    apart member0 tokenMember pending pending0 ours admitted tokenOutside firstPays tokenPays rules posted
    (Lp.posm_takesAfterRemoval req flag paid notStatic depth) receipt quiet upperFits lowerFits upperOK lowerOK (PositionManager.GasCallback.lanesMeet_zero _)
    ((Nat.add_le_add_left bounded _).trans reserve) width tracked layout
    covered zero code firstAt stage0 stage1 sites keeps tariffs

/-- `Lp.pair_finishZeroRemovalKept` with no carry. -/
theorem Lp.pair_finishZeroRemovalFunded {root : CallMade} {site : Frame.Running} {W : World} {T0 : Nat}
    {a r : Address} {t : U256} {access g0 g1 d0 d1 : Nat}
    {B0 B : RuleBook} {seeds listed : List Bytes} {U U0 : Int} {K K0 : Nat}
    (packet : site.context.calldata =
      Lp.callbackCalldata t 0 (Lp.currency W t 0) (Lp.currency W t 1) r)
    (token : (Lp.poolKey W t).currency1 = B.token.addr)
    (paid : site.state.memory.size = 992) (notStatic : site.context.isStatic = false)
    (depth : 2 + max d0 d1 ≤ site.context.depthLeft) (siteGas : site.state.machine.gasMeasure < 2 ^ 63)
    (apart : Proof.PreApart (seeds ++ listed ++ constantPres))
    (member0 : deltaPre site.context.recipient (Lp.poolKey W t).currency0 ∈ seeds ++ listed)
    (tokenMember : deltaPre site.context.recipient B.token.addr ∈ seeds ++ listed)
    (pending : 0 ≤ U) (pending0 : 0 ≤ U0) (ours : Lp.Ours root.call.message.context) (admitted : Lp.Admits r)
    (tokenOutside : ∀ ctx : CallContext, ctx.recipient = B.token.addr → ¬ Lp.Ours ctx)
    (firstPays : Lp.FirstPaysOut (Lp.poolKey W t).currency0 B0 B r g0 d0 root.attempt) (tokenPays : TokenPaysOut B r g1 d1 root.attempt)
    (rules : KeepsRulesInside B root.attempt)
    (hmgr : W.state.getCode manager = managerCode) (hook : Lp.NoRemovalHook (Lp.poolKey W t)) :
    let ctx := site.context
    let v := Lp.vals W a t 0
    let child := modifyChild ctx (Lp.callbackWorld W a) site.state v site.state.machine.gasLeft access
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
    let events := modifyEventMemory (freshZeroPositionMemory C)
    let postKey0 := PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xa0)
    let postKey1 := PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xc0)
    let first := accountDeltaWorld (positionCheckpointWorld V C.recipient slot in0 in1) C postKey0
      (delta.arithmeticShiftRight 128)
    let after := accountDeltaWorld first C postKey1 (U256.signextend 0xf delta)
    let selected := takePairRecipient ctx after (cw ctx 0x264)
    Req ctx v → U256.and 0xff v.info = 0 →
    C.caller = Posm.addr → C.recipient = manager → C.calldata = Lp.modifyCalldata W t 0 →
    V = Lp.callbackWorld W a →
    step site = .ok (.spawn child ⟨.call 0x240 64, false⟩ 0x5792) →
    75573 ≤ child.message.gas → Lp.ZeroRemovalOwed W a t site access →
    841 + 650 + Lp.pairNeed (Lp.poolKey W t).currency0 T0 g0 g1 + 75573 ≤ child.checkpoint.gasLeft + child.message.gas →
    child.checkpoint.gasLeft + child.message.gas + 347400 < 2 ^ 256 →
    Lp.TransferTracked seeds child →
    (∀ b ∈ B.token.reads ++ B.allowanceReads, manager ≠ b ∧ child.checkpoint.world.state.Protected b) →
    TokenState (seeds ++ listed) B.token U child.checkpoint.world K →
    (∀ s, B.allowance child.checkpoint.world manager s = 0) →
    (child.checkpoint.world.state.get B.token.addr).code.size ≠ 0 →
    Lp.FirstAt (Lp.poolKey W t).currency0 B0 (seeds ++ listed) U0 K0 child.checkpoint.world →
    TakePairStage ctx after (cw ctx 0x224) selected → TakePairStage ctx after (cw ctx 0x244) selected →
    Lp.EtherTokenPaymentSites root site 0x280 after seeds B0 B r →
    PairTariffs site 0x280 (cw ctx 0x224) (cw ctx 0x244) selected after T0 36600 →
    ∃ out, RunKeeps site (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
      (Lp.WithdrawalFundedCalls (Lp.FirstOK (Lp.poolKey W t).currency0 B0 B (seeds ++ listed) U0 K0
        site.context.recipient) (fun w => TokenState (seeds ++ listed) B.token U w K ∧
        deltaCount w ≤ 1) g0 d0 g1 d1 W a t 0 0 0 r) ∧
      (out.world.transientStorage.getD managerWord.toAddress .empty).get PoolManager.countSlotU256 = 0 := by
  intro ctx v child C V base lo up slot liq in0 in1 fees delta events postKey0 postKey1 first after
    selected req flag childCaller childRec childPacket childWorld spawn enough owed reserve width
    tracked layout covered zero code firstAt stage0 stage1 sites tariffs
  obtain ⟨out, run, countZero⟩ := Lp.pair_finishZeroRemovalKept (carry := fun _ => True) packet
    token paid notStatic depth siteGas apart member0 tokenMember pending pending0 ours admitted
    tokenOutside firstPays tokenPays rules hmgr hook (fun _ _ _ => trivial) req flag childCaller childRec
    childPacket childWorld spawn enough owed reserve width tracked layout covered zero code firstAt stage0
    stage1 sites (Lp.EtherTokenKeepSites.trivial site 0x280 after) tariffs
  exact ⟨out, run.mono fun _ kept => kept.funded, countZero⟩

/-- **A fee-only collection pays out through the funded callback.** At a zero amount the
removal child settles with its accrued fees posted (`Lp.callback_zeroModify_settleQuiet`), its
two reply words coincide (`zeroModifyReply_checks`), and it charges at most `75573`; the ETH and
token callback then finishes as on the nonzero path, with the same caller obligations read at
the settled world `after`. -/
theorem Lp.pair_finishZeroRemoval {root : CallMade} {site : Frame.Running} {W : World} {T0 : Nat}
    {a r : Address} {t : U256} {access g0 g1 d0 d1 : Nat}
    {B0 B : RuleBook} {seeds listed : List Bytes} {U U0 : Int} {K K0 : Nat}
    (packet : site.context.calldata =
      Lp.callbackCalldata t 0 (Lp.currency W t 0) (Lp.currency W t 1) r)
    (token : (Lp.poolKey W t).currency1 = B.token.addr)
    (paid : site.state.memory.size = 992) (notStatic : site.context.isStatic = false)
    (depth : 2 + max d0 d1 ≤ site.context.depthLeft) (siteGas : site.state.machine.gasMeasure < 2 ^ 63)
    (apart : Proof.PreApart (seeds ++ listed ++ constantPres))
    (member0 : deltaPre site.context.recipient (Lp.poolKey W t).currency0 ∈ seeds ++ listed)
    (tokenMember : deltaPre site.context.recipient B.token.addr ∈ seeds ++ listed)
    (pending : 0 ≤ U) (pending0 : 0 ≤ U0) (ours : Lp.Ours root.call.message.context) (admitted : Lp.Admits r)
    (tokenOutside : ∀ ctx : CallContext, ctx.recipient = B.token.addr → ¬ Lp.Ours ctx)
    (firstPays : Lp.FirstPaysOut (Lp.poolKey W t).currency0 B0 B r g0 d0 root.attempt) (tokenPays : TokenPaysOut B r g1 d1 root.attempt)
    (rules : KeepsRulesInside B root.attempt)
    (hmgr : W.state.getCode manager = managerCode) (hook : Lp.NoRemovalHook (Lp.poolKey W t)) :
    let ctx := site.context
    let v := Lp.vals W a t 0
    let child := modifyChild ctx (Lp.callbackWorld W a) site.state v site.state.machine.gasLeft access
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
    let events := modifyEventMemory (freshZeroPositionMemory C)
    let postKey0 := PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xa0)
    let postKey1 := PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xc0)
    let first := accountDeltaWorld (positionCheckpointWorld V C.recipient slot in0 in1) C postKey0
      (delta.arithmeticShiftRight 128)
    let after := accountDeltaWorld first C postKey1 (U256.signextend 0xf delta)
    let selected := takePairRecipient ctx after (cw ctx 0x264)
    Req ctx v → U256.and 0xff v.info = 0 →
    C.caller = Posm.addr → C.recipient = manager → C.calldata = Lp.modifyCalldata W t 0 →
    V = Lp.callbackWorld W a →
    step site = .ok (.spawn child ⟨.call 0x240 64, false⟩ 0x5792) →
    75573 ≤ child.message.gas → Lp.ZeroRemovalOwed W a t site access →
    841 + 650 + Lp.pairNeed (Lp.poolKey W t).currency0 T0 g0 g1 + 75573 ≤ child.checkpoint.gasLeft + child.message.gas →
    child.checkpoint.gasLeft + child.message.gas + 347400 < 2 ^ 256 →
    Lp.TransferTracked seeds child →
    (∀ b ∈ B.token.reads ++ B.allowanceReads, manager ≠ b ∧ child.checkpoint.world.state.Protected b) →
    TokenState (seeds ++ listed) B.token U child.checkpoint.world K →
    (∀ s, B.allowance child.checkpoint.world manager s = 0) →
    (child.checkpoint.world.state.get B.token.addr).code.size ≠ 0 →
    Lp.FirstAt (Lp.poolKey W t).currency0 B0 (seeds ++ listed) U0 K0 child.checkpoint.world →
    TakePairStage ctx after (cw ctx 0x224) selected → TakePairStage ctx after (cw ctx 0x244) selected →
    Lp.EtherTokenPaymentSites root site 0x280 after seeds B0 B r →
    PairTariffs site 0x280 (cw ctx 0x224) (cw ctx 0x244) selected after T0 36600 →
    ∃ out, RunKeeps site (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
      (Lp.WithdrawalCallbackCalls W a t 0 0 0 r) ∧
      (out.world.transientStorage.getD managerWord.toAddress .empty).get PoolManager.countSlotU256 = 0 := by
  intro ctx v child C V base lo up slot liq in0 in1 fees delta events postKey0 postKey1 first after
    selected req flag childCaller childRec childPacket childWorld spawn enough owed reserve width
    tracked layout covered zero code firstAt stage0 stage1 sites tariffs
  obtain ⟨out, keeps, countZero⟩ := Lp.pair_finishZeroRemovalFunded packet token paid
    notStatic depth siteGas apart member0 tokenMember pending pending0 ours admitted tokenOutside firstPays
    tokenPays rules hmgr hook req flag childCaller childRec childPacket childWorld spawn enough owed
    reserve width tracked layout covered zero code firstAt stage0 stage1 sites tariffs
  exact ⟨out, keeps.mono fun _ funded => funded.forgetFloors.forget, countZero⟩

end Blanc.V4

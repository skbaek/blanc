import Blanc.Chain.TransientRestored
import Blanc.Chain.TransientKept
import Blanc.Chain.StaticCallFacts
import Blanc.Chain.CodeHistoryRoute
import Blanc.Lift.CallBoundary

/-!
Concrete regression controls for transient cells, static propagation, direct
call provenance, frame-relative settlement, observable logs, and transaction
reset. The transaction controls use two independently signed legacy
transactions from the same sender with successive nonces; the first returned
state and block output are the exact inputs to the second.
-/

namespace Blanc.TransientSettlementRegression

open Jaune Blanc

private def addressA : Address := 0x0000000000000000000000000000000000000a01
private def addressB : Address := 0x0000000000000000000000000000000000000b02
private def delegateAddress : Address := 0x0000000000000000000000000000000000000d03
private def key : U256 := 1
private def otherKey : U256 := 2

private def emptyFrameState : Frame.State :=
  { machine := { stack := [], memory := .empty, gasLeft := 0, returnData := [] }
    world := ⟨.empty, .empty, .emptyWithCapacity⟩
    substate := { logs := [], refund := 0, selfDestructs := .emptyWithCapacity,
                  accessedAddresses := .emptyWithCapacity,
                  accessedStorageKeys := .emptyWithCapacity }
    trail := { createdAccounts := .emptyWithCapacity } }

private def dynamicCtx : CallContext :=
  { (default : CallContext) with recipient := addressA, depthLeft := 1020, isStatic := false }

private def staticCtx : CallContext := { dynamicCtx with isStatic := true }

private def cellPre : Frame.State :=
  emptyFrameState
    |>.setTransientValue addressA key 5
    |>.setTransientValue addressA otherKey 7
    |>.setTransientValue addressB key 9
    |>.withGasLeft 100000
    |>.withStack [key, 0]

private def cellClear : Except (ExceptionalHalt × Frame.State) Frame.State :=
  PlainOp.step ⟨0, dynamicCtx, cellPre⟩ .tstore

private def cellClearControl : Bool :=
  match cellClear with
  | .ok post =>
      post.transientValue addressA key == 0 &&
      post.transientValue addressA otherKey == 7 &&
      post.transientValue addressB key == 9
  | _ => false

private def tloadPre : Frame.State :=
  emptyFrameState
    |>.setTransientValue addressA key 42
    |>.withGasLeft 100000
    |>.withStack [key]

private def tloadControl : Bool :=
  match PlainOp.step ⟨0, dynamicCtx, tloadPre⟩ .tload with
  | .ok post => post.stack == [42] &&
      post.transientValue addressA key == tloadPre.transientValue addressA key &&
      post.transientValue addressB otherKey ==
        tloadPre.transientValue addressB otherKey
  | _ => false

private def writeInStaticPreservesWorld (pre : Frame.State) :
    Except (ExceptionalHalt × Frame.State) Frame.State → Bool
  | .error (.writeInStaticContext .none, post) =>
      post.storageValue addressA key == pre.storageValue addressA key &&
      post.transientValue addressA otherKey == pre.transientValue addressA otherKey
  | _ => false

private def isStackUnderflow : Except (ExceptionalHalt × Frame.State) Frame.State → Bool
  | .error (.stackUnderflow .none, _) => true
  | _ => false

private def isOutOfGas : Except (ExceptionalHalt × Frame.State) Frame.State → Bool
  | .error (.outOfGas .none, _) => true
  | _ => false

private def staticTstoreControl : Bool :=
  let pre := (emptyFrameState.setTransientValue addressA otherKey 19)
    |>.withGasLeft 100000
    |>.withStack [key, 5]
  writeInStaticPreservesWorld pre <| PlainOp.step ⟨0, staticCtx, pre⟩ .tstore

private def staticSstoreControl : Bool :=
  let pre := (emptyFrameState.setTransientValue addressA otherKey 23)
    |>.withGasLeft 100000
    |>.withStack [key, 5]
    |>.withState (State.setBalance .empty addressA 7)
  writeInStaticPreservesWorld pre <| PlainOp.step ⟨0, staticCtx, pre⟩ .sstore

private def staticTloadControl : Bool :=
  match PlainOp.step ⟨0, staticCtx,
      (emptyFrameState.setTransientValue addressA key 11
        |>.withGasLeft 100000
        |>.withStack [key])⟩ .tload with
  | .ok post => post.stack == [11]
  | _ => false

private def staticUnderstackControl : Bool :=
  isStackUnderflow <| PlainOp.step ⟨0, staticCtx, emptyFrameState⟩ .tstore

private def staticUndergasControl : Bool :=
  isOutOfGas <| PlainOp.step ⟨0, staticCtx,
    (emptyFrameState.withGasLeft 0).withStack [key, 5]⟩ .tstore

private def spawnedStatic : MessageOp.Outcome → Bool
  | .spawn frame _ => frame.message.context.isStatic
  | _ => false

private def staticCallPre : Frame.State :=
  emptyFrameState
    |>.withGasLeft 100000
    |>.withStack [50000, addressA.toU256, 0, 0, 0, 0, 0]

private def staticDelcallPre : Frame.State :=
  emptyFrameState
    |>.withGasLeft 100000
    |>.withStack [50000, addressA.toU256, 0, 0, 0, 0]

private def staticCallFamilyControls : Bool :=
  spawnedStatic (MessageOp.step staticCtx staticCallPre .call) &&
  spawnedStatic (MessageOp.step staticCtx staticCallPre .callcode) &&
  spawnedStatic (MessageOp.step staticCtx staticDelcallPre .delegatecall) &&
  spawnedStatic (MessageOp.step dynamicCtx staticDelcallPre .staticcall)

private def isWriteInStaticOutcome : MessageOp.Outcome → Bool
  | .done (.error (.writeInStaticContext .none, _)) => true
  | _ => false

private def staticCreateControl : Bool :=
  let createPre := (emptyFrameState.withGasLeft 100000).withStack [0, 0, 0]
  let create2Pre := (emptyFrameState.withGasLeft 100000).withStack [0, 0, 0, 0]
  isWriteInStaticOutcome (MessageOp.step staticCtx createPre .create) &&
  isWriteInStaticOutcome (MessageOp.step staticCtx create2Pre .create2)

private def directPre : Frame.State :=
  (emptyFrameState.setTransientValue addressA key 31)
    |>.withGasLeft 100000
    |>.withStack [50000, addressB.toU256, 0, 0, 0, 0, 0]

private def directCallControl : Bool :=
  match MessageOp.step dynamicCtx directPre .call with
  | .spawn frame _ =>
      let msg := frame.message
      let child := msg.context
      child.recipient == addressB &&
      msg.codeAddress == some addressB &&
      child.caller == addressA && child.value == 0 &&
      msg.transfersValue && child.isStatic == false &&
      frame.checkpoint.transientValue addressA key ==
        directPre.transientValue addressA key
  | _ => false

private def directStatcallPre : Frame.State :=
  (emptyFrameState.setTransientValue addressA key 37)
    |>.withGasLeft 100000
    |>.withStack [50000, addressB.toU256, 0, 0, 0, 0]

private def directStatcallControl : Bool :=
  match MessageOp.step dynamicCtx directStatcallPre .staticcall with
  | .spawn frame _ =>
      let msg := frame.message
      let child := msg.context
      child.recipient == addressB &&
      msg.codeAddress == some addressB &&
      child.caller == addressA && child.value == 0 &&
      msg.transfersValue && child.isStatic &&
      frame.checkpoint.transientValue addressA key ==
        directStatcallPre.transientValue addressA key
  | _ => false

/-- Actual CALLCODE and DELEGATECALL edges can have the same target and code
address as the current frame. Their opcode edge—not a field inequality—is what
keeps them distinct from the direct CALL/STATICCALL projections. -/
private def coincidentIndirectEdgesControl : Bool :=
  match MessageOp.step dynamicCtx staticCallPre .callcode,
      MessageOp.step dynamicCtx staticDelcallPre .delegatecall with
  | .spawn callcodeFrame _, .spawn delegateFrame _ =>
      callcodeFrame.message.context.recipient == addressA &&
      callcodeFrame.message.codeAddress == some addressA &&
      callcodeFrame.message.transfersValue &&
      delegateFrame.message.context.recipient == addressA &&
      delegateFrame.message.codeAddress == some addressA &&
      !delegateFrame.message.transfersValue
  | _, _ => false

private def delegationCode : ByteArray :=
  ByteArray.mk <| (eoaDelegationMarker ++ delegateAddress.toBytes).toArray

private def delegatedBody : ByteArray := ByteArray.mk #[0x00]

private def delegatedState : State :=
  State.setCode (State.setCode .empty addressB delegationCode)
    delegateAddress delegatedBody

private def delegatedPre : Frame.State :=
  directPre.withState delegatedState

private def delegatedCtx : CallContext :=
  { dynamicCtx with tx := { dynamicCtx.tx with originalState := delegatedState } }

private def delegatedDirectCallControl : Bool :=
  match MessageOp.step delegatedCtx delegatedPre .call with
  | .spawn frame _ =>
      let msg := frame.message
      let child := msg.context
      child.recipient == addressB &&
      -- EIP-7702: the storage owner stays the popped callee, while the code
      -- address is the account its designator names.
      msg.codeAddress == some delegateAddress &&
      child.recipient != msg.codeAddress.getD addressB &&
      child.code == delegatedBody && child.code != delegationCode
  | _ => false

private def sharedParent : Frame.State :=
  emptyFrameState
    |>.setTransientValue addressA key 42
    |>.setTransientValue addressB key 0
    |>.withGasLeft 100000

private def foreignMsg : Message :=
  callMessage dynamicCtx 10000 0 addressA addressB addressB
    true false [] ByteArray.empty false

private def reentryMsg : Message :=
  callMessage dynamicCtx 10000 0 addressB addressA addressA
    true false [] ByteArray.empty false

private def foreignFrame : Frame := ⟨foreignMsg, sharedParent⟩
private def reentryFrame : Frame := ⟨reentryMsg, sharedParent⟩

private def sameTransactionAddressIsolation : Bool :=
  match enter foreignFrame, enter reentryFrame with
  | .run foreign, .run reentry =>
      let foreignLoad := PlainOp.step
        { foreign with state := (foreign.state.withGasLeft 100000).withStack [key] } .tload
      let reentryLoad := PlainOp.step
        { reentry with state := (reentry.state.withGasLeft 100000).withStack [key] } .tload
      foreign.state.transientValue addressB key == 0 &&
      foreign.state.transientValue addressA key == 42 &&
      match foreignLoad, reentryLoad with
      | .ok foreignPost, .ok reentryPost =>
          foreignPost.stack == [0] && reentryPost.stack == [42]
      | _, _ => false
  | _, _ => false

private def resumedSharingControl : Bool :=
  match enter foreignFrame with
  | .run cr =>
      let childDone := cr.state.setTransientValue addressB otherKey 17
      match settle foreignFrame (.finished [] childDone) with
      | .ok settled =>
          match resumeCaller dynamicCtx.block.rules foreignFrame
              ⟨.call 0 0, false⟩ (.ok settled) with
          | .ok resumed =>
              resumed.transientValue addressA key == 42 &&
              resumed.transientValue addressB otherKey == 17
          | _ => false
      | _ => false
  | _ => false

private def rawLogRevertCode : ByteArray := ByteArray.mk #[
  0x60,0xaa,0x60,0x00,0x53,
  0x60,0x01,0x60,0x00,0xa0,
  0x60,0x00,0x60,0x00,0xfd]

private def rawRollbackKeepsLogs : Bool :=
  let entryState := State.setBalance .empty addressA 5
  let entryTra := TransientStorage.setStorageValue .empty addressA key 7
  let checkpoint := emptyFrameState
    |>.withWorld ⟨entryState, entryTra, .emptyWithCapacity⟩
    |>.withGasLeft 100000
  let msg := callMessage dynamicCtx 80000 0 addressA addressA addressA
    true false [] rawLogRevertCode false
  let frame : Frame := ⟨msg, checkpoint⟩
  match enter frame with
  | .run cr =>
      match Frame.run cr with
      | .ok raw =>
          match raw.state.logs, settle frame raw with
          | [log], .ok settled =>
              match resumeCaller dynamicCtx.block.rules frame
                  ⟨.call 0 0, false⟩ (.ok settled) with
              | .ok resumed =>
                  raw.failed && log.data == [0xaa] &&
                  settled.failed && resumed.logs.isEmpty &&
                  resumed.balance addressA == entryState.balance addressA &&
                  resumed.transientValue addressA key == 7
              | _ => false
          | _, _ => false
      | _ => false
  | _ => false

private def failedCode : ByteArray := ByteArray.mk #[
  0x60,0x37,0x60,0x04,0x5d,
  0x60,0x42,0x60,0x05,0x55,
  0x60,0x04,0x5c,0x60,0x05,0x54,
  0x60,0x00,0x60,0x00,0xa2,
  0x60,0x01,0x60,0x00,0x53,
  0x60,0x01,0x60,0x00,0xfd]

private def cleanLogCode : ByteArray := ByteArray.mk #[
  0x60,0x00,0x60,0x00,0xa0,0x00]

private def topLevelMessage (code : ByteArray) : Message :=
  { context := { (default : CallContext) with
      recipient := addressA, code := code, depthLeft := 1024 }
    kind := .call
    codeAddress := some addressA
    target := some addressA
    gas := 100000
    stateGasGrant := 0
    transfersValue := true
    disablePrecompiles := false }

private def topLevelInput (code : ByteArray)
    (world : World := ⟨.empty, .empty, .emptyWithCapacity⟩) : TopLevel.Input :=
  let msg := topLevelMessage code
  ⟨msg, msg.initialCheckpoint world .emptyWithCapacity .emptyWithCapacity
    .emptyWithCapacity .emptyWithCapacity, []⟩

private def runTopLevelRaw (input : TopLevel.Input) : Except Fault Frame.Exit :=
  let frame : Frame := ⟨input.message, input.checkpoint⟩
  match enterWith frame frame.checkpoint with
  | .run cr => Frame.run cr
  | .done _ => .error (.internal (.assertion .none))

private def parentLog : Log :=
  { address := addressA, topics := [], data := [0xbb] }

private def settlementParent : Frame.State :=
  let state := (State.setBalance .empty addressA 13).setStorageValue addressB 5 9
  (sharedParent.setTransientValue addressB 4 11)
    |>.withState state
    |>.withLogs [parentLog]
    |>.withGasLeft 100000

private def childFrame (code : ByteArray) : Frame :=
  ⟨callMessage dynamicCtx 80000 0 addressA addressB addressB
    true false [] code false, settlementParent⟩

private def runChild (frame : Frame) :
    Option (Frame.Exit × Frame.Result × Frame.State) :=
  match enter frame with
  | .run cr =>
      match Frame.run cr with
      | .ok raw =>
          match settle frame raw with
          | .ok settled =>
              match resumeCaller dynamicCtx.block.rules frame
                  ⟨.call 0 0, false⟩ (.ok settled) with
              | .ok resumed => some (raw, settled, resumed)
              | _ => none
          | _ => none
      | _ => none
  | _ => none

private def caughtChildSettlementControl : Bool :=
  let frame := childFrame failedCode
  match runChild frame with
  | some (raw, settled, resumed) =>
      raw.failed && raw.state.logs.length == 1 &&
      (match raw.state.logs with
        | [log] => log.topics == [0x42, 0x37]
        | _ => false) &&
      settled.failed && settled.output == [1] &&
      resumed.transientValue addressB 4 == 11 &&
      resumed.storageValue addressB 5 == 9 &&
      resumed.balance addressA == frame.checkpoint.balance addressA &&
      resumed.transientValue addressA key ==
        frame.checkpoint.transientValue addressA key &&
      resumed.logs.length == settlementParent.logs.length &&
      resumed.transientValue addressA key == 42 &&
      resumed.returnData == [1]
  | none => false

private def cleanChildSettlementControl : Bool :=
  let frame := childFrame cleanLogCode
  match runChild frame with
  | some (raw, settled, resumed) =>
      !raw.failed && raw.state.logs.length == 1 &&
      !settled.failed &&
      resumed.logs.length == settlementParent.logs.length + raw.state.logs.length &&
      resumed.balance addressA == raw.state.balance addressA &&
      resumed.transientValue addressA key == raw.state.transientValue addressA key
  | none => false

private def settledWorldOf (f : Frame) : Frame.Result → World
  | .success _ _ _ w _ _ => w
  | _ => f.checkpoint.world

private def outerRollbackControl : Bool :=
  let outerState := (State.setBalance .empty addressA 3).setStorageValue addressA 5 3
  let outerTra := TransientStorage.setStorageValue .empty addressA 4 6
  let input := topLevelInput failedCode ⟨outerState, outerTra, .emptyWithCapacity⟩
  match runTopLevelRaw input, TopLevel.run input with
  | .ok raw, .ok (.frame frame _ settled) =>
      let w := settledWorldOf frame settled
      let out := (TopLevel.Result.frame frame 0 settled).settlement input
      raw.failed && raw.state.logs.length == 1 &&
      settled.failed && out.error.isSome && out.logs.isEmpty &&
      w.state.balance addressA == outerState.balance addressA &&
      (w.transientStorage.getD addressA .empty).get 4 == 6 &&
      (w.state.get addressA).storage.get 5 == 3 &&
      (w.state.get addressA).storage.get 5 != settlementParent.storageValue addressB 5
  | _, _ => false

private def failedTopLevelControl : Bool :=
  let input := topLevelInput failedCode
  match runTopLevelRaw input, TopLevel.run input with
  | .ok raw, .ok res =>
      let out := res.settlement input
      raw.state.logs.length == 1 && raw.output == [1] && raw.failed &&
      out.logs.isEmpty && out.returnData == [1] && out.error.isSome
  | _, _ => false

private def cleanTopLevelControl : Bool :=
  let input := topLevelInput cleanLogCode
  match TopLevel.run input with
  | .ok res =>
      let out := res.settlement input
      out.error.isNone && out.logs.length == 1
  | _ => false

private def fatalResumeControl : Bool :=
  match resumeCaller dynamicCtx.block.rules (childFrame ByteArray.empty)
      ⟨.call 0 0, false⟩ (.error (.crypto (.invalidSignature .none))) with
  | .error (.error (.crypto (.invalidSignature .none))) => true
  | _ => false

private def internalFatalResumeControl : Bool :=
  match resumeCaller dynamicCtx.block.rules (childFrame ByteArray.empty)
      ⟨.call 0 0, false⟩ (.error (.internal (.assertion .none))) with
  | .error (.error (.internal (.assertion .none))) => true
  | _ => false

/-! ## Two actual accepted transactions -/

private def fromHex (s : String) : Bytes := (Hex.toBytes s).getD []

private def signed0 : Bytes := fromHex
  "f860800a83030d409400000000000000000000000000000000dead0001808026a0c110143e674a68273614d920180e28deef6f56ff58f3a033cfa10decab08cd95a0222d5d6b7c5419a1330d46d402c74368a134abc95a391a5f541ad59aa35f8052"

private def signed1 : Bytes := fromHex
  "f860010a83030d409400000000000000000000000000000000dead0001808025a009835eead9ef60d95947adcfa59e56cacee1dbfd9e7a152a4b2882ccb3ca26b9a05fb6ef64fa01db1a6cdfe9e4a34005a3272878501ce97d3b3cf89fb6bc6ddf6d"

private def decodeLegacy (bs : Bytes) : Option Transaction :=
  bs.toRlpItem?.bind fun item => item.toExceptTransaction.toOption

private def tx0 : Transaction := (decodeLegacy signed0).get (by native_decide)
private def tx1 : Transaction := (decodeLegacy signed1).get (by native_decide)
private def txSender : Address := 0xcd09f75e2bf2a4d11f3ab23f1389fcc1621c0cc2
private def txTarget : Address := 0x00000000000000000000000000000000dead0001

/-- Transaction one writes transient `42`, TLOADs it into persistent slot two,
and sets persistent flag zero. Transaction two follows the flag branch, first
TLOADs the same transient cell (freshly zero), clears slot two, and sets a
persistent marker. -/
private def resetProgram : ByteArray := ByteArray.mk #[
  0x60,0x00,0x54,0x60,0x17,0x57,
  0x60,0x2a,0x60,0x01,0x5d,0x60,0x01,0x5c,0x60,0x02,0x55,
  0x60,0x01,0x60,0x00,0x55,0x00,0x5b,
  0x60,0x01,0x5c,0x60,0x02,0x55,
  0x60,0x01,0x60,0x03,0x55,0x00]

private def transactionState : State :=
  State.set (State.set .empty txSender
    { Account.nil with balance := Nat.toU256 100000000 }) txTarget
    { Account.nil with nonce := 1, code := resetProgram }

private def txBlock : BlockContext :=
  { (default : BlockContext) with chainId := 1, gasLimit := 1000000 }

/-- The exact admission-and-preparation prefix of `Transaction.run`, retained
in the fixture so reset and receipt controls cannot substitute a freely built
empty transaction environment. -/
private def preparedTransactionFor
    (state : State) (bout : BlockOutput) (tx : Transaction) (index : Nat) :
    Except TransitionError Transaction.Prepared := do
  let admitted ← Transaction.admit txBlock state bout tx index
  Transaction.prepare txBlock state admitted tx

private def firstTransaction :=
  Transaction.run txBlock transactionState .init tx0 0

private def secondTransaction := firstTransaction >>= fun (res1, bout1) =>
  Transaction.run txBlock res1.state bout1 tx1 1

private def sequentialResetControl : Bool :=
  match preparedTransactionFor transactionState .init tx0 0, firstTransaction with
  | .ok prep1, .ok (res1, bout1) =>
    match runTopLevelRaw prep1.input,
        preparedTransactionFor res1.state bout1 tx1 1,
        secondTransaction with
    | .ok raw1, .ok prep2, .ok (res2, bout2) =>
      match runTopLevelRaw prep2.input with
      | .ok raw2 =>
          prep1.input.checkpoint.world.transientStorage.isEmpty &&
          raw1.state.transientValue txTarget key == 42 &&
          (res1.state.get txTarget).storage.get 2 == 42 &&
          (res1.state.get txTarget).storage.get 0 == 1 &&
          prep2.input.checkpoint.world.transientStorage.isEmpty &&
          raw2.state.transientValue txTarget key == 0 &&
          (res2.state.get txTarget).storage.get 2 == 0 &&
          (res2.state.get txTarget).storage.get 3 == 1 &&
          bout1.receiptKeys.length == 1 && bout2.receiptKeys.length == 2
      | _ => false
    | _, _, _ => false
  | _, _ => false

private def failedTransactionState : State :=
  State.setCode transactionState txTarget failedCode

private def failedInitialBout : BlockOutput :=
  { BlockOutput.init with blockLogs := [parentLog] }

private def sameLog (left right : Log) : Bool :=
  left.address == right.address && left.topics == right.topics &&
    left.data == right.data

private def sameLogs : List Log → List Log → Bool
  | [], [] => true
  | left :: ls, right :: rs => sameLog left right && sameLogs ls rs
  | _, _ => false

private def linkedFailedReceiptControl : Bool :=
  match preparedTransactionFor failedTransactionState failedInitialBout tx0 0,
      Transaction.run txBlock failedTransactionState failedInitialBout tx0 0 with
  | .ok prep, .ok (res, bout) =>
    match runTopLevelRaw prep.input with
    | .ok raw =>
        let out := res.messageResult.settlement res.entry
        raw.state.logs.length == 1 && raw.output == [1] && raw.failed &&
        out.logs.isEmpty && out.returnData == [1] && out.error.isSome &&
        sameLogs bout.blockLogs failedInitialBout.blockLogs &&
        bout.receiptKeys.length == 1 &&
        match Std.TreeMap.get? bout.receiptsTrie bout.receiptKeys[0]! with
        | some (_, receipt) => receipt.logs.isEmpty && !receipt.status
        | none => false
    | _ => false
  | _, _ => false

private def controls : List Bool := [
  cellClearControl,
  tloadControl,
  staticTstoreControl,
  staticSstoreControl,
  staticTloadControl,
  staticUnderstackControl,
  staticUndergasControl,
  staticCallFamilyControls,
  staticCreateControl,
  directCallControl,
  directStatcallControl,
  coincidentIndirectEdgesControl,
  delegatedDirectCallControl,
  sameTransactionAddressIsolation,
  resumedSharingControl,
  rawRollbackKeepsLogs,
  caughtChildSettlementControl,
  cleanChildSettlementControl,
  outerRollbackControl,
  failedTopLevelControl,
  cleanTopLevelControl,
  fatalResumeControl,
  internalFatalResumeControl,
  sequentialResetControl,
  linkedFailedReceiptControl]

private theorem concrete_controls : controls = List.replicate 25 true := by
  native_decide

/-- Lean-level positive manifest. Deleting any required common theorem makes
this fixture fail elaboration before the evaluator can run. -/
private theorem required_positive_controls : True := by
  let _spineProt := @Blanc.Chain.spine_protected
  let _restoredScoped := @Blanc.Chain.transient_restored_scoped
  let _restored := @Blanc.Chain.transient_restored
  let _rootRestores := @Blanc.Chain.root_restores
  let _tstore := @Blanc.Lift.step_tstore_world
  let _tload := @Blanc.Lift.step_tload
  let _sstore := @Blanc.Lift.step_sstore_world
  let _createNotStatic := @Blanc.Chain.create_spawn_not_static
  let _staticSpawnCall := @Blanc.Chain.static_spawn_call
  let _staticChildKeeps := @Blanc.Chain.static_child_keeps
  let _msgNextTrans := @Blanc.Chain.step_message_next_transient
  let _callDoneTrans := @Blanc.Chain.parentNext_callDone_transient
  let _delcallFields := @Blanc.Chain.delegatecall_spawn_fields
  let _directRoute := @Blanc.Chain.spawn_call_code_at_recipient
  let _runEndKept := @Blanc.Chain.run_endKept
  let _resumeCall := @Blanc.Lift.resume_call_result
  let _concrete := concrete_controls
  exact True.intro

#eval! controls

private theorem positive_deletion_witness : True := by
  let _ := concrete_controls
  let _ := required_positive_controls
  exact True.intro

-- ADDRESS-COORDINATE-MUTANT-CONTROL
-- KEY-COORDINATE-MUTANT-CONTROL
-- OPERAND-ORDER-MUTANT-CONTROL
-- WHOLE-MAP-CLEAR-MUTANT-CONTROL
-- STATIC-GUARD-MUTANT-CONTROL
-- STATIC-PRECEDENCE-MUTANT-CONTROL
-- FIELD-ONLY-DIRECT-CALL-MUTANT-CONTROL
-- CALLCODE-DIRECT-MUTANT-CONTROL
-- DELEGATECALL-DIRECT-MUTANT-CONTROL
-- STATIC-PARENT-MUTANT-CONTROL
-- STATIC-CREATE-MUTANT-CONTROL
-- DELEGATED-CODE-IDENTITY-MUTANT-CONTROL
-- CHILD-OUTER-ROLLBACK-MUTANT-CONTROL
-- RAW-LOG-CLEAR-MUTANT-CONTROL
-- CHILD-LOG-APPEND-MUTANT-CONTROL
-- FATAL-CAUGHT-MUTANT-CONTROL
-- TOP-LEVEL-LOG-LEAK-MUTANT-CONTROL
-- REVERT-DATA-ERASURE-MUTANT-CONTROL
-- UNLINKED-RECEIPT-MUTANT-CONTROL
-- UNRELATED-TRANSACTIONS-MUTANT-CONTROL
-- CROSS-TRANSACTION-INHERITANCE-MUTANT-CONTROL
-- PER-FRAME-CLEAR-MUTANT-CONTROL

end Blanc.TransientSettlementRegression

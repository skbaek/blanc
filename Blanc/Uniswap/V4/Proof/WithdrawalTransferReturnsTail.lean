import Blanc.Uniswap.V4.Proof.WithdrawalTransferReturns

/-! # Both withdrawal tails with bounded, delta-preserving payments -/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4
open Blanc.Lift.UniswapV4.PoolManager.GasModify (cw tget)
open Blanc.Lift.UniswapV4.PositionManager.GasToCall (managerWord)
open Blanc.Lift.UniswapV4.PositionManager.GasCallback
  (currencyDeltaKey takePairRecipient takePairCredit TakePairStage TakePairTransferWithPostedWorld)

/-- Site obligations for positive credits on the two takes. The first transfer
must leave the manager unlocked for a remaining credit. Each actual transfer
is tracked against the manager's accounting and obeys the bounded return
condition; neither transfer restricts the calls made by the recipient. -/
def Lp.TakeTransfersReturn (site : Frame.Running) (C : CallContext) (X : World) (low : U256)
    (q0 q1 g0 g1 d0 d1 : Nat) : Prop :=
  let currency0 := cw site.context 0x224
  let currency1 := cw site.context 0x244
  let key0 := currencyDeltaKey site.context currency0
  let key1 := currencyDeltaKey site.context currency1
  let posted0 := PoolManager.GasUnlock.takePostedWorld X managerWord.toAddress key0
  let posted1 := fun world =>
    PoolManager.GasUnlock.takePostedWorld world managerWord.toAddress key1
  (∀ cut take, Nonempty (Frame.Run.Prefix site cut) →
    cut.pc = 0x3f51 → step cut = .ok (.spawn take ⟨.call q0 0, false⟩ 0x3f52) →
    take.checkpoint.stack[1]? = some 0x413e → take.checkpoint.world = X →
    takePairCredit site.context X currency0 ≠ 0 →
    Lp.TakeReturnsWithin take (currency0.and addrMask) posted0 g0 d0 ∧
    Lp.TakeCountEvidence take (currency0.and addrMask) posted0 ∧
    Lp.TakeNested take (currency0.and addrMask) posted0
      (Lp.TransferLeavesUnlocked site.context posted0 currency1)) ∧
  (∀ cut take, Nonempty (Frame.Run.Prefix site cut) →
    cut.pc = 0x3f51 → step cut = .ok (.spawn take ⟨.call q1 0, false⟩ 0x3f52) →
    take.checkpoint.stack[1]? = some 0x2b5 → tget take.checkpoint.world C key1 = low →
    tget take.checkpoint.world C PoolManager.countSlotU256 = (if low = 0 then 0 else 1) →
    takePairCredit site.context take.checkpoint.world currency1 ≠ 0 →
    let posted := posted1 take.checkpoint.world
    posted.state.Protected manager ∧
    Lp.TakeReturnsWithin take (currency1.and addrMask) posted g1 d1 ∧
    Lp.TakeCountEvidence take (currency1.and addrMask) posted)

/-- The endpoint conditions read by the tail follow at each reached take. -/
theorem Lp.TakeTransfersReturn.posts {site : Frame.Running} {C : CallContext} {X : World}
    {low selected : U256} {q0 q1 g0 g1 d0 d1 : Nat}
    (h : Lp.TakeTransfersReturn site C X low q0 q1 g0 g1 d0 d1)
    (hrec : C.recipient = managerWord.toAddress)
    (stage1 : TakePairStage site.context X (cw site.context 0x244) selected)
    (keys : currencyDeltaKey site.context (cw site.context 0x244) ≠
      currencyDeltaKey site.context (cw site.context 0x224))
    (keyCount1 : currencyDeltaKey site.context (cw site.context 0x244) ≠
      PoolManager.countSlotU256)
    (flag0 : PoolManager.GasUnlock.unlockKey ≠
      currencyDeltaKey site.context (cw site.context 0x224))
    (token1 : (cw site.context 0x244).and addrMask ≠ 0)
    (contract1 : (X.state.get ((cw site.context 0x244).and addrMask).toAddress).code.size ≠ 0) :
    let currency0 := cw site.context 0x224
    let currency1 := cw site.context 0x244
    let key0 := currencyDeltaKey site.context currency0
    let key1 := currencyDeltaKey site.context currency1
    let count := fun world => tget world C PoolManager.countSlotU256
    let lowCredit := fun world => tget world C key1
    let posted0 := PoolManager.GasUnlock.takePostedWorld X managerWord.toAddress key0
    let posted1 := fun world =>
      PoolManager.GasUnlock.takePostedWorld world managerWord.toAddress key1
    (∀ cut take, Nonempty (Frame.Run.Prefix site cut) →
      cut.pc = 0x3f51 → step cut = .ok (.spawn take ⟨.call q0 0, false⟩ 0x3f52) →
      take.checkpoint.stack[1]? = some 0x413e → take.checkpoint.world = X →
      takePairCredit site.context X currency0 ≠ 0 →
      TakePairTransferWithPostedWorld take (currency0.and addrMask) posted0 g0 d0
        (fun world => TakePairStage site.context world currency1 selected ∧
          count world = count posted0 ∧ lowCredit world = lowCredit posted0)) ∧
    (∀ cut take, Nonempty (Frame.Run.Prefix site cut) →
      cut.pc = 0x3f51 → step cut = .ok (.spawn take ⟨.call q1 0, false⟩ 0x3f52) →
      take.checkpoint.stack[1]? = some 0x2b5 → lowCredit take.checkpoint.world = low →
      count take.checkpoint.world = (if low = 0 then 0 else 1) →
      takePairCredit site.context take.checkpoint.world currency1 ≠ 0 →
      TakePairTransferWithPostedWorld take (currency1.and addrMask)
        (posted1 take.checkpoint.world) g1 d1
        (fun world => count world = count (posted1 take.checkpoint.world))) := by
  intro currency0 currency1 key0 key1 count lowCredit posted0 posted1
  obtain ⟨take0, take1⟩ := h
  constructor
  · intro cut take path atCall spawned stack world credit
    obtain ⟨pays, books, lock⟩ := take0 cut take path atCall spawned stack world credit
    have stage := Lp.takePairStage_posted stage1 keys keyCount1 flag0
    exact pays.firstPost books hrec stage token1
      (by rw [takePostedWorld_state]; exact contract1) lock
  · intro cut take path atCall spawned stack lowWord countWord credit
    obtain ⟨prot, pays, evidence⟩ := take1 cut take path atCall spawned stack lowWord countWord credit
    have counted := pays.countPost evidence hrec prot
    obtain ⟨_, _, _, _, _, tracked⟩ := evidence
    exact Lp.takeTransfer_of_frames counted tracked fun _ result _ _ => result.post.1

/-- The ordinary withdrawal tail with payments that can call the manager. -/
theorem Lp.unnotifiedTakePairTail_of_returns {site : Frame.Running} {child : Frame} {after : World}
    {low : U256} {g0 g1 d0 d1 : Nat}
    (childRec : child.message.context.recipient = managerWord.toAddress)
    (stage0 : TakePairStage site.context after (cw site.context 0x224)
      (takePairRecipient site.context after (cw site.context 0x264)))
    (stage1 : TakePairStage site.context after (cw site.context 0x244)
      (takePairRecipient site.context after (cw site.context 0x264)))
    (keys : currencyDeltaKey site.context (cw site.context 0x244) ≠
      currencyDeltaKey site.context (cw site.context 0x224))
    (keyCount1 : currencyDeltaKey site.context (cw site.context 0x244) ≠
      PoolManager.countSlotU256)
    (flag0 : PoolManager.GasUnlock.unlockKey ≠
      currencyDeltaKey site.context (cw site.context 0x224))
    (token1 : (cw site.context 0x244).and addrMask ≠ 0)
    (contract1 :
      (after.state.get ((cw site.context 0x244).and addrMask).toAddress).code.size ≠ 0)
    (transfers : Lp.TakeTransfersReturn site child.message.context after low 0x2a0 0x2c0
      g0 g1 d0 d1) :
    Lp.UnnotifiedTakePairTail site child after low g0 g1 d0 d1 := by
  obtain ⟨post0, post1⟩ := transfers.posts childRec stage1 keys keyCount1 flag0 token1 contract1
  exact ⟨stage0, fun _ => stage1, post0, post1⟩

/-- The subscribed withdrawal tail uses the same payment lemmas in the
world returned by the subscription callback. -/
theorem Lp.notifiedTakePairTail_of_returns {site : Frame.Running} {child : Frame} {after : World}
    {low : U256} {g0 g1 gs d0 d1 ds : Nat}
    (childRec : child.message.context.recipient = managerWord.toAddress)
    (keys : currencyDeltaKey site.context (cw site.context 0x244) ≠
      currencyDeltaKey site.context (cw site.context 0x224))
    (keyCount1 : currencyDeltaKey site.context (cw site.context 0x244) ≠
      PoolManager.countSlotU256)
    (flag0 : PoolManager.GasUnlock.unlockKey ≠
      currencyDeltaKey site.context (cw site.context 0x224))
    (token1 : (cw site.context 0x244).and addrMask ≠ 0)
    (notified : ∀ cut subscriber, Nonempty (Frame.Run.Prefix site cut) →
      cut.pc = 0x3361 → step cut = .ok (.spawn subscriber ⟨.call 0 0, false⟩ 0x3362) →
      gs ≤ subscriber.message.gas →
      ds ≤ subscriber.message.context.depthLeft →
      subscriber.message.context.isStatic = false →
      ∃ running raw reply refund stateGas returned substate touches,
        enter subscriber = .run running ∧ Nonempty (Frame.Run running (.exit (.ok raw))) ∧
        settle subscriber raw = .ok (.success reply refund stateGas returned substate touches) ∧
        subscriber.message.gas ≤ refund + gs ∧
        tget returned child.message.context
            (currencyDeltaKey site.context (cw site.context 0x224)) =
          tget after child.message.context
            (currencyDeltaKey site.context (cw site.context 0x224)) ∧
        tget returned child.message.context
            (currencyDeltaKey site.context (cw site.context 0x244)) =
          tget after child.message.context
            (currencyDeltaKey site.context (cw site.context 0x244)) ∧
        tget returned child.message.context PoolManager.countSlotU256 =
          tget after child.message.context PoolManager.countSlotU256 ∧
        TakePairStage site.context returned (cw site.context 0x224)
          (takePairRecipient site.context returned (cw site.context 0x264)) ∧
        TakePairStage site.context returned (cw site.context 0x244)
          (takePairRecipient site.context returned (cw site.context 0x264)) ∧
        (returned.state.get ((cw site.context 0x244).and addrMask).toAddress).code.size ≠ 0 ∧
        Lp.TakeTransfersReturn site child.message.context returned low 0x340 0x360
          g0 g1 d0 d1) :
    Lp.NotifiedTakePairTail site child after low g0 g1 gs d0 d1 ds := by
  unfold Lp.NotifiedTakePairTail
  intro C currency0 currency1 key0 key1 highCredit lowCredit count cut subscriber path atCall
    spawned gasFloor depthFloor notStatic
  obtain ⟨running, raw, reply, refund, stateGas, returned, substate, touches, entered, run,
    settled, gasBack, high, lowKept, countKept, stage0, stage1, contract1, transfers⟩ :=
    notified cut subscriber path atCall spawned gasFloor depthFloor notStatic
  obtain ⟨post0, post1⟩ := transfers.posts childRec stage1 keys keyCount1 flag0 token1 contract1
  exact ⟨running, raw, reply, refund, stateGas, returned, substate, touches, entered, run,
    settled, gasBack, high, lowKept, countKept, stage0, fun _ => stage1, post0, post1⟩

end Blanc.V4

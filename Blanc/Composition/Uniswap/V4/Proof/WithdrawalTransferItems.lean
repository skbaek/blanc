import Blanc.Composition.Uniswap.V4.Proof.WithdrawalTransferPost
import Blanc.Lift.CallKeepSite

/-!
# A take's transfer, read from the call it lists

`Lp.TakeTransfersAvoid` (`WithdrawalTransferPost.lean`) asks of each take's transfer a fact about
the nested frame spawned at the transfer site, for every such site a prefix of the take reaches
(`Lp.TakeNested`). The take's call record gives instead one whole run of the take whose calls at
its own level are exactly one item, the transfer (`take_transferItem`). Runs are unique, so every
such site spawns the child whose item that is (`CallView.callItem_of_site`), and a fact about the
listed item is a fact about the nested frame.

* `Lp.TakeItem take R`: the take's run lists exactly one call, and its item satisfies `R`.
* `Lp.ItemAvoids a`: the item's callee is not `a`, and no call listed inside it that ran code and
  succeeded has callee `a`.
* `Lp.TakeItem.nested`, `Lp.TakeItem.avoids`, `Lp.TakeItem.avoidsCall`: the `Lp.TakeNested` forms.
* `Lp.TakeTransfersItems`, `Lp.TakeTransfersItems.avoid`: `Lp.TakeTransfersAvoid` with the frames
  premise in item form.
* `Lp.unnotifiedTakePairTail_of_items`, `Lp.notifiedTakePairTail_of_items`: the two tails.
-/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4
open Blanc.Lift.UniswapV4.PoolManager.GasModify (cw tget)
open Blanc.Lift.UniswapV4.PositionManager.GasToCall (managerWord)
open Blanc.Lift.UniswapV4.PositionManager.GasCallback
  (currencyDeltaKey takePairRecipient takePairCredit TakePairStage TakePairTransferWithPostedWorld)

/-- **A take's run lists one call, satisfying `R`**: for the run the take's code enters, some
whole run of it makes exactly one call at its own level, and that call's item satisfies `R`. -/
def Lp.TakeItem (take : Frame) (R : CallView.Call → List CallView.Item → Prop) : Prop :=
  ∀ running, enter take = .run running →
    ∃ E, ∃ t : Frame.Run running (.exit E), ∃ made inside after,
      CallView.calls (CallView.tried t) = [.call made inside after] ∧ R made inside

/-- One run of the take listing one call satisfying `R` gives `Lp.TakeItem`. -/
theorem Lp.TakeItem.of_run {take : Frame} {running : Frame.Running} {E : Except Fault Frame.Exit}
    {R : CallView.Call → List CallView.Item → Prop} (entered : enter take = .run running)
    (t : Frame.Run running (.exit E)) {made : CallView.Call} {inside : List CallView.Item}
    {after : World} (single : CallView.calls (CallView.tried t) = [.call made inside after])
    (holds : R made inside) : Lp.TakeItem take R := by
  intro running' entered'
  cases entered.symm.trans entered'
  exact ⟨E, t, made, inside, after, single, holds⟩

/-- **The listed call never runs code as `a`**: its callee is not `a`, and no call listed inside
it that ran code and succeeded has callee `a`. -/
def Lp.ItemAvoids (a : Address) (made : CallView.Call) (inside : List CallView.Item) : Prop :=
  made.message.context.recipient ≠ a ∧ NoCodeRunsAs a inside

/-- **The child of every transfer site is the listed call's**: with the take's one call listed,
each nested frame `Lp.TakeNested` binds has the item's message and the item is its own. -/
theorem Lp.TakeItem.nested {take : Frame} {currency : U256} {postedWorld : World}
    {R : CallView.Call → List CallView.Item → Prop} (h : Lp.TakeItem take R) :
    Lp.TakeNested take currency postedWorld fun nested =>
      ∃ made inside, made.message = nested.message ∧ CallItemOf nested made inside ∧
        R made inside := by
  intro running site nested entered ⟨path⟩ _ spawned _ _
  obtain ⟨E, t, made, inside, after, single, holds⟩ := h running entered
  obtain ⟨_, message, item⟩ := CallView.callItem_of_site t path spawned single
  exact ⟨made, inside, message, item, holds⟩

/-- A nested frame whose item avoids `a` never runs code as `a`. -/
theorem Lp.transferAvoids_of_item {a : Address} {nested : Frame} {made : CallView.Call}
    {inside : List CallView.Item} (message : made.message = nested.message)
    (item : CallItemOf nested made inside) (avoids : Lp.ItemAvoids a made inside) :
    Lp.TransferAvoids a nested :=
  ⟨message ▸ avoids.1, item.noCodeRunsAs avoids.2⟩

/-- **The frames premise of the second take, from its listed call.** -/
theorem Lp.TakeItem.avoids {take : Frame} {currency : U256} {postedWorld : World} {a : Address}
    (h : Lp.TakeItem take (Lp.ItemAvoids a)) :
    Lp.TakeNested take currency postedWorld (Lp.TransferAvoids a) := by
  intro running site nested entered path atCall spawned checkpoint spawn
  obtain ⟨made, inside, message, item, avoids⟩ :=
    Lp.TakeItem.nested h running site nested entered path atCall spawned checkpoint spawn
  exact Lp.transferAvoids_of_item message item avoids

/-- **The frames premise of the first take, from its listed call**, which is a plain call. -/
theorem Lp.TakeItem.avoidsCall {take : Frame} {currency : U256} {postedWorld : World}
    {a : Address}
    (h : Lp.TakeItem take fun made inside =>
      made.message.kind = .call ∧ Lp.ItemAvoids a made inside) :
    Lp.TakeNested take currency postedWorld fun nested =>
      Lp.TransferAvoids a nested ∧ nested.message.kind = .call := by
  intro running site nested entered path atCall spawned checkpoint spawn
  obtain ⟨made, inside, message, item, kind, avoids⟩ :=
    Lp.TakeItem.nested h running site nested entered path atCall spawned checkpoint spawn
  exact ⟨Lp.transferAvoids_of_item message item avoids, message ▸ kind⟩

/-- **A take's listed call, from its transfer item** (`take_transferItem`'s conclusion): the
transfer is a plain call, so the take's run lists one plain call that avoids `a` when the transfer's
callee (the recipient for the native currency, else the token) is not `a` and no call listed inside
the transfer's item that ran code and succeeded has callee `a`. -/
theorem Lp.takeItem_of_transferItem {f : Frame} {currency recipient amount : U256} {W : World}
    {P : World → Prop} {a : Address}
    (h : ∃ running out, enter f = .run running ∧
      ∃ t : Frame.Run running (.exit (.ok (.finished [] out))), ∃ made inside after,
        CallView.calls (CallView.tried t) = [.call made inside after] ∧
        PoolManager.GasUnlock.TakeTransferCall f.message.context currency recipient amount W
          made inside ∧
        P out.world)
    (notCallee : (if currency = 0 then recipient else currency).toAddress ≠ a)
    (quiet : ∀ made inside,
      PoolManager.GasUnlock.TakeTransferCall f.message.context currency recipient amount W
        made inside → NoCodeRunsAs a inside) :
    Lp.TakeItem f fun made inside =>
      made.message.kind = .call ∧ Lp.ItemAvoids a made inside := by
  obtain ⟨running, _, entered, t, made, inside, after, single, item, _⟩ := h
  refine Lp.TakeItem.of_run entered t single ⟨item.2.2.1, ?_, quiet made inside item⟩
  have callee := item.2.2.2.2
  by_cases native : currency = 0
  · rw [ite_eq_left native] at callee notCallee
    rw [callee.1]
    exact notCallee
  · rw [ite_eq_right native] at callee notCallee
    rw [callee.1]
    exact notCallee

/-- **What the two takes' transfers are asked, with the frames read from the takes' calls.** As
`Lp.TakeTransfersAvoid`, except that each take's frames premise is about the one call the take's
run lists (`Lp.TakeItem`): the first take's is a plain call, and each one's callee is not the
manager and no call listed inside it that ran code and succeeded has the manager as callee. -/
def Lp.TakeTransfersItems (site : Frame.Running) (C : CallContext) (X : World) (low : U256)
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
    TakePairTransferWithPostedWorld take (currency0.and addrMask) posted0 g0 d0 (fun _ => True) ∧
    Lp.TakeItem take fun made inside =>
      made.message.kind = .call ∧ Lp.ItemAvoids managerWord.toAddress made inside) ∧
  (∀ cut take, Nonempty (Frame.Run.Prefix site cut) →
    cut.pc = 0x3f51 → step cut = .ok (.spawn take ⟨.call q1 0, false⟩ 0x3f52) →
    take.checkpoint.stack[1]? = some 0x2b5 → tget take.checkpoint.world C key1 = low →
    tget take.checkpoint.world C PoolManager.countSlotU256 = (if low = 0 then 0 else 1) →
    takePairCredit site.context take.checkpoint.world currency1 ≠ 0 →
    take.checkpoint.world.state.Protected managerWord.toAddress ∧
    TakePairTransferWithPostedWorld take (currency1.and addrMask)
      (posted1 take.checkpoint.world) g1 d1 (fun _ => True) ∧
    Lp.TakeItem take (Lp.ItemAvoids managerWord.toAddress))

/-- The item-form premise gives the frames-form one. -/
theorem Lp.TakeTransfersItems.avoid {site : Frame.Running} {C : CallContext} {X : World}
    {low : U256} {q0 q1 g0 g1 d0 d1 : Nat}
    (h : Lp.TakeTransfersItems site C X low q0 q1 g0 g1 d0 d1) :
    Lp.TakeTransfersAvoid site C X low q0 q1 g0 g1 d0 d1 := by
  obtain ⟨take0, take1⟩ := h
  constructor
  · intro cut take path atCall spawned stack world credit
    obtain ⟨transfer, item⟩ := take0 cut take path atCall spawned stack world credit
    exact ⟨transfer, item.avoidsCall⟩
  · intro cut take path atCall spawned stack lowWord countWord credit
    obtain ⟨prot, transfer, item⟩ :=
      take1 cut take path atCall spawned stack lowWord countWord credit
    exact ⟨prot, transfer, item.avoids⟩

/-- **The withdrawal's TAKE_PAIR tail, from the transfers' own behaviour and the takes' listed
calls.** As `Lp.unnotifiedTakePairTail_of_avoids`, with each take's frames premise read from the
one call its run lists (`Lp.TakeTransfersItems`). -/
theorem Lp.unnotifiedTakePairTail_of_items {site : Frame.Running} {child : Frame} {after : World}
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
    (transfers : Lp.TakeTransfersItems site child.message.context after low 0x2a0 0x2c0
      g0 g1 d0 d1) :
    Lp.UnnotifiedTakePairTail site child after low g0 g1 d0 d1 :=
  Lp.unnotifiedTakePairTail_of_avoids childRec stage0 stage1 keys keyCount1 flag0 token1 contract1
    transfers.avoid

/-- **The notified tail, from the subscriber's call, the transfers' own behaviour and the takes'
listed calls.** As `Lp.notifiedTakePairTail_of_avoids`, with each take's frames premise read from
the one call its run lists (`Lp.TakeTransfersItems`). -/
theorem Lp.notifiedTakePairTail_of_items {site : Frame.Running} {child : Frame} {after : World}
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
        Lp.TakeTransfersItems site child.message.context returned low 0x340 0x360
          g0 g1 d0 d1) :
    Lp.NotifiedTakePairTail site child after low g0 g1 gs d0 d1 ds := by
  refine Lp.notifiedTakePairTail_of_avoids childRec keys keyCount1 flag0 token1 ?_
  intro cut subscriber path atCall spawned gasFloor depthFloor notStatic
  obtain ⟨running, raw, reply, refund, stateGas, returned, substate, touches, entered, run,
    settled, gasBack, high, lowKept, countKept, stage0, stage1, contract1, transfers⟩ :=
    notified cut subscriber path atCall spawned gasFloor depthFloor notStatic
  exact ⟨running, raw, reply, refund, stateGas, returned, substate, touches, entered, run,
    settled, gasBack, high, lowKept, countKept, stage0, stage1, contract1, transfers.avoid⟩

end Blanc.V4

import Blanc.Uniswap.V4.Proof.WithdrawalTransferItems
import Blanc.Uniswap.V4.Proof.WithdrawalDeltaCount
import Blanc.Uniswap.V4.Proof.OuterReturnLockRoot
import Blanc.Uniswap.V4.Headline.Withdrawal

/-! # From a recorded payment to the transfer made by a take -/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4
open Blanc.Lift.UniswapV4.PoolManager.GasUnlock (TakeTransferReturn TakeTransferSettles)
open Blanc.Lift.UniswapV4.PositionManager.GasCallback (TakePairTransferWithPostedWorld)

/-- The result and gas bound in the recorded payment are those of the actual
transfer frame. Entering that frame, including a native value transfer, keeps
the checkpoint's transient storage, where the manager records its deltas. -/
theorem Lp.transferReturn_of_returnsWithin {child : Frame} {c : Headline.CallMade}
    {gas : Nat} {out : Bytes} {world : World}
    (message : c.call.message = child.message)
    (item : CallItemOf child c.call c.inside)
    (returns : Headline.ReturnsWithin c gas out world) :
    ∃ result : TakeTransferReturn child
        (fun w => ∀ a cur, delta w a cur = delta child.checkpoint.world a cur),
      result.output = out ∧ result.world = world ∧ child.message.gas ≤ result.gas + gas := by
  obtain ⟨⟨gl, meter, sub, trail, returned, bound⟩, deltas⟩ := returns
  have settled : TakeTransferSettles child (.success out gl meter world sub trail) ∧
      c.call.start.transientStorage = child.checkpoint.world.transientStorage := by
    rcases item with ⟨_, done, start, _⟩ | ⟨_, running, raw, t, entered, start, res, _⟩
    · refine ⟨.inl (returned ▸ done), ?_⟩
      rw [start]
      unfold Frame.enteredWorld
      cases child.message.kind <;> rfl
    · obtain ⟨exit, hr, hs⟩ := Except.bind_eq_ok (res.symm.trans returned)
      subst raw
      exact ⟨.inr ⟨running, exit, entered, ⟨t⟩, hs⟩, start ▸ Proof.enterWith_transient entered⟩
  refine ⟨⟨out, gl, meter, world, sub, trail, settled.1, ?_⟩, rfl, rfl, message ▸ bound⟩
  intro a cur
  rw [deltas]
  unfold delta tload
  rw [settled.2]

/-- A successful token reply supplies the first word checked by the take. -/
private theorem takeReply_of_accepted {out : Bytes} (h : Lp.Accepted out) :
    out.length = 0 ∨ 32 ≤ out.length ∧ Bytes.toU256 (out.take 32) = 1 := by
  rcases h with rfl | ⟨size, word⟩
  · exact .inl rfl
  · refine .inr ⟨size, ?_⟩
    apply U256.toNat_inj
    rw [show (1 : U256).toNat = 1 by decide]
    simpa only [replyWord, Nat.mul_zero, List.drop_zero,
      List.take_append_of_le_length size] using word

/-- Bounded success and the optional token reply check on the recorded call. -/
def Lp.PaymentReturns (c : Headline.CallMade) (cur : U256) (gas depth : Nat) : Prop :=
  gas ≤ c.call.message.gas → depth ≤ c.call.message.context.depthLeft →
    c.call.message.context.isStatic = false →
    ∃ out world, Headline.ReturnsWithin c gas out world ∧
      (cur ≠ 0 → out.length < 2 ^ 256 ∧ Lp.Accepted out)

/-- Native payments need bounded success. No return-data word is examined. -/
theorem Lp.PaymentReturns.ether {c : Headline.CallMade} {r : Address} {amount : U256}
    {gas depth : Nat} (answers : Headline.EtherPaymentAnswers r gas depth c)
    (role : Headline.IsManagerCall (.payEther r amount) c.call) :
    Lp.PaymentReturns c 0 gas depth := by
  intro gasFloor depthFloor nonstatic
  obtain ⟨out, w, h⟩ := answers amount role gasFloor depthFloor nonstatic
  exact ⟨out, w, h, fun impossible => (impossible rfl).elim⟩

/-- Token payments consume the manager's funds at the recorded payment start.
The caller supplies the return-data width for this actual call's success. -/
theorem Lp.PaymentReturns.token {c : Headline.CallMade} {B : RuleBook} {r : Address}
    {amount cur : U256} {gas depth : Nat} (answers : Headline.TransferAnswers B r gas depth c)
    (role : Headline.IsManagerCall (.transfer B.token.addr r amount) c.call)
    (funds : amount.toNat ≤ B.token.balance c.call.start manager)
    (width : ∀ out w, Headline.ReturnsWithin c gas out w → out.length < 2 ^ 256) :
    Lp.PaymentReturns c cur gas depth := by
  intro gasFloor depthFloor _
  obtain ⟨out, w, h, ok, _⟩ := answers amount role gasFloor depthFloor funds
  exact ⟨out, w, h, fun _ => ⟨width out w h, ok⟩⟩


/-- Each transfer site reached by the take names its actual recorded payment.
This binds a prefix and the payment frame, without requiring the take to have
finished successfully. -/
def Lp.TakeReturnsWithin (take : Frame) (cur : U256) (posted : World) (gas depth : Nat) : Prop :=
  Lp.TakeNested take cur posted fun nested =>
    ∃ c : Headline.CallMade, c.call.message = nested.message ∧
      CallItemOf nested c.call c.inside ∧ Lp.PaymentReturns c cur gas depth

/-- A take whose run already lists the payment supplies the same site evidence. -/
theorem Lp.TakeItem.returnsWithin {take : Frame} {cur : U256} {posted : World} {gas depth : Nat}
    (h : Lp.TakeItem take fun made inside =>
      ∃ after, Lp.PaymentReturns ⟨made, inside, after⟩ cur gas depth) :
    Lp.TakeReturnsWithin take cur posted gas depth := by
  intro running site nested entered path atCall spawned checkpoint
  obtain ⟨made, inside, message, item, after, pays⟩ :=
    Lp.TakeItem.nested (currency := cur) (postedWorld := posted) h
      running site nested entered path atCall spawned checkpoint
  exact ⟨⟨made, inside, after⟩, message, item, pays⟩

/-- A take whose reached payment satisfies the published return premise
has a transfer witness that preserves every delta in the posted world. The
token byte-length bound is explicit because the walk checks RETURNDATASIZE. -/
theorem Lp.takeTransfer_of_returnsWithin {take : Frame} {cur : U256} {posted : World}
    {gas depth : Nat}
    (h : Lp.TakeReturnsWithin take cur posted gas depth) :
    TakePairTransferWithPostedWorld take cur posted gas depth
      (fun world => ∀ a c, delta world a c = delta posted a c) := by
  intro running site nested entered path atCall spawned checkpoint gasFloor depthFloor notStatic
  obtain ⟨c, message, item, pays⟩ := h running site nested entered path atCall spawned checkpoint
  rw [← message] at gasFloor depthFloor notStatic
  obtain ⟨out, world, returns, accepted⟩ := pays gasFloor depthFloor notStatic
  obtain ⟨result, output, _, bound⟩ := Lp.transferReturn_of_returnsWithin message item returns
  subst posted
  refine ⟨result, bound, fun token => ?_⟩
  rw [output]
  obtain ⟨width, word⟩ := accepted token
  exact ⟨width, takeReply_of_accepted word⟩

open Blanc.Lift.UniswapV4.PoolManager.GasModify (tget cw)
open Blanc.Lift.UniswapV4.PositionManager.GasToCall (managerWord)
open Blanc.Lift.UniswapV4.PositionManager.GasCallback
  (TakePairStage takePairCredit currencyDeltaKey takePair_debitSlot takePairRecipient)

/-- The take's raw credit word is unchanged for every currency, including
when its encoded argument has high bits that the bytecode masks out. -/
theorem Lp.takePairCredit_of_deltas {before after : World}
    (same : ∀ a c, delta after a c = delta before a c) (ctx : CallContext) (cur : U256) :
    takePairCredit ctx after cur = takePairCredit ctx before cur := by
  have key : currencyDeltaKey ctx cur =
      PoolManager.deltaSlotU256 ctx.recipient.toU256 (cur.and addrMask) :=
    (takePair_debitSlot ctx cur).symm
  rw [and_mask160, Proof.deltaSlotU256_eq] at key
  apply WordBits.U256.toInt_inj
  have eq := same ctx.recipient cur.toAddress
  unfold delta tload at eq
  rw [wrapI256_word, wrapI256_word] at eq
  simpa only [takePairCredit, key, managerWord_toAddress] using eq

/-- Reconstruct the next token's take stage after the first payment.
The delta premise gives its credit and code permanence gives both code
facts. The remaining protocol obligation is the unlocked flag. -/
private theorem takePairStage_of_returnedFrame {ctx : CallContext} {posted : World} {currency selected : U256}
    {nested : Frame} {P : World → Prop} (result : TakeTransferReturn nested P)
    (checkpoint : nested.checkpoint.world = posted)
    (safe : ∀ b, (posted.state.get b).code.size ≠ 0 →
      nested.message.kind = .call ∨ nested.message.context.recipient ≠ b)
    (stage : TakePairStage ctx posted currency selected)
    (token : currency.and addrMask ≠ 0)
    (code : (posted.state.get (currency.and addrMask).toAddress).code.size ≠ 0)
    (same : ∀ a c, delta result.world a c = delta posted a c)
    (unlocked : takePairCredit ctx posted currency ≠ 0 →
      (result.world.transientStorage.getD managerWord.toAddress .empty).get
        PoolManager.GasUnlock.unlockKey ≠ 0) :
    TakePairStage ctx result.world currency selected := by
  subst posted
  have installed : (nested.checkpoint.world.state.get managerWord.toAddress).code.size ≠ 0 := by
    rw [stage.installed, PoolManager.code_eq_managerCode]
    exact Proof.managerCode_size_ne
  have managerCode := Lp.takeTransferReturn_code result installed (safe _ installed)
  have tokenCode := Lp.takeTransferReturn_code result code (safe _ code)
  have credit := Lp.takePairCredit_of_deltas same ctx currency
  refine ⟨managerCode.trans stage.installed, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [credit]
    exact stage.nonnegative
  · rw [credit]
    exact stage.fits
  · rw [credit]
    exact stage.distinct
  · rw [credit]
    exact unlocked
  · intro nonzero
    rw [credit] at nonzero
    have ordinary := stage.ordinary nonzero
    split
    · rename_i native
      exact absurd native token
    · rename_i foreign
      rw [ite_eq_right foreign] at ordinary
      exact (congrArg getDelegatedCodeAddress tokenCode).trans ordinary
  · intro _ native
    exact absurd native token

/-- For a plain call, neither account can be the target of a creation. -/
theorem Lp.takePairStage_of_returns {ctx : CallContext} {posted : World} {currency selected : U256}
    {nested : Frame} {P : World → Prop} (result : TakeTransferReturn nested P)
    (checkpoint : nested.checkpoint.world = posted) (plain : nested.message.kind = .call)
    (stage : TakePairStage ctx posted currency selected)
    (token : currency.and addrMask ≠ 0)
    (code : (posted.state.get (currency.and addrMask).toAddress).code.size ≠ 0)
    (same : ∀ a c, delta result.world a c = delta posted a c)
    (unlocked : takePairCredit ctx posted currency ≠ 0 →
      (result.world.transientStorage.getD managerWord.toAddress .empty).get
        PoolManager.GasUnlock.unlockKey ≠ 0) :
    TakePairStage ctx result.world currency selected :=
  takePairStage_of_returnedFrame result checkpoint (fun _ _ => .inl plain) stage token code same unlocked

/-- A transfer that starts with the manager unlocked and settles successfully leaves it
unlocked, including when it called the manager during its execution. -/
theorem Lp.takeTransferReturn_unlocked {seeds listed : List Bytes} {nested : Frame} {P : World → Prop}
    (apart : Proof.PreApart (seeds ++ listed ++ constantPres))
    (result : TakeTransferReturn nested P) (prot : nested.checkpoint.world.state.Protected manager)
    (tracked : Lp.TransferTracked seeds nested) (initial : Unlocked nested.checkpoint.world) :
    Unlocked result.world := by
  rcases result.settled with done | ⟨running, raw, entered, ⟨run⟩, settled⟩
  · have kept := (enter_keeps manager nested prot tracked.1).2 _ _ _ _ _ _ done
    rwa [Unlocked, kept.tload_eq]
  · obtain ⟨facts, hashed⟩ := tracked.2 running raw run entered
    have entry := (enter_keeps manager nested prot tracked.1).1 running entered
    have atStart : Unlocked running.state.world := by rwa [Unlocked, entry.tload_eq]
    have finished := settle_success_rawFinished settled
    have atExit := (Headline.seededFrame_unlocked apart ⟨running, _, run⟩ facts finished hashed).2
      atStart raw rfl
    have kept := (settle_world settled).2 manager tracked.1
    rwa [Unlocked, kept.tload_eq]

private theorem unlocked_iff_takeFlag (w : World) : Unlocked w ↔
    (w.transientStorage.getD managerWord.toAddress .empty).get PoolManager.GasUnlock.unlockKey ≠ 0 := by
  rw [managerWord_toAddress, unlockKey_word, PoolManager.unlockedSlotU256_eq]
  unfold Unlocked tload
  exact not_congr ⟨fun h => U256.toNat_inj _ _ h, fun h => congrArg U256.toNat h⟩

/-- The accounting and frame evidence consumed by the count proof for one take. -/
def Lp.TakeCountEvidence (take : Frame) (cur : U256) (posted : World) : Prop :=
  ∃ (seeds listed : List Bytes) (G : Proof.Ghost), Proof.PreApart (seeds ++ listed ++ constantPres) ∧
    Proof.RelOn (seeds ++ listed) posted G ∧ Lp.TakeNested take cur posted (Lp.TransferTracked seeds)

/-- The count and all deltas at the transfer's posted checkpoint survive
the call. This uses the seeded frame induction even when the payment nests
another call to the manager. -/
theorem Lp.TakeReturnsWithin.countPost {take : Frame} {cur : U256} {posted : World}
    {g d : Nat} {C : CallContext} (pays : Lp.TakeReturnsWithin take cur posted g d)
    (evidence : Lp.TakeCountEvidence take cur posted)
    (recipient : C.recipient = managerWord.toAddress) (prot : posted.state.Protected manager) :
    TakePairTransferWithPostedWorld take cur posted g d (fun w =>
      tget w C PoolManager.countSlotU256 = tget posted C PoolManager.countSlotU256 ∧
      ∀ a c, delta w a c = delta posted a c) := by
  obtain ⟨seeds, listed, G, apart, books, tracked⟩ := evidence
  have h := Lp.take_count_post apart recipient prot books
    (Lp.takeTransfer_of_returnsWithin pays) tracked
  exact Lp.takeTransfer_of_frames h tracked fun _ result _ _ => ⟨result.post.1, result.post.2.2⟩

/-- After the first transfer, the next currency's stage, its credit word,
and the count word are ready for the second take. -/
theorem Lp.TakeReturnsWithin.firstPost {take : Frame} {cur other selected : U256}
    {ctx C : CallContext} {posted : World} {g d : Nat} (pays : Lp.TakeReturnsWithin take cur posted g d)
    (evidence : Lp.TakeCountEvidence take cur posted)
    (recipient : C.recipient = managerWord.toAddress)
    (stage : TakePairStage ctx posted other selected) (token : other.and addrMask ≠ 0)
    (code : (posted.state.get (other.and addrMask).toAddress).code.size ≠ 0) :
    TakePairTransferWithPostedWorld take cur posted g d (fun w =>
      TakePairStage ctx w other selected ∧
      tget w C PoolManager.countSlotU256 = tget posted C PoolManager.countSlotU256 ∧
      tget w C (currencyDeltaKey ctx other) = tget posted C (currencyDeltaKey ctx other)) := by
  have prot := Lp.manager_protected stage.installed
  rw [managerWord_toAddress] at prot
  have counted := pays.countPost evidence recipient prot
  obtain ⟨seeds, listed, _, apart, _, frames⟩ := evidence
  intro running site nested entered path atCall spawned checkpoint gasFloor depthFloor notStatic
  obtain ⟨result, gas, reply⟩ := counted running site nested entered path atCall spawned checkpoint
    gasFloor depthFloor notStatic
  have tracked := frames running site nested entered path atCall spawned checkpoint
  subst posted
  have safe (b : Address) (coded : (nested.checkpoint.world.state.get b).code.size ≠ 0) :=
    create_recipient_ne spawned (a := b) (by rwa [← ((spawn_checkpoint_accounts spawned).2 b).2.1])
  have nextStage := takePairStage_of_returnedFrame result rfl safe stage token code result.post.2 fun live =>
    (unlocked_iff_takeFlag _).mp (Lp.takeTransferReturn_unlocked apart result prot tracked
      ((unlocked_iff_takeFlag _).mpr (stage.unlocked live)))
  refine ⟨⟨result.output, result.gas, result.meter, result.world, result.sub, result.trail,
    result.settled, nextStage, result.post.1, ?_⟩, gas, reply⟩
  simpa only [tget, takePairCredit, recipient] using Lp.takePairCredit_of_deltas result.post.2 ctx other

end Blanc.V4

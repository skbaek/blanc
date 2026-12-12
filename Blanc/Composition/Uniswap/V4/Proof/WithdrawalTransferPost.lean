import Blanc.Composition.Uniswap.V4.Proof.WithdrawalBooksWords
import Blanc.Chain.TransientKeptCode

/-!
# What a take's transfer leaves of the manager's transient words

After the removal, the withdrawal's callback takes the two credits (TAKE_PAIR). Each `take` makes
one nested call, the transfer: to the token, or to the recipient for the native currency. The gas
walk (`Lp.UnnotifiedTakePairTail`, `WithdrawalModifyGas.lean`) asks of each transfer a
`TakeTransferReturn` whose world keeps three things of the manager: the count of open deltas, the
other currency's credit, and the next take's `TakePairStage`.

Those are words of the manager's own account, and transient storage is per account. So they
follow from a premise about frames alone, `Lp.TransferAvoids`: the transfer's callee is not the
manager, and no call its run lists at any depth that ran code and succeeded has the manager as
callee. `Blanc/Chain/TransientKept.lean` proves the general fact (`call_keeps`); this module
applies it. The stage also reads the second token's code (it must not be a delegation); a call
cannot change the code of an account that holds code (`call_keeps_code`), so that too is kept.

* `Lp.takeTransferReturn_kept`: the world a transfer returns keeps the manager's storage,
  transient storage, code and nonce from the transfer's checkpoint.
* `Lp.takeTransferReturn_code`: it keeps the code of any account that holds code.
* `Lp.takeTransfer_of_frames`: a transfer witness with any post-world predicate, upgraded by what
  the frames give.
* `Lp.takePairStage_posted`, `Lp.takePairStage_of_kept`: a take's stage survives another take's
  posting, and a world that keeps the manager.
* `Lp.take0_post`, `Lp.take1_post`: the two post-world predicates of the tail.
* `Lp.TakeTransfersAvoid.posts`: both conditions at once, from the two transfers' own behaviour
  (success, output word, gas returned) and the premise about frames.
* `Lp.unnotifiedTakePairTail_of_avoids`, `Lp.notifiedTakePairTail_of_avoids`: the two tails.

What stays a premise about the token or the recipient: that the transfer succeeds, its output
word, and the gas it returns. Nothing is asked of the world it returns.
-/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4
open Blanc.Lift.UniswapV4.PoolManager.GasModify
open Blanc.Lift.UniswapV4.PositionManager.GasToCall (managerWord)
open Blanc.Lift.UniswapV4.PositionManager.GasCallback
  (currencyDeltaKey takePairRecipient takePairCredit TakePairStage TakePairTransferWithPostedWorld)
open Blanc.Chain.CallView (did)

/-! ### The premise about frames -/

/-- **A nested call never runs code as `a`**: its callee is not `a`, and no call its run lists at
any depth that ran code and succeeded has callee `a`. -/
def Lp.TransferAvoids (a : Address) (nested : Frame) : Prop :=
  nested.message.context.recipient ≠ a ∧
    ∀ (running : Frame.Running) (raw : Frame.Exit) (t : Frame.Run running (.exit (.ok raw))),
      enter nested = .run running → NoCodeRunsAs a (did t)

/-- **A fact `F` of the transfer a take makes**, at the call the take's walk reaches on the
posted world, whose message is the take's transfer for the take's own call data
(`PoolManager.GasUnlock.TakeSpawn`): the binders are those of `TakePairTransferWithPostedWorld`. -/
def Lp.TakeNested (take : Frame) (currency : U256) (postedWorld : World) (F : Frame → Prop) :
    Prop :=
  ∀ running site nested, enter take = .run running →
    Nonempty (Frame.Run.Prefix running site) →
    site.pc = (if currency = 0 then 0x3222 else 0x3341) →
    step site = .ok (.spawn nested ⟨.call 0 (if currency = 0 then 0 else 32), false⟩
      (if currency = 0 then 0x3223 else 0x3342)) →
    nested.checkpoint.world = postedWorld → PoolManager.GasUnlock.TakeSpawn take currency nested.message →
    F nested

/-! ### The world a transfer returns -/

/-- **The world a take's transfer returns keeps `a`** from the transfer's checkpoint, when the
transfer never runs code as `a` and `a` is protected there. -/
theorem Lp.takeTransferReturn_kept {a : Address} {nested : Frame} {P : World → Prop}
    (result : PoolManager.GasUnlock.TakeTransferReturn nested P)
    (prot : nested.checkpoint.world.state.Protected a) (avoids : Lp.TransferAvoids a nested) :
    AccountKept a nested.checkpoint.world result.world := by
  rcases result.settled with done | ⟨running, raw, entered, ⟨t⟩, settled⟩
  · exact callDone_keeps prot avoids.1 done
  · exact call_keeps prot avoids.1 entered t (avoids.2 running raw t entered) settled

/-- **The world a take's transfer returns keeps the code of an account that holds code**, when
the transfer is not a creation at that account. No premise on who runs. -/
theorem Lp.takeTransferReturn_code {b : Address} {nested : Frame} {P : World → Prop}
    (result : PoolManager.GasUnlock.TakeTransferReturn nested P)
    (code : (nested.checkpoint.world.state.get b).code.size ≠ 0)
    (callee : nested.message.kind = .call ∨ nested.message.context.recipient ≠ b) :
    (result.world.state.get b).code = (nested.checkpoint.world.state.get b).code := by
  rcases result.settled with done | ⟨running, raw, entered, ⟨t⟩, settled⟩
  · exact callDone_keeps_code code callee done
  · exact call_keeps_code code callee entered t settled

/-- **A take's transfer witness, upgraded by what the frames give**: a witness whose post-world
predicate is `P` is one whose predicate is `Q`, when the transfer has the fact `F` and `Q` follows,
at the world any such transfer returns from the posted world. -/
theorem Lp.takeTransfer_of_frames {take : Frame} {currency : U256}
    {postedWorld : World} {gFloor dFloor : Nat} {P Q : World → Prop} {F : Frame → Prop}
    (transfer : TakePairTransferWithPostedWorld take currency postedWorld gFloor dFloor P)
    (frames : Lp.TakeNested take currency postedWorld F)
    (post : ∀ nested (result : PoolManager.GasUnlock.TakeTransferReturn nested P),
      nested.checkpoint.world = postedWorld → F nested → Q result.world) :
    TakePairTransferWithPostedWorld take currency postedWorld gFloor dFloor Q := by
  intro running site nested entered path atCall spawned checkpoint gasFloor depthFloor notStatic spawn
  obtain ⟨result, spendCap, accepted⟩ :=
    transfer running site nested entered path atCall spawned checkpoint gasFloor depthFloor notStatic spawn
  exact ⟨⟨result.output, result.gas, result.meter, result.world, result.sub, result.trail,
    result.settled, post nested result checkpoint
      (frames running site nested entered path atCall spawned checkpoint spawn)⟩, spendCap, accepted⟩

/-- **The world a take's transfer returns keeps `a` from the posted world**, when the transfer
never runs code as `a` and `a` is protected there. -/
theorem Lp.takeTransferReturn_keptPosted {a : Address} {nested : Frame} {P : World → Prop}
    {postedWorld : World} (result : PoolManager.GasUnlock.TakeTransferReturn nested P)
    (checkpoint : nested.checkpoint.world = postedWorld)
    (prot : postedWorld.state.Protected a) (avoids : Lp.TransferAvoids a nested) :
    AccountKept a postedWorld result.world := by
  subst checkpoint
  exact Lp.takeTransferReturn_kept result prot avoids

/-! ### Words of a kept account -/

/-- A transient word of a frame's account is the same in a world that keeps the account. -/
theorem tget_of_kept {a : Address} {w w' : World} (kept : AccountKept a w w') {C : CallContext}
    (hrec : C.recipient = a) (k : U256) : tget w' C k = tget w C k := by
  unfold tget
  rw [hrec, kept.transient]

/-- A storage word of a frame's account is the same in a world that keeps the account. -/
theorem sget_of_kept {a : Address} {w w' : World} (kept : AccountKept a w w') {C : CallContext}
    (hrec : C.recipient = a) (k : U256) : sget w' C k = sget w C k := by
  unfold sget
  rw [hrec, kept.storage]

/-- The manager, holding its code, is protected. -/
theorem Lp.manager_protected {W : World}
    (installed : (W.state.get managerWord.toAddress).code = PoolManager.code) :
    W.state.Protected managerWord.toAddress :=
  protected_of_code (by rw [installed, PoolManager.code_eq_managerCode]; exact Proof.managerCode_size_ne)

/-- A take's posting leaves every transient word of the account but the credit it clears and the
count. -/
theorem takePostedWorld_get (W : World) (a : Address) {key s : U256} (hk : s ≠ key)
    (hc : s ≠ PoolManager.countSlotU256) :
    ((PoolManager.GasUnlock.takePostedWorld W a key).transientStorage.getD a .empty).get s =
      (W.transientStorage.getD a .empty).get s := by
  unfold PoolManager.GasUnlock.takePostedWorld tstoreWorld
  dsimp only
  rw [getD_setStorageValue_other _ _ hc, getD_setStorageValue_other _ _ hk]

/-- A take's posting writes transient words only: the accounts are as before. -/
theorem takePostedWorld_state (W : World) (a : Address) (key : U256) :
    (PoolManager.GasUnlock.takePostedWorld W a key).state = W.state := by
  unfold PoolManager.GasUnlock.takePostedWorld tstoreWorld
  rfl

/-- An account protected before a take's posting is protected after it. -/
theorem takePostedWorld_protected {W : World} {a : Address} (b : Address) (key : U256)
    (prot : W.state.Protected a) :
    (PoolManager.GasUnlock.takePostedWorld W b key).state.Protected a := by
  rw [takePostedWorld_state]
  exact prot

/-! ### A take's stage -/

/-- **A take's stage survives another take's posting**: the posting writes the other credit and
the count, and no account. -/
theorem Lp.takePairStage_posted {ctx : CallContext} {W : World} {key currency selected : U256}
    (stage : TakePairStage ctx W currency selected)
    (apart : currencyDeltaKey ctx currency ≠ key)
    (notCount : currencyDeltaKey ctx currency ≠ PoolManager.countSlotU256)
    (flag : PoolManager.GasUnlock.unlockKey ≠ key) :
    TakePairStage ctx (PoolManager.GasUnlock.takePostedWorld W managerWord.toAddress key) currency
      selected := by
  have credit : takePairCredit ctx
      (PoolManager.GasUnlock.takePostedWorld W managerWord.toAddress key) currency =
      takePairCredit ctx W currency := takePostedWorld_get W _ apart notCount
  have unlock : ((PoolManager.GasUnlock.takePostedWorld W managerWord.toAddress
      key).transientStorage.getD managerWord.toAddress .empty).get PoolManager.GasUnlock.unlockKey =
      (W.transientStorage.getD managerWord.toAddress .empty).get PoolManager.GasUnlock.unlockKey :=
    takePostedWorld_get W _ flag (by decide +kernel)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [takePostedWorld_state]
    exact stage.installed
  · rw [credit]
    exact stage.nonnegative
  · rw [credit]
    exact stage.fits
  · rw [credit]
    exact stage.distinct
  · rw [credit, unlock]
    exact stage.unlocked
  · rw [credit, takePostedWorld_state]
    exact stage.ordinary
  · rw [credit, takePostedWorld_state]
    exact stage.funds

/-- **A token's take stage holds at a world that keeps the manager.** The stage's facts about the
manager's own words and code carry over; the token is not the native currency, so the manager's
balance is not asked; that the token's code is the same at the new world is the second
premise. -/
theorem Lp.takePairStage_of_kept {ctx : CallContext} {W W' : World} {currency selected : U256}
    (stage : TakePairStage ctx W currency selected)
    (kept : AccountKept managerWord.toAddress W W')
    (token : currency.and addrMask ≠ 0)
    (code : (W'.state.get (currency.and addrMask).toAddress).code =
      (W.state.get (currency.and addrMask).toAddress).code) :
    TakePairStage ctx W' currency selected := by
  have credit : takePairCredit ctx W' currency = takePairCredit ctx W currency := by
    unfold takePairCredit
    rw [kept.transient]
  refine ⟨kept.code.trans stage.installed, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [credit]
    exact stage.nonnegative
  · rw [credit]
    exact stage.fits
  · rw [credit]
    exact stage.distinct
  · rw [credit, kept.transient]
    exact stage.unlocked
  · intro nonzero foreign
    rw [credit] at nonzero
    exact (congrArg getDelegatedCodeAddress code).trans (stage.ordinary nonzero foreign)
  · intro _ native
    exact absurd native token

/-! ### The tail's two post-world predicates -/

/-- **The first take's transfer leaves the second take's stage, the count and the other credit.**
From any witness of the transfer, with the second token holding code, and the premise that the
transfer is a call that never runs code as the manager. -/
theorem Lp.take0_post {ctx C : CallContext} {X : World} {currency1 selected key0 currency : U256}
    {take : Frame} {g d : Nat} {P : World → Prop}
    (hrec : C.recipient = managerWord.toAddress)
    (stage1 : TakePairStage ctx X currency1 selected)
    (keys : currencyDeltaKey ctx currency1 ≠ key0)
    (keyCount1 : currencyDeltaKey ctx currency1 ≠ PoolManager.countSlotU256)
    (flag0 : PoolManager.GasUnlock.unlockKey ≠ key0)
    (token1 : currency1.and addrMask ≠ 0)
    (contract1 : (X.state.get (currency1.and addrMask).toAddress).code.size ≠ 0)
    (transfer : TakePairTransferWithPostedWorld take currency
      (PoolManager.GasUnlock.takePostedWorld X managerWord.toAddress key0) g d P)
    (frames : Lp.TakeNested take currency
      (PoolManager.GasUnlock.takePostedWorld X managerWord.toAddress key0)
      (fun nested => Lp.TransferAvoids managerWord.toAddress nested ∧
        nested.message.kind = .call)) :
    TakePairTransferWithPostedWorld take currency
      (PoolManager.GasUnlock.takePostedWorld X managerWord.toAddress key0) g d
      (fun world => TakePairStage ctx world currency1 selected ∧
        tget world C PoolManager.countSlotU256 =
          tget (PoolManager.GasUnlock.takePostedWorld X managerWord.toAddress key0) C
            PoolManager.countSlotU256 ∧
        tget world C (currencyDeltaKey ctx currency1) =
          tget (PoolManager.GasUnlock.takePostedWorld X managerWord.toAddress key0) C
            (currencyDeltaKey ctx currency1)) := by
  have posted := Lp.takePairStage_posted stage1 keys keyCount1 flag0
  refine Lp.takeTransfer_of_frames transfer frames fun nested result checkpoint fact => ?_
  have kept := Lp.takeTransferReturn_keptPosted result checkpoint
    (Lp.manager_protected posted.installed) fact.1
  have code := Lp.takeTransferReturn_code result (b := (currency1.and addrMask).toAddress)
    (by rw [checkpoint, takePostedWorld_state]; exact contract1) (.inl fact.2)
  rw [checkpoint] at code
  exact ⟨Lp.takePairStage_of_kept posted kept token1 code,
    tget_of_kept kept hrec _, tget_of_kept kept hrec _⟩

/-- **The second take's transfer leaves the count.** From any witness of the transfer, and the
premise that it never runs code as the manager. -/
theorem Lp.take1_post {C : CallContext} {posted : World} {currency : U256} {take : Frame}
    {g d : Nat} {P : World → Prop}
    (hrec : C.recipient = managerWord.toAddress)
    (prot : posted.state.Protected managerWord.toAddress)
    (transfer : TakePairTransferWithPostedWorld take currency posted g d P)
    (frames : Lp.TakeNested take currency posted (Lp.TransferAvoids managerWord.toAddress)) :
    TakePairTransferWithPostedWorld take currency posted g d
      (fun world => tget world C PoolManager.countSlotU256 =
        tget posted C PoolManager.countSlotU256) :=
  Lp.takeTransfer_of_frames transfer frames fun _ result checkpoint avoids =>
    tget_of_kept (Lp.takeTransferReturn_keptPosted result checkpoint prot avoids) hrec _

/-! ### The two tails -/

/-- **What the two takes' transfers are asked, once the frames are a premise.** At the world `X`
the takes start from, with `q0` and `q1` the takes' memory pointers:

* the first take's transfer (run when the first credit is not zero) succeeds with an accepted
  output word, returns its gas, and is a call that never runs code as the manager;
* the second take's transfer (run when the second credit is not zero) starts where the manager is
  protected, succeeds with an accepted output word, returns its gas, and never runs code as the
  manager.

Neither is asked anything about the world it returns. -/
def Lp.TakeTransfersAvoid (site : Frame.Running) (C : CallContext) (X : World) (low : U256)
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
    Lp.TakeNested take (currency0.and addrMask) posted0
      (fun nested => Lp.TransferAvoids managerWord.toAddress nested ∧
        nested.message.kind = .call)) ∧
  (∀ cut take, Nonempty (Frame.Run.Prefix site cut) →
    cut.pc = 0x3f51 → step cut = .ok (.spawn take ⟨.call q1 0, false⟩ 0x3f52) →
    take.checkpoint.stack[1]? = some 0x2b5 → tget take.checkpoint.world C key1 = low →
    tget take.checkpoint.world C PoolManager.countSlotU256 = (if low = 0 then 0 else 1) →
    takePairCredit site.context take.checkpoint.world currency1 ≠ 0 →
    take.checkpoint.world.state.Protected managerWord.toAddress ∧
    TakePairTransferWithPostedWorld take (currency1.and addrMask)
      (posted1 take.checkpoint.world) g1 d1 (fun _ => True) ∧
    Lp.TakeNested take (currency1.and addrMask) (posted1 take.checkpoint.world)
      (Lp.TransferAvoids managerWord.toAddress))

/-- **The two takes' transfers leave what the walk asks of the manager's transient words.** With
the second take's stage at the world the takes start from, the two credits' slots apart from each
other, from the count's and from the lock flag's, and the second currency a token that holds
code: the transfers of `Lp.TakeTransfersAvoid` return worlds that keep the count, the other credit and the second
take's stage. These are the two take conditions of the tails, word for word. -/
theorem Lp.TakeTransfersAvoid.posts {site : Frame.Running} {C : CallContext} {X : World}
    {low selected : U256} {q0 q1 g0 g1 d0 d1 : Nat}
    (h : Lp.TakeTransfersAvoid site C X low q0 q1 g0 g1 d0 d1)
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
    obtain ⟨transfer, frames⟩ := take0 cut take path atCall spawned stack world credit
    exact Lp.take0_post hrec stage1 keys keyCount1 flag0 token1 contract1 transfer frames
  · intro cut take path atCall spawned stack lowWord countWord credit
    obtain ⟨prot, transfer, avoids⟩ :=
      take1 cut take path atCall spawned stack lowWord countWord credit
    exact Lp.take1_post hrec (takePostedWorld_protected _ _ prot) transfer avoids

/-- **The withdrawal's TAKE_PAIR tail, from the transfers' own behaviour and the frames.** With
both takes' stages at the world the removal returns in, the two credits' slots apart from each
other, from the count's and from the lock flag's, and the second currency a token that holds
code: the tail holds when each take's transfer succeeds with an accepted output word, returns its
gas, and never runs code as the manager (`Lp.TakeTransfersAvoid`). The manager's count, the other credit and the
second take's stage are read off the manager's own transient words, which the transfers leave. -/
theorem Lp.unnotifiedTakePairTail_of_avoids {site : Frame.Running} {child : Frame} {after : World}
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
    (transfers : Lp.TakeTransfersAvoid site child.message.context after low 0x2a0 0x2c0
      g0 g1 d0 d1) :
    Lp.UnnotifiedTakePairTail site child after low g0 g1 d0 d1 := by
  obtain ⟨post0, post1⟩ := transfers.posts childRec stage1 keys keyCount1 flag0 token1 contract1
  exact ⟨stage0, fun _ => stage1, post0, post1⟩

/-- **The notified tail, from the subscriber's call, the transfers' own behaviour and the
frames.** The subscriber's notification is another nested call, and what the tail asks of the
world it returns stays a premise here, with both takes' stages there. The two takes' transfers
are asked as in `Lp.unnotifiedTakePairTail_of_avoids`. -/
theorem Lp.notifiedTakePairTail_of_avoids {site : Frame.Running} {child : Frame} {after : World}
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
        Lp.TakeTransfersAvoid site child.message.context returned low 0x340 0x360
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

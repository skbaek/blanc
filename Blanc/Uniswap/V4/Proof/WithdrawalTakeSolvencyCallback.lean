import Blanc.Uniswap.V4.Proof.WithdrawalTakeSolvencyPair

/-! # The ETH and token withdrawal callback through both takes -/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4 Headline
open PositionManager.GasCallback
open PositionManager.GasToCall (managerWord)
open PoolManager.GasModify (cw tget)
open PoolManager.GasUnlock (takePostedWorld)

/-- The actual frames and payment records at the two positive-credit TAKE_PAIR sites. -/
structure Lp.EtherTokenPaymentSites (root : CallMade) (site : Frame.Running) (p : Nat)
    (before : World) (seeds : List Bytes) (B : RuleBook) (r : Address) : Prop where
  ether :
    let ctx := site.context
    let first := cw ctx 0x224
    let posted := takePostedWorld before managerWord.toAddress (currencyDeltaKey ctx first)
    ∀ cut take, Nonempty (Frame.Run.Prefix site cut) → cut.pc = 0x3f51 →
      step cut = .ok (.spawn take ⟨.call (p + 32) 0, false⟩ 0x3f52) →
      take.checkpoint.stack[1]? = some 0x413e → take.checkpoint.world = before →
      takePairCredit ctx before first ≠ 0 →
      Lp.TakeNested take 0 posted (Lp.TransferTracked seeds) ∧
      Lp.TakeNested take 0 posted (fun child => ∃ c, Lp.ReachedPayment root child c ∧
        IsManagerCall (.payEther r (takePairCredit ctx before first)) c.call)
  token :
    let ctx := site.context
    let other := cw ctx 0x244
    ∀ cut take, Nonempty (Frame.Run.Prefix site cut) → cut.pc = 0x3f51 →
      step cut = .ok (.spawn take ⟨.call (p + 64) 0, false⟩ 0x3f52) →
      take.checkpoint.stack[1]? = some 0x2b5 → takePairCredit ctx take.checkpoint.world other ≠ 0 →
      let posted := takePostedWorld take.checkpoint.world managerWord.toAddress (currencyDeltaKey ctx other)
      Lp.TakeNested take (other.and addrMask) posted (Lp.TransferTracked seeds) ∧
      Lp.TakeNested take (other.and addrMask) posted (fun child => ∃ c, Lp.ReachedPayment root child c ∧
        IsManagerCall (.transfer B.token.addr r (takePairCredit ctx take.checkpoint.world other)) c.call)

/-- **A take's transfer keeps `carry`**: from a checkpoint world where `carry` holds, every world
the transfer frame settles in successfully has `carry`. This is the per-child premise of the payout's
carry: the frame is the take's nested call (to the recipient or the token), entered at the site
`Lp.TakeNested` names, on the posted world. -/
def Lp.TransferKeeps (carry : World → Prop) (nested : Frame) : Prop :=
  carry nested.checkpoint.world → ∀ output gas meter w sub trail,
    PoolManager.GasUnlock.TakeTransferSettles nested (.success output gas meter w sub trail) → carry w

/-- The two transfers of the two positive-credit TAKE_PAIR takes keep `carry`: at the same sites
as `Lp.EtherTokenPaymentSites`, each take's nested call keeps it (`Lp.TransferKeeps`). -/
structure Lp.EtherTokenKeepSites (site : Frame.Running) (p : Nat) (before : World)
    (carry : World → Prop) : Prop where
  ether :
    let ctx := site.context
    let first := cw ctx 0x224
    let posted := takePostedWorld before managerWord.toAddress (currencyDeltaKey ctx first)
    ∀ cut take, Nonempty (Frame.Run.Prefix site cut) → cut.pc = 0x3f51 →
      step cut = .ok (.spawn take ⟨.call (p + 32) 0, false⟩ 0x3f52) →
      take.checkpoint.stack[1]? = some 0x413e → take.checkpoint.world = before →
      takePairCredit ctx before first ≠ 0 →
      Lp.TakeNested take 0 posted (Lp.TransferKeeps carry)
  token :
    let ctx := site.context
    let other := cw ctx 0x244
    ∀ cut take, Nonempty (Frame.Run.Prefix site cut) → cut.pc = 0x3f51 →
      step cut = .ok (.spawn take ⟨.call (p + 64) 0, false⟩ 0x3f52) →
      take.checkpoint.stack[1]? = some 0x2b5 → takePairCredit ctx take.checkpoint.world other ≠ 0 →
      let posted := takePostedWorld take.checkpoint.world managerWord.toAddress (currencyDeltaKey ctx other)
      Lp.TakeNested take (other.and addrMask) posted (Lp.TransferKeeps carry)

/-- Every transfer keeps `True`. -/
theorem Lp.EtherTokenKeepSites.trivial (site : Frame.Running) (p : Nat) (before : World) :
    Lp.EtherTokenKeepSites site p before (fun _ => True) := by
  refine ⟨?_, ?_⟩ <;> (intros; unfold Lp.TakeNested Lp.TransferKeeps; intros; trivial)

/-- From the decoded TAKE_PAIR, the native and token payout rules fund the
two arms and the callback returns with the manager's open-delta count zero.
The token's coverage is supplied once, before either payment. -/
theorem Lp.etherToken_finishTakePairKept (query : QueryObservation) {root : CallMade}
    {site : Frame.Running} {C : CallContext} {before : World} {v : Vals}
    {prior : List (CallView.Call → List CallView.Item → Prop)} {m : Memory}
    {G cost p g0 g1 d0 d1 : Nat} {high low : U256} {r : Address} {B : RuleBook}
    {seeds listed : List Bytes} {U : Int} {K : Nat} {carry : World → Prop}
    (req : Req site.context v)
    (reached : ReachKeeps site (CallView.CallsAre · prior) fun q =>
      q.pc = 0x379e ∧ q.context = site.context ∧ Sh before q.state ((callRest v).drop 11) m G cost)
    (notStatic : site.context.isStatic = false) (depth : 2 + max d0 d1 ≤ site.context.depthLeft)
    (size : m.size = 992) (free : m.wordAt 0x40 = p.toU256) (pointer : p = 0x280 ∨ p = 0x320)
    (budget : cost + 650 + takePairBodyGas g0 g1 ≤ G) (width : G < 2 ^ 256)
    (siteGas : site.state.machine.gasMeasure < 2 ^ 63)
    (managerCtx : C.recipient = managerWord.toAddress) (fits : totalEther before.state < 2 ^ 256)
    (apart : Proof.PreApart (seeds ++ listed ++ constantPres))
    (nativeMember : deltaPre site.context.recipient 0 ∈ seeds ++ listed)
    (tokenMember : deltaPre site.context.recipient B.token.addr ∈ seeds ++ listed)
    (covered : TokenState (seeds ++ listed) B.token U before K) (pending : 0 ≤ U)
    (zero : ∀ spender, B.allowance before manager spender = 0)
    (ours : Lp.Ours root.call.message.context) (admitted : Lp.Admits r)
    (tokenOutside : ∀ context : CallContext, context.recipient = B.token.addr → ¬ Lp.Ours context)
    (nativePays : EtherPaysOut r g0 d0 root.attempt) (tokenPays : TokenPaysOut B r g1 d1 root.attempt)
    (rules : KeepsRulesInside B root.attempt)
    (posted : ∀ w key, carry w → carry (takePostedWorld w managerWord.toAddress key)) :
    let ctx := site.context
    let first := cw ctx 0x224
    let other := cw ctx 0x244
    let selected := takePairRecipient ctx before (cw ctx 0x264)
    let key0 := currencyDeltaKey ctx first
    let key1 := currencyDeltaKey ctx other
    first.and addrMask = 0 → other.toAddress = B.token.addr → B.token.addr ≠ 0 →
    (before.state.get (other.and addrMask).toAddress).code.size ≠ 0 →
    tget before C key0 = high → tget before C key1 = low →
    tget before C PoolManager.countSlotU256 = (if high = 0 then 0 else 1) + (if low = 0 then 0 else 1) →
    TakePairStage ctx before first selected → TakePairStage ctx before other selected →
    Lp.EtherTokenPaymentSites root site p before seeds B r → Lp.EtherTokenKeepSites site p before carry →
    ∃ out W1, RunKeeps site (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
      (CallView.CallsAre · (prior ++ takePairObservedCalls query ctx first other selected high low before W1
        (some (g0, d0)) (some (g1, d1)))) ∧
      TokenState (seeds ++ listed) B.token U W1 K ∧ deltaCount W1 ≤ 1 ∧
      (out.world.transientStorage.getD managerWord.toAddress .empty).get PoolManager.countSlotU256 = 0 ∧
      (carry before → carry out.world) := by
  intro ctx first other selected key0 key1 native addr nonzeroToken code
    highRead lowRead count stage0 stage1 sites keeps
  let posted0 := takePostedWorld before managerWord.toAddress key0
  let posted1 := fun w => takePostedWorld w managerWord.toAddress key1
  have keyWord (raw : U256) : currencyDeltaKey ctx raw =
      Nat.toU256 (hashSlot (deltaPre ctx.recipient raw.toAddress) 0) := by
    have hk : currencyDeltaKey ctx raw = PoolManager.deltaSlotU256 ctx.recipient.toU256 (raw.and addrMask) :=
      (takePair_debitSlot ctx raw).symm
    rw [hk, and_mask160, Proof.deltaSlotU256_eq]
  have nativeAddr : first.toAddress = 0 := Address.toU256_inj ((and_mask160 first).symm.trans native)
  have tag : other.and addrMask ≠ 0 := by
    rw [and_mask160, addr]
    exact fun h => nonzeroToken (Address.toU256_inj h)
  have key0Eq : key0 = Nat.toU256 (hashSlot (deltaPre ctx.recipient 0) 0) := by rw [show key0 = currencyDeltaKey ctx first from rfl, keyWord, nativeAddr]
  have key1Eq : key1 = Nat.toU256 (hashSlot (deltaPre ctx.recipient B.token.addr) 0) := by rw [show key1 = currencyDeltaKey ctx other from rfl, keyWord, addr]
  obtain ⟨keys, notCount0, notCount1⟩ := Lp.takeKeys_apart apart nativeMember tokenMember nonzeroToken.symm
  rw [← key0Eq, ← key1Eq] at keys
  rw [← key0Eq] at notCount0
  rw [← key1Eq] at notCount1
  have flag := (deltaWord_ne_constants apart nativeMember).2.symm
  rw [← key0Eq] at flag
  let inner := fun w => ((TokenState (seeds ++ listed) B.token U w K ∧
    ∀ spender, B.allowance w manager spender = 0) ∧ w.state.Protected manager) ∧
    (carry before → carry w)
  have protectedAt {w : World} (installed : (w.state.get managerWord.toAddress).code = PoolManager.code) :
      w.state.Protected manager := by
    rw [← managerWord_toAddress]
    exact Lp.manager_protected installed
  have finish := takePair_finishFromPrefix_countZeroFinalWithQueries query true (carry := inner)
    (final := fun w => carry before → carry w) req reached notStatic depth
    size free pointer budget width managerCtx (key0 := key0) (key1 := key1) rfl rfl keys
    notCount0 notCount1 highRead lowRead count (fun _ h => h.2) stage0
    (fun _ => ⟨⟨⟨⟨covered, zero⟩, protectedAt stage0.installed⟩, id⟩, stage1⟩)
  suffices witnessed : ∃ out W1, RunKeeps site
      (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
      (CallView.CallsAre · (prior ++ takePairObservedCalls query ctx first other selected high low before W1
        (some (g0, d0)) (some (g1, d1)))) ∧
      inner W1 ∧ tget W1 C PoolManager.countSlotU256 = (if low = 0 then 0 else 1) ∧
      (out.world.transientStorage.getD managerWord.toAddress .empty).get PoolManager.countSlotU256 = 0 ∧
      (carry before → carry out.world) by
    obtain ⟨out, W1, run, carried, openCount, zeroCount, kept⟩ := witnessed
    refine ⟨out, W1, run, carried.1.1.1, ?_, zeroCount, kept⟩
    unfold tget at openCount
    rw [managerCtx, managerWord_toAddress, PoolManager.countSlotU256_eq] at openCount
    by_cases empty : low = 0
    · rw [ite_eq_left empty] at openCount
      exact (congrArg U256.toNat openCount).le.trans (Nat.zero_le 1)
    · rw [ite_eq_right empty] at openCount
      exact (congrArg U256.toNat openCount).le
  apply finish
  · intro cut take path pc spawn stack world live
    obtain ⟨track, payments⟩ := sites.ether cut take path pc spawn stack world live
    have stage := Lp.takePairStage_posted stage1 keys.symm notCount1 flag
    have firstPost := Lp.firstEtherTake_countPost managerCtx native stage0 live nonzeroToken tag apart nativeMember
      fits admitted ours nativePays rules zero covered stage (by rw [takePostedWorld_state]; exact code)
      track payments
    change TakePairTransferWithPostedWorld take (first.and addrMask) posted0 g0 d0 _
    rw [native]
    refine Lp.takeTransfer_of_frames firstPost (keeps.ether cut take path pc spawn stack world live)
      fun nested result checkpoint kept => ?_
    refine ⟨⟨⟨result.post.1, protectedAt result.post.2.1.installed⟩, fun start => ?_⟩, result.post.2⟩
    exact kept (by rw [checkpoint]; exact posted _ _ start) _ _ _ _ _ _ result.settled
  · intro cut take path pc spawn stack credit openCount h
    obtain ⟨⟨carried, carriedFrom⟩, live⟩ := h
    obtain ⟨track, payments⟩ := sites.token cut take path pc spawn stack live
    obtain ⟨prefixPath⟩ := path
    have siteFork := Frame.Run.prefix_induction (P := fun q => q.context.block.rules.stateGas = none)
      (fun _ h => h) (fun _ _ _ h => h) prefixPath req.fork.noStateGas
    obtain ⟨_, message⟩ := step_spawn_message spawn
    have childFork : take.message.context.block.rules.stateGas = none := by
      rwa [(MessageOp.step_spawn_context message).1]
    have grant := (step_gasBound cut _ spawn).1
    have below := prefixPath.gasMeasure_le.trans_lt siteGas
    have smallGrant : take.message.gas < 2 ^ 63 := by omega
    have rawCredit : takePairCredit ctx before other = low := by
      simpa only [tget, managerCtx, takePairCredit] using lowRead
    have nowCredit : takePairCredit ctx take.checkpoint.world other = low := by
      simpa only [tget, managerCtx, takePairCredit] using credit
    have small := stage1.fits (fun hz => live (nowCredit.trans (rawCredit.symm.trans hz)))
    rw [rawCredit] at small
    have protectedManager : (posted1 take.checkpoint.world).state.Protected manager := by
      change (takePostedWorld _ _ _).state.Protected manager
      rw [takePostedWorld_state]
      exact carried.2
    refine Lp.takeTransfer_of_frames (Lp.secondTokenTake_countPost managerCtx apart carried.1.1 pending credit
      openCount tokenMember addr small live ours tokenOutside tokenPays childFork smallGrant payments track
      protectedManager) (keeps.token cut take ⟨prefixPath⟩ pc spawn stack live) fun nested result checkpoint kept => ?_
    refine ⟨fun start => ?_, result.post⟩
    exact kept (by rw [checkpoint]; exact posted _ _ (carriedFrom start)) _ _ _ _ _ _ result.settled

/-- `Lp.etherToken_finishTakePairKept` with no carry. -/
theorem Lp.etherToken_finishTakePair (query : QueryObservation) {root : CallMade}
    {site : Frame.Running} {C : CallContext} {before : World} {v : Vals}
    {prior : List (CallView.Call → List CallView.Item → Prop)} {m : Memory}
    {G cost p g0 g1 d0 d1 : Nat} {high low : U256} {r : Address} {B : RuleBook}
    {seeds listed : List Bytes} {U : Int} {K : Nat}
    (req : Req site.context v)
    (reached : ReachKeeps site (CallView.CallsAre · prior) fun q =>
      q.pc = 0x379e ∧ q.context = site.context ∧ Sh before q.state ((callRest v).drop 11) m G cost)
    (notStatic : site.context.isStatic = false) (depth : 2 + max d0 d1 ≤ site.context.depthLeft)
    (size : m.size = 992) (free : m.wordAt 0x40 = p.toU256) (pointer : p = 0x280 ∨ p = 0x320)
    (budget : cost + 650 + takePairBodyGas g0 g1 ≤ G) (width : G < 2 ^ 256)
    (siteGas : site.state.machine.gasMeasure < 2 ^ 63)
    (managerCtx : C.recipient = managerWord.toAddress) (fits : totalEther before.state < 2 ^ 256)
    (apart : Proof.PreApart (seeds ++ listed ++ constantPres))
    (nativeMember : deltaPre site.context.recipient 0 ∈ seeds ++ listed)
    (tokenMember : deltaPre site.context.recipient B.token.addr ∈ seeds ++ listed)
    (covered : TokenState (seeds ++ listed) B.token U before K) (pending : 0 ≤ U)
    (zero : ∀ spender, B.allowance before manager spender = 0)
    (ours : Lp.Ours root.call.message.context) (admitted : Lp.Admits r)
    (tokenOutside : ∀ context : CallContext, context.recipient = B.token.addr → ¬ Lp.Ours context)
    (nativePays : EtherPaysOut r g0 d0 root.attempt) (tokenPays : TokenPaysOut B r g1 d1 root.attempt)
    (rules : KeepsRulesInside B root.attempt) :
    let ctx := site.context
    let first := cw ctx 0x224
    let other := cw ctx 0x244
    let selected := takePairRecipient ctx before (cw ctx 0x264)
    let key0 := currencyDeltaKey ctx first
    let key1 := currencyDeltaKey ctx other
    first.and addrMask = 0 → other.toAddress = B.token.addr → B.token.addr ≠ 0 →
    (before.state.get (other.and addrMask).toAddress).code.size ≠ 0 →
    tget before C key0 = high → tget before C key1 = low →
    tget before C PoolManager.countSlotU256 = (if high = 0 then 0 else 1) + (if low = 0 then 0 else 1) →
    TakePairStage ctx before first selected → TakePairStage ctx before other selected →
    Lp.EtherTokenPaymentSites root site p before seeds B r →
    ∃ out W1, RunKeeps site (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
      (CallView.CallsAre · (prior ++ takePairObservedCalls query ctx first other selected high low before W1
        (some (g0, d0)) (some (g1, d1)))) ∧
      TokenState (seeds ++ listed) B.token U W1 K ∧ deltaCount W1 ≤ 1 ∧
      (out.world.transientStorage.getD managerWord.toAddress .empty).get PoolManager.countSlotU256 = 0 := by
  intro ctx first other selected key0 key1 native addr nonzeroToken code
    highRead lowRead count stage0 stage1 sites
  obtain ⟨out, W1, run, state, delta, zero, _⟩ := Lp.etherToken_finishTakePairKept (carry := fun _ => True)
    query req reached notStatic depth size free pointer budget width siteGas managerCtx fits apart
    nativeMember tokenMember covered pending zero ours admitted tokenOutside nativePays tokenPays rules
    (fun _ _ _ => trivial) native addr nonzeroToken code highRead lowRead count stage0 stage1 sites
    (Lp.EtherTokenKeepSites.trivial site p before)
  exact ⟨out, W1, run, state, delta, zero⟩

end Blanc.V4

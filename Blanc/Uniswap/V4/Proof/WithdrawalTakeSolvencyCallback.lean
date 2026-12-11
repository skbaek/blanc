import Blanc.Uniswap.V4.Proof.WithdrawalTakeSolvencyPair

/-! # The ETH and token withdrawal callback through both takes -/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4 Headline
open PositionManager.GasCallback
open PositionManager.GasToCall (managerWord)
open PoolManager.GasModify (cw tget)
open PoolManager.GasUnlock (takePostedWorld)

/-- **The payment the first take of a TAKE_PAIR sends** for currency word `first` and amount
`amount`: ether to the recipient when the currency is zero, else the transfer of token `B0` to it. -/
def Lp.firstPayment (first : U256) (B0 : RuleBook) (r : Address) (amount : U256) : Sent :=
  if first.and addrMask = 0 then .payEther r amount else .transfer B0.token.addr r amount

/-- **What currency 0 of the pool pays out in**, for the first take of a TAKE_PAIR (`c0`, the
pool's `currency0`): ether, the recipient's code taking each payment of it (`EtherPaysOut`); or a
token `B0` at `c0`, other than the second take's token `B`, that pays out (`TokenPaysOut`) and
whose calls are not the two contracts'. -/
def Lp.FirstPaysOut (c0 : Address) (B0 B : RuleBook) (r : Address) (g d : Nat) (run : CallView.Item) : Prop :=
  if c0 = 0 then EtherPaysOut r g d run
  else B0.token.addr = c0 ∧ c0 ≠ B.token.addr ∧ TokenPaysOut B0 r g d run ∧
    ∀ context : CallContext, context.recipient = c0 → ¬ Lp.Ours context

/-- **The first take's checkpoint** (world `w`, where the removal returned): if currency 0 is a
token, `B0`'s state over the seeds; at most one delta open, or two with `p`'s credit in `B`'s
token among them; and the books related to `w` over the seeds. -/
def Lp.FirstOK (c0 : Address) (B0 B : RuleBook) (S : List Bytes) (U0 : Int) (K0 : Nat) (p : Address)
    (w : World) : Prop :=
  (c0 ≠ 0 → TokenState S B0.token U0 w K0) ∧
    (deltaCount w ≤ 1 ∨ deltaCount w ≤ 2 ∧ delta w p B.token.addr ≠ 0) ∧ ∃ G, Proof.RelOn S w G

/-- Currency 0, paid out as `Lp.FirstPaysOut` says where it is a token, is not the second take's
token. -/
theorem Lp.FirstPaysOut.distinct {c0 : Address} {B0 B : RuleBook} {r : Address} {g d : Nat}
    {run : CallView.Item} (firstPays : c0 ≠ 0 → Lp.FirstPaysOut c0 B0 B r g d run) : c0 ≠ B.token.addr := by
  by_cases ether : c0 = 0
  · rw [ether]
    exact B.token.addr_ne_zero.symm
  · have pays := firstPays ether
    simp only [Lp.FirstPaysOut, ether, ↓reduceIte] at pays
    exact pays.2.1

/-- A currency-0 token paid out as `Lp.FirstPaysOut` says is neither contract: a call to it with
either contract's code (`base` with its recipient and code replaced) would be ours. -/
theorem Lp.FirstPaysOut.apart {c0 : Address} {B0 B : RuleBook} {r : Address} {g d : Nat}
    {run : CallView.Item} (firstPays : c0 ≠ 0 → Lp.FirstPaysOut c0 B0 B r g d run) (base : CallContext)
    (token0 : c0 ≠ 0) : c0 ≠ manager ∧ c0 ≠ Posm.addr := by
  have pays := firstPays token0
  simp only [Lp.FirstPaysOut, token0, ↓reduceIte] at pays
  have outside := pays.2.2.2
  exact ⟨fun same => outside { base with recipient := c0, code := managerCode } rfl (.inl ⟨same, rfl⟩),
    fun same => outside { base with recipient := c0, code := Posm.code } rfl (.inr ⟨same, rfl⟩)⟩

/-- The actual frames and payment records at the two positive-credit TAKE_PAIR sites: the first
take's payment (`Lp.firstPayment`: ether, or token `B0`) and the second take's transfer of `B`.
Each take is the call to the manager on the TAKE_PAIR's packet for its currency, the selected
recipient and its credit (`TakeOfPair`). -/
structure Lp.EtherTokenPaymentSites (root : CallMade) (site : Frame.Running) (p : Nat)
    (before : World) (seeds : List Bytes) (B0 B : RuleBook) (r : Address) : Prop where
  ether :
    let ctx := site.context
    let first := cw ctx 0x224
    let selected := takePairRecipient ctx before (cw ctx 0x264)
    let posted := takePostedWorld before managerWord.toAddress (currencyDeltaKey ctx first)
    ∀ cut take, Nonempty (Frame.Run.Prefix site cut) → cut.pc = 0x3f51 →
      step cut = .ok (.spawn take ⟨.call (p + 32) 0, false⟩ 0x3f52) →
      take.checkpoint.stack[1]? = some 0x413e → take.checkpoint.world = before →
      takePairCredit ctx before first ≠ 0 → TakeOfPair first selected (takePairCredit ctx before first) take →
      Lp.TakeNested take (first.and addrMask) posted (Lp.TransferTracked seeds) ∧
      Lp.TakeNested take (first.and addrMask) posted (fun child => ∃ c, Lp.ReachedPayment root child c ∧
        IsManagerCall (Lp.firstPayment first B0 r (takePairCredit ctx before first)) c.call)
  token :
    let ctx := site.context
    let other := cw ctx 0x244
    let selected := takePairRecipient ctx before (cw ctx 0x264)
    ∀ cut take, Nonempty (Frame.Run.Prefix site cut) → cut.pc = 0x3f51 →
      step cut = .ok (.spawn take ⟨.call (p + 64) 0, false⟩ 0x3f52) →
      take.checkpoint.stack[1]? = some 0x2b5 → takePairCredit ctx take.checkpoint.world other ≠ 0 →
      TakeOfPair other selected (takePairCredit ctx take.checkpoint.world other) take →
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
    let selected := takePairRecipient ctx before (cw ctx 0x264)
    let posted := takePostedWorld before managerWord.toAddress (currencyDeltaKey ctx first)
    ∀ cut take, Nonempty (Frame.Run.Prefix site cut) → cut.pc = 0x3f51 →
      step cut = .ok (.spawn take ⟨.call (p + 32) 0, false⟩ 0x3f52) →
      take.checkpoint.stack[1]? = some 0x413e → take.checkpoint.world = before →
      takePairCredit ctx before first ≠ 0 → TakeOfPair first selected (takePairCredit ctx before first) take →
      Lp.TakeNested take (first.and addrMask) posted (Lp.TransferKeeps carry)
  token :
    let ctx := site.context
    let other := cw ctx 0x244
    let selected := takePairRecipient ctx before (cw ctx 0x264)
    ∀ cut take, Nonempty (Frame.Run.Prefix site cut) → cut.pc = 0x3f51 →
      step cut = .ok (.spawn take ⟨.call (p + 64) 0, false⟩ 0x3f52) →
      take.checkpoint.stack[1]? = some 0x2b5 → takePairCredit ctx take.checkpoint.world other ≠ 0 →
      TakeOfPair other selected (takePairCredit ctx take.checkpoint.world other) take →
      let posted := takePostedWorld take.checkpoint.world managerWord.toAddress (currencyDeltaKey ctx other)
      Lp.TakeNested take (other.and addrMask) posted (Lp.TransferKeeps carry)

/-- Every transfer keeps `True`. -/
theorem Lp.EtherTokenKeepSites.trivial (site : Frame.Running) (p : Nat) (before : World) :
    Lp.EtherTokenKeepSites site p before (fun _ => True) := by
  refine ⟨?_, ?_⟩ <;> (intros; unfold Lp.TakeNested Lp.TransferKeeps; intros; trivial)

/-- **The open deltas where the TAKE_PAIR starts**: the manager's count holds one per nonzero
credit, so at most one delta is open, or two with the second credit (in `B`'s token) among them. -/
theorem Lp.takePair_openCount {C ctx : CallContext} {before : World} {B : RuleBook}
    {other high low : U256} (managerCtx : C.recipient = managerWord.toAddress)
    (addr : other.toAddress = B.token.addr) (lowRead : tget before C (currencyDeltaKey ctx other) = low)
    (count : tget before C PoolManager.countSlotU256 = (if high = 0 then 0 else 1) + (if low = 0 then 0 else 1)) :
    deltaCount before ≤ 1 ∨ deltaCount before ≤ 2 ∧ delta before ctx.recipient B.token.addr ≠ 0 := by
  have key1Eq : currencyDeltaKey ctx other = Nat.toU256 (hashSlot (deltaPre ctx.recipient B.token.addr) 0) := by
    have hk : currencyDeltaKey ctx other = PoolManager.deltaSlotU256 ctx.recipient.toU256 (other.and addrMask) :=
      (takePair_debitSlot ctx other).symm
    rw [hk, and_mask160, Proof.deltaSlotU256_eq, addr]
  have rawLow : takePairCredit ctx before other = low := by
    simpa only [tget, managerCtx, takePairCredit] using lowRead
  have lowWord : delta before ctx.recipient B.token.addr = low.toInt := by
    rw [← rawLow]
    unfold delta tload takePairCredit
    rw [key1Eq, managerWord_toAddress, wrapI256_word]
  have counted := count
  unfold tget at counted
  rw [managerCtx, managerWord_toAddress, PoolManager.countSlotU256_eq] at counted
  by_cases lowZero : low = 0
  · rw [ite_eq_left lowZero] at counted
    left
    by_cases highZero : high = 0
    · rw [ite_eq_left highZero] at counted
      exact (congrArg U256.toNat counted).le.trans (by decide)
    · rw [ite_eq_right highZero] at counted
      exact (congrArg U256.toNat counted).le
  · rw [ite_eq_right lowZero] at counted
    have live : delta before ctx.recipient B.token.addr ≠ 0 := by
      rw [lowWord]
      exact fun zero => lowZero (WordBits.U256.toInt_eq_zero_iff.mp zero)
    by_cases highZero : high = 0
    · rw [ite_eq_left highZero] at counted
      exact .inl (congrArg U256.toNat counted).le
    · rw [ite_eq_right highZero] at counted
      exact .inr ⟨(congrArg U256.toNat counted).le, live⟩

/-- `Lp.pair_finishTakePairKept` by currency and tariff: the pair needs
`takePairBodyGasOf first other T0 36600 g0 g1` (an ERC-20 first arm priced as one, an ether first
arm with its send charged at most `T0`, `PairTariffs`). -/
theorem Lp.pair_finishTakePairKeptAt (query : QueryObservation) {root : CallMade}
    {site : Frame.Running} {C : CallContext} {before : World} {v : Vals}
    {prior : List (CallView.Call → List CallView.Item → Prop)} {m : Memory}
    {G cost p g0 g1 d0 d1 T0 : Nat} {high low : U256} {r c0 : Address} {B0 B : RuleBook}
    {seeds listed : List Bytes} {U U0 : Int} {K K0 : Nat} {carry : World → Prop}
    (req : Req site.context v)
    (reached : ReachKeeps site (CallView.CallsAre · prior) fun q =>
      q.pc = 0x379e ∧ q.context = site.context ∧ Sh before q.state ((callRest v).drop 11) m G cost)
    (notStatic : site.context.isStatic = false) (depth : 2 + max d0 d1 ≤ site.context.depthLeft)
    (size : m.size = 992) (free : m.wordAt 0x40 = p.toU256) (pointer : p = 0x280 ∨ p = 0x320)
    (budget : cost + 650 + takePairBodyGasOf (cw site.context 0x224) (cw site.context 0x244) T0 36600
      g0 g1 ≤ G) (width : G < 2 ^ 256)
    (siteGas : site.state.machine.gasMeasure < 2 ^ 63)
    (managerCtx : C.recipient = managerWord.toAddress) (fits : c0 = 0 → totalEther before.state < 2 ^ 256)
    (apart : Proof.PreApart (seeds ++ listed ++ constantPres))
    (member0 : deltaPre site.context.recipient c0 ∈ seeds ++ listed)
    (tokenMember : deltaPre site.context.recipient B.token.addr ∈ seeds ++ listed)
    (covered0 : c0 ≠ 0 → TokenState (seeds ++ listed) B0.token U0 before K0) (pending0 : 0 ≤ U0)
    (covered : TokenState (seeds ++ listed) B.token U before K) (pending : 0 ≤ U)
    (zero : ∀ spender, B.allowance before manager spender = 0)
    (ours : Lp.Ours root.call.message.context) (admitted : Lp.Admits r)
    (tokenOutside : ∀ context : CallContext, context.recipient = B.token.addr → ¬ Lp.Ours context)
    (firstPays : Lp.FirstPaysOut c0 B0 B r g0 d0 root.attempt) (tokenPays : TokenPaysOut B r g1 d1 root.attempt)
    (rules : KeepsRulesInside B root.attempt)
    (posted : ∀ w key, carry w → carry (takePostedWorld w managerWord.toAddress key)) :
    let ctx := site.context
    let first := cw ctx 0x224
    let other := cw ctx 0x244
    let selected := takePairRecipient ctx before (cw ctx 0x264)
    let key0 := currencyDeltaKey ctx first
    let key1 := currencyDeltaKey ctx other
    first.toAddress = c0 → other.toAddress = B.token.addr → B.token.addr ≠ 0 →
    (before.state.get (other.and addrMask).toAddress).code.size ≠ 0 →
    tget before C key0 = high → tget before C key1 = low →
    tget before C PoolManager.countSlotU256 = (if high = 0 then 0 else 1) + (if low = 0 then 0 else 1) →
    TakePairStage ctx before first selected → TakePairStage ctx before other selected →
    Lp.EtherTokenPaymentSites root site p before seeds B0 B r → Lp.EtherTokenKeepSites site p before carry →
    PairTariffs site p first other selected before T0 36600 →
    ∃ out W1, RunKeeps site (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
      (CallView.CallsAre · (prior ++ takePairObservedCallsAt query ctx first other selected high low before W1
        g0 d0 g1 d1)) ∧
      TokenState (seeds ++ listed) B.token U W1 K ∧ deltaCount W1 ≤ 1 ∧
      (out.world.transientStorage.getD managerWord.toAddress .empty).get PoolManager.countSlotU256 = 0 ∧
      (carry before → carry out.world) := by
  intro ctx first other selected key0 key1 firstWord addr nonzeroToken code
    highRead lowRead count stage0 stage1 sites keeps tariffs
  let posted0 := takePostedWorld before managerWord.toAddress key0
  let posted1 := fun w => takePostedWorld w managerWord.toAddress key1
  have keyWord (raw : U256) : currencyDeltaKey ctx raw =
      Nat.toU256 (hashSlot (deltaPre ctx.recipient raw.toAddress) 0) := by
    have hk : currencyDeltaKey ctx raw = PoolManager.deltaSlotU256 ctx.recipient.toU256 (raw.and addrMask) :=
      (takePair_debitSlot ctx raw).symm
    rw [hk, and_mask160, Proof.deltaSlotU256_eq]
  have tag : other.and addrMask ≠ 0 := by
    rw [and_mask160, addr]
    exact fun h => nonzeroToken (Address.toU256_inj h)
  have key0Eq : key0 = Nat.toU256 (hashSlot (deltaPre ctx.recipient c0) 0) := by rw [show key0 = currencyDeltaKey ctx first from rfl, keyWord, firstWord]
  have key1Eq : key1 = Nat.toU256 (hashSlot (deltaPre ctx.recipient B.token.addr) 0) := by rw [show key1 = currencyDeltaKey ctx other from rfl, keyWord, addr]
  have apart01 : c0 ≠ B.token.addr := Lp.FirstPaysOut.distinct fun _ => firstPays
  obtain ⟨keys, notCount0, notCount1⟩ := Lp.takeKeys_apart apart member0 tokenMember apart01
  rw [← key0Eq, ← key1Eq] at keys
  rw [← key0Eq] at notCount0
  rw [← key1Eq] at notCount1
  have flag := (deltaWord_ne_constants apart member0).2.symm
  rw [← key0Eq] at flag
  let inner := fun w => ((TokenState (seeds ++ listed) B.token U w K ∧
    ∀ spender, B.allowance w manager spender = 0) ∧ w.state.Protected manager) ∧
    (carry before → carry w)
  have protectedAt {w : World} (installed : (w.state.get managerWord.toAddress).code = PoolManager.code) :
      w.state.Protected manager := by
    rw [← managerWord_toAddress]
    exact Lp.manager_protected installed
  have finish := takePair_finishFromPrefix_countZeroFinalWithQueriesAt query (T0 := T0) (T1 := 36600)
    (carry := inner)
    (final := fun w => carry before → carry w) req reached notStatic depth
    size free pointer budget width managerCtx (key0 := key0) (key1 := key1) rfl rfl keys
    notCount0 notCount1 highRead lowRead count (fun _ h => h.2) stage0
    (fun _ => ⟨⟨⟨⟨covered, zero⟩, protectedAt stage0.installed⟩, id⟩, stage1⟩)
  suffices witnessed : ∃ out W1, RunKeeps site
      (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
      (CallView.CallsAre · (prior ++ takePairObservedCallsAt query ctx first other selected high low before W1
        g0 d0 g1 d1)) ∧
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
  refine finish ?_ ?_ tariffs
  · intro cut take path pc spawn stack world live pair
    obtain ⟨track, payments⟩ := sites.ether cut take path pc spawn stack world live pair
    have stage := Lp.takePairStage_posted stage1 keys.symm notCount1 flag
    have stageCode : (posted0.state.get (other.and addrMask).toAddress).code.size ≠ 0 := by
      rw [takePostedWorld_state]
      exact code
    have firstPost : TakePairTransferWithPostedWorld take (first.and addrMask) posted0 g0 d0 (fun w =>
        (TokenState (seeds ++ listed) B.token U w K ∧ ∀ spender, B.allowance w manager spender = 0) ∧
        TakePairStage ctx w other selected ∧
        tget w C PoolManager.countSlotU256 = tget posted0 C PoolManager.countSlotU256 ∧
        tget w C (currencyDeltaKey ctx other) = tget posted0 C (currencyDeltaKey ctx other)) := by
      by_cases ether : c0 = 0
      · have native : first.and addrMask = 0 := by rw [and_mask160, firstWord, ether]; rfl
        simp only [Lp.FirstPaysOut, ether, ↓reduceIte] at firstPays
        rw [native] at track
        rw [Lp.firstPayment, native, ite_eq_left rfl] at payments
        rw [native]
        exact Lp.firstEtherTake_countPost managerCtx native stage0 live nonzeroToken tag apart
          (ether ▸ member0) (fits ether) admitted ours firstPays rules zero covered stage stageCode track
          payments
      · simp only [Lp.FirstPaysOut, ether, ↓reduceIte] at firstPays
        obtain ⟨addr0, distinct, pays0, outside0⟩ := firstPays
        have tokenWord : first.toAddress = B0.token.addr := firstWord.trans addr0.symm
        have notNative : ¬ first.and addrMask = 0 := by
          rw [and_mask160, tokenWord]
          exact fun h => B0.token.addr_ne_zero (Address.toU256_inj h)
        rw [Lp.firstPayment, ite_eq_right notNative] at payments
        obtain ⟨prefixPath⟩ := path
        have siteFork := Frame.Run.prefix_induction (P := fun q => q.context.block.rules.stateGas = none)
          (fun _ h => h) (fun _ _ _ h => h) prefixPath req.fork.noStateGas
        obtain ⟨_, message⟩ := step_spawn_message spawn
        have childFork : take.message.context.block.rules.stateGas = none := by
          rwa [(MessageOp.step_spawn_context message).1]
        have grant := (step_gasBound cut _ spawn).1
        have below := prefixPath.gasMeasure_le.trans_lt siteGas
        have smallGrant : take.message.gas < 2 ^ 63 := by omega
        have open01 := Lp.takePair_openCount managerCtx addr lowRead count
        exact Lp.firstTokenTake_countPost managerCtx world tokenWord (fun h => distinct (addr0.symm.trans h))
          stage0 live tag apart (addr0 ▸ member0) tokenMember open01 ours
          (fun context hc => outside0 context (hc.trans addr0)) pays0 childFork smallGrant
          (covered0 ether) pending0 rules zero covered stage stageCode track payments
    refine Lp.takeTransfer_of_frames firstPost (keeps.ether cut take path pc spawn stack world live pair)
      fun nested result checkpoint kept => ?_
    refine ⟨⟨⟨result.post.1, protectedAt result.post.2.1.installed⟩, fun start => ?_⟩, result.post.2⟩
    exact kept (by rw [checkpoint]; exact posted _ _ start) _ _ _ _ _ _ result.settled
  · intro cut take path pc spawn stack credit openCount h pair
    obtain ⟨⟨carried, carriedFrom⟩, live⟩ := h
    obtain ⟨track, payments⟩ := sites.token cut take path pc spawn stack live pair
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
      protectedManager) (keeps.token cut take ⟨prefixPath⟩ pc spawn stack live pair) fun nested result checkpoint kept => ?_
    refine ⟨fun start => ?_, result.post⟩
    exact kept (by rw [checkpoint]; exact posted _ _ (carriedFrom start)) _ _ _ _ _ _ result.settled

/-- From the decoded TAKE_PAIR, the native and token payout rules fund the
two arms and the callback returns with the manager's open-delta count zero.
The token's coverage is supplied once, before either payment. -/
theorem Lp.pair_finishTakePairKept (query : QueryObservation) {root : CallMade}
    {site : Frame.Running} {C : CallContext} {before : World} {v : Vals}
    {prior : List (CallView.Call → List CallView.Item → Prop)} {m : Memory}
    {G cost p g0 g1 d0 d1 : Nat} {high low : U256} {r c0 : Address} {B0 B : RuleBook}
    {seeds listed : List Bytes} {U U0 : Int} {K K0 : Nat} {carry : World → Prop}
    (req : Req site.context v)
    (reached : ReachKeeps site (CallView.CallsAre · prior) fun q =>
      q.pc = 0x379e ∧ q.context = site.context ∧ Sh before q.state ((callRest v).drop 11) m G cost)
    (notStatic : site.context.isStatic = false) (depth : 2 + max d0 d1 ≤ site.context.depthLeft)
    (size : m.size = 992) (free : m.wordAt 0x40 = p.toU256) (pointer : p = 0x280 ∨ p = 0x320)
    (budget : cost + 650 + takePairBodyGas g0 g1 ≤ G) (width : G < 2 ^ 256)
    (siteGas : site.state.machine.gasMeasure < 2 ^ 63)
    (managerCtx : C.recipient = managerWord.toAddress) (fits : c0 = 0 → totalEther before.state < 2 ^ 256)
    (apart : Proof.PreApart (seeds ++ listed ++ constantPres))
    (member0 : deltaPre site.context.recipient c0 ∈ seeds ++ listed)
    (tokenMember : deltaPre site.context.recipient B.token.addr ∈ seeds ++ listed)
    (covered0 : c0 ≠ 0 → TokenState (seeds ++ listed) B0.token U0 before K0) (pending0 : 0 ≤ U0)
    (covered : TokenState (seeds ++ listed) B.token U before K) (pending : 0 ≤ U)
    (zero : ∀ spender, B.allowance before manager spender = 0)
    (ours : Lp.Ours root.call.message.context) (admitted : Lp.Admits r)
    (tokenOutside : ∀ context : CallContext, context.recipient = B.token.addr → ¬ Lp.Ours context)
    (firstPays : Lp.FirstPaysOut c0 B0 B r g0 d0 root.attempt) (tokenPays : TokenPaysOut B r g1 d1 root.attempt)
    (rules : KeepsRulesInside B root.attempt)
    (posted : ∀ w key, carry w → carry (takePostedWorld w managerWord.toAddress key)) :
    let ctx := site.context
    let first := cw ctx 0x224
    let other := cw ctx 0x244
    let selected := takePairRecipient ctx before (cw ctx 0x264)
    let key0 := currencyDeltaKey ctx first
    let key1 := currencyDeltaKey ctx other
    first.toAddress = c0 → other.toAddress = B.token.addr → B.token.addr ≠ 0 →
    (before.state.get (other.and addrMask).toAddress).code.size ≠ 0 →
    tget before C key0 = high → tget before C key1 = low →
    tget before C PoolManager.countSlotU256 = (if high = 0 then 0 else 1) + (if low = 0 then 0 else 1) →
    TakePairStage ctx before first selected → TakePairStage ctx before other selected →
    Lp.EtherTokenPaymentSites root site p before seeds B0 B r → Lp.EtherTokenKeepSites site p before carry →
    ∃ out W1, RunKeeps site (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
      (CallView.CallsAre · (prior ++ takePairObservedCalls query ctx first other selected high low before W1
        (some (g0, d0)) (some (g1, d1)))) ∧
      TokenState (seeds ++ listed) B.token U W1 K ∧ deltaCount W1 ≤ 1 ∧
      (out.world.transientStorage.getD managerWord.toAddress .empty).get PoolManager.countSlotU256 = 0 ∧
      (carry before → carry out.world) := by
  intro ctx first other selected key0 key1 firstWord addr nonzeroToken code
    highRead lowRead count stage0 stage1 sites keeps
  let posted0 := takePostedWorld before managerWord.toAddress key0
  let posted1 := fun w => takePostedWorld w managerWord.toAddress key1
  have keyWord (raw : U256) : currencyDeltaKey ctx raw =
      Nat.toU256 (hashSlot (deltaPre ctx.recipient raw.toAddress) 0) := by
    have hk : currencyDeltaKey ctx raw = PoolManager.deltaSlotU256 ctx.recipient.toU256 (raw.and addrMask) :=
      (takePair_debitSlot ctx raw).symm
    rw [hk, and_mask160, Proof.deltaSlotU256_eq]
  have tag : other.and addrMask ≠ 0 := by
    rw [and_mask160, addr]
    exact fun h => nonzeroToken (Address.toU256_inj h)
  have key0Eq : key0 = Nat.toU256 (hashSlot (deltaPre ctx.recipient c0) 0) := by rw [show key0 = currencyDeltaKey ctx first from rfl, keyWord, firstWord]
  have key1Eq : key1 = Nat.toU256 (hashSlot (deltaPre ctx.recipient B.token.addr) 0) := by rw [show key1 = currencyDeltaKey ctx other from rfl, keyWord, addr]
  have apart01 : c0 ≠ B.token.addr := Lp.FirstPaysOut.distinct fun _ => firstPays
  obtain ⟨keys, notCount0, notCount1⟩ := Lp.takeKeys_apart apart member0 tokenMember apart01
  rw [← key0Eq, ← key1Eq] at keys
  rw [← key0Eq] at notCount0
  rw [← key1Eq] at notCount1
  have flag := (deltaWord_ne_constants apart member0).2.symm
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
  · intro cut take path pc spawn stack world live pair
    obtain ⟨track, payments⟩ := sites.ether cut take path pc spawn stack world live pair
    have stage := Lp.takePairStage_posted stage1 keys.symm notCount1 flag
    have stageCode : (posted0.state.get (other.and addrMask).toAddress).code.size ≠ 0 := by
      rw [takePostedWorld_state]
      exact code
    have firstPost : TakePairTransferWithPostedWorld take (first.and addrMask) posted0 g0 d0 (fun w =>
        (TokenState (seeds ++ listed) B.token U w K ∧ ∀ spender, B.allowance w manager spender = 0) ∧
        TakePairStage ctx w other selected ∧
        tget w C PoolManager.countSlotU256 = tget posted0 C PoolManager.countSlotU256 ∧
        tget w C (currencyDeltaKey ctx other) = tget posted0 C (currencyDeltaKey ctx other)) := by
      by_cases ether : c0 = 0
      · have native : first.and addrMask = 0 := by rw [and_mask160, firstWord, ether]; rfl
        simp only [Lp.FirstPaysOut, ether, ↓reduceIte] at firstPays
        rw [native] at track
        rw [Lp.firstPayment, native, ite_eq_left rfl] at payments
        rw [native]
        exact Lp.firstEtherTake_countPost managerCtx native stage0 live nonzeroToken tag apart
          (ether ▸ member0) (fits ether) admitted ours firstPays rules zero covered stage stageCode track
          payments
      · simp only [Lp.FirstPaysOut, ether, ↓reduceIte] at firstPays
        obtain ⟨addr0, distinct, pays0, outside0⟩ := firstPays
        have tokenWord : first.toAddress = B0.token.addr := firstWord.trans addr0.symm
        have notNative : ¬ first.and addrMask = 0 := by
          rw [and_mask160, tokenWord]
          exact fun h => B0.token.addr_ne_zero (Address.toU256_inj h)
        rw [Lp.firstPayment, ite_eq_right notNative] at payments
        obtain ⟨prefixPath⟩ := path
        have siteFork := Frame.Run.prefix_induction (P := fun q => q.context.block.rules.stateGas = none)
          (fun _ h => h) (fun _ _ _ h => h) prefixPath req.fork.noStateGas
        obtain ⟨_, message⟩ := step_spawn_message spawn
        have childFork : take.message.context.block.rules.stateGas = none := by
          rwa [(MessageOp.step_spawn_context message).1]
        have grant := (step_gasBound cut _ spawn).1
        have below := prefixPath.gasMeasure_le.trans_lt siteGas
        have smallGrant : take.message.gas < 2 ^ 63 := by omega
        have open01 := Lp.takePair_openCount managerCtx addr lowRead count
        exact Lp.firstTokenTake_countPost managerCtx world tokenWord (fun h => distinct (addr0.symm.trans h))
          stage0 live tag apart (addr0 ▸ member0) tokenMember open01 ours
          (fun context hc => outside0 context (hc.trans addr0)) pays0 childFork smallGrant
          (covered0 ether) pending0 rules zero covered stage stageCode track payments
    refine Lp.takeTransfer_of_frames firstPost (keeps.ether cut take path pc spawn stack world live pair)
      fun nested result checkpoint kept => ?_
    refine ⟨⟨⟨result.post.1, protectedAt result.post.2.1.installed⟩, fun start => ?_⟩, result.post.2⟩
    exact kept (by rw [checkpoint]; exact posted _ _ start) _ _ _ _ _ _ result.settled
  · intro cut take path pc spawn stack credit openCount h pair
    obtain ⟨⟨carried, carriedFrom⟩, live⟩ := h
    obtain ⟨track, payments⟩ := sites.token cut take path pc spawn stack live pair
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
      protectedManager) (keeps.token cut take ⟨prefixPath⟩ pc spawn stack live pair) fun nested result checkpoint kept => ?_
    refine ⟨fun start => ?_, result.post⟩
    exact kept (by rw [checkpoint]; exact posted _ _ (carriedFrom start)) _ _ _ _ _ _ result.settled

/-- `Lp.pair_finishTakePairKept` with no carry. -/
theorem Lp.pair_finishTakePair (query : QueryObservation) {root : CallMade}
    {site : Frame.Running} {C : CallContext} {before : World} {v : Vals}
    {prior : List (CallView.Call → List CallView.Item → Prop)} {m : Memory}
    {G cost p g0 g1 d0 d1 : Nat} {high low : U256} {r c0 : Address} {B0 B : RuleBook}
    {seeds listed : List Bytes} {U U0 : Int} {K K0 : Nat}
    (req : Req site.context v)
    (reached : ReachKeeps site (CallView.CallsAre · prior) fun q =>
      q.pc = 0x379e ∧ q.context = site.context ∧ Sh before q.state ((callRest v).drop 11) m G cost)
    (notStatic : site.context.isStatic = false) (depth : 2 + max d0 d1 ≤ site.context.depthLeft)
    (size : m.size = 992) (free : m.wordAt 0x40 = p.toU256) (pointer : p = 0x280 ∨ p = 0x320)
    (budget : cost + 650 + takePairBodyGas g0 g1 ≤ G) (width : G < 2 ^ 256)
    (siteGas : site.state.machine.gasMeasure < 2 ^ 63)
    (managerCtx : C.recipient = managerWord.toAddress) (fits : c0 = 0 → totalEther before.state < 2 ^ 256)
    (apart : Proof.PreApart (seeds ++ listed ++ constantPres))
    (member0 : deltaPre site.context.recipient c0 ∈ seeds ++ listed)
    (tokenMember : deltaPre site.context.recipient B.token.addr ∈ seeds ++ listed)
    (covered0 : c0 ≠ 0 → TokenState (seeds ++ listed) B0.token U0 before K0) (pending0 : 0 ≤ U0)
    (covered : TokenState (seeds ++ listed) B.token U before K) (pending : 0 ≤ U)
    (zero : ∀ spender, B.allowance before manager spender = 0)
    (ours : Lp.Ours root.call.message.context) (admitted : Lp.Admits r)
    (tokenOutside : ∀ context : CallContext, context.recipient = B.token.addr → ¬ Lp.Ours context)
    (firstPays : Lp.FirstPaysOut c0 B0 B r g0 d0 root.attempt) (tokenPays : TokenPaysOut B r g1 d1 root.attempt)
    (rules : KeepsRulesInside B root.attempt) :
    let ctx := site.context
    let first := cw ctx 0x224
    let other := cw ctx 0x244
    let selected := takePairRecipient ctx before (cw ctx 0x264)
    let key0 := currencyDeltaKey ctx first
    let key1 := currencyDeltaKey ctx other
    first.toAddress = c0 → other.toAddress = B.token.addr → B.token.addr ≠ 0 →
    (before.state.get (other.and addrMask).toAddress).code.size ≠ 0 →
    tget before C key0 = high → tget before C key1 = low →
    tget before C PoolManager.countSlotU256 = (if high = 0 then 0 else 1) + (if low = 0 then 0 else 1) →
    TakePairStage ctx before first selected → TakePairStage ctx before other selected →
    Lp.EtherTokenPaymentSites root site p before seeds B0 B r →
    ∃ out W1, RunKeeps site (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
      (CallView.CallsAre · (prior ++ takePairObservedCalls query ctx first other selected high low before W1
        (some (g0, d0)) (some (g1, d1)))) ∧
      TokenState (seeds ++ listed) B.token U W1 K ∧ deltaCount W1 ≤ 1 ∧
      (out.world.transientStorage.getD managerWord.toAddress .empty).get PoolManager.countSlotU256 = 0 := by
  intro ctx first other selected key0 key1 firstWord addr nonzeroToken code
    highRead lowRead count stage0 stage1 sites
  obtain ⟨out, W1, run, state, delta, zero, _⟩ := Lp.pair_finishTakePairKept (carry := fun _ => True)
    query req reached notStatic depth size free pointer budget width siteGas managerCtx fits apart
    member0 tokenMember covered0 pending0 covered pending zero ours admitted tokenOutside firstPays tokenPays
    rules (fun _ _ _ => trivial) firstWord addr nonzeroToken code highRead lowRead count stage0 stage1 sites
    (Lp.EtherTokenKeepSites.trivial site p before)
  exact ⟨out, W1, run, state, delta, zero⟩

/-! ### The payment roles at the two take sites -/

/-- **A take's transfer is the manager's payment to the selected recipient.** A call `made`
recorded for the frame `nested` a take spawned (`PoolManager.GasUnlock.TakeSpawn`: its message is
the take's transfer for the take's own call data), from the take's context, where the take is the
TAKE_PAIR's call to the manager for `cur`, `selected` and `amount` (`TakeOfPair`): `made` is the
manager's payment of `amount` of ether to `selected` when the currency is zero, else its transfer
of the token `cur` to `selected`. -/
theorem Lp.takeSpawn_isManagerCall {take nested : Frame} {made : CallView.Call}
    {cur selected amount : U256} (pair : TakeOfPair cur selected amount take)
    (spawn : PoolManager.GasUnlock.TakeSpawn take (cur.and addrMask) nested.message)
    (message : made.message = nested.message) (caller : made.caller = some take.message.context) :
    IsManagerCall (if cur.and addrMask = 0 then .payEther selected.toAddress amount
      else .transfer cur.toAddress selected.toAddress amount) made := by
  obtain ⟨recipient, amt, packet, kind, target, static, sender, branch⟩ := spawn
  obtain ⟨toManager, data⟩ := pair
  obtain ⟨_, sameRecipient, sameAmount⟩ := PoolManager.GasUnlock.takePacket_inj (packet.symm.trans data)
  subst sameRecipient sameAmount
  have managerCtx : take.message.context.recipient = manager := toManager.trans managerWord_toAddress
  have sent : SentByManagerCode made :=
    ⟨take.message.context, caller, managerCtx, by rw [message, sender, managerCtx], by rw [message, kind]⟩
  have goes (a : Address) (callee : nested.message.context.recipient = a) : GoesTo made a := by
    rw [GoesTo, message, callee]
    exact ⟨callee ▸ target, rfl⟩
  by_cases ether : cur.and addrMask = 0
  · rw [if_pos ether] at branch ⊢
    obtain ⟨callee, value, data⟩ := branch
    rw [toAddress_toU256] at callee
    exact ⟨sent, goes _ callee, by rw [message, value], by rw [message, data]⟩
  · rw [if_neg ether] at branch ⊢
    obtain ⟨callee, value, data⟩ := branch
    rw [and_mask160, toAddress_toU256] at callee
    have nonzero : cur.toAddress ≠ 0 := fun zero => ether (by rw [and_mask160, zero]; rfl)
    refine ⟨sent, goes _ callee, nonzero, by rw [message, static], by rw [message, value], ?_⟩
    rw [message, data]
    unfold PoolManager.GasUnlock.takeTransferPacket addrWord
    rw [show (wordOf selTransfer).drop 28 = [0xa9, 0x05, 0x9c, 0xbb] by decide +kernel]

/-- **The two take sites, as the withdrawal's trace reaches them**: at the same sites as
`Lp.EtherTokenPaymentSites`, each take's nested call is tracked by the seeds and is reached as a
call `c` recorded under `root`, made from the take's context. -/
structure Lp.EtherTokenReachedSites (root : CallMade) (site : Frame.Running) (p : Nat)
    (before : World) (seeds : List Bytes) : Prop where
  ether :
    let ctx := site.context
    let first := cw ctx 0x224
    let selected := takePairRecipient ctx before (cw ctx 0x264)
    let posted := takePostedWorld before managerWord.toAddress (currencyDeltaKey ctx first)
    ∀ cut take, Nonempty (Frame.Run.Prefix site cut) → cut.pc = 0x3f51 →
      step cut = .ok (.spawn take ⟨.call (p + 32) 0, false⟩ 0x3f52) →
      take.checkpoint.stack[1]? = some 0x413e → take.checkpoint.world = before →
      takePairCredit ctx before first ≠ 0 → TakeOfPair first selected (takePairCredit ctx before first) take →
      Lp.TakeNested take (first.and addrMask) posted (Lp.TransferTracked seeds) ∧
      Lp.TakeNested take (first.and addrMask) posted (fun child =>
        ∃ c, c.call.caller = some take.message.context ∧ Lp.ReachedPayment root child c)
  token :
    let ctx := site.context
    let other := cw ctx 0x244
    let selected := takePairRecipient ctx before (cw ctx 0x264)
    ∀ cut take, Nonempty (Frame.Run.Prefix site cut) → cut.pc = 0x3f51 →
      step cut = .ok (.spawn take ⟨.call (p + 64) 0, false⟩ 0x3f52) →
      take.checkpoint.stack[1]? = some 0x2b5 → takePairCredit ctx take.checkpoint.world other ≠ 0 →
      TakeOfPair other selected (takePairCredit ctx take.checkpoint.world other) take →
      let posted := takePostedWorld take.checkpoint.world managerWord.toAddress (currencyDeltaKey ctx other)
      Lp.TakeNested take (other.and addrMask) posted (Lp.TransferTracked seeds) ∧
      Lp.TakeNested take (other.and addrMask) posted (fun child =>
        ∃ c, c.call.caller = some take.message.context ∧ Lp.ReachedPayment root child c)

/-- **The payment roles at the two take sites.** Where the trace reaches each take's nested call
(`Lp.EtherTokenReachedSites`), the call is the manager's payment to `r` of the take's credit: ether
or `B0`'s token for the first take, `B`'s token for the second, when the TAKE_PAIR's selected
recipient is `r`, a token first currency is `B0`'s token, and the second currency is `B`'s. -/
theorem Lp.EtherTokenPaymentSites.of_reached {root : CallMade} {site : Frame.Running} {p : Nat}
    {before : World} {seeds : List Bytes} {B0 B : RuleBook} {r : Address}
    (reached : Lp.EtherTokenReachedSites root site p before seeds)
    (recipient : (takePairRecipient site.context before (cw site.context 0x264)).toAddress = r)
    (token0 : (cw site.context 0x224).and addrMask ≠ 0 → (cw site.context 0x224).toAddress = B0.token.addr)
    (token1 : (cw site.context 0x244).toAddress = B.token.addr) :
    Lp.EtherTokenPaymentSites root site p before seeds B0 B r := by
  refine ⟨?_, ?_⟩
  · intro ctx first selected posted cut take path pc spawn stack world live pair
    obtain ⟨tracked, seen⟩ := reached.ether cut take path pc spawn stack world live pair
    refine ⟨tracked, fun running nestedSite nested entered nestedPath atCall spawned checkpoint transfer => ?_⟩
    obtain ⟨c, caller, payment⟩ :=
      seen running nestedSite nested entered nestedPath atCall spawned checkpoint transfer
    refine ⟨c, payment, ?_⟩
    have role := Lp.takeSpawn_isManagerCall pair transfer payment.message caller
    rw [recipient] at role
    unfold Lp.firstPayment
    by_cases ether : first.and addrMask = 0
    · rwa [if_pos ether] at role ⊢
    · rw [if_neg ether, token0 ether] at role
      rwa [if_neg ether]
  · intro ctx other selected cut take path pc spawn stack live pair posted
    obtain ⟨tracked, seen⟩ := reached.token cut take path pc spawn stack live pair
    refine ⟨tracked, fun running nestedSite nested entered nestedPath atCall spawned checkpoint transfer => ?_⟩
    obtain ⟨c, caller, payment⟩ :=
      seen running nestedSite nested entered nestedPath atCall spawned checkpoint transfer
    refine ⟨c, payment, ?_⟩
    have role := Lp.takeSpawn_isManagerCall pair transfer payment.message caller
    have tokenWord : other.and addrMask ≠ 0 := by
      rw [and_mask160, token1]
      exact fun h => B.token.addr_ne_zero (Address.toU256_inj h)
    rwa [recipient, if_neg tokenWord, token1] at role

end Blanc.V4

import Blanc.Composition.Uniswap.V4.Proof.WithdrawalRemovalSolvency
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalTakeSolvencyCallback

/-! # The ETH and token callback from its liquidity-removal receipt -/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4 Headline
open PositionManager.GasCallback
open PositionManager.GasToCall (managerWord)
open PoolManager.GasModify (cw)

/-- **The callback's funded rows, with the payout's carry to the callback's exit**: as
`Lp.WithdrawalFundedCalls`, and if `carry` holds in the world the removal returned in (`after`, the
rows' own), it holds in `final`, the world the callback finishes in. -/
def Lp.OwnerFundedCallsKept (o : Address) (carry : World → Prop) (firstOK : Frame.Running → U256 → World → Prop)
    (middleOK : World → Prop) (g0 d0 g1 d1 : Nat)
    (W : World) (a : Address) (t : U256) (x min0 min1 : Nat) (recipient : Address) (final : World)
    (items : List CallView.Item) : Prop :=
  ∃ (site : Frame.Running) (access : Nat) (after middle : World) (delta fees : U256),
    firstOK site delta after ∧ middleOK middle ∧ (carry after → carry final) ∧
      Lp.WithdrawalCallbackRows W a t x min0 min1 recipient site access after middle delta fees items
        (some (g0, d0)) (some (g1, d1)) o

/-- The funded callback records for the deployed position manager. -/
abbrev Lp.WithdrawalFundedCallsKept (carry F : World → Prop) :=
  Lp.OwnerFundedCallsKept Posm.addr carry (fun _ _ => F)

theorem Lp.WithdrawalFundedCallsKept.funded {carry F P : World → Prop} {g0 d0 g1 d1 : Nat}
    {W : World} {a r : Address} {t : U256} {x min0 min1 : Nat} {final : World} {items : List CallView.Item}
    (kept : Lp.WithdrawalFundedCallsKept carry F P g0 d0 g1 d1 W a t x min0 min1 r final items) :
    Lp.WithdrawalFundedCalls F P g0 d0 g1 d1 W a t x min0 min1 r items :=
  let ⟨site, access, after, middle, delta, fees, firstChecked, checked, _, rows⟩ := kept
  ⟨site, access, after, middle, delta, fees, firstChecked, checked, rows⟩

/-- **Currency 0 where the removal's call starts** (world `w`): ether, the ether in existence
fitting in a word; or token `B0`, its accounts apart from the manager and holding code, its state
over the seeds, and no allowance from the manager standing. -/
def Lp.FirstAt (c0 : Address) (B0 : RuleBook) (S : List Bytes) (U0 : Int) (K0 : Nat) (w : World) :
    Prop :=
  if c0 = 0 then totalEther w.state < 2 ^ 256
  else (∀ b ∈ B0.token.reads ++ B0.allowanceReads, manager ≠ b ∧ w.state.Protected b) ∧
    TokenState S B0.token U0 w K0 ∧ ∀ s, B0.allowance w manager s = 0

/-- How the owner responds to the manager's two-word reply at the reached removal.
For each answer passing the signed lane checks and the minima, use the remaining
gas for the two credit queries and the takes. -/
def Lp.TakesAfterRemoval (site : Frame.Running) (v : Vals) (child : Frame)
    (T0 g0 g1 d0 d1 : Nat) : Prop :=
  ∀ (delta fees : U256) (after : World) (charge : Nat),
    let ctx := site.context
    let upper := delta.arithmeticShiftRight 128 - fees.arithmeticShiftRight 128
    let lower := U256.signextend 0xf delta - U256.signextend 0xf fees
    let packed := U256.or (upper <<< (128 : Nat)) (U256.and 0xffffffffffffffffffffffffffffffff lower)
    NegativeModifyCallbackReceipt site child delta fees after charge →
    U256.signextend 0xf upper = upper → U256.signextend 0xf lower = lower →
    U256.sltCheck (U256.signextend 0xf (packed.arithmeticShiftRight 128)) 0 = 0 →
    U256.sltCheck (U256.signextend 0xf (U256.signextend 0xf packed)) 0 = 0 →
    LanesMeet packed v.m0 v.m1 →
    841 + 650 + takePairBodyGasOf (cw ctx 0x224) (cw ctx 0x244) T0 36600 g0 g1 + charge ≤
      child.checkpoint.gasLeft + child.message.gas →
    child.checkpoint.gasLeft + child.message.gas + 347400 < 2 ^ 256 →
    OwnerTakes .leaf site [ChildCall ctx child] after 0x280 g0 g1 d0 d1 T0 36600

/-- The position manager continues after any such reply, once the subscriber
flag is clear. The callback's walk from the reply to the next action costs 841. -/
theorem Lp.posm_takesAfterRemoval {site : Frame.Running} {v : Vals} {before : World}
    {access T0 g0 g1 d0 d1 : Nat}
    (req : Req site.context v) (flag : U256.and 0xff v.info = 0)
    (paid : site.state.memory.size = 992) (notStatic : site.context.isStatic = false)
    (depth : 2 + max d0 d1 ≤ site.context.depthLeft) :
    Lp.TakesAfterRemoval site v
      (modifyChild site.context before site.state v site.state.machine.gasLeft access) T0 g0 g1 d0 d1 := by
  unfold Lp.TakesAfterRemoval
  intro delta fees after charge ctx upper lower packed receipt
    upperFits lowerFits upperOK lowerOK minima reserve width
  let child := modifyChild site.context before site.state v site.state.machine.gasLeft access
  obtain ⟨spawn, _, _, _, running, state, gas, meter, sub, trail, entered, ⟨run⟩,
    settled, lowerGas, upperGas, _⟩ := receipt
  obtain ⟨length, upperRead, lowerRead, packedRead⟩ :=
    modifyReply_twoWordChecks delta fees packed upperFits lowerFits rfl
  let output := delta.toBytes ++ fees.toBytes
  let m := (site.state.memory.write 0x240 output).write 0x40 (0x280 : U256).toBytes
  let G := child.checkpoint.gasLeft + (gas - charge)
  have budget : 841 + 650 + takePairBodyGasOf (cw ctx 0x224) (cw ctx 0x244) T0 36600 g0 g1 ≤ G := by
    dsimp only [G, child]
    omega
  obtain ⟨q, prefixPath, calls, pc, same, size, free, ready⟩ :=
    callback_unnotifiedToTakePairKeeps req paid length flag upperRead lowerRead packedRead upperOK lowerOK
      minima spawn entered run settled (show 841 ≤ G by omega)
  have reached : ReachKeeps site (CallView.CallsAre · [ChildCall ctx child]) fun q =>
      q.pc = 0x379e ∧ q.context = ctx ∧ Sh after q.state ((callRest v).drop 11) m G 841 :=
    ⟨q, prefixPath, calls, pc, same, ready⟩
  exact Req.ownerTakes req reached notStatic depth size free (.inl rfl) budget
    (by dsimp only [G, child]; omega)

/-- The owner's first call removes liquidity. The call-free prefix leaves
the books as received. The owner continues for any permitted manager reply. -/
def Lp.OwnerRemoves (start : Frame.Running) (before : World) (v : Vals)
    (data : Bytes) (gas T0 g0 g1 d0 d1 : Nat) : Prop :=
  Reach start fun site =>
    site.pc = 0x5791 ∧ site.context = start.context ∧
    gas - 21371 ≤ site.state.gasLeft ∧ site.state.gasLeft ≤ gas ∧
    ∃ access, access ≤ 100 ∧
      let child := modifyChild site.context before site.state v site.state.machine.gasLeft access
      step site = .ok (.spawn child ⟨.call 0x240 64, false⟩ 0x5792) ∧
      except64th (gas - 21471) ≤ child.message.gas ∧
      child.message.context.recipient = manager ∧
      child.message.context.calldata = data ∧ child.checkpoint.world = before ∧
      Lp.TakesAfterRemoval site v child T0 g0 g1 d0 d1

/-- The deployed position manager opens this removal and continues after
the manager's reply. The subscription has already been cleared. -/
theorem Lp.posm_ownerRemoves {ctx : CallContext} {s : Frame.State} {g : Nat} {W : World}
    (a : Address) (t : U256) (x : Nat) (r : Address) {min0 min1 T0 g0 g1 d0 d1 : Nat}
    (code : ctx.code = Posm.code) (fork : ctx.block.fork ∈ managerForks)
    (packet : ctx.calldata =
      Lp.callbackCalldataWith t x min0 min1 (Lp.currency W t 0) (Lp.currency W t 1) r)
    (value : ctx.value = 0) (notStatic : ctx.isStatic = false)
    (depth : 2 + max d0 d1 ≤ ctx.depthLeft) (rec : ctx.recipient = Posm.addr)
    (caller : ctx.caller = manager) (side : Lp.ApprovedOrOwner W a t)
    (part : x ≤ Lp.liquidity W t) (installed : W.state.getCode manager = managerCode)
    (fresh : Sh (Lp.callbackWorld W a) s [] Memory.empty g 0)
    (warm : manager ∈ s.accessedAddresses) (floor : 21471 ≤ g) (width : g < 2 ^ 256)
    (flag : U256.and 0xff (Lp.valsWith W a t x min0 min1).info = 0) :
    Lp.OwnerRemoves ⟨0, ctx, s⟩ (Lp.callbackWorld W a) (Lp.valsWith W a t x min0 min1)
      (Lp.modifyCalldata W t x) g T0 g0 g1 d0 d1 := by
  obtain ⟨site, walk, atCall, context, lo, hi, child, pending, _, spawned,
      grant, _, _, _, recipient, _, _, _, _, _, data, world, _, _, _, _,
      paid, access, bound, model, pendingEq⟩ :=
    Lp.callback_opens_modify (W := W) a t x _ _ r code fork packet value (by omega)
      rec caller side part installed fresh warm floor width
  change site.context = ctx at context
  rw [← context] at model
  rw [model, pendingEq] at spawned
  rw [model] at grant recipient data world
  refine ⟨site, walk, atCall, context, lo, hi, access, bound, spawned, grant,
    recipient, data, world, ?_⟩
  have request : Req site.context (Lp.valsWith W a t x min0 min1) := by
    rw [context]
    exact Lp.callback_reqWith W a t x min0 min1 _ _ r code fork packet value caller
  exact Lp.posm_takesAfterRemoval request flag paid (by rw [context]; exact notStatic)
    (by rw [context]; exact depth)

/-- After the bundled unsubscribe, the removal has no subscriber to notify. Its actual
two-word result drives the next action. The removal's checkpoint supplies token coverage
and zero allowances, and its posted credits determine the two payments in the call list.
Each positive take records its grant against the gas and depth floors of its payment. -/
theorem Lp.pair_finishRemovalKeptOfSeen {seenAt : CallMade → Prop} {site : Frame.Running} {W : World} {T0 : Nat}
    {a o r rword : Address} {t delta fees : U256} {x min0 min1 access charge g0 g1 d0 d1 : Nat}
    {after : World} {B0 B : RuleBook} {seeds listed : List Bytes} {U U0 : Int} {K K0 : Nat}
    {carry : World → Prop}
    (packet : site.context.calldata =
      Lp.callbackCalldataWith t x min0 min1 (Lp.currency W t 0) (Lp.currency W t 1) rword)
    (token : (Lp.poolKey W t).currency1 = B.token.addr)
    (fork : WalkRules site.context.block.fork) (siteGas : site.state.machine.gasMeasure < 2 ^ 63)
    (apart : Proof.PreApart (seeds ++ listed ++ constantPres))
    (member0 : deltaPre site.context.recipient (Lp.poolKey W t).currency0 ∈ seeds ++ listed)
    (tokenMember : deltaPre site.context.recipient B.token.addr ∈ seeds ++ listed)
    (pending : 0 ≤ U) (pending0 : 0 ≤ U0) (admitted : Lp.Admits r)
    (tokenOutside : ∀ ctx : CallContext, ctx.recipient = B.token.addr → ¬ Lp.Ours ctx)
    (firstPays : Lp.FirstAnswersAt seenAt (Lp.poolKey W t).currency0 B0 B r g0 d0)
    (tokenPays : ∀ c, seenAt c → ¬ Lp.Ours c.call.message.context → TransferAnswers B r g1 d1 c)
    (rules : Lp.PaymentRulesAt seenAt B)
    (posted : ∀ w key, carry w → carry (PoolManager.GasUnlock.takePostedWorld w managerWord.toAddress key))
    {record : Frame.Running → U256 → World → Prop}
    (capture : Lp.FirstOK (Lp.poolKey W t).currency0 B0 B (seeds ++ listed) U0 K0
      site.context.recipient after → record site delta after) :
    let ctx := site.context
    let v := Lp.valsWith W a t x min0 min1
    let child := modifyChild ctx (Lp.callbackWorld W a o) site.state v site.state.machine.gasLeft access
    let first := cw ctx 0x224
    let other := cw ctx 0x244
    let selected := takePairRecipient ctx after (cw ctx 0x264)
    let upper := delta.arithmeticShiftRight 128 - fees.arithmeticShiftRight 128
    let lower := U256.signextend 0xf delta - U256.signextend 0xf fees
    let packed := U256.or (upper <<< (128 : Nat)) (U256.and 0xffffffffffffffffffffffffffffffff lower)
    Lp.TakesAfterRemoval site v child T0 g0 g1 d0 d1 →
    NegativeModifyCallbackReceipt site child delta fees after charge → ChildKeeps child (CallView.CallsAre · []) →
    U256.signextend 0xf upper = upper → U256.signextend 0xf lower = lower →
    U256.sltCheck (U256.signextend 0xf (packed.arithmeticShiftRight 128)) 0 = 0 →
    U256.sltCheck (U256.signextend 0xf (U256.signextend 0xf packed)) 0 = 0 →
    PositionManager.GasCallback.LanesMeet packed v.m0 v.m1 →
    841 + 650 + Lp.pairNeed (Lp.poolKey W t).currency0 T0 g0 g1 + charge ≤ child.checkpoint.gasLeft + child.message.gas →
    child.checkpoint.gasLeft + child.message.gas + 347400 < 2 ^ 256 →
    Lp.TransferTracked seeds child →
    (∀ b ∈ B.token.reads ++ B.allowanceReads, manager ≠ b ∧ child.checkpoint.world.state.Protected b) →
    TokenState (seeds ++ listed) B.token U child.checkpoint.world K →
    (∀ s, B.allowance child.checkpoint.world manager s = 0) →
    (child.checkpoint.world.state.get B.token.addr).code.size ≠ 0 →
    Lp.FirstAt (Lp.poolKey W t).currency0 B0 (seeds ++ listed) U0 K0 child.checkpoint.world →
    TakePairStage ctx after first selected → TakePairStage ctx after other selected →
    Lp.EtherTokenPaymentSitesAt seenAt site 0x280 after seeds B0 B r → Lp.EtherTokenKeepSites site 0x280 after carry →
    PairTariffs site 0x280 first other selected after T0 36600 →
    ∃ out, RunKeeps site (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
      (Lp.OwnerFundedCallsKept o carry record (fun w => TokenState (seeds ++ listed) B.token U w K ∧
        deltaCount w ≤ 1) g0 d0 g1 d1 W a t x min0 min1 rword out.world) ∧
      (out.world.transientStorage.getD managerWord.toAddress .empty).get PoolManager.countSlotU256 = 0 := by
  intro ctx v child first other selected upper lower packed continueWith receipt quiet
    upperFits lowerFits upperOK lowerOK minima reserve width tracked layout covered zero code firstAt stage0 stage1 sites keeps tariffs
  obtain ⟨atPayout, zeroAtPayout⟩ := negativeRemoval_keeps_tokenState apart tracked receipt quiet layout covered zero
  have covered0 : (Lp.poolKey W t).currency0 ≠ 0 → TokenState (seeds ++ listed) B0.token U0 after K0 := by
    intro token0
    simp only [Lp.FirstAt, token0, ↓reduceIte] at firstAt
    exact (negativeRemoval_keeps_tokenState apart tracked receipt quiet firstAt.1 firstAt.2.1 firstAt.2.2).1
  have answer := receipt
  obtain ⟨spawn, credit0, credit1, count, running, state, gas, meter, sub, trail, entered, ⟨run⟩,
    settled, lowerGas, upperGas, _⟩ := receipt
  have fitsAfter : (Lp.poolKey W t).currency0 = 0 → totalEther after.state < 2 ^ 256 := by
    intro ether
    simp only [Lp.FirstAt, ether, ↓reduceIte] at firstAt
    exact (settle_fle (run_fle firstAt run (run_start_fle firstAt (Nat.le_refl _) entered)) settled).trans_lt
      firstAt
  have tokenCode := call_keeps_code code (Or.inl (show child.message.kind = .call from rfl)) entered run settled
  have nativeWord : first = (Lp.poolKey W t).currency0.toU256 := by
    change Bytes.toU256 (site.context.calldata.sliceD (U256.toNat 0x224) 32 0) = _
    rw [packet]
    exact Lp.callback_wordWith t x min0 min1 _ _ rword 0x224 17 _ (by decide +kernel) rfl
  have tokenWord : other = (Lp.poolKey W t).currency1.toU256 := by
    change Bytes.toU256 (site.context.calldata.sliceD (U256.toNat 0x244) 32 0) = _
    rw [packet]
    exact Lp.callback_wordWith t x min0 min1 _ _ rword 0x244 18 _ (by decide +kernel) rfl
  have firstAddr : first.toAddress = (Lp.poolKey W t).currency0 := by
    rw [nativeWord, toAddress_toU256]
  have otherAddr : other.toAddress = B.token.addr := by
    rw [tokenWord, toAddress_toU256, token]
  have need : takePairBodyGasOf first other T0 36600 g0 g1 = Lp.pairNeed (Lp.poolKey W t).currency0 T0 g0 g1 := by
    rw [takePairBodyGasOf_eq_toAddress, firstAddr, otherAddr, decide_eq_false B.token.addr_ne_zero]
    rfl
  have script := continueWith delta fees after charge answer upperFits lowerFits upperOK lowerOK
    minima (by change 841 + 650 + takePairBodyGasOf first other T0 36600 g0 g1 + charge ≤ _
               rw [need]; exact reserve) width
  obtain ⟨out, middle, tail, middleState, openCount, countZero, kept⟩ := Lp.pair_finishTakePairKeptAtOfSeen .leaf
    (C := child.message.context) (p := 0x280) (T0 := T0) fork script
    siteGas rfl fitsAfter apart member0
    tokenMember covered0 pending0 atPayout pending zeroAtPayout admitted tokenOutside firstPays tokenPays
    rules posted (by change first.toAddress = _; rw [nativeWord, toAddress_toU256])
    (by change other.toAddress = _; rw [tokenWord, toAddress_toU256, token]) B.token.addr_ne_zero
    (by change (after.state.get (other.and addrMask).toAddress).code.size ≠ 0
        rw [tokenWord, and_mask160_addr, toAddress_toU256, token, tokenCode]; exact code)
    credit0 credit1 count stage0 stage1 sites keeps tariffs
  have firstOK : Lp.FirstOK (Lp.poolKey W t).currency0 B0 B (seeds ++ listed) U0 K0 ctx.recipient after :=
    ⟨covered0, Lp.takePair_openCount (C := child.message.context) rfl
      (by change other.toAddress = _; rw [tokenWord, toAddress_toU256, token]) credit1 count,
      atPayout.2.2.imp fun _ related => related.1⟩
  refine ⟨out, tail.mono (fun items observed => ?_), countZero⟩
  refine ⟨site, access, after, middle, delta, fees, capture firstOK, ⟨middleState, openCount⟩, kept, ?_⟩
  exact Lp.WithdrawalCallbackRows.of_settled (o := o) site access after middle delta fees packet
    ⟨running, state, _, meter, sub, trail, entered, ⟨run⟩, settled⟩ quiet observed

/-- Specialize the owner's removal to the position manager's own payment records. -/
theorem Lp.pair_finishRemovalKept {root : CallMade} {site : Frame.Running} {W : World} {T0 : Nat}
    {a r rword : Address} {t delta fees : U256} {x min0 min1 access charge g0 g1 d0 d1 : Nat}
    {after : World} {B0 B : RuleBook} {seeds listed : List Bytes} {U U0 : Int} {K K0 : Nat}
    {carry : World → Prop}
    (packet : site.context.calldata =
      Lp.callbackCalldataWith t x min0 min1 (Lp.currency W t 0) (Lp.currency W t 1) rword)
    (token : (Lp.poolKey W t).currency1 = B.token.addr)
    (fork : WalkRules site.context.block.fork) (siteGas : site.state.machine.gasMeasure < 2 ^ 63)
    (apart : Proof.PreApart (seeds ++ listed ++ constantPres))
    (member0 : deltaPre site.context.recipient (Lp.poolKey W t).currency0 ∈ seeds ++ listed)
    (tokenMember : deltaPre site.context.recipient B.token.addr ∈ seeds ++ listed)
    (pending : 0 ≤ U) (pending0 : 0 ≤ U0) (ours : Lp.Ours root.call.message.context) (admitted : Lp.Admits r)
    (tokenOutside : ∀ ctx : CallContext, ctx.recipient = B.token.addr → ¬ Lp.Ours ctx)
    (firstPays : Lp.FirstPaysOut (Lp.poolKey W t).currency0 B0 B r g0 d0 root.attempt) (tokenPays : TokenPaysOut B r g1 d1 root.attempt)
    (rules : KeepsRulesInside B root.attempt)
    (posted : ∀ w key, carry w → carry (PoolManager.GasUnlock.takePostedWorld w managerWord.toAddress key)) :
    let ctx := site.context
    let v := Lp.valsWith W a t x min0 min1
    let child := modifyChild ctx (Lp.callbackWorld W a) site.state v site.state.machine.gasLeft access
    let first := cw ctx 0x224
    let other := cw ctx 0x244
    let selected := takePairRecipient ctx after (cw ctx 0x264)
    let upper := delta.arithmeticShiftRight 128 - fees.arithmeticShiftRight 128
    let lower := U256.signextend 0xf delta - U256.signextend 0xf fees
    let packed := U256.or (upper <<< (128 : Nat)) (U256.and 0xffffffffffffffffffffffffffffffff lower)
    Lp.TakesAfterRemoval site v child T0 g0 g1 d0 d1 →
    NegativeModifyCallbackReceipt site child delta fees after charge → ChildKeeps child (CallView.CallsAre · []) →
    U256.signextend 0xf upper = upper → U256.signextend 0xf lower = lower →
    U256.sltCheck (U256.signextend 0xf (packed.arithmeticShiftRight 128)) 0 = 0 →
    U256.sltCheck (U256.signextend 0xf (U256.signextend 0xf packed)) 0 = 0 →
    PositionManager.GasCallback.LanesMeet packed v.m0 v.m1 →
    841 + 650 + Lp.pairNeed (Lp.poolKey W t).currency0 T0 g0 g1 + charge ≤ child.checkpoint.gasLeft + child.message.gas →
    child.checkpoint.gasLeft + child.message.gas + 347400 < 2 ^ 256 →
    Lp.TransferTracked seeds child →
    (∀ b ∈ B.token.reads ++ B.allowanceReads, manager ≠ b ∧ child.checkpoint.world.state.Protected b) →
    TokenState (seeds ++ listed) B.token U child.checkpoint.world K →
    (∀ s, B.allowance child.checkpoint.world manager s = 0) →
    (child.checkpoint.world.state.get B.token.addr).code.size ≠ 0 →
    Lp.FirstAt (Lp.poolKey W t).currency0 B0 (seeds ++ listed) U0 K0 child.checkpoint.world →
    TakePairStage ctx after first selected → TakePairStage ctx after other selected →
    Lp.EtherTokenPaymentSites root site 0x280 after seeds B0 B r → Lp.EtherTokenKeepSites site 0x280 after carry →
    PairTariffs site 0x280 first other selected after T0 36600 →
    ∃ out, RunKeeps site (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
      (Lp.WithdrawalFundedCallsKept carry (Lp.FirstOK (Lp.poolKey W t).currency0 B0 B (seeds ++ listed) U0 K0
        site.context.recipient) (fun w => TokenState (seeds ++ listed) B.token U w K ∧
        deltaCount w ≤ 1) g0 d0 g1 d1 W a t x min0 min1 rword out.world) ∧
      (out.world.transientStorage.getD managerWord.toAddress .empty).get PoolManager.countSlotU256 = 0 :=
  Lp.pair_finishRemovalKeptOfSeen (o := Posm.addr) (a := a) (access := access) (charge := charge) (delta := delta)
    (fees := fees) (after := after) (T0 := T0) packet token fork siteGas apart member0 tokenMember
    pending pending0 admitted tokenOutside (firstPays.answersAt ours)
    (fun _ found outside => tokenPays.at_raw_payment ours outside found) (rules.at_payment ours) posted
    (record := fun _ _ => Lp.FirstOK (Lp.poolKey W t).currency0 B0 B (seeds ++ listed) U0 K0
      site.context.recipient) id

/-- `Lp.pair_finishRemovalKept` with no carry. -/
theorem Lp.pair_finishRemoval {root : CallMade} {site : Frame.Running} {W : World} {T0 : Nat}
    {a r rword : Address} {t delta fees : U256} {x min0 min1 access charge g0 g1 d0 d1 : Nat}
    {after : World} {B0 B : RuleBook} {seeds listed : List Bytes} {U U0 : Int} {K K0 : Nat}
    (packet : site.context.calldata =
      Lp.callbackCalldataWith t x min0 min1 (Lp.currency W t 0) (Lp.currency W t 1) rword)
    (token : (Lp.poolKey W t).currency1 = B.token.addr)
    (paid : site.state.memory.size = 992) (notStatic : site.context.isStatic = false)
    (depth : 2 + max d0 d1 ≤ site.context.depthLeft) (siteGas : site.state.machine.gasMeasure < 2 ^ 63)
    (apart : Proof.PreApart (seeds ++ listed ++ constantPres))
    (member0 : deltaPre site.context.recipient (Lp.poolKey W t).currency0 ∈ seeds ++ listed)
    (tokenMember : deltaPre site.context.recipient B.token.addr ∈ seeds ++ listed)
    (pending : 0 ≤ U) (pending0 : 0 ≤ U0) (ours : Lp.Ours root.call.message.context) (admitted : Lp.Admits r)
    (tokenOutside : ∀ ctx : CallContext, ctx.recipient = B.token.addr → ¬ Lp.Ours ctx)
    (firstPays : Lp.FirstPaysOut (Lp.poolKey W t).currency0 B0 B r g0 d0 root.attempt) (tokenPays : TokenPaysOut B r g1 d1 root.attempt)
    (rules : KeepsRulesInside B root.attempt) :
    let ctx := site.context
    let v := Lp.valsWith W a t x min0 min1
    let child := modifyChild ctx (Lp.callbackWorld W a) site.state v site.state.machine.gasLeft access
    let first := cw ctx 0x224
    let other := cw ctx 0x244
    let selected := takePairRecipient ctx after (cw ctx 0x264)
    let upper := delta.arithmeticShiftRight 128 - fees.arithmeticShiftRight 128
    let lower := U256.signextend 0xf delta - U256.signextend 0xf fees
    let packed := U256.or (upper <<< (128 : Nat)) (U256.and 0xffffffffffffffffffffffffffffffff lower)
    Req ctx v → U256.and 0xff v.info = 0 →
    NegativeModifyCallbackReceipt site child delta fees after charge → ChildKeeps child (CallView.CallsAre · []) →
    U256.signextend 0xf upper = upper → U256.signextend 0xf lower = lower →
    U256.sltCheck (U256.signextend 0xf (packed.arithmeticShiftRight 128)) 0 = 0 →
    U256.sltCheck (U256.signextend 0xf (U256.signextend 0xf packed)) 0 = 0 →
    PositionManager.GasCallback.LanesMeet packed v.m0 v.m1 →
    841 + 650 + Lp.pairNeed (Lp.poolKey W t).currency0 T0 g0 g1 + charge ≤ child.checkpoint.gasLeft + child.message.gas →
    child.checkpoint.gasLeft + child.message.gas + 347400 < 2 ^ 256 →
    Lp.TransferTracked seeds child →
    (∀ b ∈ B.token.reads ++ B.allowanceReads, manager ≠ b ∧ child.checkpoint.world.state.Protected b) →
    TokenState (seeds ++ listed) B.token U child.checkpoint.world K →
    (∀ s, B.allowance child.checkpoint.world manager s = 0) →
    (child.checkpoint.world.state.get B.token.addr).code.size ≠ 0 →
    Lp.FirstAt (Lp.poolKey W t).currency0 B0 (seeds ++ listed) U0 K0 child.checkpoint.world →
    TakePairStage ctx after first selected → TakePairStage ctx after other selected →
    Lp.EtherTokenPaymentSites root site 0x280 after seeds B0 B r →
    PairTariffs site 0x280 first other selected after T0 36600 →
    ∃ out, RunKeeps site (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
      (Lp.WithdrawalFundedCalls (Lp.FirstOK (Lp.poolKey W t).currency0 B0 B (seeds ++ listed) U0 K0
        site.context.recipient) (fun w => TokenState (seeds ++ listed) B.token U w K ∧
        deltaCount w ≤ 1) g0 d0 g1 d1 W a t x min0 min1 rword) ∧
      (out.world.transientStorage.getD managerWord.toAddress .empty).get PoolManager.countSlotU256 = 0 := by
  intro ctx v child first other selected upper lower packed req flag receipt quiet
    upperFits lowerFits upperOK lowerOK minima reserve width tracked layout covered zero code firstAt stage0 stage1 sites
    tariffs
  obtain ⟨out, run, countZero⟩ := Lp.pair_finishRemovalKept (carry := fun _ => True) packet
    token req.fork siteGas apart member0 tokenMember pending pending0 ours admitted tokenOutside
    firstPays tokenPays rules (fun _ _ _ => trivial)
    (Lp.posm_takesAfterRemoval req flag paid notStatic depth) receipt quiet upperFits lowerFits upperOK
    lowerOK minima reserve width tracked layout covered zero code firstAt stage0 stage1 sites
    (Lp.EtherTokenKeepSites.trivial site 0x280 after) tariffs
  exact ⟨out, run.mono fun _ kept => kept.funded, countZero⟩

end Blanc.V4

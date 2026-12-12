import Blanc.Composition.Uniswap.V4.Proof.WithdrawalTakeSolvencyDebit

/-! # Coverage at the two payment calls of a withdrawal -/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4
open PoolManager.GasUnlock (takePostedWorld TakeTransferReturn)
open PositionManager.GasCallback (TakePairTransferWithPostedWorld currencyDeltaKey takePairCredit)
open PositionManager.GasToCall (managerWord)
open Headline

/-- A payment recorded at the frame spawned by the take. The predicate
`seenAt` locates it in the trace used to justify the payment rules. On a successful return its recorded continuation has the settled world. -/
structure Lp.ReachedPaymentAt (seenAt : CallMade → Prop) (child : Frame) (c : CallMade) : Prop where
  message : c.call.message = child.message
  item : CallItemOf child c.call c.inside
  seen : seenAt c
  after_success : ∀ out gas meter world sub trail,
    c.call.result = .ok (.success out gas meter world sub trail) → c.after = world

/-- Payment records in the position manager's own calls. -/
def Lp.inWithdrawal (root c : CallMade) : Prop :=
  CallView.Item.call c.call c.inside c.after ∈ ownCalls root.inside

/-- For a position manager withdrawal the enclosing call supplies the trace. -/
abbrev Lp.ReachedPayment (root : CallMade) := Lp.ReachedPaymentAt (Lp.inWithdrawal root)

/-- The second book's rules at a successful payment, including its committed children. -/
def Lp.PaymentRulesAt (seenAt : CallMade → Prop) (B : RuleBook) : Prop :=
  ∀ c, seenAt c → ¬ Lp.Ours c.call.message.context → CallView.succeeded c.call.result = true →
    RulesOver B c.call.start [.call c.call (CallView.keeping (fun _ => False) c.inside) c.after] c.after

/-- A prefix reaching the payment supplies its trace record even when the
enclosing take later fails. The inclusion follows the enclosing contract calls. -/
theorem Lp.ReachedPayment.of_prefix {root : CallMade} {start site : Frame.Running}
    {exit : Except Fault Frame.Exit} {child : Frame} {p : Pending} {pc : Nat}
    (run : Frame.Run start (.exit exit)) (path : Frame.Run.Prefix start site)
    (spawn : step site = .ok (.spawn child p pc)) (room : child.checkpoint.stack.length < 1024)
    (fork : site.context.block.rules.stateGas = none)
    (enclosed : ∀ i ∈ ownCalls (CallView.tried run), i ∈ ownCalls root.inside) :
    ∃ c, c.call.caller = some site.context ∧ Lp.ReachedPayment root child c := by
  obtain ⟨made, inside, after, caller, msg, item, seen, returned⟩ :=
    payment_at_reached_site_world run path spawn room fork
  exact ⟨⟨made, inside, after⟩, caller, msg, item, enclosed _ seen, returned⟩

/-- At a payment reached by a take, the EVM's bound on the child's output
follows from the take's gas grant. This also covers precompile replies. -/
theorem Lp.takePayment_reply_width {take child : Frame} {start site : Frame.Running}
    {p : Pending} {pc gas : Nat} {c : CallMade} {out : Bytes} {world : World}
    (entered : enter take = .run start) (path : Frame.Run.Prefix start site)
    (spawn : step site = .ok (.spawn child p pc)) (fork : take.message.context.block.rules.stateGas = none)
    (grant : take.message.gas < 2 ^ 63) (item : CallItemOf child c.call c.inside)
    (returns : ReturnsWithin c gas out world) : out.length < 2 ^ 256 := by
  let tail := Frame.Run.canonical site
  let F : Frame.Run.Node := ⟨start, _, Frame.Run.append path tail⟩
  let N : Frame.Run.Node := ⟨site, _, tail⟩
  have inside : N ∈ Frame.Run.spine F.run :=
    (Frame.Run.Node.prefix_iff_mem_spine F N).mp ⟨path, rfl, rfl⟩
  obtain ⟨v, same, visit⟩ := spine_visit_exists inside
  have rules : start.context.block.rules.stateGas = none := by rwa [Frame.enter_run_context entered]
  have siteRules := Frame.Run.visits_block F.run visit
  have bound := Frame.Run.visits_memoryPotential_le F.run rules visit
  rw [same] at bound siteRules
  have size : Machine.memoryPotential start.state.machine < 2 ^ 63 := by
    obtain ⟨_, _, machine⟩ := Frame.enterWith_run (f := take) (start := take.startState) entered
    have empty : start.state.machine.memory.size = 0 := by rw [machine]; rfl
    unfold Machine.memoryPotential
    rw [enter_run_gasMeasure entered, empty]
    exact grant
  obtain ⟨⟨left, meter, sub, trail, ok, _⟩, _⟩ := returns
  have result : Frame.ChildResult child c.call.result := by
    rcases item with ⟨_, done, _, _⟩ | ⟨_, _, _, run, ran, _, recorded, _⟩
    · exact .done done
    · rw [recorded, ← (Frame.run_iff ..).mp ⟨run⟩]
      exact .ran ran
  rw [ok] at result
  have width := step_spawn_result_output_length_lt_two_pow_63 spawn
    (siteRules ▸ rules) (bound.trans_lt size) result
  exact Nat.lt_trans width (by decide)

/-- The transfer witness and the trace record describe the same outcome, even
when the child runs code before returning. -/
theorem Lp.takeReturn_result {child : Frame} {made : CallView.Call} {inside : List CallView.Item}
    {P : World → Prop} (item : CallItemOf child made inside) (result : TakeTransferReturn child P) :
    made.result = .ok (.success result.output result.gas result.meter result.world result.sub result.trail) := by
  exact result.recorded item

/-- Read the native-payment response at the ETH call the take actually
reaches. The recipient may itself call the manager during that payment. -/
theorem Lp.firstEtherTake_returnsWithin {seenAt : CallMade → Prop} {take : Frame} {posted : World}
    {r : Address} {amount : U256} {g d : Nat}
    (outside : ∀ ctx : CallContext, ctx.recipient = r → ¬ Lp.Ours ctx)
    (pays : ∀ c, seenAt c → ¬ Lp.Ours c.call.message.context → EtherPaymentAnswers r g d c)
    (payments : Lp.TakeNested take 0 posted (fun child => ∃ c, Lp.ReachedPaymentAt seenAt child c ∧
      IsManagerCall (.payEther r amount) c.call)) : Lp.TakeReturnsWithin take 0 posted g d := by
  intro running site child entered path atCall spawn checkpoint made
  obtain ⟨c, recorded, role⟩ := payments running site child entered path atCall spawn checkpoint made
  have answers := pays c recorded.seen (outside _ role.2.1.2)
  exact ⟨c, recorded.message, recorded.item, Lp.PaymentReturns.ether answers role⟩

/-- Strengthen the first ETH transfer's existing postcondition with coverage
and zero allowances of the second token in the very same returned world. -/
theorem Lp.firstEtherTake_with_coverage {seenAt : CallMade → Prop} {take : Frame} {before : World}
    {caller r : Address} {amount : U256} {seeds listed : List Bytes}
    {B : RuleBook} {U : Int} {K g d : Nat} {P : World → Prop}
    (apart : Proof.PreApart (seeds ++ listed ++ constantPres))
    (member : deltaPre caller 0 ∈ seeds ++ listed)
    (read : (before.transientStorage.getD manager .empty).get
      (PoolManager.deltaSlotU256 caller.toU256 (0 : Address).toU256) = amount)
    (positive : amount ≠ 0) (small : amount.toNat < 2 ^ 127) (token : B.token.addr ≠ 0)
    (unlocked : Unlocked before) (protectedManager : before.state.Protected manager)
    (fits : totalEther before.state < 2 ^ 256)
    (outside : ∀ ctx : CallContext, ctx.recipient = r → ¬ Lp.Ours ctx)
    (keeps : Lp.PaymentRulesAt seenAt B) (zero : ∀ spender, B.allowance before manager spender = 0)
    (covered : TokenState (seeds ++ listed) B.token U before K) :
    let posted := takePostedWorld before manager (PoolManager.deltaSlotU256 caller.toU256 (0 : Address).toU256)
    TakePairTransferWithPostedWorld take 0 posted g d P →
    Lp.TakeNested take 0 posted (Lp.TransferTracked seeds) →
    Lp.TakeNested take 0 posted (fun child => ∃ c, Lp.ReachedPaymentAt seenAt child c ∧
      IsManagerCall (.payEther r amount) c.call) →
    TakePairTransferWithPostedWorld take 0 posted g d (fun w =>
      (TokenState (seeds ++ listed) B.token U w K ∧ ∀ spender, B.allowance w manager spender = 0) ∧ P w) := by
  intro posted transfer tracks payments running site child entered path atCall spawn checkpoint gas depth nonstatic made
  obtain ⟨result, cap, accepted⟩ := transfer running site child entered path atCall spawn checkpoint gas depth nonstatic made
  obtain ⟨c, recorded, role⟩ := payments running site child entered path atCall spawn checkpoint made
  have settled := Lp.takeReturn_result recorded.item result
  have rules := keeps c recorded.seen (outside _ role.2.1.2) (by rw [settled]; rfl)
  rw [recorded.after_success _ _ _ _ _ _ settled] at rules
  have next := firstTake_keeps_secondToken apart member read positive small token.symm unlocked protectedManager
    checkpoint (tracks running site child entered path atCall spawn checkpoint made) recorded.message recorded.item role
    (outside _ role.2.1.2) (recorded.message.symm ▸ nonstatic) (.inr role.2.2.2) (fun _ => fits)
    settled rules zero covered
  exact ⟨⟨result.output, result.gas, result.meter, result.world, result.sub, result.trail,
    result.settled, next, result.post⟩, cap, accepted⟩

/-- **A token take's payment returns as the token's rule says**: coverage at the take's actual
checkpoint, with at most one other credit open (`Lp.takeCredit_funded`), and the public token
rule on the enclosing attempt discharge the token response. -/
theorem Lp.tokenTake_returnsWithin {seenAt : CallMade → Prop} {take : Frame} {B : RuleBook}
    {ctx : CallContext} {cur : U256} {r : Address} {S : List Bytes} {U : Int} {K g d : Nat}
    (covered : TokenState S B.token U take.checkpoint.world K) (pending : 0 ≤ U)
    (count : deltaCount take.checkpoint.world ≤ 1 ∨ ∃ c1, deltaCount take.checkpoint.world ≤ 2 ∧
      deltaPre ctx.recipient c1 ∈ S ∧ B.token.addr ≠ c1 ∧ delta take.checkpoint.world ctx.recipient c1 ≠ 0)
    (member : deltaPre ctx.recipient B.token.addr ∈ S)
    (token : cur.toAddress = B.token.addr) (small : (takePairCredit ctx take.checkpoint.world cur).toNat < 2 ^ 127)
    (positive : takePairCredit ctx take.checkpoint.world cur ≠ 0)
    (outside : ∀ context : CallContext, context.recipient = B.token.addr → ¬ Lp.Ours context)
    (pays : ∀ c, seenAt c → ¬ Lp.Ours c.call.message.context → TransferAnswers B r g d c)
    (fork : take.message.context.block.rules.stateGas = none)
    (grant : take.message.gas < 2 ^ 63) :
    let posted := takePostedWorld take.checkpoint.world managerWord.toAddress (currencyDeltaKey ctx cur)
    Lp.TakeNested take (cur.and addrMask) posted (fun child => ∃ c, Lp.ReachedPaymentAt seenAt child c ∧
      IsManagerCall (.transfer B.token.addr r (takePairCredit ctx take.checkpoint.world cur)) c.call) →
    Lp.TakeReturnsWithin take (cur.and addrMask) posted g d := by
  intro posted payments running site child entered path atCall spawn checkpoint made
  obtain ⟨c, recorded, role⟩ := payments running site child entered path atCall spawn checkpoint made
  obtain ⟨prefixPath⟩ := path
  have width := fun out world (returned : ReturnsWithin c g out world) =>
    Lp.takePayment_reply_width entered prefixPath spawn fork grant recorded.item returned
  have answers := pays c recorded.seen (outside _ role.2.1.2)
  exact ⟨c, recorded.message, recorded.item, Lp.takePaymentReturns covered.coveredAt pending count
    member token small positive recorded.message recorded.item checkpoint role answers width⟩

/-- Use coverage handed to the second take at its actual checkpoint and the
token rule at the reached call to discharge the token response. -/
theorem Lp.secondTokenTake_returnsWithin {seenAt : CallMade → Prop} {take : Frame} {B : RuleBook}
    {ctx : CallContext} {cur : U256} {r : Address} {S : List Bytes} {U : Int} {K g d : Nat}
    (covered : TokenState S B.token U take.checkpoint.world K) (pending : 0 ≤ U)
    (single : deltaCount take.checkpoint.world ≤ 1) (member : deltaPre ctx.recipient B.token.addr ∈ S)
    (token : cur.toAddress = B.token.addr) (small : (takePairCredit ctx take.checkpoint.world cur).toNat < 2 ^ 127)
    (positive : takePairCredit ctx take.checkpoint.world cur ≠ 0)
    (outside : ∀ context : CallContext, context.recipient = B.token.addr → ¬ Lp.Ours context)
    (pays : ∀ c, seenAt c → ¬ Lp.Ours c.call.message.context → TransferAnswers B r g d c)
    (fork : take.message.context.block.rules.stateGas = none)
    (grant : take.message.gas < 2 ^ 63) :
    let posted := takePostedWorld take.checkpoint.world managerWord.toAddress (currencyDeltaKey ctx cur)
    Lp.TakeNested take (cur.and addrMask) posted (fun child => ∃ c, Lp.ReachedPaymentAt seenAt child c ∧
      IsManagerCall (.transfer B.token.addr r (takePairCredit ctx take.checkpoint.world cur)) c.call) →
    Lp.TakeReturnsWithin take (cur.and addrMask) posted g d :=
  Lp.tokenTake_returnsWithin covered pending (.inl single) member token small positive outside
    pays fork grant

open PoolManager.GasModify (tget)

/-- Posting a take only writes transient storage. The accounting relation
needed to preserve the count therefore comes from coverage before the debit. -/
theorem Lp.takePosted_countEvidence {take : Frame} {cur key : U256} {before : World}
    {seeds listed : List Bytes} {B : Token} {U : Int} {K : Nat}
    (apart : Proof.PreApart (seeds ++ listed ++ constantPres))
    (covered : TokenState (seeds ++ listed) B U before K)
    (tracked : Lp.TakeNested take cur (takePostedWorld before managerWord.toAddress key)
      (Lp.TransferTracked seeds)) :
    Lp.TakeCountEvidence take cur (takePostedWorld before managerWord.toAddress key) := by
  obtain ⟨_, _, G, related, _⟩ := covered
  refine ⟨seeds, listed, G, apart, Proof.relOn_sload ?_ related, tracked⟩
  intro k
  unfold sload
  rw [takePostedWorld_state]

open PositionManager.GasCallback (TakePairStage takePair_debitSlot)

/-- The ETH arm supplies the stage, count, remaining credit, token coverage
and allowances in one returned world for the callback's second arm. -/
theorem Lp.firstEtherTake_countPost {seenAt : CallMade → Prop} {take : Frame} {before : World}
    {ctx managerCtx : CallContext} {first other selected : U256} {r : Address}
    {seeds listed : List Bytes} {B : RuleBook} {U : Int} {K g d : Nat}
    (recipient : managerCtx.recipient = managerWord.toAddress) (native : first.and addrMask = 0)
    (stage : TakePairStage ctx before first selected) (positive : takePairCredit ctx before first ≠ 0)
    (token : B.token.addr ≠ 0) (otherToken : other.and addrMask ≠ 0)
    (apart : Proof.PreApart (seeds ++ listed ++ constantPres)) (member : deltaPre ctx.recipient 0 ∈ seeds ++ listed)
    (fits : totalEther before.state < 2 ^ 256) (admitted : Lp.Admits r)
    (pays : ∀ c, seenAt c → ¬ Lp.Ours c.call.message.context → EtherPaymentAnswers r g d c)
    (keeps : Lp.PaymentRulesAt seenAt B) (zero : ∀ spender, B.allowance before manager spender = 0)
    (covered : TokenState (seeds ++ listed) B.token U before K) :
    let posted := takePostedWorld before managerWord.toAddress (currencyDeltaKey ctx first)
    TakePairStage ctx posted other selected → (posted.state.get (other.and addrMask).toAddress).code.size ≠ 0 →
    Lp.TakeNested take 0 posted (Lp.TransferTracked seeds) →
    Lp.TakeNested take 0 posted (fun child => ∃ c, Lp.ReachedPaymentAt seenAt child c ∧
      IsManagerCall (.payEther r (takePairCredit ctx before first)) c.call) →
    TakePairTransferWithPostedWorld take 0 posted g d (fun w =>
      (TokenState (seeds ++ listed) B.token U w K ∧ ∀ spender, B.allowance w manager spender = 0) ∧
      TakePairStage ctx w other selected ∧
      tget w managerCtx PoolManager.countSlotU256 = tget posted managerCtx PoolManager.countSlotU256 ∧
      tget w managerCtx (currencyDeltaKey ctx other) = tget posted managerCtx (currencyDeltaKey ctx other)) := by
  intro posted secondStage code tracked payments
  have outside (c : CallContext) (hr : c.recipient = r) : ¬ Lp.Ours c :=
    fun h => h.elim (fun a => admitted.1 (hr.symm.trans a.1)) (fun a => admitted.2.1 (hr.symm.trans a.1))
  have returns := Lp.firstEtherTake_returnsWithin outside pays payments
  have books := Lp.takePosted_countEvidence apart covered tracked
  have counted := returns.firstPost books recipient secondStage otherToken code
  have key : PoolManager.deltaSlotU256 ctx.recipient.toU256 (0 : Address).toU256 = currencyDeltaKey ctx first := by
    have h : PoolManager.deltaSlotU256 ctx.recipient.toU256 (first.and addrMask) = currencyDeltaKey ctx first :=
      takePair_debitSlot ctx first
    rwa [native] at h
  have read : (before.transientStorage.getD manager .empty).get
      (PoolManager.deltaSlotU256 ctx.recipient.toU256 (0 : Address).toU256) = takePairCredit ctx before first := by
    rw [key, takePairCredit, managerWord_toAddress]
  have unlocked : Unlocked before := by
    intro eq
    apply stage.unlocked positive
    rw [managerWord_toAddress, unlockKey_word, PoolManager.unlockedSlotU256_eq]
    exact U256.toNat_inj _ _ eq
  have protectedManager := Lp.manager_protected stage.installed
  rw [managerWord_toAddress] at protectedManager
  have postedKey : posted = takePostedWorld before manager
      (PoolManager.deltaSlotU256 ctx.recipient.toU256 (0 : Address).toU256) := by
    rw [key, ← managerWord_toAddress]
  rw [postedKey] at counted tracked payments ⊢
  exact Lp.firstEtherTake_with_coverage apart member read positive (stage.fits positive) token unlocked
    protectedManager fits outside keeps zero covered counted tracked payments

/-- At the second take, the count and credit words from the callback supply
the funds bound. The transfer then returns with the posted count preserved,
as required for the manager to close the withdrawal. -/
theorem Lp.secondTokenTake_countPost {seenAt : CallMade → Prop} {take : Frame} {B : RuleBook}
    {ctx managerCtx : CallContext} {cur low : U256} {r : Address} {seeds listed : List Bytes}
    {U : Int} {K g d : Nat} (recipient : managerCtx.recipient = managerWord.toAddress)
    (apart : Proof.PreApart (seeds ++ listed ++ constantPres))
    (covered : TokenState (seeds ++ listed) B.token U take.checkpoint.world K) (pending : 0 ≤ U)
    (read : tget take.checkpoint.world managerCtx (currencyDeltaKey ctx cur) = low)
    (count : tget take.checkpoint.world managerCtx PoolManager.countSlotU256 = if low = 0 then 0 else 1)
    (member : deltaPre ctx.recipient B.token.addr ∈ seeds ++ listed) (token : cur.toAddress = B.token.addr)
    (small : low.toNat < 2 ^ 127) (positive : takePairCredit ctx take.checkpoint.world cur ≠ 0)
    (outside : ∀ context : CallContext, context.recipient = B.token.addr → ¬ Lp.Ours context)
    (pays : ∀ c, seenAt c → ¬ Lp.Ours c.call.message.context → TransferAnswers B r g d c)
    (fork : take.message.context.block.rules.stateGas = none)
    (grant : take.message.gas < 2 ^ 63) :
    let posted := takePostedWorld take.checkpoint.world managerWord.toAddress (currencyDeltaKey ctx cur)
    Lp.TakeNested take (cur.and addrMask) posted (fun child => ∃ c, Lp.ReachedPaymentAt seenAt child c ∧
      IsManagerCall (.transfer B.token.addr r (takePairCredit ctx take.checkpoint.world cur)) c.call) →
    Lp.TakeNested take (cur.and addrMask) posted (Lp.TransferTracked seeds) → posted.state.Protected manager →
    TakePairTransferWithPostedWorld take (cur.and addrMask) posted g d
      (fun w => tget w managerCtx PoolManager.countSlotU256 = tget posted managerCtx PoolManager.countSlotU256) := by
  intro posted payments tracked prot
  have books := Lp.takePosted_countEvidence apart covered tracked
  have credit : takePairCredit ctx take.checkpoint.world cur = low := by
    simpa only [tget, recipient, takePairCredit] using read
  have bounded : deltaCount take.checkpoint.world ≤ 1 := by
    rw [ite_eq_right (fun zero => positive (credit.trans zero))] at count
    unfold tget at count
    rw [recipient, managerWord_toAddress, PoolManager.countSlotU256_eq] at count
    exact (congrArg U256.toNat count).le
  have returns := Lp.secondTokenTake_returnsWithin covered pending bounded member token
    (credit ▸ small) positive outside pays fork grant payments
  have counted := returns.countPost books recipient prot
  exact Lp.takeTransfer_of_frames counted tracked fun _ result _ _ => result.post.1

/-- **The first take in a token** `B0`, other than the second take's token `B`. Coverage of `B0`
at the takes' start world funds its credit with the second credit open beside it, so its transfer
returns as `B0`'s rule says; and, as for ether (`Lp.firstEtherTake_countPost`), the second token's
coverage and zero allowances, the second take's stage, the count and the second credit come out in
the world the transfer returns in. -/
theorem Lp.firstTokenTake_countPost {seenAt : CallMade → Prop} {take : Frame} {before : World}
    {ctx managerCtx : CallContext} {first other selected : U256} {r : Address}
    {seeds listed : List Bytes} {B0 B : RuleBook} {U U0 : Int} {K K0 g d : Nat}
    (recipient : managerCtx.recipient = managerWord.toAddress) (world : take.checkpoint.world = before)
    (tokenFirst : first.toAddress = B0.token.addr) (distinct : B0.token.addr ≠ B.token.addr)
    (stage : TakePairStage ctx before first selected) (positive : takePairCredit ctx before first ≠ 0)
    (otherToken : other.and addrMask ≠ 0) (apart : Proof.PreApart (seeds ++ listed ++ constantPres))
    (member0 : deltaPre ctx.recipient B0.token.addr ∈ seeds ++ listed)
    (member : deltaPre ctx.recipient B.token.addr ∈ seeds ++ listed)
    (count : deltaCount before ≤ 1 ∨
      deltaCount before ≤ 2 ∧ delta before ctx.recipient B.token.addr ≠ 0)
    (outside0 : ∀ context : CallContext, context.recipient = B0.token.addr → ¬ Lp.Ours context)
    (pays : ∀ c, seenAt c → ¬ Lp.Ours c.call.message.context → TransferAnswers B0 r g d c)
    (fork : take.message.context.block.rules.stateGas = none) (grant : take.message.gas < 2 ^ 63)
    (covered0 : TokenState (seeds ++ listed) B0.token U0 before K0) (pending0 : 0 ≤ U0)
    (keeps : Lp.PaymentRulesAt seenAt B) (zero : ∀ spender, B.allowance before manager spender = 0)
    (covered : TokenState (seeds ++ listed) B.token U before K) :
    let posted := takePostedWorld before managerWord.toAddress (currencyDeltaKey ctx first)
    TakePairStage ctx posted other selected → (posted.state.get (other.and addrMask).toAddress).code.size ≠ 0 →
    Lp.TakeNested take (first.and addrMask) posted (Lp.TransferTracked seeds) →
    Lp.TakeNested take (first.and addrMask) posted (fun child => ∃ c, Lp.ReachedPaymentAt seenAt child c ∧
      IsManagerCall (.transfer B0.token.addr r (takePairCredit ctx before first)) c.call) →
    TakePairTransferWithPostedWorld take (first.and addrMask) posted g d (fun w =>
      (TokenState (seeds ++ listed) B.token U w K ∧ ∀ spender, B.allowance w manager spender = 0) ∧
      TakePairStage ctx w other selected ∧
      tget w managerCtx PoolManager.countSlotU256 = tget posted managerCtx PoolManager.countSlotU256 ∧
      tget w managerCtx (currencyDeltaKey ctx other) = tget posted managerCtx (currencyDeltaKey ctx other)) := by
  subst world
  intro posted secondStage code tracked payments
  have returns := Lp.tokenTake_returnsWithin covered0 pending0
    (count.imp_right fun ⟨double, live⟩ => ⟨B.token.addr, double, member, distinct, live⟩)
    member0 tokenFirst (stage.fits positive) positive outside0 pays fork grant payments
  have books := Lp.takePosted_countEvidence apart covered tracked
  have counted := returns.firstPost books recipient secondStage otherToken code
  have key : PoolManager.deltaSlotU256 ctx.recipient.toU256 B0.token.addr.toU256 =
      currencyDeltaKey ctx first := by
    have h : PoolManager.deltaSlotU256 ctx.recipient.toU256 (first.and addrMask) = currencyDeltaKey ctx first :=
      takePair_debitSlot ctx first
    rwa [and_mask160, tokenFirst] at h
  have read : (take.checkpoint.world.transientStorage.getD manager .empty).get
      (PoolManager.deltaSlotU256 ctx.recipient.toU256 B0.token.addr.toU256) =
        takePairCredit ctx take.checkpoint.world first := by
    rw [key, takePairCredit, managerWord_toAddress]
  have unlocked : Unlocked take.checkpoint.world := by
    intro eq
    apply stage.unlocked positive
    rw [managerWord_toAddress, unlockKey_word, PoolManager.unlockedSlotU256_eq]
    exact U256.toNat_inj _ _ eq
  have protectedManager := Lp.manager_protected stage.installed
  rw [managerWord_toAddress] at protectedManager
  have postedKey : posted = takePostedWorld take.checkpoint.world manager
      (PoolManager.deltaSlotU256 ctx.recipient.toU256 B0.token.addr.toU256) := by
    rw [key, ← managerWord_toAddress]
  rw [← key, managerWord_toAddress] at counted
  rw [postedKey] at tracked payments ⊢
  intro running site child entered path atCall spawn checkpoint gas depth nonstatic made
  obtain ⟨result, cap, accepted⟩ := counted running site child entered path atCall spawn checkpoint gas depth
    nonstatic made
  obtain ⟨c, recorded, role⟩ := payments running site child entered path atCall spawn checkpoint made
  have settled := Lp.takeReturn_result recorded.item result
  have rules := keeps c recorded.seen (outside0 _ role.2.1.2) (by rw [settled]; rfl)
  rw [recorded.after_success _ _ _ _ _ _ settled] at rules
  have next := firstTake_keeps_secondToken apart member0 read positive (stage.fits positive) distinct
    unlocked protectedManager checkpoint (tracked running site child entered path atCall spawn checkpoint made)
    recorded.message recorded.item role (outside0 _ role.2.1.2) (recorded.message.symm ▸ nonstatic)
    (.inl role.2.1.2) (fun value => absurd (by rw [← recorded.message]; exact role.2.2.2.2.1) value)
    settled rules zero covered
  exact ⟨⟨result.output, result.gas, result.meter, result.world, result.sub, result.trail,
    result.settled, next, result.post⟩, cap, accepted⟩

end Blanc.V4

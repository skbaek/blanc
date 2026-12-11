import Blanc.Uniswap.V4.Proof.WithdrawalJoin
import Blanc.Uniswap.V4.Proof.WithdrawalJoinZero
import Blanc.Uniswap.V4.Proof.WithdrawalJoinLimit
import Blanc.Uniswap.V4.Proof.WithdrawalJoinBooks
import Blanc.Uniswap.V4.Proof.WithdrawalLiquidityKept
import Blanc.Chain.CodeHistoryTop
import Blanc.Chain.WordsHistoryMessage
import Blanc.Chain.WordsHistorySettlement
import Blanc.Uniswap.V4.Proof.SolvencyCallCore

/-!
# The withdrawal join, for the transaction

`withdrawal_join_of_frame` (`WithdrawalJoin.lean`) concludes `WithdrawnIn` for a call item of the
request's frame. This module bridges to the transaction that carries the request:

* the transaction's own call (`ownCall execution`) is entered at its first instruction, with the
  request's message (`Lp.prepare_frame_of_carries`, `Lp.entered_of_prepares`), and the walk's
  start shape (`Sh`) holds there;
* the two contracts' code and their transient words where the call's code starts are those of
  the state the transaction lands in, whose transient storage is empty
  (`Lp.entryWorld_of_prepares`);
* what that call kept is `executionDid execution` once it succeeded (`withdrawnIn_executionDid`);
* the transaction runs (`Ran`) once its call succeeded with a refund counter that is not
  negative (`Lp.ran_of_isRun`).

`withdrawal_join_of_execution` is the join for the transaction's own call, with the request's
deadline and minima left general; `v4_withdrawn_of_sends` states it with the premises phrased as
`v4_withdraws_headline` phrases them.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.UniswapV4
open PositionManager.GasCallback (modifyChild NegativeModifyCallbackReceipt)

/-! ### What preparing the transaction gives -/

/-- The position manager's deployed runtime is not empty. -/
theorem Posm.code_size_ne : Posm.code.size ≠ 0 := by decide +kernel

/-- A top-level call input without state gas, with no authorization list and code that is not a
delegation designator, is prepared as itself. -/
theorem Lp.topPrepare_call_self {input : TopLevel.Input} {m : Message} {cp : Frame.State} {r : Nat}
    (noGas : input.message.context.block.rules.stateGas = none) (call : input.message.kind = .call)
    (auths : input.authorizationList = [])
    (direct : input.message.context.block.rules.delegatedCodeAddress input.message.context.code = none)
    (h : TopLevel.prepare input = .ok (.frame m cp r)) : m = input.message ∧ cp = input.checkpoint := by
  simp only [TopLevel.prepare, noGas, TopLevel.prepareWithoutStateGas, call,
    TopLevel.applyAuthorizations, auths, List.isEmpty_nil, Bool.or_true, ↓reduceIte] at h
  simp only [bind, Except.bind, TopLevel.resolveCodeDelegation, direct, Except.ok.injEq,
    TopLevel.Prepared.frame.injEq] at h
  exact ⟨h.1.symm, h.2.1.symm⟩

/-- **The input a transaction to `dest` prepares**: a call to `dest` with the transaction's data and
the code at `dest` in the prepared state, from the sender, not static, at depth `1024`, in the
block, with the transaction's authorization list. -/
theorem Lp.transactionPrepare_call {block : BlockContext} {σ : State} {tx : Jaune.Transaction}
    {adm : Transaction.Admitted} {prep : Transaction.Prepared} {dest : Address}
    (hto : tx.type.to? = some dest) (hp : Transaction.prepare block σ adm tx = .ok prep) :
    prep.input.message.kind = .call ∧ prep.input.message.context.recipient = dest ∧
      prep.input.message.context.calldata = tx.data ∧
      prep.input.message.context.code = prep.input.checkpoint.world.state.getCode dest ∧
      prep.input.message.context.caller = adm.sender ∧ prep.input.message.context.isStatic = false ∧
      prep.input.message.context.depthLeft = 1024 ∧ prep.input.message.context.block = block ∧
      prep.input.authorizationList = tx.authorizationList ∧
      prep.input.message.gas = (allocateEvmGas block.rules tx.gasLimit adm.intrinsicGas).executionGas ∧
      prep.input.checkpoint.machine.gasLeft = prep.input.message.gas := by
  unfold Transaction.prepare at hp
  obtain ⟨st, _, hp⟩ := Except.bind_eq_ok hp
  cases hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [hto, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
  all_goals rfl

/-- **The frame a transaction carrying data `cd` to the position manager prepares**, under a
block without state gas, for a fee-market transaction (no authorization list) and the position
manager's code in the state it lands in: a call to the position manager, with `cd` as data, the
position manager's code, from the sender, not static, at depth `1024`, in the block; its
checkpoint is the prepared input's, and its machine holds the execution gas the transaction
leaves. -/
theorem Lp.prepare_frame_of_carries {block : BlockContext} {σ : State} {tx : Jaune.Transaction}
    {adm : Transaction.Admitted} {prep : Transaction.Prepared} {f : Frame} {cd : Bytes}
    (noGas : block.rules.stateGas = none) (fee : Lp.FeeMarket tx) (carries : Lp.Carries tx cd)
    (code : σ.getCode Posm.addr = Posm.code) (prepares : Lp.Prepares block σ tx adm prep f) :
    f.message.kind = .call ∧ f.message.context.recipient = Posm.addr ∧
      f.message.context.calldata = cd ∧ f.message.context.code = Posm.code ∧
      f.message.context.caller = adm.sender ∧ f.message.context.isStatic = false ∧
      f.message.context.depthLeft = 1024 ∧ f.message.context.block = block ∧
      f.checkpoint = prep.input.checkpoint ∧
      f.checkpoint.machine.gasLeft = (allocateEvmGas block.rules tx.gasLimit adm.intrinsicGas).executionGas := by
  obtain ⟨hp, refund, framed⟩ := prepares
  obtain ⟨hto, _, hdata⟩ := carries
  have atCheckpoint := (transaction_prepare_code Posm.code_size_ne code hp).2.2
  have auths : tx.authorizationList = [] := by
    unfold Lp.FeeMarket at fee
    unfold Transaction.authorizationList
    split
    · next h =>
      rw [h] at fee
      exact fee.elim
    · rfl
  obtain ⟨kind, recipient, calldata, codeEq, caller, static, depth, blockEq, authsEq, gasEq, held⟩ :=
    Lp.transactionPrepare_call hto hp
  have direct : prep.input.message.context.block.rules.delegatedCodeAddress
      prep.input.message.context.code = none := by
    rw [codeEq, atCheckpoint]
    unfold ForkRules.delegatedCodeAddress
    split
    · exact Posm.code_not_designator
    · rfl
  obtain ⟨hm, hc⟩ := Lp.topPrepare_call_self (by rw [blockEq]; exact noGas) kind
    (authsEq.trans auths) direct framed
  rw [hm, hc]
  exact ⟨kind, recipient, calldata.trans hdata, codeEq.trans atCheckpoint, caller, static, depth,
    blockEq, rfl, held.trans gasEq⟩

/-- **The transaction's call is entered**: the execution's frame is the prepared frame, and its
code starts at the first instruction, under the frame's context, with an empty stack, memory and
return buffer and a gas figure below `2^63` (`Frame.Running.Entered`), with the checkpoint's
machine. -/
theorem Lp.entered_of_prepares {block : BlockContext} {σ : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {adm : Transaction.Admitted} {prep : Transaction.Prepared}
    {f : Frame} {execution : TopLevel.Execution}
    (admits : Transaction.admit block σ bout tx index = .ok adm) (gasLimit : block.gasLimit < 2 ^ 63)
    (prepares : Lp.Prepares block σ tx adm prep f) (entry : f.topLevelExecution? = some execution) :
    execution.frame = f ∧ execution.running.Entered ∧
      execution.running.context = f.message.context ∧
      execution.running.state.machine = f.checkpoint.machine := by
  obtain ⟨hp, _, framed⟩ := prepares
  obtain ⟨hd, hg⟩ := Transaction.admit_bounds admits
  have hi := Transaction.prepare_fresh hp (by omega) (by omega)
  obtain ⟨hdata, hfresh⟩ := TopLevel.prepare_fresh hi.1 framed
  obtain ⟨running, he, rfl⟩ := Frame.topLevelExecution?_eq_some entry
  obtain ⟨hpc, hctx, hm⟩ := Frame.enterWith_run he
  refine ⟨rfl, ⟨hpc, hm ▸ hfresh.1, hm ▸ hfresh.2.1, hm ▸ hfresh.2.2.1, ?_, hm ▸ hfresh.2.2.2⟩, hctx, hm⟩
  change running.context.calldata.length < 2 ^ 256
  rw [hctx, hdata]
  exact hi.2

/-- **The two contracts where the transaction's call starts**: if the state the transaction lands
in has the manager's and the position manager's code, the world the call's code starts in has
them too, and the manager is locked and no request of the position manager is in progress there
(a transaction starts with empty transient storage). -/
theorem Lp.entryWorld_of_prepares {block : BlockContext} {σ : State} {tx : Jaune.Transaction}
    {adm : Transaction.Admitted} {prep : Transaction.Prepared} {f : Frame} {cd : Bytes}
    {execution : TopLevel.Execution}
    (noGas : block.rules.stateGas = none) (fee : Lp.FeeMarket tx) (carries : Lp.Carries tx cd)
    (hmgr : σ.getCode manager = managerCode) (hposm : σ.getCode Posm.addr = Posm.code)
    (prepares : Lp.Prepares block σ tx adm prep f) (entry : f.topLevelExecution? = some execution) :
    execution.running.state.world.state.getCode manager = managerCode ∧
      execution.running.state.world.state.getCode Posm.addr = Posm.code ∧
      Lp.NoRequest execution.running.state.world ∧ Locked execution.running.state.world := by
  obtain ⟨kind, _, _, _, _, _, _, _, checkpoint, _⟩ :=
    Lp.prepare_frame_of_carries noGas fee carries hposm prepares
  have empty := transaction_prepare_transient_empty prepares.1
  rw [← checkpoint] at empty
  obtain ⟨running, entered, rfl⟩ := Frame.topLevelExecution?_eq_some entry
  have kept : ∀ {a : Address} {code : ByteArray}, code.size ≠ 0 → σ.getCode a = code →
      AccountKept a f.checkpoint.world running.state.world ∧ f.checkpoint.world.state.getCode a = code := by
    intro a code size hcode
    have atInput := (transaction_prepare_code size hcode prepares.1).2.2
    rw [← checkpoint] at atInput
    refine ⟨(enterWith_keeps_account a f f.checkpoint (protected_of_code ?_) (.inl kind)).1 running
      entered, atInput⟩
    change (f.checkpoint.world.state.getCode a).size ≠ 0
    rw [atInput]
    exact size
  obtain ⟨keptM, codeM⟩ := kept Blanc.V4.Proof.managerCode_size_ne hmgr
  obtain ⟨keptP, codeP⟩ := kept Posm.code_size_ne hposm
  have zero : ∀ {a : Address}, AccountKept a f.checkpoint.world running.state.world →
      ∀ k, tload a running.state.world k = 0 := fun h k =>
    (h.tload_eq k).trans (tload_of_emptyTransient _ empty k)
  refine ⟨keptM.code.trans codeM, keptP.code.trans codeP, ?_, zero keptM _⟩
  change bits (tload Posm.addr running.state.world Posm.lockSlot) 0 160 = 0
  rw [zero keptP]
  rfl

/-! ### The transaction runs -/

/-- **The transaction runs** (`Ran`) once the block admits it, its call is `execution`, and that
call succeeded with a refund counter that is not negative. A successful top-level frame with a
negative refund counter is the one fault `Transaction.settle` raises
(`TopLevel.Result.refundCounter`). -/
theorem Lp.ran_of_isRun {hist : History} {landing : BlockInProgress hist} {tx : Jaune.Transaction}
    {admitted : Transaction.Admitted} {execution : TopLevel.Execution}
    (admits : AdmittedNext landing tx admitted) (run : IsRunAs landing tx admitted execution)
    {out : Bytes} {gl : Nat} {sg : StateGasMeter} {w : World} {sub : Substate} {tr : Trail}
    (success : execution.settled = .ok (.success out gl sg w sub tr)) (refund : 0 ≤ sub.refund) :
    Ran landing tx execution := by
  obtain ⟨prep, f, ⟨hp, r, framed⟩, entry⟩ := run
  obtain ⟨running, entered, rfl⟩ := Frame.topLevelExecution?_eq_some entry
  have top : TopLevel.run prep.input = .ok (.frame f r (.success out gl sg w sub tr)) := by
    unfold TopLevel.run
    rw [framed]
    change (Frame.runTop f).map _ = _
    rw [Frame.runTop_eq, entered]
    change Except.map _ (TopLevel.Execution.ofEntry f running entered).settled = _
    rw [success]
    rfl
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le refund
  unfold AdmittedNext at admits
  have settled : ∃ res, Transaction.settle admitted prep tx landing.earlier.length
      (.frame f r (.success out gl sg w sub tr)) = .ok res ∧
      res.1.messageResult = .frame f r (.success out gl sg w sub tr) := by
    have counter : ∃ k, (TopLevel.Result.frame f r (.success out gl sg w sub tr)).refundCounter = .ok k := by
      have ht : sub.refund.toNat? = some n := by rw [hn]; rfl
      unfold TopLevel.Result.refundCounter
      dsimp only
      rw [ht]
      split <;> exact ⟨_, rfl⟩
    obtain ⟨k, hk⟩ := counter
    unfold Transaction.settle
    rw [hk]
    refine ⟨_, rfl, ?_⟩
    rfl
  obtain ⟨res, hs, hm⟩ := settled
  refine ⟨res.1, res.2, ?_, by rw [hm]; exact entry⟩
  simp only [Transaction.run, admits, hp, top, bind, Except.bind, Except.mapError]
  exact hs

/-! ### The transaction's own call -/

/-- **What the transaction's call kept is what it did**: `WithdrawnIn` read from the call's own
item, as far as it was kept, is `WithdrawnIn` read from `executionDid` (the call succeeded, since
`WithdrawnIn` says it returns). -/
theorem withdrawnIn_executionDid {books : RuleBooks} {held : Holding} {ask : Ask}
    {execution : TopLevel.Execution}
    (h : WithdrawnIn books held ask (ownCall execution).made.call.result (ownCall execution).made.kept) :
    WithdrawnIn books held ask execution.settled (executionDid execution) := by
  have success : succeeded execution.settled = true := by
    obtain ⟨_, _, ⟨⟨_, _, _, _, _, returned⟩, _⟩, _⟩ := h
    change succeeded (ownCall execution).made.call.result = true
    rw [returned]
    rfl
  rw [← withdrawal_ownCall_kept_eq_executionDid execution success]
  exact h

/-- **A top-level call whose code finished with the position manager's lock clear and the manager
locked returns at rest**, in the world the code finished in, and what it tried is what that run
tried. -/
theorem Lp.returnsTo_of_execution {execution : TopLevel.Execution} {out : Frame.State}
    (kind : execution.frame.message.kind = .call)
    (run : Frame.Run execution.running (.exit (.ok (.finished [] out))))
    (hrec : execution.frame.message.context.recipient = Posm.addr)
    (cleared : PositionManager.GasToCall.lockWord out.world execution.frame.message.context = 0)
    (locked : Locked out.world) :
    ReturnsTo execution.settled out.world ∧ tried execution.run = tried run := by
  have outcome : execution.outcome = .ok (.finished [] out) := Frame.Run.exit_unique execution.run run
  have same : ∀ {a b : Except Fault Frame.Exit} (p : Frame.Run execution.running (.exit a))
      (q : Frame.Run execution.running (.exit b)), tried p = tried q := by
    intro a b p q
    cases Frame.Run.exit_unique p q
    cases Subsingleton.elim p q
    rfl
  have settled := MessageExecution.settle_ok_call execution.frame [] out kind
  exact ⟨⟨⟨_, _, _, _, _, (congrArg (· >>= settle execution.frame) outcome).trans settled⟩, locked,
    Lp.noRequest_of_lockWord hrec cleared⟩, same _ _⟩

/-- **The withdrawal join for the transaction's own call** (a positive amount, no subscriber).
The call's code is entered at its first instruction (`entered`), under its message's context
`ctx`, in world `W`, with `G` gas; the request walk on it supplies the funded envelope, the exact
removal and the call's return at rest, and the join (`withdrawal_join`) gives `WithdrawnIn`, read
from what the call did (`executionDid`). The request's deadline is any `deadline` not yet past.
Still taken, as in `withdrawal_join_of_frame`: the per-site `core` and `funded`, the facts about
`W` the walk reads, the public pool, recipient and token facts, the seed bookkeeping, and T3
(`endpoints`, WSL's). -/
theorem withdrawal_join_of_execution {min0 min1 : Nat} {execution : TopLevel.Execution} {ctx : CallContext} {W : World}
    {G : Nat} {books : RuleBooks} {held : Holding} {ask : Ask} {seeds : List Bytes} {U U0 : Int}
    {K K0 g0 d0 gas depth : Nat} {rword : Address} (deadline : Nat)
    (entered : execution.running.Entered) (context : execution.running.context = ctx)
    (message : execution.frame.message.context = ctx) (start : execution.running.state.world = W)
    (budget : execution.running.state.machine.gasLeft = G)
    (kind : execution.frame.message.kind = .call)
    (hcode : ctx.code = Posm.code) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = Lp.withdrawalWith W held.t ask.amount deadline min0 min1 rword)
    (hlive : ctx.block.timestamp.toNat ≤ deadline) (hdl : deadline < 2 ^ 256)
    (hstatic : ctx.isStatic = false)
    (hdepth : 4 + max d0 depth ≤ ctx.depthLeft) (hrec : ctx.recipient = Posm.addr)
    (hlock : Lp.NoRequest W) (hlocked : Locked W)
    (hmgr : W.state.getCode manager = managerCode) (hposm : W.state.getCode Posm.addr = Posm.code)
    (hside : Lp.ApprovedOrOwner W ctx.caller held.t) (hx : 0 < ask.amount)
    (hpart : ask.amount ≤ Lp.liquidity W held.t)
    (quiet : Lp.NoRemovalHook (Lp.poolKey W held.t)) (wordsApart : Lp.WordsApart W held.t)
    (hgas : Lp.withdrawGasFloor false g0 gas 0 ≤ G)
    (core : ∀ callback state site access,
      Lp.NegativeRemovalSite W ctx G held.t ask.amount min0 min1 rword callback state site access →
      Lp.NegativeModifyCore W ctx.caller held.t ask.amount min0 min1 site access fun _ _ _ _ => True)
    (funded : ∀ callback state site access,
      Lp.NegativeRemovalSite W ctx G held.t ask.amount min0 min1 rword callback state site access →
      ∃ out, RunKeeps site (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
        (Lp.WithdrawalFundedCalls
          (Lp.FirstOK held.pool.currency0 books.forCurrency0 books.forCurrency1 seeds U0 K0 Posm.addr)
          (fun w => TokenState seeds books.forCurrency1.token U w K ∧
          deltaCount w ≤ 1) g0 d0 gas depth W ctx.caller held.t ask.amount min0 min1 rword) ∧
        (out.world.transientStorage.getD PositionManager.GasToCall.managerWord.toAddress .empty).get
          PoolManager.countSlotU256 = 0)
    (token : held.pool.currency1 = books.forCurrency1.token.addr)
    (pool : Lp.poolKey W held.t = held.pool)
    (paid : Lp.RecipientResolves (· = ctx.caller) rword ask.recipient)
    (apart : books.forCurrency1.token.addr ≠ manager ∧ books.forCurrency1.token.addr ≠ Posm.addr)
    (pending : 0 ≤ U) (member : deltaPre Posm.addr books.forCurrency1.token.addr ∈ seeds)
    (pays : TokenPaysOut books.forCurrency1 ask.recipient gas depth (attempt execution))
    (pending0 : 0 ≤ U0) (member0 : deltaPre Posm.addr held.pool.currency0 ∈ seeds)
    (firstPays : held.pool.currency0 ≠ 0 → Lp.FirstPaysOut held.pool.currency0 books.forCurrency0
      books.forCurrency1 ask.recipient g0 d0 (attempt execution))
    (endpoints : ∀ (removal : CallMade) (w' : World), liquidityCallsIn (executionDid execution) = [removal] →
      removal.call.start = Lp.callbackWorld W ctx.caller →
      Lp.RemovedExactly removal.call.start held.t ask.amount removal.after →
      ReturnsTo execution.settled w' → Lp.WithdrawalEndpoints held ask removal w') :
    WithdrawnIn books held ask execution.settled (executionDid execution) := by
  obtain ⟨frame, running, ent⟩ := execution
  obtain ⟨pc, c, st⟩ := running
  obtain rfl : pc = 0 := entered.pc
  dsimp only at context message start budget kind
  subst context message start budget
  have hfresh : Sh st.world st [] Memory.empty st.machine.gasLeft 0 :=
    ⟨entered.stack, entered.memory, (Nat.sub_zero _).symm, Nat.zero_le _, rfl⟩
  have hG : st.machine.gasLeft + 351900 < 2 ^ 256 := by
    have := entered.gasLeft_lt
    dsimp only at this
    omega
  obtain ⟨out, run, _, cleared, locked, opens, recorded⟩ :=
    Lp.withdrawalUntil_negative_fundedExact (g1 := gas) (d1 := depth) held.t ask.amount rword
      deadline hcode hfork hcd hlive hdl hstatic hdepth hrec hlock hlocked hmgr hposm hside hx hpart quiet
      wordsApart hfresh hG hgas core funded
  obtain ⟨returns, inside⟩ := Lp.returnsTo_of_execution (execution := ⟨frame, ⟨0, frame.message.context, st⟩, ent⟩)
    kind run hrec cleared locked
  rw [← inside] at opens recorded
  have prot : st.world.state.Protected Posm.addr := by
    refine .inr ?_
    change (st.world.state.getCode Posm.addr).size ≠ 0
    rw [hposm]
    decide +kernel
  refine withdrawnIn_executionDid (withdrawal_join (root := (ownCall ⟨frame, _, ent⟩).made) ⟨hrec, hcode⟩
    token pool (paid.mono fun sender => ⟨sender, prot⟩) apart recorded opens pending member pays
    pending0 member0 firstPays returns ?_)
  intro removal only startAt removed
  have success : succeeded (TopLevel.Execution.settled ⟨frame, ⟨0, frame.message.context, st⟩, ent⟩) =
      true := by
    obtain ⟨⟨_, _, _, _, _, returned⟩, _⟩ := returns
    rw [returned]
    rfl
  rw [withdrawal_ownCall_kept_eq_executionDid _ success] at only
  exact endpoints removal out.world only startAt removed returns

/-! ### The transaction -/

/-- **The withdrawal is made by the transaction** (a positive amount, a position with no
subscriber, ether or a token as currency 0 and a token as currency 1), for a request with any deadline not
yet past where the transaction lands and any minima. The transaction is admitted next in `landing`, is a
fee-market transaction to the position manager carrying data `cd`, which is the request the walk
reads at the world the call starts in (`request`; for the headline's request,
`requestOf_eq_withdrawalWith`), and is sent by the owner; the request's recipient word `rword`
resolves to `ask.recipient` (`paid`: plainly, or as the sender's alias with the owner paid);
its gas less its intrinsic cost covers `gasFigure`, which covers the walk's floor; `execution` is
its call. Then `Withdrawn`, given:

* both contracts' code in the state the transaction lands in;
* about the world `execution.running.state.world` the call's code starts in: the pool as read,
  the owner allowed to act on the position, the amount at most the liquidity there, no removal
  hook, and the hashed words apart;
* the per-site `core` and `funded` of the request walk, the seed bookkeeping `pending`, `member`,
  `pending0`, `member0`, and the currency facts `token`, `apart`, `distinct` (the two currencies
  differ) and `apart0` (a currency-0 token is neither contract);
* `behave`: the pool's currencies behave in the transaction's call at `payDepth`
  (`CurrenciesBehave`, as `v4_withdraws_headline` asks it), which supplies the token's payout;
* T3 (`endpoints`, WSL's);
* `refund`: a successful call leaves a refund counter that is not negative (the one fault
  `Transaction.settle` can raise after a successful call). -/
theorem withdrawn_of_carries {min0 min1 : Nat} (gasFigure : Lp.GasFigure) {hist : History} {landing : BlockInProgress hist}
    {tx : Jaune.Transaction} {admitted : Transaction.Admitted} {execution : TopLevel.Execution}
    {books : RuleBooks} {held : Holding} {ask : Ask} {seeds : List Bytes} {U U0 : Int} {K K0 freshAt : Nat}
    {plainRecipient : Prop} {cd : Bytes} {rword : Address} (deadline : Nat)
    (admits : AdmittedNext landing tx admitted) (fee : Lp.FeeMarket tx) (carries : Lp.Carries tx cd)
    (request : cd = Lp.withdrawalWith execution.running.state.world held.t ask.amount deadline min0 min1
      rword)
    (owner : admitted.sender = held.owner)
    (paid : Lp.RecipientResolves (· = held.owner) rword ask.recipient)
    (covers : CoversGas gasFigure landing tx admitted held.subscribed ask.gas)
    (run : IsRunAs landing tx admitted execution)
    (live : landing.block.timestamp.toNat ≤ deadline) (hdl : deadline < 2 ^ 256)
    (unsubscribed : held.subscribed = false)
    (figure : Lp.withdrawGasFloor false (ask.gas.forSide .token0) (ask.gas.forSide .token1) 0 ≤
      gasFigure landing.block.fork false ask.gas)
    (managerInPlace : landing.state.getCode manager = managerCode)
    (posmInPlace : landing.state.getCode Posm.addr = Posm.code)
    (pool : Lp.poolKey execution.running.state.world held.t = held.pool)
    (hside : Lp.ApprovedOrOwner execution.running.state.world held.owner held.t) (hx : 0 < ask.amount)
    (hpart : ask.amount ≤ Lp.liquidity execution.running.state.world held.t)
    (quiet : Lp.NoRemovalHook (Lp.poolKey execution.running.state.world held.t))
    (wordsApart : Lp.WordsApart execution.running.state.world held.t)
    (core : ∀ callback state site access,
      Lp.NegativeRemovalSite execution.running.state.world execution.frame.message.context
        execution.running.state.machine.gasLeft held.t ask.amount min0 min1 rword callback state site access →
      Lp.NegativeModifyCore execution.running.state.world held.owner held.t ask.amount min0 min1 site access
        fun _ _ _ _ => True)
    (funded : ∀ callback state site access,
      Lp.NegativeRemovalSite execution.running.state.world execution.frame.message.context
        execution.running.state.machine.gasLeft held.t ask.amount min0 min1 rword callback state site access →
      ∃ out, RunKeeps site (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
        (Lp.WithdrawalFundedCalls
          (Lp.FirstOK held.pool.currency0 books.forCurrency0 books.forCurrency1 seeds U0 K0 Posm.addr)
          (fun w => TokenState seeds books.forCurrency1.token U w K ∧
          deltaCount w ≤ 1) (ask.gas.forSide .token0) payDepth (ask.gas.forSide .token1) payDepth
          execution.running.state.world held.owner held.t ask.amount min0 min1 rword) ∧
        (out.world.transientStorage.getD PositionManager.GasToCall.managerWord.toAddress .empty).get
          PoolManager.countSlotU256 = 0)
    (token : held.pool.currency1 = books.forCurrency1.token.addr)
    (apart : books.forCurrency1.token.addr ≠ manager ∧ books.forCurrency1.token.addr ≠ Posm.addr)
    (distinct : held.pool.currency0 ≠ held.pool.currency1)
    (apart0 : held.pool.currency0 ≠ 0 → held.pool.currency0 ≠ manager ∧ held.pool.currency0 ≠ Posm.addr)
    (pending : 0 ≤ U) (member : deltaPre Posm.addr books.forCurrency1.token.addr ∈ seeds)
    (pending0 : 0 ≤ U0) (member0 : deltaPre Posm.addr held.pool.currency0 ∈ seeds)
    (behave : CurrenciesBehave books hist freshAt landing (ownCall execution) held ask payDepth
      plainRecipient)
    (endpoints : ∀ (removal : CallMade) (w' : World), liquidityCallsIn (executionDid execution) = [removal] →
      removal.call.start = Lp.callbackWorld execution.running.state.world held.owner →
      Lp.RemovedExactly removal.call.start held.t ask.amount removal.after →
      ReturnsTo execution.settled w' → Lp.WithdrawalEndpoints held ask removal w')
    (refund : ∀ out gl sg w sub tr, execution.settled = .ok (.success out gl sg w sub tr) →
      0 ≤ sub.refund) :
    Withdrawn books held ask landing tx execution := by
  have noGas : landing.block.rules.stateGas = none := (managerForks_rules landing.fork_mem).1
  have ran := run
  obtain ⟨prep, f, prepares, entry⟩ := run
  obtain ⟨kind, hrec, hcd, hcode, caller, hstatic, depth, block, _, gasLeft⟩ :=
    Lp.prepare_frame_of_carries noGas fee carries posmInPlace prepares
  obtain ⟨frameEq, entered, context, machine⟩ :=
    Lp.entered_of_prepares admits landing.gasLimit_lt prepares entry
  obtain ⟨hmgr, hposm, hlock, hlocked⟩ :=
    Lp.entryWorld_of_prepares noGas fee carries managerInPlace posmInPlace prepares entry
  subst frameEq
  have pays : TokenPaysOut books.forCurrency1 ask.recipient (ask.gas.forSide .token1) payDepth
      (attempt execution) := by
    have side := behave .token1
    have nonzero : currencyOf held.pool .token1 ≠ 0 := by
      change held.pool.currency1 ≠ 0
      rw [token]
      exact books.forCurrency1.token.addr_ne_zero
    simp only [nonzero, ↓reduceIte] at side
    exact side.2.2.2.2.2
  have firstPays : held.pool.currency0 ≠ 0 → Lp.FirstPaysOut held.pool.currency0 books.forCurrency0
      books.forCurrency1 ask.recipient (ask.gas.forSide .token0) payDepth (attempt execution) := by
    intro token0
    have side := behave .token0
    simp only [currencyOf, token0, ↓reduceIte, RuleBooks.forSide] at side
    simp only [Lp.FirstPaysOut, token0, ↓reduceIte]
    refine ⟨side.1, by rw [← token]; exact distinct, side.2.2.2.2.2, ?_⟩
    rintro cr atToken (m | p)
    · exact (apart0 token0).1 (atToken.symm.trans m.1)
    · exact (apart0 token0).2 (atToken.symm.trans p.1)
  have hgas : Lp.withdrawGasFloor false (ask.gas.forSide .token0) (ask.gas.forSide .token1) 0 ≤
      execution.running.state.machine.gasLeft := by
    rw [machine, gasLeft]
    unfold CoversGas at covers
    rw [unsubscribed] at covers
    exact figure.trans covers
  have joined := withdrawal_join_of_execution (g0 := ask.gas.forSide .token0) (d0 := payDepth)
    (gas := ask.gas.forSide .token1) (depth := payDepth) deadline entered context rfl rfl rfl kind hcode
    (by rw [block]; exact landing.fork_mem)
    (hcd.trans request)
    (by rw [block]; exact live) hdl hstatic (by rw [depth]; decide) hrec hlock hlocked hmgr hposm
    (by rw [caller, owner]; exact hside) hx hpart quiet wordsApart hgas
    (by rw [caller, owner]; exact core) (by rw [caller, owner]; exact funded) token pool
    (paid.mono fun sender => sender.trans (by rw [caller, owner])) apart pending member pays pending0 member0
    firstPays
    (by rw [caller, owner]; exact endpoints)
  refine ⟨?_, joined⟩
  obtain ⟨_, _, ⟨⟨out, gl, sg, sub, tr, returned⟩, _⟩, _⟩ := joined
  exact Lp.ran_of_isRun admits ran returned (refund _ _ _ _ _ _ returned)

/-- **The transaction's own call returns where its code's run does** (`Lp.ReturnsBack`): a
top-level call to the position manager whose code finished with the lock clear and the manager
locked returns at rest there, and what it tried is what that run tried
(`Lp.returnsTo_of_execution`). -/
theorem Lp.returnsBack_of_execution {frame : Frame} {s : Frame.State}
    {ent : enterWith frame frame.checkpoint = .run ⟨0, frame.message.context, s⟩}
    (kind : frame.message.kind = .call) (hrec : frame.message.context.recipient = Posm.addr) :
    Lp.ReturnsBack (ownCall ⟨frame, ⟨0, frame.message.context, s⟩, ent⟩).made frame.message.context s :=
  fun _ run cleared locked =>
    Lp.returnsTo_of_execution (execution := ⟨frame, ⟨0, frame.message.context, s⟩, ent⟩) kind run hrec
      cleared locked

/-- **The withdrawal join for the transaction's own call, on the books route, for every amount**
up to the position's liquidity, the position holding liquidity: `withdrawal_join_of_frame_books_any`
for the call (`Lp.returnsBack_of_execution`), read from what the call did (`executionDid`). The
request's minima and the token limits are read off the headline's `MinimaMet` and `BelowLimit`
at the removal the request opens in what the call tried (`Lp.withdrawalUntil_tried_opensThen`,
`minima_of_minimaMet`, `Lp.balance_lt_of_belowLimit`), and what the position is owed fits from
`owed`, the shape the books give it. Still taken: the per-site `payments`
(`Lp.RemovalPaymentSite`) and T3 (`endpoints`). -/
theorem withdrawal_join_of_execution_books {execution : TopLevel.Execution} {ctx : CallContext}
    {W : World} {G : Nat} {books : RuleBooks} {held : Holding} {ask : Ask} {S seeds : List Bytes}
    {Gh : Proof.Ghost} {K K0 g0 d0 gas depth : Nat} {rword : Address} (deadline : Nat)
    (entered : execution.running.Entered) (context : execution.running.context = ctx)
    (message : execution.frame.message.context = ctx) (start : execution.running.state.world = W)
    (budget : execution.running.state.machine.gasLeft = G)
    (kind : execution.frame.message.kind = .call)
    (hcode : ctx.code = Posm.code) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = Lp.withdrawalWith W held.t ask.amount deadline ask.min0.val ask.min1.val rword)
    (hlive : ctx.block.timestamp.toNat ≤ deadline) (hdl : deadline < 2 ^ 256)
    (hstatic : ctx.isStatic = false)
    (hdepth : 4 + max d0 depth ≤ ctx.depthLeft) (hrec : ctx.recipient = Posm.addr)
    (hlock : Lp.NoRequest W) (hlocked : Locked W)
    (hmgr : W.state.getCode manager = managerCode) (hposm : W.state.getCode Posm.addr = Posm.code)
    (hside : Lp.ApprovedOrOwner W ctx.caller held.t) (holds : 0 < Lp.liquidity W held.t)
    (hpart : ask.amount ≤ Lp.liquidity W held.t) (unsubscribed : Lp.hasSubscriber W held.t = false)
    (quiet : Lp.NoRemovalHook (Lp.poolKey W held.t))
    (minimaMet : MinimaMet held ask (attempt execution))
    (hgas : Lp.withdrawGasFloor false g0 gas 0 ≤ G)
    (related : Proof.RelOn S W Gh)
    (positionListed : ∀ pre ∈ (Lp.position W held.t).readPre, pre ∈ S)
    (owed : books.forCurrency1.token.balance W manager < 2 ^ 127 →
      (held.pool.currency0 ≠ 0 → books.forCurrency0.token.balance W manager < 2 ^ 127) →
      ∀ i : Fin 2, Lp.owed W held.t ask.amount i < 2 ^ 127)
    (below1 : BelowLimit books.forCurrency1 (attempt execution))
    (below0 : held.pool.currency0 ≠ 0 → BelowLimit books.forCurrency0 (attempt execution))
    (facts : LockFactsOn S W) (preApart : Proof.PreApart (S ++ constantPres))
    (tracked0 : deltaPre Posm.addr (Lp.poolKey W held.t).currency0 ∈ S)
    (tracked1 : deltaPre Posm.addr (Lp.poolKey W held.t).currency1 ∈ S)
    (lowerBitmap : bitmapPre (Lp.poolKey W held.t)
      (PoolManager.flipWordPos (PoolManager.intW (Lp.position W held.t).lo.val)
        (PoolManager.intW (Lp.poolKey W held.t).tickSpacing.val)).toInt ∈ S)
    (upperBitmap : bitmapPre (Lp.poolKey W held.t)
      (PoolManager.flipWordPos (PoolManager.intW (Lp.position W held.t).hi.val)
        (PoolManager.intW (Lp.poolKey W held.t).tickSpacing.val)).toInt ∈ S)
    (seedsApart : Proof.PreApart (seeds ++
      [deltaPre Posm.addr held.pool.currency0, deltaPre Posm.addr books.forCurrency1.token.addr] ++ constantPres))
    (layout : ∀ b ∈ books.forCurrency1.token.reads ++ books.forCurrency1.allowanceReads,
      manager ≠ b ∧ (Lp.callbackWorld W ctx.caller).state.Protected b)
    (covered : TokenState (seeds ++
      [deltaPre Posm.addr held.pool.currency0, deltaPre Posm.addr books.forCurrency1.token.addr])
      books.forCurrency1.token 0 (Lp.callbackWorld W ctx.caller) K)
    (zero : ∀ s, books.forCurrency1.allowance (Lp.callbackWorld W ctx.caller) manager s = 0)
    (code : ((Lp.callbackWorld W ctx.caller).state.get books.forCurrency1.token.addr).code.size ≠ 0)
    (firstAt : Lp.FirstAt held.pool.currency0 books.forCurrency0
      (seeds ++ [deltaPre Posm.addr held.pool.currency0, deltaPre Posm.addr books.forCurrency1.token.addr]) 0 K0
      (Lp.callbackWorld W ctx.caller))
    (token : held.pool.currency1 = books.forCurrency1.token.addr)
    (pool : Lp.poolKey W held.t = held.pool)
    (paid : Lp.RecipientResolves (· = ctx.caller) rword ask.recipient)
    (apart : books.forCurrency1.token.addr ≠ manager ∧ books.forCurrency1.token.addr ≠ Posm.addr)
    (firstPays : Lp.FirstPaysOut held.pool.currency0 books.forCurrency0 books.forCurrency1 ask.recipient g0 d0
      (attempt execution))
    (pays : TokenPaysOut books.forCurrency1 ask.recipient gas depth (attempt execution))
    (rules : KeepsRulesInside books.forCurrency1 (attempt execution))
    (payments : ∀ callback state site access after,
      Lp.NegativeRemovalSite W ctx G held.t ask.amount ask.min0.val ask.min1.val rword callback state
        site access →
      (∃ delta fees charge, NegativeModifyCallbackReceipt site
        (modifyChild site.context (Lp.callbackWorld W ctx.caller) site.state
          (Lp.valsWith W ctx.caller held.t ask.amount ask.min0.val ask.min1.val) site.state.machine.gasLeft
          access)
        delta fees after charge) →
      Lp.RemovalPaymentSite (ownCall execution).made W ctx.caller held.t ask.amount ask.min0.val
        ask.min1.val ask.recipient books.forCurrency0 books.forCurrency1 seeds site access after)
    (endpoints : ∀ (removal : CallMade) (w' : World), liquidityCallsIn (executionDid execution) = [removal] →
      removal.call.start = Lp.callbackWorld W ctx.caller →
      Lp.RemovedExactly removal.call.start held.t ask.amount removal.after →
      ReturnsTo execution.settled w' → Lp.WithdrawalEndpoints held ask removal w') :
    WithdrawnIn books held ask execution.settled (executionDid execution) := by
  obtain ⟨frame, running, ent⟩ := execution
  obtain ⟨pc, c, st⟩ := running
  obtain rfl : pc = 0 := entered.pc
  dsimp only at context message start budget kind
  subst context message start budget
  have hfresh : Sh st.world st [] Memory.empty st.machine.gasLeft 0 :=
    ⟨entered.stack, entered.memory, (Nat.sub_zero _).symm, Nat.zero_le _, rfl⟩
  have hG : st.machine.gasLeft + 351900 < 2 ^ 256 := by
    have := entered.gasLeft_lt
    dsimp only at this
    omega
  have hg : 32744 ≤ st.machine.gasLeft := by
    have floor := hgas
    simp only [Lp.withdrawGasFloor, PositionManager.GasCallback.inv64, Bool.false_eq_true,
      ↓reduceIte] at floor
    omega
  -- The removal the request opens in what the call tried.
  have opens := (Lp.withdrawalUntil_tried_opensThen (min0 := ask.min0.val) (min1 := ask.min1.val)
    (fun _ _ => True) st.world held.t ask.amount rword deadline hcode hfork hcd hlive hdl hstatic
    (by omega) hrec hlock hlocked hmgr hposm hside hpart hfresh hg (by omega)
    (by intros; trivial) (Frame.Run.canonical _)).opens
  have ours : Lp.Ours (ownCall ⟨frame, ⟨0, frame.message.context, st⟩, ent⟩).made.call.message.context :=
    .inr ⟨hrec, hcode⟩
  obtain ⟨removal, mem, startAt⟩ := Lp.removal_mem_liquidityCallsIn ours opens
  have minima := minima_of_minimaMet minimaMet mem startAt
  have owedFits := owed (Lp.balance_lt_of_belowLimit ours opens below1)
    fun token0 => Lp.balance_lt_of_belowLimit ours opens (below0 token0)
  refine withdrawnIn_executionDid (withdrawal_join_of_frame_books_any deadline rfl
    (Lp.returnsBack_of_execution kind hrec) hcode hfork hcd hlive hdl hstatic hdepth hrec hlock hlocked
    hmgr hposm hside holds hpart unsubscribed quiet minima hfresh hG hgas related positionListed
    owedFits facts preApart tracked0 tracked1 lowerBitmap upperBitmap seedsApart layout covered zero code
    firstAt token pool paid apart firstPays pays rules payments ?_)
  intro removal w' only startAt removed returns
  have success : succeeded (TopLevel.Execution.settled ⟨frame, ⟨0, frame.message.context, st⟩, ent⟩) =
      true := by
    obtain ⟨⟨_, _, _, _, _, returned⟩, _⟩ := returns
    change succeeded (ownCall ⟨frame, ⟨0, frame.message.context, st⟩, ent⟩).made.call.result = true
    rw [returned]
    rfl
  rw [withdrawal_ownCall_kept_eq_executionDid _ success] at only
  exact endpoints removal w' only startAt removed returns

/-- **The withdrawal is made by the transaction**, on the books route, for every amount up to the
position's liquidity (`0` collects the fees), the position holding liquidity (`holds`), with no
subscriber, in any pool (currency 0 ether or a token), for every ask: the request carries the
ask's deadline, minima and recipient word (`Ask.recipientWord`: the recipient, or `1`, the
sender's alias, which `RecipientFits` ties to the owner, who sends it).

The premises are the headline's (`sends`, `run`, `behave` with `PlainRecipient`, `minimaMet`) and
`joined`, stated exactly as `Lp.joinPremises_of_headline'` concludes it (the contracts' code, the
position at the world `W` the call's code starts in, the books at `W` over the transaction's seeds
`Lp.landingSeeds`, the token and currency 0 at the callback's world). Still taken beyond them:

* `unsubscribed` and `subscriberAt`: the position has no subscriber, as held and at `W`;
* `figure`: the gas figure covers the walk's floor;
* `etherPays`: the recipient's code takes ether payments in what the call tried, when currency 0
  is ether;
* `payments`: at each actual removal site, what the site owes the two takes
  (`Lp.RemovalPaymentSite`);
* T3's parts 2 to 4 at the removal (`removalKeeps`, `payoutKept`, `ticksLive`); part 1 is read off
  `subscriberAt` (`Lp.hasSubscriber_callbackWorld`);
* `refund`: a successful call leaves a refund counter that is not negative. -/
theorem v4_withdrawn_of_sends (gasFigure : Lp.GasFigure) {hist : History} {freshAt readAt : Nat}
    {held : Holding} {ask : Ask} {landing : BlockInProgress hist} {tx : Jaune.Transaction}
    {admitted : Transaction.Admitted} {execution : TopLevel.Execution} {books : RuleBooks}
    (sends : SendsAs gasFigure landing tx admitted held ask)
    (run : IsRunAs landing tx admitted execution)
    (behave : CurrenciesBehave books hist freshAt landing (ownCall execution) held ask payDepth
      (PlainRecipient hist readAt landing ask.recipient))
    (minimaMet : MinimaMet held ask (attempt execution))
    (joined :
      let W := execution.running.state.world
      let S := Lp.landingSeeds landing execution W held.t
      let B := books.forCurrency1
      (landing.state.getCode manager = managerCode ∧ landing.state.getCode Posm.addr = Posm.code) ∧
      (Lp.poolKey W held.t = held.pool ∧ Lp.NoRemovalHook (Lp.poolKey W held.t) ∧
        Lp.ApprovedOrOwner W held.owner held.t ∧ ask.amount ≤ Lp.liquidity W held.t ∧
        Lp.WordsApart W held.t) ∧
      (B.token.addr ≠ manager ∧ B.token.addr ≠ Posm.addr) ∧
      (held.pool.currency0 ≠ 0 → held.pool.currency0 ≠ manager ∧ held.pool.currency0 ≠ Posm.addr) ∧
      held.pool.currency0.toU256.toNat < held.pool.currency1.toU256.toNat ∧
      ((∃ Gh, Proof.RelOn S W Gh) ∧ (∀ pre ∈ (Lp.position W held.t).readPre, pre ∈ S) ∧
        LockFactsOn S W ∧ Proof.PreApart (S ++ constantPres) ∧ Locked W ∧
        (B.token.balance W manager < 2 ^ 127 →
          (held.pool.currency0 ≠ 0 → books.forCurrency0.token.balance W manager < 2 ^ 127) →
          ∀ i : Fin 2, Lp.owed W held.t ask.amount i < 2 ^ 127)) ∧
      (deltaPre Posm.addr (Lp.poolKey W held.t).currency0 ∈ S ∧
        deltaPre Posm.addr (Lp.poolKey W held.t).currency1 ∈ S ∧
        bitmapPre (Lp.poolKey W held.t)
          (PoolManager.flipWordPos (PoolManager.intW (Lp.position W held.t).lo.val)
            (PoolManager.intW (Lp.poolKey W held.t).tickSpacing.val)).toInt ∈ S ∧
        bitmapPre (Lp.poolKey W held.t)
          (PoolManager.flipWordPos (PoolManager.intW (Lp.position W held.t).hi.val)
            (PoolManager.intW (Lp.poolKey W held.t).tickSpacing.val)).toInt ∈ S) ∧
      Proof.PreApart (S ++ [deltaPre Posm.addr held.pool.currency0, deltaPre Posm.addr B.token.addr] ++
        constantPres) ∧
      ∀ a, (∀ b ∈ B.token.reads ++ B.allowanceReads,
          manager ≠ b ∧ (Lp.callbackWorld W a).state.Protected b) ∧
        TokenState (S ++ [deltaPre Posm.addr held.pool.currency0, deltaPre Posm.addr B.token.addr]) B.token 0
          (Lp.callbackWorld W a) 0 ∧
        (∀ s, B.allowance (Lp.callbackWorld W a) manager s = 0) ∧
        ((Lp.callbackWorld W a).state.get B.token.addr).code.size ≠ 0 ∧
        Lp.FirstAt held.pool.currency0 books.forCurrency0
          (S ++ [deltaPre Posm.addr held.pool.currency0, deltaPre Posm.addr B.token.addr]) 0 0
          (Lp.callbackWorld W a))
    (holds : 0 < Lp.liquidity execution.running.state.world held.t)
    (unsubscribed : held.subscribed = false)
    (subscriberAt : Lp.hasSubscriber execution.running.state.world held.t = held.subscribed)
    (figure : Lp.withdrawGasFloor false (ask.gas.forSide .token0) (ask.gas.forSide .token1) 0 ≤
      gasFigure landing.block.fork false ask.gas)
    (etherPays : held.pool.currency0 = 0 →
      EtherPaysOut ask.recipient (ask.gas.forSide .token0) payDepth (attempt execution))
    (payments : ∀ callback state site access after,
      Lp.NegativeRemovalSite execution.running.state.world execution.frame.message.context
        execution.running.state.machine.gasLeft held.t ask.amount ask.min0.val ask.min1.val
        ask.recipientWord callback state site access →
      (∃ delta fees charge, NegativeModifyCallbackReceipt site
        (modifyChild site.context (Lp.callbackWorld execution.running.state.world held.owner) site.state
          (Lp.valsWith execution.running.state.world held.owner held.t ask.amount ask.min0.val
            ask.min1.val) site.state.machine.gasLeft access)
        delta fees after charge) →
      Lp.RemovalPaymentSite (ownCall execution).made execution.running.state.world held.owner held.t
        ask.amount ask.min0.val ask.min1.val ask.recipient books.forCurrency0 books.forCurrency1
        (Lp.landingSeeds landing execution execution.running.state.world held.t) site access after)
    (removalKeeps : ∀ (removal : CallMade) (w' : World),
      liquidityCallsIn (executionDid execution) = [removal] →
      removal.call.start = Lp.callbackWorld execution.running.state.world held.owner →
      Lp.RemovedExactly removal.call.start held.t ask.amount removal.after →
      ReturnsTo execution.settled w' → Lp.RecordFlagKept removal.call.start held.t removal.after)
    (payoutKept : ∀ (removal : CallMade) (w' : World),
      liquidityCallsIn (executionDid execution) = [removal] →
      removal.call.start = Lp.callbackWorld execution.running.state.world held.owner →
      Lp.RemovedExactly removal.call.start held.t ask.amount removal.after →
      ReturnsTo execution.settled w' → Lp.PositionKept removal.after held.t w')
    (ticksLive : ∀ (removal : CallMade) (w' : World),
      liquidityCallsIn (executionDid execution) = [removal] →
      removal.call.start = Lp.callbackWorld execution.running.state.world held.owner →
      Lp.RemovedExactly removal.call.start held.t ask.amount removal.after →
      ReturnsTo execution.settled w' →
      ask.amount < Lp.liquidity removal.call.start held.t →
      Lp.TicksLive removal.call.start held.t removal.after)
    (refund : ∀ out gl sg w sub tr, execution.settled = .ok (.success out gl sg w sub tr) →
      0 ≤ sub.refund) :
    Withdrawn books held ask landing tx execution := by
  obtain ⟨⟨managerInPlace, posmInPlace⟩, ⟨pool, quiet, hside, hpart, _⟩, apart, apart0, ordered,
    ⟨⟨Gh, related⟩, positionListed, facts, preApart, hlocked, owed⟩,
    ⟨tracked0, tracked1, lowerBitmap, upperBitmap⟩, seedsApart, atCallback⟩ := joined
  obtain ⟨_, fits, admits, owner, ⟨live, hdl⟩, fee, carries, covers⟩ := sends
  have paid : Lp.RecipientResolves (· = held.owner) ask.recipientWord ask.recipient := by
    refine ⟨fits.1, ?_⟩
    unfold Ask.recipientWord
    cases sender : ask.toSender
    · exact .inl rfl
    · exact .inr ⟨rfl, fits.2 sender⟩
  have request := requestOf_eq_withdrawalWith execution.running.state.world held ask pool unsubscribed
  -- Currency 1 is the book's token; its behaviour; and currency 0's.
  have tokenSide := behave .token1
  have token : held.pool.currency1 = books.forCurrency1.token.addr := by
    by_cases ether : held.pool.currency1 = 0
    · rw [ether] at ordered
      exact absurd ordered (Nat.not_lt_zero _)
    · simp only [currencyOf, ether, ↓reduceIte, RuleBooks.forSide] at tokenSide
      exact tokenSide.1.symm
  have nonzero : currencyOf held.pool .token1 ≠ 0 := by
    change held.pool.currency1 ≠ 0
    rw [token]
    exact books.forCurrency1.token.addr_ne_zero
  simp only [nonzero, ↓reduceIte] at tokenSide
  obtain ⟨_, _, _, rules, below1, pays⟩ := tokenSide
  have distinct : held.pool.currency0 ≠ held.pool.currency1 := fun same => by
    rw [same] at ordered
    exact Nat.lt_irrefl _ ordered
  have below0 : held.pool.currency0 ≠ 0 → BelowLimit books.forCurrency0 (attempt execution) := by
    intro token0
    have side := behave .token0
    simp only [currencyOf, token0, ↓reduceIte, RuleBooks.forSide] at side
    exact side.2.2.2.2.1
  have firstPays : Lp.FirstPaysOut held.pool.currency0 books.forCurrency0 books.forCurrency1 ask.recipient
      (ask.gas.forSide .token0) payDepth (attempt execution) := by
    by_cases token0 : held.pool.currency0 = 0
    · simp only [Lp.FirstPaysOut, token0, ↓reduceIte]
      exact etherPays token0
    have side := behave .token0
    simp only [currencyOf, token0, ↓reduceIte, RuleBooks.forSide] at side
    simp only [Lp.FirstPaysOut, token0, ↓reduceIte]
    refine ⟨side.1, by rw [← token]; exact distinct, side.2.2.2.2.2, ?_⟩
    rintro cr atToken (m | p)
    · exact (apart0 token0).1 (atToken.symm.trans m.1)
    · exact (apart0 token0).2 (atToken.symm.trans p.1)
  -- The transaction's call.
  have noGas : landing.block.rules.stateGas = none := (managerForks_rules landing.fork_mem).1
  have ran := run
  obtain ⟨prep, f, prepares, entry⟩ := run
  obtain ⟨kind, hrec, hcd, hcode, caller, hstatic, depth, block, _, gasLeft⟩ :=
    Lp.prepare_frame_of_carries noGas fee carries posmInPlace prepares
  obtain ⟨frameEq, entered, context, machine⟩ :=
    Lp.entered_of_prepares admits landing.gasLimit_lt prepares entry
  obtain ⟨hmgr, hposm, hlock, _⟩ :=
    Lp.entryWorld_of_prepares noGas fee carries managerInPlace posmInPlace prepares entry
  subst frameEq
  have hgas : Lp.withdrawGasFloor false (ask.gas.forSide .token0) (ask.gas.forSide .token1) 0 ≤
      execution.running.state.machine.gasLeft := by
    rw [machine, gasLeft]
    unfold CoversGas at covers
    rw [unsubscribed] at covers
    exact figure.trans covers
  have callerOwner : execution.frame.message.context.caller = held.owner := by rw [caller, owner]
  have notSubscribed : Lp.hasSubscriber execution.running.state.world held.t = false :=
    subscriberAt.trans unsubscribed
  obtain ⟨layout, covered, zero, code, firstAt⟩ := atCallback held.owner
  have joined := withdrawal_join_of_execution_books (g0 := ask.gas.forSide .token0) (d0 := payDepth)
    (gas := ask.gas.forSide .token1) (depth := payDepth) ask.deadline entered context rfl rfl rfl kind
    hcode (by rw [block]; exact landing.fork_mem) (hcd.trans request) (by rw [block]; exact live) hdl
    hstatic (by rw [depth]; decide) hrec hlock hlocked hmgr hposm (by rw [callerOwner]; exact hside)
    holds hpart notSubscribed quiet minimaMet hgas related positionListed owed below1 below0 facts
    preApart tracked0 tracked1 lowerBitmap upperBitmap seedsApart (by rw [callerOwner]; exact layout)
    (by rw [callerOwner]; exact covered) (by rw [callerOwner]; exact zero)
    (by rw [callerOwner]; exact code) (by rw [callerOwner]; exact firstAt) token pool
    (paid.mono fun sender => sender.trans callerOwner.symm) apart firstPays pays rules
    (by rw [callerOwner]; exact payments)
    (fun removal w' only startAt removed returns => by
      rw [callerOwner] at startAt
      exact withdrawalEndpoints_of_kept removed
        ⟨by rw [startAt, Lp.hasSubscriber_callbackWorld]; exact notSubscribed,
          removalKeeps removal w' only startAt removed returns,
          payoutKept removal w' only startAt removed returns,
          ticksLive removal w' only startAt removed returns⟩)
  refine ⟨?_, joined⟩
  obtain ⟨_, _, ⟨⟨out, gl, sg, sub, tr, returned⟩, _⟩, _⟩ := joined
  exact Lp.ran_of_isRun admits ran returned (refund _ _ _ _ _ _ returned)

end Blanc.V4.Headline

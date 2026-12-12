import Blanc.Composition.Uniswap.V4.Proof.WithdrawalJoin
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalJoinZero
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalJoinLimit
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalJoinBooks
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalJoinTxParts
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalJoinRefund
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalLiquidityKept
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalPayoutKept
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalWalkFigure
import Blanc.Chain.CodeHistoryTop
import Blanc.Chain.WordsHistoryMessage
import Blanc.Chain.WordsHistorySettlement
import Blanc.Uniswap.V4.Proof.SolvencyCallCore
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalEtherPays

/-!
# The withdrawal join, for the transaction

`withdrawal_join_of_frame_books_any` (`WithdrawalJoinZero.lean`) concludes `WithdrawnIn` for a
call item of the request's frame. This module bridges to the transaction that carries the request:

* the transaction's own call (`ownCall execution`) is entered at its first instruction, with the
  request's message (`Lp.prepare_frame_of_carries`, `Lp.entered_of_prepares`), and the walk's
  start shape (`Sh`) holds there;
* the two contracts' code and their transient words where the call's code starts are those of
  the state the transaction lands in, whose transient storage is empty
  (`Lp.entryWorld_of_prepares`);
* what that call kept is `executionDid execution` once it succeeded (`withdrawnIn_executionDid`);
* the transaction runs (`Ran`) once its call succeeded with a refund counter that is not
  negative (`Lp.ran_of_isRun`).

`withdrawal_join_of_execution_books` is the join for the transaction's own call on the books
route, with the request's deadline left general; `v4_withdrawn_of_sends` states it with the
premises phrased as the withdrawal headline (`v4_withdrawal_pays_headline`) phrases them.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.UniswapV4
open PositionManager.GasCallback (modifyChild NegativeModifyCallbackReceipt)

/-! ### What preparing the transaction gives -/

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

/-- Entering a frame from a start state keeps the start state's accessed addresses. -/
theorem Lp.enterWith_run_accessedAddresses {f : Frame} {start : Frame.State} {r : Frame.Running}
    (h : enterWith f start = .run r) : r.state.accessedAddresses = start.accessedAddresses := by
  unfold enterWith at h
  rcases ht : f.message.transfer f.enteredWorld with fault | world <;> simp only [ht] at h
  · cases h
  · rcases hc : f.message.codeAddress with _ | address <;> simp only [hc] at h
    · cases h; rfl
    · split at h
      · cases h
      · cases h; rfl

/-- **The position manager is warm where the transaction's call starts** (EIP-2929): preparing the
transaction puts its recipient, the position manager, in the accessed set, and entering the call
keeps the set. -/
theorem Lp.posm_warm_of_run {gasFigure : Lp.GasFigure} {hist : History}
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {held : Holding} {ask : Ask} {execution : TopLevel.Execution}
    (code : landing.state.getCode Posm.addr = Posm.code)
    (sends : SendsAs gasFigure landing tx admitted held ask)
    (run : IsRunAs landing tx admitted execution) :
    Posm.addr ∈ execution.running.state.accessedAddresses := by
  obtain ⟨-, -, -, -, -, fee, carries, -⟩ := sends
  obtain ⟨prep, f, prepares, entry⟩ := run
  have noGas : landing.block.rules.stateGas = none := (managerForks_rules landing.fork_mem).1
  obtain ⟨-, -, -, -, -, -, -, -, checkpoint, -⟩ :=
    Lp.prepare_frame_of_carries noGas fee carries code prepares
  obtain ⟨running, entered, rfl⟩ := Frame.topLevelExecution?_eq_some entry
  change Posm.addr ∈ running.state.accessedAddresses
  rw [Lp.enterWith_run_accessedAddresses entered, checkpoint]
  have hp := prepares.1
  unfold Transaction.prepare at hp
  obtain ⟨feePaid, -, hp⟩ := Except.bind_eq_ok hp
  have ht : tx.type.to? = some Posm.addr := carries.1
  simp only [ht, pure, Except.pure] at hp
  cases hp
  exact Std.HashSet.mem_insertMany_list.2
    (.inr (List.elem_iff.mpr (List.mem_append_right _
      (List.mem_cons_of_mem _ List.mem_cons_self))))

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

/-- `withdrawnIn_executionDid`, with what the removal is (`Lp.RemovalCallIs`) carried along. -/
theorem withdrawnIn_executionDid' {books : RuleBooks} {held : Holding} {ask : Ask} {W0 : World}
    {execution : TopLevel.Execution}
    (h : WithdrawnIn books held ask (ownCall execution).made.call.result (ownCall execution).made.kept ∧
      Lp.RemovalCallIs held ask W0 (ownCall execution).made.kept) :
    WithdrawnIn books held ask execution.settled (executionDid execution) ∧
      Lp.RemovalCallIs held ask W0 (executionDid execution) := by
  have success : succeeded execution.settled = true := by
    obtain ⟨⟨_, _, ⟨⟨_, _, _, _, _, returned⟩, _⟩, _⟩, _⟩ := h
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
    (posmWarm : Posm.addr ∈ execution.running.state.accessedAddresses)
    (minimaMet : MinimaMet held ask (attempt execution))
    {M : Nat} {T0 : Nat} (within : Lp.ModifyWithin W ctx.caller held.t ask.amount M)
    (hgas : Lp.withdrawGasFloorAt M (Lp.pairNeed (Lp.poolKey W held.t).currency0 T0 g0 gas) ≤ G)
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
      Lp.ActualCallback ⟨0, ctx, execution.running.state⟩ callback state →
      (∃ delta fees charge, NegativeModifyCallbackReceipt site
        (modifyChild site.context (Lp.callbackWorld W ctx.caller) site.state
          (Lp.valsWith W ctx.caller held.t ask.amount ask.min0.val ask.min1.val) site.state.machine.gasLeft
          access)
        delta fees after charge) →
      Lp.RemovalPaymentSiteAt T0 (ownCall execution).made W ctx.caller held.t ask.amount ask.min0.val
        ask.min1.val ask.recipient books.forCurrency0 books.forCurrency1 seeds site access after)
    (endpoints : ∀ (removal : CallMade) (w' : World), liquidityCallsIn (executionDid execution) = [removal] →
      removal.call.start = Lp.callbackWorld W ctx.caller →
      Lp.RemovedExactly removal.call.start held.t ask.amount removal.after →
      Lp.RecordFlagKept removal.call.start held.t removal.after →
      (∃ G, Proof.RelOn (seeds ++ [deltaPre Posm.addr held.pool.currency0,
        deltaPre Posm.addr books.forCurrency1.token.addr]) removal.after G) →
      ReturnsTo execution.settled w' →
      ((∀ c ∈ callsAmong (ownCalls [attempt execution]), ¬ Lp.Ours c.call.message.context →
          SamePosition held.t c.call.start c.after) → SamePosition held.t removal.after w') →
      Lp.WithdrawalEndpoints held ask removal w') :
    WithdrawnIn books held ask execution.settled (executionDid execution) ∧
      Lp.RemovalCallIs held ask W (executionDid execution) := by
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
    have floor := (within.floor_bounds hgas).1
    omega
  -- The removal the request opens in what the call tried.
  have opens := (Lp.withdrawalUntil_tried_opensThen (min0 := ask.min0.val) (min1 := ask.min1.val)
    (fun _ _ => True) st.world held.t ask.amount rword deadline hcode hfork hcd hlive hdl hstatic
    (by omega) hrec hlock hlocked hmgr hposm hside hpart hfresh posmWarm hg (by omega)
    (by intros; trivial) (Frame.Run.canonical _)).opens
  have ours : Lp.Ours (ownCall ⟨frame, ⟨0, frame.message.context, st⟩, ent⟩).made.call.message.context :=
    .inr ⟨hrec, hcode⟩
  obtain ⟨removal, mem, startAt⟩ := Lp.removal_mem_liquidityCallsIn ours opens
  have minima := minima_of_minimaMet minimaMet mem startAt
  have owedFits := owed (Lp.balance_lt_of_belowLimit ours opens below1)
    fun token0 => Lp.balance_lt_of_belowLimit ours opens (below0 token0)
  refine withdrawnIn_executionDid' (withdrawal_join_of_frame_books_any deadline rfl
    (Lp.returnsBack_of_execution kind hrec) hcode hfork hcd hlive hdl hstatic hdepth hrec hlock hlocked
    hmgr hposm hside holds hpart unsubscribed quiet minima hfresh posmWarm hG within hgas related positionListed
    owedFits facts preApart tracked0 tracked1 lowerBitmap upperBitmap seedsApart layout covered zero code
    firstAt token pool paid apart firstPays pays rules payments ?_).1
  intro removal w' only startAt removed kept relatedAfter returns
  have payout := fun outside => withdrawal_payout_samePosition_any deadline rfl
    (Lp.returnsBack_of_execution kind hrec) hcode hfork hcd hlive hdl hstatic hdepth hrec hlock hlocked
    hmgr hposm hside holds hpart unsubscribed quiet minima hfresh posmWarm hG within hgas related positionListed
    owedFits facts preApart tracked0 tracked1 lowerBitmap upperBitmap seedsApart layout covered zero code
    firstAt token pool paid apart firstPays pays rules payments outside removal w' only returns
  have success : succeeded (TopLevel.Execution.settled ⟨frame, ⟨0, frame.message.context, st⟩, ent⟩) =
      true := by
    obtain ⟨⟨_, _, _, _, _, returned⟩, _⟩ := returns
    change succeeded (ownCall ⟨frame, ⟨0, frame.message.context, st⟩, ent⟩).made.call.result = true
    rw [returned]
    rfl
  rw [withdrawal_ownCall_kept_eq_executionDid _ success] at only
  exact endpoints removal w' only startAt removed kept relatedAfter returns payout

/-- **T3, composed, at integrity's grain**: `withdrawalEndpoints_of_kept` with the payout's part
read as `SamePosition` from the removal's return to `w'` (the liquidity and the subscriber flag are
two of its parts). -/
theorem withdrawalEndpoints_of_samePosition {held : Holding} {ask : Ask} {removal : CallMade} {w' : World}
    (removed : Lp.RemovedExactly removal.call.start held.t ask.amount removal.after)
    (unsubscribed : Lp.hasSubscriber removal.call.start held.t = false)
    (removalKeeps : Lp.RecordFlagKept removal.call.start held.t removal.after)
    (payout : SamePosition held.t removal.after w')
    (ticksLive : ask.amount < Lp.liquidity removal.call.start held.t →
      Lp.TicksLive removal.call.start held.t removal.after) :
    (ask.amount < Lp.liquidity removal.call.start held.t → FeesCountAfresh removal held.t) ∧
      Lp.liquidity w' held.t = Lp.liquidity removal.call.start held.t - ask.amount ∧
      Lp.hasSubscriber w' held.t = false := by
  refine ⟨fun remains => feesCountAfresh_of_removedExactly removed (ticksLive remains), ?_, ?_⟩
  · have atAfter : Lp.liquidity removal.after held.t =
        positionLiquidity removal.after (Lp.position removal.call.start held.t) := by
      unfold Lp.liquidity
      rw [Lp.position_eq_of_recordKept removalKeeps.1]
    exact payout.2.2.1.trans (atAfter.trans removed.liquidity)
  · exact payout.2.2.2.2.1.trans ((Lp.hasSubscriber_of_recordFlagKept removalKeeps).trans unsubscribed)

/-- **The withdrawal is made by the transaction, the first take's send charged at most `T0`, for any
gas figure that covers the walks' floor**: as `v4_withdrawn_of_sends`, with `payments` owing the two
takes at the tariff `T0` (`Lp.RemovalPaymentSiteAt`), the removal's need within `M` (`within`), and
the walks' floor at `M` and that tariff within the figure `gasFigure` where the transaction lands
(`need`).

The withdrawal is made by the transaction, on the books route, for every amount up to the
position's liquidity (`0` collects the fees), the position holding liquidity, with no
subscriber, in any pool (currency 0 ether or a token), for every ask: the request carries the
ask's deadline, minima and recipient word (`Ask.recipientWord`: the recipient, or `1`, the
sender's alias, which `RecipientFits` ties to the owner, who sends it).

The premises are the headline's (`forks`, `sends` at the uniform gas figure `Lp.uniformFigure`, whose
cover of the removal's floor is `Lp.uniformFigure_covers`, `run`, `behave` with `PlainRecipient`,
`minimaMet`, `read`),
integrity's `same`, and
`joined`, stated exactly as `Lp.joinPremises_of_headline'` concludes it (the contracts' code, the
position at the world `W` the call's code starts in, the books at `W` over the transaction's seeds
`Lp.landingSeeds`, the token and currency 0 at the callback's world). Still taken beyond them:

* `unsubscribed`: the position has no subscriber, as held (at `W` by `read` and `same`, the
  headline's `ReadAtBlockEnds` and the join's `SamePosition`, which also give that the position
  holds liquidity at `W`);
* `payments`: at each actual removal site, what the site owes the two takes
  (`Lp.RemovalPaymentSite`);
* `outsideKept`: across each call the two contracts make to outside code in what the call tried,
  the position is the same. T3's part 3, the position the same from the removal's return to the
  world the call returns in, follows (`withdrawal_payout_samePosition_any`); part 1 is read off the
  subscriber flag at `W`
  (`Lp.hasSubscriber_callbackWorld`), part 2 is the removal's own (`Lp.withdrawalCallback_removalKeeps`,
  inside `withdrawal_join`), and part 4 comes from the books where the removal returns
  (`Lp.ticksLive_of_relOn`, over the first take's checkpoint `Lp.FirstOK`).

That a successful call leaves a refund counter that is not negative is `Lp.refund_of_isRun`; that
the recipient takes ether payments, when currency 0 is ether, is `etherPays_of_behave`. -/
theorem v4_withdrawn_of_sendsAt {hist : History} {freshAt posmFreshAt readAt : Nat} {T0 M : Nat}
    {gasFigure : Lp.GasFigure}
    {held : Holding} {ask : Ask} {landing : BlockInProgress hist} {tx : Jaune.Transaction}
    {admitted : Transaction.Admitted} {execution : TopLevel.Execution} {books : RuleBooks}
    (forks : UnderManagerForks hist)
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
    (read : ReadAtBlockEnds hist freshAt posmFreshAt readAt held)
    (same : ∀ inHist : readAt < hist.runs.length,
      SamePosition held.t (stateWorld hist.runs[readAt].post.state) execution.running.state.world)
    (unsubscribed : held.subscribed = false)
    (payments : ∀ callback state site access after,
      Lp.NegativeRemovalSite execution.running.state.world execution.frame.message.context
        execution.running.state.machine.gasLeft held.t ask.amount ask.min0.val ask.min1.val
        ask.recipientWord callback state site access →
      Lp.ActualCallback ⟨0, execution.frame.message.context, execution.running.state⟩ callback state →
      (∃ delta fees charge, NegativeModifyCallbackReceipt site
        (modifyChild site.context (Lp.callbackWorld execution.running.state.world held.owner) site.state
          (Lp.valsWith execution.running.state.world held.owner held.t ask.amount ask.min0.val
            ask.min1.val) site.state.machine.gasLeft access)
        delta fees after charge) →
      Lp.RemovalPaymentSiteAt T0 (ownCall execution).made execution.running.state.world held.owner
        held.t ask.amount ask.min0.val ask.min1.val ask.recipient books.forCurrency0 books.forCurrency1
        (Lp.landingSeeds landing execution execution.running.state.world held.t) site access after)
    (within : Lp.ModifyWithin execution.running.state.world held.owner held.t ask.amount M)
    (need : Lp.withdrawGasFloorAt M
        (Lp.pairNeed held.pool.currency0 T0 (ask.gas.forSide .token0) (ask.gas.forSide .token1)) ≤
      gasFigure landing.block.fork landing.world held ask)
    (outsideKept : ∀ c ∈ callsAmong (ownCalls [attempt execution]), ¬ Lp.Ours c.call.message.context →
      SamePosition held.t c.call.start c.after) :
    Withdrawn books held ask landing tx execution ∧
      Lp.RemovalCallIs held ask execution.running.state.world (executionDid execution) := by
  obtain ⟨⟨managerInPlace, posmInPlace⟩, ⟨pool, quiet, hside, hpart, _⟩, apart, apart0, ordered,
    ⟨⟨Gh, related⟩, positionListed, facts, preApart, hlocked, owed⟩,
    ⟨tracked0, tracked1, lowerBitmap, upperBitmap⟩, seedsApart, atCallback⟩ := joined
  have etherPays := etherPays_of_behave forks sends run managerInPlace behave
  have holds := (Lp.positionParts_of_same read sends.1 same).2.2.2.2
  have subscriberAt := Lp.subscriberAt_of_same read.2.1 same
  have posmWarm := Lp.posm_warm_of_run posmInPlace sends run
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
  have hgasAt : Lp.withdrawGasFloorAt M (Lp.pairNeed (Lp.poolKey execution.running.state.world
      held.t).currency0 T0 (ask.gas.forSide .token0) (ask.gas.forSide .token1)) ≤
      execution.running.state.machine.gasLeft := by
    rw [pool, machine, gasLeft]
    exact need.trans covers
  have callerOwner : execution.frame.message.context.caller = held.owner := by rw [caller, owner]
  have notSubscribed : Lp.hasSubscriber execution.running.state.world held.t = false :=
    subscriberAt.trans unsubscribed
  obtain ⟨layout, covered, zero, code, firstAt⟩ := atCallback held.owner
  rw [(ownCall execution).made.forRules_of_ours (.inr ⟨hrec, hcode⟩)] at rules
  have joined := withdrawal_join_of_execution_books (g0 := ask.gas.forSide .token0) (d0 := payDepth)
    (gas := ask.gas.forSide .token1) (depth := payDepth) ask.deadline entered context rfl rfl rfl kind
    hcode (by rw [block]; exact landing.fork_mem) (hcd.trans request) (by rw [block]; exact live) hdl
    hstatic (by rw [depth]; decide) hrec hlock hlocked hmgr hposm (by rw [callerOwner]; exact hside)
    holds hpart notSubscribed quiet posmWarm minimaMet (by rw [callerOwner]; exact within)
    hgasAt related positionListed owed below1 below0 facts
    preApart tracked0 tracked1 lowerBitmap upperBitmap seedsApart (by rw [callerOwner]; exact layout)
    (by rw [callerOwner]; exact covered) (by rw [callerOwner]; exact zero)
    (by rw [callerOwner]; exact code) (by rw [callerOwner]; exact firstAt) token pool
    (paid.mono fun sender => sender.trans callerOwner.symm) apart firstPays pays rules
    (by rw [callerOwner]; exact fun callback state site access after atSite actual receipt =>
      payments callback state site access after atSite actual receipt)
    (fun removal w' only startAt removed kept related returns payout => by
      rw [callerOwner] at startAt
      obtain ⟨_, related⟩ := related
      refine withdrawalEndpoints_of_samePosition removed
        (by rw [startAt, Lp.hasSubscriber_callbackWorld]; exact notSubscribed) kept
        (payout outsideKept) (Lp.ticksLive_of_relOn removed related ?_)
      rw [startAt]
      exact fun pre listed => List.mem_append_left _ (positionListed pre listed))
  refine ⟨⟨?_, joined.1⟩, joined.2⟩
  obtain ⟨⟨_, _, ⟨⟨out, gl, sg, sub, tr, returned⟩, _⟩, _⟩, _⟩ := joined
  exact Lp.ran_of_isRun admits ran returned (Lp.refund_of_isRun fee ran _ _ _ _ _ _ returned)

/-- **The withdrawal is made by the transaction**, on the books route, for every amount up to the
position's liquidity (`0` collects the fees), the position holding liquidity, with no
subscriber, in any pool (currency 0 ether or a token), for every ask: the request carries the
ask's deadline, minima and recipient word (`Ask.recipientWord`: the recipient, or `1`, the
sender's alias, which `RecipientFits` ties to the owner, who sends it).

The premises are the headline's (`forks`, `sends` at the uniform gas figure `Lp.uniformFigure`, whose
cover of the removal's floor is `Lp.uniformFigure_covers`, `run`, `behave` with `PlainRecipient`,
`minimaMet`, `read`),
integrity's `same`, and
`joined`, stated exactly as `Lp.joinPremises_of_headline'` concludes it (the contracts' code, the
position at the world `W` the call's code starts in, the books at `W` over the transaction's seeds
`Lp.landingSeeds`, the token and currency 0 at the callback's world). Still taken beyond them:

* `unsubscribed`: the position has no subscriber, as held (at `W` by `read` and `same`, the
  headline's `ReadAtBlockEnds` and the join's `SamePosition`, which also give that the position
  holds liquidity at `W`);
* `payments`: at each actual removal site, what the site owes the two takes
  (`Lp.RemovalPaymentSite`);
* `outsideKept`: across each call the two contracts make to outside code in what the call tried,
  the position is the same. T3's part 3, the position the same from the removal's return to the
  world the call returns in, follows (`withdrawal_payout_samePosition_any`); part 1 is read off the
  subscriber flag at `W`
  (`Lp.hasSubscriber_callbackWorld`), part 2 is the removal's own (`Lp.withdrawalCallback_removalKeeps`,
  inside `withdrawal_join`), and part 4 comes from the books where the removal returns
  (`Lp.ticksLive_of_relOn`, over the first take's checkpoint `Lp.FirstOK`).

That a successful call leaves a refund counter that is not negative is `Lp.refund_of_isRun`; that
the recipient takes ether payments, when currency 0 is ether, is `etherPays_of_behave`. -/
theorem v4_withdrawn_of_sends {hist : History} {freshAt posmFreshAt readAt : Nat}
    {held : Holding} {ask : Ask} {landing : BlockInProgress hist} {tx : Jaune.Transaction}
    {admitted : Transaction.Admitted} {execution : TopLevel.Execution} {books : RuleBooks}
    (forks : UnderManagerForks hist)
    (sends : SendsAs Lp.uniformFigure landing tx admitted held ask)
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
    (read : ReadAtBlockEnds hist freshAt posmFreshAt readAt held)
    (same : ∀ inHist : readAt < hist.runs.length,
      SamePosition held.t (stateWorld hist.runs[readAt].post.state) execution.running.state.world)
    (unsubscribed : held.subscribed = false)
    (payments : ∀ callback state site access after,
      Lp.NegativeRemovalSite execution.running.state.world execution.frame.message.context
        execution.running.state.machine.gasLeft held.t ask.amount ask.min0.val ask.min1.val
        ask.recipientWord callback state site access →
      Lp.ActualCallback ⟨0, execution.frame.message.context, execution.running.state⟩ callback state →
      (∃ delta fees charge, NegativeModifyCallbackReceipt site
        (modifyChild site.context (Lp.callbackWorld execution.running.state.world held.owner) site.state
          (Lp.valsWith execution.running.state.world held.owner held.t ask.amount ask.min0.val
            ask.min1.val) site.state.machine.gasLeft access)
        delta fees after charge) →
      Lp.RemovalPaymentSite (ownCall execution).made execution.running.state.world held.owner held.t
        ask.amount ask.min0.val ask.min1.val ask.recipient books.forCurrency0 books.forCurrency1
        (Lp.landingSeeds landing execution execution.running.state.world held.t) site access after)
    (outsideKept : ∀ c ∈ callsAmong (ownCalls [attempt execution]), ¬ Lp.Ours c.call.message.context →
      SamePosition held.t c.call.start c.after) :
    Withdrawn books held ask landing tx execution ∧
      Lp.RemovalCallIs held ask execution.running.state.world (executionDid execution) :=
  v4_withdrawn_of_sendsAt forks sends run behave minimaMet joined read same unsubscribed
    (fun callback state site access after atSite actual receipt =>
      (payments callback state site access after atSite actual receipt).worst)
    (Lp.modifyWithin_max _ _ _ _) (Lp.uniformFigure_floor _ _ _ _ _ unsubscribed) outsideKept

end Blanc.V4.Headline

import Blanc.Uniswap.V4.Proof.WithdrawalJoinExec

/-!
# The words the tight gas figure reads, where the walks read them

`Lp.tightFigure` (`Headline/GasFigure.lean`) is read off the world the transaction lands in,
`landing.world`. The walks branch on the same words at the frames that read them. This module
ties the two, along the actual run of the withdrawal (`SendsAs`, `IsRunAs`), one lemma per group
of words, each concluding that the read at the walk's frame world is the read at
`landing.world`:

* **the pool and the position** (`Lp.position_tie`, `Lp.tick_tie`, `Lp.tickInfo_tie`): the
  position as the position manager records it (its pool key, so whether currency 0 is ether, and
  its range), the pool's tick and every tick record (so the two ticks' gross liquidity), at any
  world whose accounts are those of the world the transaction's call starts in. That covers the
  call's start, the manager's `unlock` and the world the callback enters and calls
  `modifyLiquidity` from (`Lp.callbackWorld`, the removal's start world;
  `Lp.callbackWorld_state`). Preparing the transaction touches only the sender's nonce and
  balance, and entering its call (no value) nothing, so both contracts' storage is the landing
  world's (`Lp.entryStorage_of_prepares`).
* **the recipient's account** (`Lp.recipientAccount_tie`, `Lp.recipientCode_tie`): where the call
  starts, a recipient other than the sender has its account exactly as where the transaction
  lands; every account keeps its code (so whether it is a delegation designator).
* **warmth** (`Lp.sender_warm_at_entry`, `Lp.sender_warm_at_visits`): the sender is warm where the
  call starts, and at every visit of the call's run, in every frame (EIP-2929: preparing the
  transaction warms its sender; the accessed set only grows, `Frame.Run.visits_warm`). With
  `ask.recipient = held.owner` and `admitted.sender = held.owner` the recipient is warm at the
  ether send.

## What these lemmas do not reach

* **The ether send's world.** The send's checkpoint world is the posted world
  (`takePostedWorld`, transient words only) of the world the removal returned in. From the
  removal's start world (`Lp.callbackWorld`) to its return, the manager's code writes only its own
  storage and transient storage (the walk's explicit `w2`); between the return and the first take
  only the position manager's code runs, with no outside call. Each write the walk names keeps
  every account but the writer's (`Lp.OthersKept` and its lemmas for `sstoreWorld`,
  `tstoreWorld`, the tick updates, the position's checkpoint, the cleared ticks, the delta
  postings and the take's posting), and `Lp.recipientAccount_tie_of_kept` turns such a chain into
  the tie for a recipient other than the manager (`Lp.Admits`) and the sender. Composing the chain
  at the walk's own sites (the removal's explicit result world, the position manager's frames
  between the return and the take) is left to the stage that re-prices those sites.
* **A subscribed position.** Its request is the bundle; the `unsubscribe` runs first and notifies
  the subscriber, outside code, which can move the pool's price, change the ticks' liquidity and
  pay or create the recipient. The ties above then hold at the removal leg's own start world `W1`
  (the world after `unsubscribe`), not at `landing.world`; `Lp.tightFigure` read at
  `landing.world` prices a run that may not be the one that happens.
* **A recipient that is the sender.** Preparing raises the sender's nonce and takes its fee, so
  the sender, empty where the transaction lands (nonce `0`, balance `0`, and so a fee of `0`), is
  not empty where the call starts. The figure then charges the `25000` of a new account the send
  does not pay: an over-charge, never an under-charge. The sender's code, so whether it is
  delegated, is the same (`Lp.recipientCode_tie`).
-/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.UniswapV4 Headline Proof

/-! ### Preparing the transaction -/

/-- **What preparing a transaction leaves of the state**: every account other than the sender as
it was, and every account's code as it was (the fee debit and the nonce increment touch only the
sender's balance and nonce). -/
theorem Lp.transactionPrepare_state {block : BlockContext} {σ : State} {adm : Transaction.Admitted}
    {tx : Jaune.Transaction} {prep : Transaction.Prepared}
    (hp : Transaction.prepare block σ adm tx = .ok prep) :
    (∀ r, r ≠ adm.sender → prep.input.checkpoint.world.state.get r = σ.get r) ∧
      ∀ r, (prep.input.checkpoint.world.state.get r).code = (σ.get r).code := by
  unfold Transaction.prepare at hp
  obtain ⟨feePaid, hfee, hp⟩ := Except.bind_eq_ok hp
  have hbalance : ∃ fee, (σ.incrementNonce adm.sender).subtractBalance adm.sender fee =
      some feePaid := by
    unfold Option.toExcept at hfee
    split at hfee
    · cases hfee
    · cases hfee
      exact ⟨_, by assumption⟩
  obtain ⟨fee, hfee⟩ := hbalance
  have paid := (State.of_subtractBalance hfee).2
  have others : ∀ r, r ≠ adm.sender → feePaid.get r = σ.get r := by
    intro r hr
    rw [paid, State.setBalance_get_ne (Ne.symm hr)]
    exact State.get_writeAccount_ne _ _ (Ne.symm hr) _
  have codes : ∀ r, (feePaid.get r).code = (σ.get r).code := by
    intro r
    rw [paid, State.setBalance_get_code]
    exact State.incrementNonce_get_code
  cases ht : tx.type.to? <;> simp only [ht, pure, Except.pure] at hp <;> cases hp
  all_goals exact ⟨others, codes⟩

/-- **The prepared frame of the withdrawal's transaction is the prepared input's**: its message and
its checkpoint. -/
theorem Lp.prepared_frame_eq {block : BlockContext} {σ : State} {tx : Jaune.Transaction}
    {adm : Transaction.Admitted} {prep : Transaction.Prepared} {f : Frame} {cd : Bytes}
    (noGas : block.rules.stateGas = none) (fee : Lp.FeeMarket tx) (carries : Lp.Carries tx cd)
    (code : σ.getCode Posm.addr = Posm.code) (prepares : Lp.Prepares block σ tx adm prep f) :
    f.message = prep.input.message ∧ f.checkpoint = prep.input.checkpoint := by
  obtain ⟨hp, refund, framed⟩ := prepares
  have atCheckpoint := (transaction_prepare_code Posm.code_size_ne code hp).2.2
  obtain ⟨kind, -, -, codeEq, -, -, -, blockEq, authsEq, -, -⟩ :=
    Lp.transactionPrepare_call carries.1 hp
  have direct : prep.input.message.context.block.rules.delegatedCodeAddress
      prep.input.message.context.code = none := by
    rw [codeEq, atCheckpoint]
    unfold ForkRules.delegatedCodeAddress
    split
    · exact Posm.code_not_designator
    · rfl
  obtain ⟨hm, hc⟩ := Lp.topPrepare_call_self (by rw [blockEq]; exact noGas) kind
    (authsEq.trans (Lp.authorizationList_of_feeMarket fee)) direct framed
  exact ⟨hm, hc⟩

/-- **The world the withdrawal's call starts in is the prepared checkpoint's**: the call moves no
value, so entering it changes no account. -/
theorem Lp.entryWorld_eq_checkpoint {block : BlockContext} {σ : State} {tx : Jaune.Transaction}
    {adm : Transaction.Admitted} {prep : Transaction.Prepared} {f : Frame} {cd : Bytes}
    {execution : TopLevel.Execution}
    (noGas : block.rules.stateGas = none) (fee : Lp.FeeMarket tx) (carries : Lp.Carries tx cd)
    (code : σ.getCode Posm.addr = Posm.code) (prepares : Lp.Prepares block σ tx adm prep f)
    (entry : f.topLevelExecution? = some execution) :
    execution.running.state.world = prep.input.checkpoint.world ∧
      execution.running.state.accessedAddresses = prep.input.checkpoint.accessedAddresses := by
  obtain ⟨message, checkpoint⟩ := Lp.prepared_frame_eq noGas fee carries code prepares
  obtain ⟨kind, -⟩ := Lp.prepare_frame_of_carries noGas fee carries code prepares
  have value : f.message.context.value = 0 := by
    rw [message, (Lp.transactionPrepare_entry carries.1 prepares.1).1, carries.2.1]
    rfl
  obtain ⟨running, entered, rfl⟩ := Frame.topLevelExecution?_eq_some entry
  change running.state.world = _ ∧ running.state.accessedAddresses = _
  rw [← checkpoint]
  unfold enterWith Message.transfer at entered
  simp only [value, ne_eq, not_true_eq_false, and_false, ↓reduceIte] at entered
  have world : f.enteredWorld = f.checkpoint.world := by
    unfold Frame.enteredWorld
    rw [kind]
  split at entered
  · split at entered
    · cases entered
    · cases entered
      exact ⟨world, rfl⟩
  · cases entered
    exact ⟨world, rfl⟩

/-! ### The pool and the position -/

/-- **The two contracts' storage at any world with the call's accounts is the landing world's**:
preparing and entering the transaction keeps the storage of every account holding code
(`Lp.entryStorage_of_prepares`), and the two contracts hold code where it lands. -/
theorem Lp.sameBooks_of_run {gasFigure : Lp.GasFigure} {hist : History}
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {held : Holding} {ask : Ask} {execution : TopLevel.Execution} {w : World}
    (code : landing.state.getCode manager = managerCode ∧ landing.state.getCode Posm.addr = Posm.code)
    (sends : SendsAs gasFigure landing tx admitted held ask)
    (run : IsRunAs landing tx admitted execution)
    (frame : w.state = execution.running.state.world.state) :
    SameBooks landing.world w := by
  obtain ⟨-, -, -, -, -, fee, carries, -⟩ := sends
  obtain ⟨prep, f, prepares, entry⟩ := run
  have noGas : landing.block.rules.stateGas = none := (managerForks_rules landing.fork_mem).1
  have storage : ∀ {a : Address}, (landing.state.getCode a).size ≠ 0 →
      (w.state.get a).storage = (landing.state.get a).storage := fun size => by
    rw [frame]
    exact Lp.entryStorage_of_prepares noGas fee carries code.2 prepares entry size
  refine SameBooks.of_storage (storage ?_) (storage ?_)
  · rw [code.2]
    exact Posm.code_size_ne
  · rw [code.1]
    exact managerCode_size_ne

/-- **The position, at the walk's frame world, is the position where the transaction lands**: its
pool key (so its two currencies, and whether currency 0 is ether), its range and its salt. The
frame world is any world with the accounts of the world the call starts in, among them the world
the callback calls `modifyLiquidity` from (`Lp.callbackWorld`, with `Lp.callbackWorld_state`). -/
theorem Lp.position_tie {gasFigure : Lp.GasFigure} {hist : History}
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {held : Holding} {ask : Ask} {execution : TopLevel.Execution} {w : World}
    (code : landing.state.getCode manager = managerCode ∧ landing.state.getCode Posm.addr = Posm.code)
    (sends : SendsAs gasFigure landing tx admitted held ask)
    (run : IsRunAs landing tx admitted execution)
    (frame : w.state = execution.running.state.world.state) (t : U256) :
    Lp.position w t = Lp.position landing.world t :=
  (Lp.sameBooks_of_run code sends run frame).position t

/-- **The pool's tick, at the walk's frame world, is the tick where the transaction lands**
(`slot0`'s tick, of any pool). -/
theorem Lp.tick_tie {gasFigure : Lp.GasFigure} {hist : History}
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {held : Holding} {ask : Ask} {execution : TopLevel.Execution} {w : World}
    (code : landing.state.getCode manager = managerCode ∧ landing.state.getCode Posm.addr = Posm.code)
    (sends : SendsAs gasFigure landing tx admitted held ask)
    (run : IsRunAs landing tx admitted execution)
    (frame : w.state = execution.running.state.world.state) (k : PoolKey) :
    tick w k = tick landing.world k := by
  unfold tick slot0
  rw [(Lp.sameBooks_of_run code sends run frame).2]

/-- **Every tick record, at the walk's frame world, is the record where the transaction lands**:
its gross liquidity (the words `Lp.MayClear` reads for the position's two ticks), its net
liquidity and its two outside growths. -/
theorem Lp.tickInfo_tie {gasFigure : Lp.GasFigure} {hist : History}
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {held : Holding} {ask : Ask} {execution : TopLevel.Execution} {w : World}
    (code : landing.state.getCode manager = managerCode ∧ landing.state.getCode Posm.addr = Posm.code)
    (sends : SendsAs gasFigure landing tx admitted held ask)
    (run : IsRunAs landing tx admitted execution)
    (frame : w.state = execution.running.state.world.state) (k : PoolKey) (i : Int) :
    tickInfo w k i = tickInfo landing.world k i := by
  have same := Lp.sameBooks_of_run code sends run frame
  unfold tickInfo
  rw [same.2, same.2, same.2]

/-! ### The recipient -/

/-- **The recipient's account where the call starts**, for a recipient other than the sender: as
where the transaction lands (its balance, nonce and code, so its emptiness and whether it is
delegated). -/
theorem Lp.recipientAccount_tie {gasFigure : Lp.GasFigure} {hist : History}
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {held : Holding} {ask : Ask} {execution : TopLevel.Execution} {w : World} {r : Address}
    (code : landing.state.getCode Posm.addr = Posm.code)
    (sends : SendsAs gasFigure landing tx admitted held ask)
    (run : IsRunAs landing tx admitted execution)
    (frame : w.state = execution.running.state.world.state) (other : r ≠ admitted.sender) :
    w.state.get r = landing.world.state.get r := by
  obtain ⟨-, -, -, -, -, fee, carries, -⟩ := sends
  obtain ⟨prep, f, prepares, entry⟩ := run
  have noGas : landing.block.rules.stateGas = none := (managerForks_rules landing.fork_mem).1
  rw [frame, (Lp.entryWorld_eq_checkpoint noGas fee carries code prepares entry).1]
  exact (Lp.transactionPrepare_state prepares.1).1 r other

/-- **Every account's code where the call starts is its code where the transaction lands**, the
sender's included (a fee-market transaction carries no authorization). -/
theorem Lp.recipientCode_tie {gasFigure : Lp.GasFigure} {hist : History}
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {held : Holding} {ask : Ask} {execution : TopLevel.Execution} {w : World}
    (code : landing.state.getCode Posm.addr = Posm.code)
    (sends : SendsAs gasFigure landing tx admitted held ask)
    (run : IsRunAs landing tx admitted execution)
    (frame : w.state = execution.running.state.world.state) (r : Address) :
    (w.state.get r).code = (landing.world.state.get r).code := by
  obtain ⟨-, -, -, -, -, fee, carries, -⟩ := sends
  obtain ⟨prep, f, prepares, entry⟩ := run
  have noGas : landing.block.rules.stateGas = none := (managerForks_rules landing.fork_mem).1
  rw [frame, (Lp.entryWorld_eq_checkpoint noGas fee carries code prepares entry).1]
  exact (Lp.transactionPrepare_state prepares.1).2 r

/-! ### Writes of one account's words keep every other account

The world the ether send is checkpointed on is built from the removal's start world by the
manager's own writes: the walk names each (`sstoreWorld` and `tstoreWorld` of the manager, the
tick updates and flips, the position's checkpoint, the cleared ticks, the delta postings, the
take's posting). Each keeps every account but the writer's (`Lp.OthersKept`), so a recipient other
than the manager keeps its account across all of them. -/

/-- **Every account but `a` is the same in `w'` as in `w`.** -/
def Lp.OthersKept (a : Address) (w w' : World) : Prop :=
  ∀ r, r ≠ a → w'.state.get r = w.state.get r

theorem Lp.OthersKept.refl (a : Address) (w : World) : Lp.OthersKept a w w := fun _ _ => rfl

theorem Lp.OthersKept.trans {a : Address} {w w' w'' : World} (h : Lp.OthersKept a w w')
    (h' : Lp.OthersKept a w' w'') : Lp.OthersKept a w w'' := fun r hr => (h' r hr).trans (h r hr)

theorem Lp.OthersKept.of_state {a : Address} {w w' : World} (h : w'.state = w.state) :
    Lp.OthersKept a w w' := fun _ _ => by rw [h]

theorem Lp.othersKept_sstoreWorld (w : World) (a : Address) (k v : U256) :
    Lp.OthersKept a w (sstoreWorld w a k v) := fun _ hr =>
  State.setStorageValue_get_ne _ (Ne.symm hr) k v

theorem Lp.othersKept_tstoreWorld (w : World) (a b : Address) (k v : U256) :
    Lp.OthersKept a w (tstoreWorld w b k v) := Lp.OthersKept.of_state rfl

theorem Lp.othersKept_takePostedWorld (w : World) (a b : Address) (key : U256) :
    Lp.OthersKept a w (PoolManager.GasUnlock.takePostedWorld w b key) := by
  unfold PoolManager.GasUnlock.takePostedWorld
  exact (Lp.othersKept_tstoreWorld _ _ _ _ _).trans (Lp.othersKept_tstoreWorld _ _ _ _ _)

theorem Lp.othersKept_callbackWorld (w : World) (a b : Address) :
    Lp.OthersKept a w (Lp.callbackWorld w b) := Lp.OthersKept.of_state rfl

theorem Lp.othersKept_flipTickWorld (w : World) (ctx : CallContext) (base tick spacing : U256) :
    Lp.OthersKept ctx.recipient w (PoolManager.GasModify.flipTickWorld w ctx base tick spacing) :=
  Lp.othersKept_sstoreWorld _ _ _ _

theorem Lp.othersKept_tickFlagsWorld (w : World) (ctx : CallContext) :
    Lp.OthersKept ctx.recipient w (PoolManager.GasModify.tickFlagsWorld w ctx) := by
  have ticks : Lp.OthersKept ctx.recipient w (PoolManager.GasModify.worldTicks w ctx) :=
    (Lp.othersKept_sstoreWorld _ _ _ _).trans (Lp.othersKept_sstoreWorld _ _ _ _)
  unfold PoolManager.GasModify.tickFlagsWorld
  dsimp only
  split
  · split
    · exact ticks
    · exact ticks.trans (Lp.othersKept_flipTickWorld _ _ _ _ _)
  · refine Lp.OthersKept.trans ?_ (Lp.othersKept_flipTickWorld _ _ _ _ _)
    split
    · exact ticks
    · exact ticks.trans (Lp.othersKept_flipTickWorld _ _ _ _ _)

theorem Lp.othersKept_positionCheckpointWorld (w : World) (a : Address) (slot in0 in1 : U256) :
    Lp.OthersKept a w (PoolManager.GasModify.positionCheckpointWorld w a slot in0 in1) :=
  (Lp.othersKept_sstoreWorld _ _ _ _).trans (Lp.othersKept_sstoreWorld _ _ _ _)

theorem Lp.othersKept_clearTickWorld (w : World) (a : Address) (key : U256) :
    Lp.OthersKept a w (PoolManager.GasModify.clearTickWorld w a key) :=
  ((Lp.othersKept_sstoreWorld _ _ _ _).trans (Lp.othersKept_sstoreWorld _ _ _ _)).trans
    (Lp.othersKept_sstoreWorld _ _ _ _)

theorem Lp.othersKept_accountDeltaWorld (w : World) (ctx : CallContext) (key signed : U256) (a : Address) :
    Lp.OthersKept a w (PoolManager.GasModify.accountDeltaWorld w ctx key signed) := by
  unfold PoolManager.GasModify.accountDeltaWorld PoolManager.GasModify.accountDeltaCountWorld
  dsimp only
  split
  · exact Lp.OthersKept.refl _ _
  · split
    · exact (Lp.othersKept_tstoreWorld _ _ _ _ _).trans (Lp.othersKept_tstoreWorld _ _ _ _ _)
    · split
      · exact (Lp.othersKept_tstoreWorld _ _ _ _ _).trans (Lp.othersKept_tstoreWorld _ _ _ _ _)
      · exact Lp.othersKept_tstoreWorld _ _ _ _ _

/-- **The account at the walk's frame world, kept from where the call starts**: a recipient other
than the sender, at a world reached from one with the call's accounts by writes that keep every
account but the writer's (`Lp.OthersKept`, the writer not the recipient), has its account as where
the transaction lands. -/
theorem Lp.recipientAccount_tie_of_kept {gasFigure : Lp.GasFigure} {hist : History}
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {held : Holding} {ask : Ask} {execution : TopLevel.Execution} {w w' : World} {a r : Address}
    (code : landing.state.getCode Posm.addr = Posm.code)
    (sends : SendsAs gasFigure landing tx admitted held ask)
    (run : IsRunAs landing tx admitted execution)
    (frame : w.state = execution.running.state.world.state) (kept : Lp.OthersKept a w w')
    (writer : r ≠ a) (other : r ≠ admitted.sender) :
    w'.state.get r = landing.world.state.get r :=
  (kept r writer).trans (Lp.recipientAccount_tie code sends run frame other)

/-! ### Warmth -/

/-- **The sender is warm where the call starts**: preparing the transaction puts the sender in the
accessed set (EIP-2929), and entering the call keeps the set. -/
theorem Lp.sender_warm_at_entry {gasFigure : Lp.GasFigure} {hist : History}
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {held : Holding} {ask : Ask} {execution : TopLevel.Execution}
    (code : landing.state.getCode Posm.addr = Posm.code)
    (sends : SendsAs gasFigure landing tx admitted held ask)
    (run : IsRunAs landing tx admitted execution) :
    admitted.sender ∈ execution.running.state.accessedAddresses := by
  obtain ⟨-, -, -, -, -, fee, carries, -⟩ := sends
  obtain ⟨prep, f, prepares, entry⟩ := run
  have noGas : landing.block.rules.stateGas = none := (managerForks_rules landing.fork_mem).1
  rw [(Lp.entryWorld_eq_checkpoint noGas fee carries code prepares entry).2]
  have hp := prepares.1
  unfold Transaction.prepare at hp
  obtain ⟨feePaid, -, hp⟩ := Except.bind_eq_ok hp
  cases ht : tx.type.to? <;> simp only [ht, pure, Except.pure] at hp <;> cases hp
  all_goals
    exact Std.HashSet.mem_insertMany_list.2
      (.inr (List.elem_iff.mpr (List.mem_append_right _ List.mem_cons_self)))

/-- **The sender is warm at every visit of the call's run**, in every frame it enters (frames that
later revert included): it is warm where the call starts (`Lp.sender_warm_at_entry`) and the
accessed set only grows (`Frame.Run.visits_warm`). In particular, when the recipient is the
position's owner, who sends the transaction, it is warm at the manager's ether send. -/
theorem Lp.sender_warm_at_visits {gasFigure : Lp.GasFigure} {hist : History}
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {held : Holding} {ask : Ask} {execution : TopLevel.Execution}
    (code : landing.state.getCode Posm.addr = Posm.code)
    (sends : SendsAs gasFigure landing tx admitted held ask)
    (run : IsRunAs landing tx admitted execution)
    {v : Frame.Run.Visit} (hv : v ∈ Frame.Run.visits execution.run) :
    admitted.sender ∈ v.node.start.state.accessedAddresses :=
  Frame.Run.visits_warm execution.run (Lp.sender_warm_at_entry code sends run) hv

/-- **The recipient is warm at every visit of the call's run** when it is the position's owner,
the transaction's sender. -/
theorem Lp.recipient_warm_at_visits {gasFigure : Lp.GasFigure} {hist : History}
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {held : Holding} {ask : Ask} {execution : TopLevel.Execution}
    (code : landing.state.getCode Posm.addr = Posm.code)
    (sends : SendsAs gasFigure landing tx admitted held ask)
    (run : IsRunAs landing tx admitted execution) (owner : ask.recipient = held.owner)
    {v : Frame.Run.Visit} (hv : v ∈ Frame.Run.visits execution.run) :
    ask.recipient ∈ v.node.start.state.accessedAddresses := by
  rw [owner, ← sends.2.2.2.1]
  exact Lp.sender_warm_at_visits code sends run hv

/-! ### The modify walk's branch figure, at the landing world -/

/-- **The branch figure of the removal's `modifyLiquidity`, read where the walk reads it, is the
branch figure read where the transaction lands**: the two ticks' gross liquidity, the pool's tick
and the range, at any world with the accounts of the world the call starts in
(`Lp.tickInfo_tie`, `Lp.tick_tie`, `Lp.position_tie`). With
`Lp.modifyBudget_le_figure_of_booked` this bounds the walk's budget by the figure
`Lp.tightFigure` charges for the removal (`Lp.walkFigureOf`'s `modify`). -/
theorem Lp.modifyFigureAt_tie {gasFigure : Lp.GasFigure} {hist : History}
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {held : Holding} {ask : Ask} {execution : TopLevel.Execution} {w : World}
    (code : landing.state.getCode manager = managerCode ∧ landing.state.getCode Posm.addr = Posm.code)
    (sends : SendsAs gasFigure landing tx admitted held ask)
    (run : IsRunAs landing tx admitted execution)
    (frame : w.state = execution.running.state.world.state) (t : U256) (x : Nat) :
    Lp.modifyFigureAt
        (Lp.MayClear (tickInfo w (Lp.position w t).key (Lp.position w t).lo.val).liquidityGross x)
        (Lp.MayClear (tickInfo w (Lp.position w t).key (Lp.position w t).hi.val).liquidityGross x)
        (Lp.priceSide (tick w (Lp.position w t).key) (Lp.position w t).lo.val
          (Lp.position w t).hi.val) =
      Lp.modifyFigureAt
        (Lp.MayClear (tickInfo landing.world (Lp.position landing.world t).key
          (Lp.position landing.world t).lo.val).liquidityGross x)
        (Lp.MayClear (tickInfo landing.world (Lp.position landing.world t).key
          (Lp.position landing.world t).hi.val).liquidityGross x)
        (Lp.priceSide (tick landing.world (Lp.position landing.world t).key)
          (Lp.position landing.world t).lo.val (Lp.position landing.world t).hi.val) := by
  rw [Lp.tickInfo_tie code sends run frame, Lp.tickInfo_tie code sends run frame,
    Lp.tick_tie code sends run frame, Lp.position_tie code sends run frame t]

end Blanc.V4

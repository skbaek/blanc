import Blanc.Uniswap.V4.Proof.WithdrawalTransferReturns
import Blanc.Uniswap.V4.Proof.TakeFunds
import Blanc.Uniswap.V4.Proof.SelfTransferQuiet

/-! # Funds at the second token payment of a withdrawal -/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4
open Blanc.Lift.UniswapV4.PositionManager.GasCallback
  (currencyDeltaKey takePairCredit takePair_debitSlot)
open Blanc.Lift.UniswapV4.PositionManager.GasToCall (managerWord)
open Blanc.Lift.UniswapV4.PoolManager.GasModify (tget)

/-- The second call sees the balance at its take's start. Posting the
debit changes transient words. Entry to the token call carries zero value. -/
theorem Lp.balance_at_takeTransfer {B : Token} {before : World} {key : U256}
    {nested : Frame} {c : Headline.CallMade}
    (message : c.call.message = nested.message)
    (item : CallItemOf nested c.call c.inside)
    (checkpoint : nested.checkpoint.world =
      PoolManager.GasUnlock.takePostedWorld before managerWord.toAddress key)
    (kind : c.call.message.kind = .call) (value : c.call.message.context.value = 0) :
    B.balance c.call.start manager = B.balance before manager := by
  have plain : nested.message.kind = .call := message ▸ kind
  have empty : nested.message.context.value = 0 := message ▸ value
  apply congrFun (a := manager)
  apply B.balance_local
  intro a _ k
  have same : (c.call.start.state.get a).storage.get k =
      (nested.checkpoint.world.state.get a).storage.get k := by
    rcases item with ⟨_, _, start, _⟩ | ⟨_, running, _, _, entered, start, _, _⟩
    · rw [start, Frame.enteredWorld, plain]
    · rw [start]
      exact Proof.transfer_words_of_zero ((enter_call_world plain).1 _ entered) empty a k
  rw [checkpoint, takePostedWorld_state] at same
  exact same

/-- **A take's credit is funded with at most one other credit open.** The take reads its credit
in the token from the manager. Where the delta count is at most one, or at most two with the other
open delta the same account's in a tracked currency `c1` other than the token, coverage of the
token's books at that unlocked world bounds this whole credit. -/
theorem Lp.takeCredit_funded {S : List Bytes} {B : RuleBook} {w : World}
    {ctx : CallContext} {cur : U256} {U : Int} {K : Nat}
    (covered : Headline.CoveredAt S B.token.addr U K w (B.token.balance w manager))
    (pending : 0 ≤ U)
    (count : deltaCount w ≤ 1 ∨ ∃ c1, deltaCount w ≤ 2 ∧ deltaPre ctx.recipient c1 ∈ S ∧
      B.token.addr ≠ c1 ∧ delta w ctx.recipient c1 ≠ 0)
    (mine : deltaPre ctx.recipient B.token.addr ∈ S) (token : cur.toAddress = B.token.addr)
    (small : (takePairCredit ctx w cur).toNat < 2 ^ 127)
    (positive : takePairCredit ctx w cur ≠ 0) :
    (takePairCredit ctx w cur).toNat ≤ B.token.balance w manager := by
  have key : currencyDeltaKey ctx cur =
      PoolManager.deltaSlotU256 ctx.recipient.toU256 (cur.and addrMask) :=
    (takePair_debitSlot ctx cur).symm
  rw [and_mask160, token, Proof.deltaSlotU256_eq] at key
  have reading : delta w ctx.recipient B.token.addr = ((takePairCredit ctx w cur).toNat : Int) := by
    rw [← (toInt_of_lt_127 small).1]
    unfold delta tload takePairCredit
    rw [key, managerWord_toAddress, wrapI256_word]
  have pos : (takePairCredit ctx w cur).toNat ≠ 0 := by
    intro hz
    apply positive
    apply U256.toNat_inj
    exact hz.trans (by decide)
  have h : delta w ctx.recipient B.token.addr + (K : Int) ≤ (B.token.balance w manager : Int) := by
    rcases count with single | ⟨c1, double, otherMember, distinct, otherOpen⟩
    · exact covered.credit_le_of_count pending
        (opened := [(ctx.recipient, B.token.addr)]) (by simp only [List.nodup_cons, List.not_mem_nil,
          not_false_eq_true, List.nodup_nil, and_self])
        (by intro p hp; rcases List.mem_singleton.mp hp with rfl; exact mine)
        (by intro p hp; rcases List.mem_singleton.mp hp with rfl; rw [reading]; omega)
        single mine (by intro b hb; exact congrArg Prod.fst (List.mem_singleton.mp hb))
    · apply covered.credit_le_of_count pending
        (opened := [(ctx.recipient, B.token.addr), (ctx.recipient, c1)])
      · simp only [List.nodup_cons, List.mem_singleton, Prod.mk.injEq, true_and, distinct,
          not_false_eq_true, List.not_mem_nil, List.nodup_nil, and_self]
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact mine
        · rcases List.mem_singleton.mp hp with rfl
          exact otherMember
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · rw [reading]; omega
        · rcases List.mem_singleton.mp hp with rfl
          exact otherOpen
      · exact double
      · exact mine
      · intro b hb
        rcases List.mem_cons.mp hb with hb | hb
        · exact congrArg Prod.fst hb
        · exact (distinct (congrArg Prod.snd (List.mem_singleton.mp hb))).elim
  rw [reading] at h
  omega

/-- The second take reads the one remaining credit from the manager.
Coverage of its books at that unlocked world bounds this whole credit,
including when the first payment entered the manager. -/
theorem Lp.secondTake_credit_funded {S : List Bytes} {B : RuleBook} {w : World}
    {ctx : CallContext} {cur : U256} {U : Int} {K : Nat}
    (covered : Headline.CoveredAt S B.token.addr U K w (B.token.balance w manager))
    (pending : 0 ≤ U) (single : deltaCount w ≤ 1)
    (mine : deltaPre ctx.recipient B.token.addr ∈ S) (token : cur.toAddress = B.token.addr)
    (small : (takePairCredit ctx w cur).toNat < 2 ^ 127)
    (positive : takePairCredit ctx w cur ≠ 0) :
    (takePairCredit ctx w cur).toNat ≤ B.token.balance w manager :=
  Lp.takeCredit_funded covered pending (.inl single) mine token small positive

/-- **At the token's real call site a take meets the funds premise** of the public token-payment
rule, with at most one other credit open (`Lp.takeCredit_funded`). This reads coverage before the
debit, then follows the balance through the debit and zero-value call entry. -/
theorem Lp.takePaymentReturns {S : List Bytes} {B : RuleBook} {w : World}
    {ctx : CallContext} {cur : U256} {U : Int} {K : Nat} {r : Address}
    {nested : Frame} {c : Headline.CallMade} {gas depth : Nat}
    (covered : Headline.CoveredAt S B.token.addr U K w (B.token.balance w manager))
    (pending : 0 ≤ U)
    (count : deltaCount w ≤ 1 ∨ ∃ c1, deltaCount w ≤ 2 ∧ deltaPre ctx.recipient c1 ∈ S ∧
      B.token.addr ≠ c1 ∧ delta w ctx.recipient c1 ≠ 0)
    (mine : deltaPre ctx.recipient B.token.addr ∈ S) (token : cur.toAddress = B.token.addr)
    (small : (takePairCredit ctx w cur).toNat < 2 ^ 127) (positive : takePairCredit ctx w cur ≠ 0)
    (message : c.call.message = nested.message) (item : CallItemOf nested c.call c.inside)
    (checkpoint : nested.checkpoint.world =
      PoolManager.GasUnlock.takePostedWorld w managerWord.toAddress (currencyDeltaKey ctx cur))
    (role : Headline.IsManagerCall (.transfer B.token.addr r (takePairCredit ctx w cur)) c.call)
    (answers : Headline.TransferAnswers B r gas depth c)
    (width : ∀ out world, Headline.ReturnsWithin c gas out world → out.length < 2 ^ 256) :
    Lp.PaymentReturns c (cur.and addrMask) gas depth := by
  obtain ⟨_, _, _, _, kind⟩ := role.1
  have balance := Lp.balance_at_takeTransfer (B := B.token) message item checkpoint kind role.2.2.2.2.1
  apply Lp.PaymentReturns.token answers role _ width
  rw [balance]
  exact Lp.takeCredit_funded covered pending count mine token small positive

/-- At the token's real call site the second take meets the funds premise
of the public token-payment rule (`Lp.takePaymentReturns` with one credit open). -/
theorem Lp.secondTake_paymentReturns {S : List Bytes} {B : RuleBook} {w : World}
    {ctx : CallContext} {cur : U256} {U : Int} {K : Nat} {r : Address}
    {nested : Frame} {c : Headline.CallMade} {gas depth : Nat}
    (covered : Headline.CoveredAt S B.token.addr U K w (B.token.balance w manager))
    (pending : 0 ≤ U) (single : deltaCount w ≤ 1)
    (mine : deltaPre ctx.recipient B.token.addr ∈ S) (token : cur.toAddress = B.token.addr)
    (small : (takePairCredit ctx w cur).toNat < 2 ^ 127) (positive : takePairCredit ctx w cur ≠ 0)
    (message : c.call.message = nested.message) (item : CallItemOf nested c.call c.inside)
    (checkpoint : nested.checkpoint.world =
      PoolManager.GasUnlock.takePostedWorld w managerWord.toAddress (currencyDeltaKey ctx cur))
    (role : Headline.IsManagerCall (.transfer B.token.addr r (takePairCredit ctx w cur)) c.call)
    (answers : Headline.TransferAnswers B r gas depth c)
    (width : ∀ out world, Headline.ReturnsWithin c gas out world → out.length < 2 ^ 256) :
    Lp.PaymentReturns c (cur.and addrMask) gas depth :=
  Lp.takePaymentReturns covered pending (.inl single) mine token small positive message item
    checkpoint role answers width

namespace Headline

open Blanc.V4.Proof Blanc.Chain.CallView

/-- A successful first payment preserves the second token's coverage even if
external code calls the manager. The second token supplies its rules on this
payment. Its nested transfers are charged to their own calls by `within`. -/
theorem firstPayment_tokenState {S₀ listed : List Bytes} {B : RuleBook}
    {nested : Frame} {running : Frame.Running} {raw : Frame.Exit}
    {out : Bytes} {gas : Nat} {meter : StateGasMeter} {w : World} {sub : Substate} {trail : Trail}
    {made : Call} (t : Frame.Run running (.exit (.ok raw)))
    (apart : PreApart (S₀ ++ listed ++ constantPres)) (facts : FrameEntryFacts ⟨running, _, t⟩)
    (hashed : HashedAmong S₀ (did t)) (settled : settle nested raw = .ok (.success out gas meter w sub trail))
    (plain : nested.message.kind = .call) (start : made.start = running.state.world)
    (other : transferBy? manager B.token.addr made = none)
    (rules : RulesOver B made.start [.call made (did t) w] w)
    (callsOK : EveryCallOK B.token.addr [.call made (did t) w])
    (zero : ∀ spender, B.allowance made.start manager spender = 0)
    {U : Int} {K : Nat} (covered : TokenState (S₀ ++ listed) B.token U made.start K) :
    TokenState (S₀ ++ listed) B.token U w K ∧ ∀ spender, B.allowance w manager spender = 0 := by
  obtain ⟨⟨last, followed, _⟩, zeroEnd, _⟩ := rulesGiveHonesty_over rules callsOK zero
  obtain ⟨left, atStart, branch⟩ := within_call followed
  obtain rfl : left = 0 := Nat.le_zero.mp (fallTo_some atStart).2
  rcases branch with ⟨_, _, _, _, sends, _⟩ | ⟨_, remaining, inner, _, walked, exitFall, _⟩
  · rw [other] at sends
    cases sends
  have recorded : ∀ item ∈ everywhere (did t), TokenRecorded S₀ B.token item := by
    intro item seen
    refine ⟨hashed item seen, ?_⟩
    intro call inside after same
    subst item
    apply rules.balanceTrue call inside after
    rw [everywhere]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ seen)
  rw [start] at covered walked
  have finished := settle_success_rawFinished settled
  obtain ⟨bytes, st, hraw⟩ := finished_form finished
  cases hraw
  obtain ⟨atEnd, exits, _⟩ := seededFrame_token apart ⟨running, _, t⟩ facts finished recorded
    U 0 K remaining inner walked (by simpa only [Nat.zero_add] using covered)
  have words := (exits bytes st rfl).1
  have finalWorld := (settle_world settled).1 plain
  change w = st.world at finalWorld
  rw [← finalWorld] at words
  have le := (fallTo_some exitFall).1
  exact ⟨atEnd.of_words words (by omega) (by omega), zeroEnd⟩

/-- A first payment that succeeds at entry also carries coverage of the
second token. The ETH can move even though the recipient runs no code.
The second token's rules bound its balance across that value transfer. -/
theorem firstPayment_done_tokenState {S : List Bytes} {B : RuleBook}
    {child : Frame} {made : Call} {kind : Sent} {out : Bytes} {gas : Nat}
    {meter : StateGasMeter} {w : World} {sub : Substate} {trail : Trail}
    (message : made.message = child.message) (role : IsManagerCall kind made)
    (immediate : made.ranCode = false) (start : made.start = child.enteredWorld)
    (done : enter child = .done (.ok (.success out gas meter w sub trail)))
    (protectedManager : child.checkpoint.world.state.Protected manager)
    (rules : RulesOver B made.start [.call made [] w] w)
    (zero : ∀ spender, B.allowance made.start manager spender = 0)
    {U : Int} {K : Nat} (covered : TokenState S B.token U made.start K) :
    TokenState S B.token U w K ∧ ∀ spender, B.allowance w manager spender = 0 := by
  obtain ⟨ctx, caller, recipient, sender, plain⟩ := role.1
  have callsOK : EveryCallOK B.token.addr [.call made [] w] := by
    intro call inside after seen
    simp only [everywhere, List.nil_append, List.mem_singleton, Item.call.injEq] at seen
    obtain ⟨rfl, rfl, rfl⟩ := seen
    refine ⟨fun _ => rfl, ?_, ?_⟩
    · intro empty
      rw [caller] at empty
      cases empty
    intro actual eq
    cases caller.symm.trans eq
    have empty : AllWorldsKept call.start [] := by rw [AllWorldsKept]; trivial
    exact ⟨fun _ => sender.trans recipient.symm, fun _ => .inl ⟨kind, role⟩,
      fun _ => empty, fun _ _ => empty⟩
  have childPlain : child.message.kind = .call := message ▸ plain
  have cp : made.start = child.checkpoint.world := by
    rw [start, Frame.enteredWorld, childPlain]
  have words : WordsEq made.start w := cp ▸ WordsEq.of_kept
    ((enter_keeps manager child protectedManager (.inl childPlain)).2 _ _ _ _ _ _ done)
  obtain ⟨⟨_, followed, _⟩, zeroEnd, _⟩ := rulesGiveHonesty_over rules callsOK zero
  obtain ⟨left, atStart, branch⟩ := within_call followed
  obtain rfl : left = 0 := Nat.le_zero.mp (fallTo_some atStart).2
  rcases branch with ⟨_, _, _, _, sends, _⟩ | ⟨_, _, _, _, walked, exitFall, _⟩
  · rw [transferBy?_none_of (.inr immediate)] at sends
    cases sends
  obtain ⟨rfl, rfl⟩ := within_nil walked
  have le := (fallTo_some exitFall).1
  exact ⟨covered.of_words words (by omega) (by omega), zeroEnd⟩

/-- The first payment's actual call record carries the second token's
coverage through to settlement. The token rules are read from the withdrawal
attempt, where a successful outside call lists exactly its committed work. -/
theorem firstPayment_keeps_secondToken {S₀ listed : List Bytes} {B : RuleBook}
    {child : Frame} {made : Call} {inside : List Item} {attempted : Item}
    {kind : Sent} {out : Bytes} {gas : Nat} {meter : StateGasMeter}
    {w : World} {sub : Substate} {trail : Trail} {U : Int} {K : Nat}
    (apart : PreApart (S₀ ++ listed ++ constantPres))
    (tracked : Lp.TransferTracked S₀ child) (protectedManager : child.checkpoint.world.state.Protected manager)
    (message : made.message = child.message) (item : CallItemOf child made inside)
    (role : IsManagerCall kind made) (outside : ¬ Lp.Ours made.message.context)
    (nonstatic : made.message.context.isStatic = false)
    (other : made.message.context.recipient ≠ B.token.addr ∨ made.message.context.calldata = [])
    (succeededAt : made.result = .ok (.success out gas meter w sub trail))
    (listedCall : ⟨made, keeping (fun _ => False) inside, w⟩ ∈ callsAmong (ownCalls [attempted]))
    (keeps : KeepsRulesInside B attempted) (zero : ∀ spender, B.allowance made.start manager spender = 0)
    (covered : TokenState (S₀ ++ listed) B.token U made.start K) :
    TokenState (S₀ ++ listed) B.token U w K ∧ ∀ spender, B.allowance w manager spender = 0 := by
  have rules := keeps _ listedCall outside
  change RulesOver B made.start [.call made (keeping (fun _ => False) inside) w] w at rules
  rcases item with ⟨immediate, done, start, rfl⟩ |
    ⟨ran, running, raw, t, entered, start, result, rfl⟩
  · rw [keeping] at rules
    exact firstPayment_done_tokenState message role immediate start (succeededAt ▸ done)
      protectedManager rules zero covered
  obtain ⟨exit, hraw, settled⟩ := Except.bind_eq_ok (result.symm.trans succeededAt)
  subst raw
  have finished := settle_success_rawFinished settled
  rw [keeping_never_tried t (fun _ eq => by cases eq; exact finished)] at rules
  obtain ⟨facts, hashed⟩ := tracked.2 running exit t entered
  obtain ⟨ctx, caller, recipient, sender, plain⟩ := role.1
  have context : running.context = made.message.context := by
    rw [message, Frame.enter_run_context entered]
  have stat : StaticOK running := by
    intro isStatic
    rw [context, nonstatic] at isStatic
    cases isStatic
  have callsOK : EveryCallOK B.token.addr [.call made (did t) w] := by
    intro call body after seen
    rw [everywhere] at seen
    rcases List.mem_cons.mp seen with first | deeper
    · cases first
      refine ⟨?_, ?_, ?_⟩
      · intro no
        rw [ran] at no
        cases no
      · intro empty
        rw [caller] at empty
        cases empty
      · intro actual eq
        cases caller.symm.trans eq
        refine ⟨fun _ => sender.trans recipient.symm, fun _ => .inl ⟨kind, role⟩, ?_, ?_⟩
        · intro yes
          rw [nonstatic] at yes
          cases yes
        · rintro _ ⟨_, _, transfer⟩
          have atManager := transfer.2.1.2
          exact (outside (.inl ⟨atManager, context ▸ facts.executes (context ▸ atManager)⟩)).elim
    · apply frame_everyCallOK B.token.addr _ facts stat
      simpa only [everywhere, List.append_nil] using deeper
  have notTransfer : transferBy? manager B.token.addr made = none := by
    unfold transferBy?
    rw [caller, plain]
    apply ite_eq_right
    rintro ⟨_, _, _, target, _, selector⟩
    rcases other with different | empty
    · exact different target
    · rw [empty] at selector
      exact (by decide +kernel : calldataSelector [] ≠ selTransfer) selector
  exact firstPayment_tokenState t apart facts hashed settled (message ▸ plain) start notTransfer
    rules callsOK zero covered

end Headline

end Blanc.V4

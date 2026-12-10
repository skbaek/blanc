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
  have h := covered.credit_le_of_count pending
    (opened := [(ctx.recipient, B.token.addr)]) (by simp only [List.nodup_cons, List.not_mem_nil,
      not_false_eq_true, List.nodup_nil, and_self])
    (by intro p hp; rcases List.mem_singleton.mp hp with rfl; exact mine)
    (by intro p hp; rcases List.mem_singleton.mp hp with rfl; rw [reading]; omega)
    single mine (by intro b hb; exact congrArg Prod.fst (List.mem_singleton.mp hb))
  rw [reading] at h
  omega

/-- At the token's real call site the second take meets the funds premise
of the public token-payment rule. This reads coverage before the debit,
then follows the balance through the debit and zero-value call entry. -/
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
    Lp.PaymentReturns c (cur.and addrMask) gas depth := by
  obtain ⟨_, _, _, _, kind⟩ := role.1
  have balance := Lp.balance_at_takeTransfer (B := B.token) message item checkpoint kind role.2.2.2.2.1
  apply Lp.PaymentReturns.token answers role _ width
  rw [balance]
  exact Lp.secondTake_credit_funded covered pending single mine token small positive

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

end Headline

end Blanc.V4

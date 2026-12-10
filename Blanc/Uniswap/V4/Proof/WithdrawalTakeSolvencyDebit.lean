import Blanc.Uniswap.V4.Proof.WithdrawalTakeSolvency
import Blanc.Uniswap.V4.Proof.WithdrawalTakeSolvencySites

/-! # Second-token coverage as the first take posts its debit -/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4
open Blanc.Lift.UniswapV4.PoolManager (DonateTStoreStep countSlotU256 deltaSlotU256)
open Blanc.Lift.UniswapV4.PoolManager.GasUnlock (takePostedWorld takePostedWorld_words
  takePostedWorld_otherWord)

/-- Taking a positive credit in full is a signed debit of exactly that credit
and removes one open delta from the count. -/
theorem Lp.takePostedWorld_debit {w : World} {a : Address} {key amount : U256}
    (distinct : key ≠ countSlotU256) (read : (w.transientStorage.getD a .empty).get key = amount)
    (positive : amount ≠ 0) (small : amount.toNat < 2 ^ 127) :
    DonateTStoreStep a key (0 - amount) w (takePostedWorld w a key) := by
  have clears : amount + (0 - amount) = 0 := by
    rw [U256.add_comm, U256.sub_add_cancel]
  obtain ⟨slot, count⟩ := takePostedWorld_words w a distinct
  refine ⟨takePostedWorld_state w a key, ?_, ?_, ?_, ?_, ?_⟩
  · intro b different
    unfold takePostedWorld tstoreWorld
    rw [TransientStorage.getD_setStorageValue_ne _ different.symm,
      TransientStorage.getD_setStorageValue_ne _ different.symm]
  · rw [read, clears, slot]
  · rw [read, clears, (toInt_of_lt_127 small).1, Proof.neg_u256_toInt_of_lt small]
    change (0 : Int) = _
    omega
  · rw [count, read, clears, ite_eq_right (not_not_intro rfl), ite_eq_left positive, U256.add_zero]
    apply U256.toNat_inj
    rw [U256.toNat_add, U256.toNat_sub]
    simp only [U256.toNat_one, show U256.max.toNat = 2 ^ 256 - 1 by decide]
    unfold Nat.lowBits
    omega
  · intro k different notCount
    exact takePostedWorld_otherWord w a different.symm notCount

namespace Headline

open Blanc.V4.Proof

/-- At the posted world of the first take the second token still covers the
manager's book. The payment can now enter using the reduced delta count. -/
theorem firstDebit_keeps_secondToken {S : List Bytes} {B : RuleBook} {w : World}
    {caller cur : Address} {amount : U256} {U : Int} {K : Nat}
    (apart : PreApart (S ++ constantPres)) (member : deltaPre caller cur ∈ S)
    (read : (w.transientStorage.getD manager .empty).get (deltaSlotU256 caller.toU256 cur.toU256) = amount)
    (positive : amount ≠ 0) (small : amount.toNat < 2 ^ 127)
    (other : cur ≠ B.token.addr) (unlocked : Unlocked w)
    (covered : TokenState S B.token U w K) :
    TokenState S B.token U
      (takePostedWorld w manager (deltaSlotU256 caller.toU256 cur.toU256)) K := by
  let after := takePostedWorld w manager (deltaSlotU256 caller.toU256 cur.toU256)
  change TokenState S B.token U after K
  have notCount : deltaSlotU256 caller.toU256 cur.toU256 ≠ countSlotU256 :=
    deltaSlotU256_ne_count apart (by
      change deltaPre caller (cur.toU256.and addrMask).toAddress ∈ S
      rwa [and_mask160_addr, toAddress_toU256])
  have debit : DonateTStoreStep manager (deltaSlotU256 caller.toU256 cur.toU256) (0 - amount) w after :=
    Lp.takePostedWorld_debit notCount read positive small
  have listed : 0 - amount ≠ 0 → deltaPre caller cur ∈ S := fun _ => member
  have fixed := deltaPosting_const_eq apart listed debit
  have stillOpen : Unlocked after := by
    unfold Unlocked
    rw [show unlockedSlot = stringSlot "Unlocked" from rfl, fixed "Unlocked" (.inl rfl)]
    exact unlocked
  obtain ⟨lock, _, G, related, balance, reserve⟩ := covered
  have persistent (k : Nat) : sload manager after k = sload manager w k := by
    unfold sload
    rw [show after.state = w.state from debit.state]
  have sameBook : book S after G B.token.addr = book S w G B.token.addr := by
    have diff := accountDelta_signed_sum apart listed debit B.token.addr
    rw [ite_eq_right other, add_zero] at diff
    unfold book claimBalance protocolFeesAccrued
    simp only [persistent, diff]
  refine ⟨⟨?_, fun locked => (stillOpen locked).elim⟩, fun locked => (stillOpen locked).elim,
    G, relOn_sload persistent related, ?_, ?_⟩
  · have count := deltaPosting_count apart listed debit
    rw [lock.count] at count
    have bound := count_fits S after (preApart_sub apart fun _ h => List.mem_append_left _ h)
    have word := tload_lt manager after countSlot
    change deltaCount after < 2 ^ 256 at word
    omega
  · have sameBalance : B.token.balance after = B.token.balance w :=
      B.token.balance_local _ _ fun a _ k => by rw [show after.state = w.state from debit.state]
    rwa [sameBalance, sameBook]
  · intro synced
    have currency : syncedCurrency after = syncedCurrency w :=
      congrArg wordAddr (fixed "Currency" (.inr (.inl rfl)))
    rw [currency] at synced
    rw [sameBook, show syncedReserve after = syncedReserve w from fixed "ReservesOf" (.inr (.inr rfl))]
    exact reserve synced

end Headline

/-- Entry to a manager payment keeps the persistent storage read by either
token. On an ETH payment the debit cannot erase the manager, and a positive
credit cannot erase the recipient while the total fits in a word. -/
theorem Lp.paymentEntry_words {child : Frame} {made : CallView.Call} {inside : List CallView.Item}
    (item : CallItemOf child made inside)
    (plain : child.message.kind = .call) (sender : child.message.context.caller = manager)
    (protectedManager : child.checkpoint.world.state.Protected manager)
    (fits : child.message.context.value ≠ 0 → totalEther child.checkpoint.world.state < 2 ^ 256) :
    WordsKept child.checkpoint.world made.start := by
  rcases item with ⟨_, _, start, _⟩ | ⟨_, running, _, _, entered, start, _, _⟩
  · rw [start, Frame.enteredWorld, plain]
    exact WordsKept.refl _
  rw [start]
  have transferred := (enter_call_world plain).1 running entered
  unfold Message.transfer at transferred
  split at transferred
  · rename_i moves
    split at transferred
    · cases transferred
    · rename_i debited debit
      have limit := fits moves.2
      have total := totalEther_world_subtractBalance debit
      have nonzero : debited.state.balance child.message.context.recipient + child.message.context.value ≠ 0 := by
        intro wrapped
        have word : (debited.state.balance child.message.context.recipient +
            child.message.context.value).toNat = 0 := by rw [wrapped, U256.toNat_zero]
        have bound := bal_le_totalEther debited.state child.message.context.recipient
        rw [U256.toNat_add, Nat.lowBits, Nat.mod_eq_of_lt
          (by change bal debited.state _ + _ < _; omega)] at word
        exact moves.2 (U256.toNat_inj _ _ (by rw [U256.toNat_zero]; omega))
      have debitWords (a : Address) : (debited.state.get a).storage =
          (child.checkpoint.world.state.get a).storage := by
        by_cases same : a = manager
        · subst a
          exact (World.subtractBalance_kept protectedManager debit).storage
        · unfold World.subtractBalance at debit
          cases hs : child.checkpoint.world.state.subtractBalance child.message.context.caller
              child.message.context.value with
          | none => rw [hs] at debit; cases debit
          | some st =>
            simp only [hs] at debit
            cases debit
            change (st.get a).storage = _
            rw [(State.of_subtractBalance hs).2, State.setBalance_get_ne (sender.trans_ne (Ne.symm same))]
      have obtained := Except.ok.inj transferred
      intro a k
      rw [← obtained]
      change ((debited.state.setBalance child.message.context.recipient _).get a).storage.get k = _
      rw [State.setBalance_get_storage, ite_eq_right (fun h => nonzero h.2.2.2), debitWords]
  · exact WordsKept.of_state (congrArg World.state (Except.ok.inj transferred).symm)

/-- From the world before the first take, through its debit, ETH or token
call entry, and settlement. Coverage and zero allowances for the remaining
token now hold in the world returned by the recorded payment. -/
theorem Headline.firstTake_keeps_secondToken {S₀ listed : List Bytes} {B : RuleBook}
    {before : World} {caller cur : Address} {amount : U256} {child : Frame}
    {made : CallView.Call} {inside : List CallView.Item} {root : CallMade}
    {kind : Sent} {out : Bytes} {gas : Nat} {meter : StateGasMeter}
    {w : World} {sub : Substate} {trail : Trail} {U : Int} {K : Nat}
    (apart : Proof.PreApart (S₀ ++ listed ++ constantPres))
    (member : deltaPre caller cur ∈ S₀ ++ listed)
    (read : (before.transientStorage.getD manager .empty).get (deltaSlotU256 caller.toU256 cur.toU256) = amount)
    (positive : amount ≠ 0) (small : amount.toNat < 2 ^ 127) (other : cur ≠ B.token.addr)
    (unlocked : Unlocked before) (protectedManager : before.state.Protected manager)
    (ck : child.checkpoint.world = takePostedWorld before manager (deltaSlotU256 caller.toU256 cur.toU256))
    (tracked : Lp.TransferTracked S₀ child) (message : made.message = child.message)
    (item : CallItemOf child made inside) (role : IsManagerCall kind made)
    (outside : ¬ Lp.Ours made.message.context) (nonstatic : made.message.context.isStatic = false)
    (first : made.message.context.recipient = cur ∨ made.message.context.calldata = [])
    (fits : child.message.context.value ≠ 0 → totalEther before.state < 2 ^ 256)
    (result : made.result = .ok (.success out gas meter w sub trail))
    (ours : Lp.Ours root.call.message.context) (seen : CallView.Item.call made inside w ∈ ownCalls root.inside)
    (keeps : KeepsRulesInside B root.attempt) (zero : ∀ spender, B.allowance before manager spender = 0)
    (covered : TokenState (S₀ ++ listed) B.token U before K) :
    TokenState (S₀ ++ listed) B.token U w K ∧ ∀ spender, B.allowance w manager spender = 0 := by
  have posted := firstDebit_keeps_secondToken apart member read positive small other unlocked covered
  rw [← ck] at posted
  have state : child.checkpoint.world.state = before.state := by rw [ck, takePostedWorld_state]
  have prot : child.checkpoint.world.state.Protected manager := state ▸ protectedManager
  obtain ⟨_, _, _, sender, kindCall⟩ := role.1
  have plain : child.message.kind = .call := message ▸ kindCall
  have persistent := Lp.paymentEntry_words item plain (message ▸ sender) prot (state ▸ fits)
  have words : Proof.WordsEq child.checkpoint.world made.start := by
    rcases item with ⟨_, _, start, _⟩ | ⟨_, running, _, _, entered, start, _, _⟩
    · rw [start, Frame.enteredWorld, plain]
      exact .refl _
    · rw [start]
      exact .of_kept ((enter_keeps manager child prot (.inl plain)).1 running entered)
  have bal := B.token.balance_local made.start child.checkpoint.world (fun a _ k => persistent a k)
  have initial := posted.of_words words (by rw [bal]) (le_refl K)
  have allowances := B.allowance_local made.start before (fun a _ k => by rw [persistent a k, state])
  have listedCall := payment_mem_withdrawalAttempt ours outside seen
  have success : CallView.succeeded made.result = true := by rw [result]; rfl
  rw [ite_eq_left success] at listedCall
  exact firstPayment_keeps_secondToken apart tracked prot message item role outside nonstatic
    (first.imp (fun eq => eq.trans_ne other) id) result listedCall keeps (by rwa [allowances]) initial

end Blanc.V4

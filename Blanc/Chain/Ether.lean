import Blanc.Chain.History
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Ether conservation over Jaune's execution (goal `blanc-uniswap-line-v1`, unit ether)

Jaune has no notion of a sum of balances. This module defines it (`totalEther`, the sum of every
account's balance as a natural number) and proves, from Jaune's definitions, that execution never
creates ether except by a block's validator withdrawals:

* **the frame invariant** (`step_fle`, `enterWith_fle`, `settle_fle`, `resume_fle`, `run_fle`,
  `events_ok`): with `B < 2^256`, if a frame's state has total at most `B`, so does every state
  of its run, children, restorations of failed frames and return boundaries included. Every fork
  (the step proof covers the state-gas branches too).
* **Lemma T** (`transaction_bound`, `TxBound`): an accepted transaction on a fork without state
  gas (every fork but Amsterdam), from a state of total `B0 < 2^256`: the fee debit lowers the
  total by the fee, which admission bounds by the sender's balance (`admit_facts`); every world of
  the message run stays at most the debited total; the refund and the tip are credited exactly
  and together are at most the fee (`gas_settle_le`: the calldata floor is within the gas limit);
  self-destruct settlement and the sweep only lower the total; the transaction ends at most at
  `B0` (`TxBound.final_le`).
* **Lemma W** (`withdrawals_exact`, `withdrawal_credit_exact`): under the per-block premise each
  withdrawal credit is exact and the fold ends at the start's total plus the withdrawals.
* **Lemma B** (`keptBlock_bound`): under Cancun through BPO2 (no state gas, no proof-of-work
  rewards), every point of a kept block's operations (system calls, transactions, withdrawals,
  request calls, in Jaune's order) and its post-state are at most the parent's total plus the
  block's withdrawals.
* **The corollary** (`History.totalEther_lt`): under `History.EtherBelowFrom p`, the total is
  below `2^256` at every place of a block from `p`'s on, so every credit made there adds exactly
  (`totalEther_move`, `transfer_credit_exact`, `TxBound.refund`, `TxBound.tip`,
  `withdrawal_credit_exact`).
* **From `p ≤ q`** (`History.block_mono`, `History.totalEther_lt_of_le`): the points of a history
  are in block order (`History.points_pairwise_block`), so an earlier place is in an earlier or the
  same block, and the corollary applies from `p ≤ q` to every place that is not a tip in `p`'s own
  block.

`totalEther`, `withdrawalTotal` and `History.EtherBelowFrom` moved here from
`Blanc/Uniswap/V4/Ledger.lean`; the module names no contract: it imports `Blanc.Chain.History` (the
history view, with `opAfter` and `withdrawalStep`) and Jaune. Apart from `EtherBelowFrom` and the
sections on `History.points`, it depends on Jaune alone: that part is a candidate for Jaune's
integrator.
-/

namespace Blanc.Chain

open Jaune

/-- The ether in existence in a state, as a natural number: the sum of every account's balance.
(Jaune has no total-ether notion.) -/
def totalEther (s : State) : Nat := s.foldl (fun acc _ a => acc + a.balance.toNat) 0

/-! ### The ether premise -/

/-- The ether a list of validator withdrawals pays out, each amount times `10^9`, as naturals. -/
def withdrawalTotal (ws : List Withdrawal) : Nat := (ws.map fun wd => wd.amount.toNat * 10 ^ 9).sum

end Blanc.Chain

namespace Jaune

open Blanc.Chain

/-- **The ether premise, per block** (the user, 2026-11-28, item A): at every block from the one
`p` lies in on, the ether in existence at its start (its parent tip), together with the validator
withdrawals the block pays out, added as natural numbers, is below `2^256` wei. -/
def History.EtherBelowFrom (hist : History) (p : hist.Place) : Prop :=
  ∀ (i : Nat) (_h : i < hist.runs.length), (hist.pt p).block ≤ i →
    totalEther (hist.runs[i].parent.state) + withdrawalTotal hist.runs[i].block.withdrawals < 2 ^ 256

end Jaune

namespace Blanc.Chain

open Jaune


/-! ### The total as a finite sum -/

/-- The balance of an account, as a natural number. -/
abbrev bal (s : State) (a : Address) : Nat := (s.get a).balance.toNat

private theorem foldl_add_map (L : List (Address × Account)) (n : Nat) :
    L.foldl (fun acc p => acc + p.2.balance.toNat) n = n + (L.map fun p => p.2.balance.toNat).sum := by
  induction L generalizing n with
  | nil => simp only [List.foldl_nil, List.map_nil, List.sum_nil, Nat.add_zero]
  | cons p L ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, Nat.add_assoc]

theorem totalEther_eq_sum_toList (s : State) :
    totalEther s = (s.toList.map fun p => p.2.balance.toNat).sum := by
  unfold totalEther
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  exact (foldl_add_map _ 0).trans (Nat.zero_add _)

theorem totalEther_eq_sum_keys (s : State) :
    totalEther s = ∑ k ∈ (s.toList.map Prod.fst).toFinset, bal s k := by
  have hfold := totalEther_eq_sum_toList s
  have hnd : (s.toList.map Prod.fst).Nodup := by
    rw [Std.TreeMap.map_fst_toList_eq_keys]; exact Std.TreeMap.nodup_keys
  rw [hfold, List.sum_toFinset _ hnd, List.map_map]
  refine congrArg List.sum (List.map_congr_left ?_)
  rintro ⟨k, v⟩ hm
  have hk : s[k]? = some v := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hm
  have hg : s.get k = v := by
    rw [State.get, Std.TreeMap.getD_eq_getD_getElem?, hk, Option.getD_some]
  show v.balance.toNat = (s.get k).balance.toNat
  rw [hg]

/-- The total is the sum of the balances over any finite set of addresses holding every present
account. -/
theorem totalEther_eq_sum (s : State) (K : Finset Address) (hK : ∀ k ∈ s, k ∈ K) :
    totalEther s = ∑ k ∈ K, bal s k := by
  rw [totalEther_eq_sum_keys]
  apply Finset.sum_subset
  · intro k hk
    rw [List.mem_toFinset, Std.TreeMap.map_fst_toList_eq_keys, Std.TreeMap.mem_keys] at hk
    exact hK k hk
  · intro k _ hk
    rw [List.mem_toFinset, Std.TreeMap.map_fst_toList_eq_keys, Std.TreeMap.mem_keys] at hk
    simp only [bal, State.get, Std.TreeMap.getD_eq_fallback hk]
    rfl

/-- The present accounts of a state, as a finite set. -/
def keySet (s : State) : Finset Address := (s.toList.map Prod.fst).toFinset

theorem mem_keySet {s : State} {k : Address} (h : k ∈ s) : k ∈ keySet s := by
  rw [keySet, List.mem_toFinset, Std.TreeMap.map_fst_toList_eq_keys, Std.TreeMap.mem_keys]
  exact h

/-- **One account changes.** If only `a`'s balance may differ between `s` and `s'`, the totals
differ by exactly what `a`'s balance does. -/
theorem totalEther_update {s s' : State} (a : Address) (h : ∀ b, b ≠ a → bal s' b = bal s b) :
    totalEther s' + bal s a = totalEther s + bal s' a := by
  let K := keySet s ∪ keySet s' ∪ {a}
  have ha : a ∈ K := Finset.mem_union_right _ (Finset.mem_singleton_self a)
  rw [totalEther_eq_sum s K (fun k hk => Finset.mem_union_left _ (Finset.mem_union_left _ (mem_keySet hk))),
    totalEther_eq_sum s' K (fun k hk => Finset.mem_union_left _ (Finset.mem_union_right _ (mem_keySet hk))),
    ← Finset.add_sum_erase K _ ha, ← Finset.add_sum_erase K _ ha]
  have hs : ∑ b ∈ K.erase a, bal s' b = ∑ b ∈ K.erase a, bal s b :=
    Finset.sum_congr rfl (fun b hb => h b (Finset.ne_of_mem_erase hb))
  rw [hs]
  omega

/-- Every balance is at most the total. -/
theorem bal_le_totalEther (s : State) (a : Address) : bal s a ≤ totalEther s := by
  let K := keySet s ∪ {a}
  have ha : a ∈ K := Finset.mem_union_right _ (Finset.mem_singleton_self a)
  rw [totalEther_eq_sum s K (fun k hk => Finset.mem_union_left _ (mem_keySet hk)),
    ← Finset.add_sum_erase K _ ha]
  exact Nat.le_add_right _ _

/-- Two distinct balances together are at most the total. -/
theorem bal_add_bal_le_totalEther (s : State) {a b : Address} (hab : a ≠ b) :
    bal s a + bal s b ≤ totalEther s := by
  let K := keySet s ∪ {a, b}
  have ha : a ∈ K := Finset.mem_union_right _ (Finset.mem_insert_self a _)
  have hb : b ∈ K.erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_union_right _ (Finset.mem_insert_of_mem
      (Finset.mem_singleton_self b))⟩
  rw [totalEther_eq_sum s K (fun k hk => Finset.mem_union_left _ (mem_keySet hk)),
    ← Finset.add_sum_erase K _ ha, ← Finset.add_sum_erase _ _ hb, ← Nat.add_assoc]
  exact Nat.le_add_right _ _

/-- Equal balances everywhere give equal totals. -/
theorem totalEther_congr {s s' : State} (h : ∀ b, bal s' b = bal s b) :
    totalEther s' = totalEther s := by
  have := totalEther_update (s := s) (s' := s') 0 (fun b _ => h b)
  rw [h 0] at this
  omega

/-! ### Account writes -/

private theorem cmp_eq_iff {a b : Address} : compare a b = .eq ↔ a = b :=
  Std.LawfulEqCmp.compare_eq_iff_eq

theorem erase_get_ne (w : State) {a b : Address} (h : b ≠ a) :
    State.get (w.erase a) b = State.get w b := by
  rw [State.get, State.get, Std.TreeMap.getD_erase]
  have : ¬ compare a b = .eq := fun e => h (cmp_eq_iff.mp e).symm
  rw [ite_eq_right_of_eq_false _ _ (eq_false this)]

theorem erase_get_self (w : State) (a : Address) : State.get (w.erase a) a = .nil := by
  rw [State.get, Std.TreeMap.getD_erase, ite_eq_left_of_eq_true _ _ (eq_true (cmp_eq_iff.mpr rfl))]

theorem insert_get_ne (w : State) {a b : Address} (ac : Account) (h : b ≠ a) :
    State.get (w.insert a ac) b = State.get w b := by
  rw [State.get, State.get, Std.TreeMap.getD_insert]
  have : ¬ compare a b = .eq := fun e => h (cmp_eq_iff.mp e).symm
  rw [ite_eq_right_of_eq_false _ _ (eq_false this)]

theorem insert_get_self (w : State) (a : Address) (ac : Account) :
    State.get (w.insert a ac) a = ac := by
  rw [State.get, Std.TreeMap.getD_insert, ite_eq_left_of_eq_true _ _ (eq_true (cmp_eq_iff.mpr rfl))]

private theorem ite_get_ne (w : State) (c : Bool) {a b : Address} (ac : Account) (h : b ≠ a) :
    State.get (if c = true then w.erase a else w.insert a ac) b = State.get w b := by
  split
  · exact erase_get_ne w h
  · exact insert_get_ne w _ h

private theorem ite_bal_self (w : State) (c : Bool) (a : Address) (ac : Account)
    (hc : c = true → ac.balance = 0) :
    bal (if c = true then w.erase a else w.insert a ac) a = ac.balance.toNat := by
  split
  · rename_i he
    rw [bal, erase_get_self, hc he]; rfl
  · rw [bal, insert_get_self]

theorem writeAccount_get_ne (w : State) (r : EmptyRule) {a b : Address} (f : Account → Account)
    (h : b ≠ a) : State.get (w.writeAccount r a f) b = State.get w b := by
  cases r <;> exact ite_get_ne w _ _ h

/-- A write leaves at its address the balance of the written account, erased or not. -/
theorem writeAccount_bal_self (w : State) (r : EmptyRule) (a : Address) (f : Account → Account) :
    bal (w.writeAccount r a f) a = (f (w.get a)).balance.toNat := by
  cases r
  · exact ite_bal_self w _ a _ (fun he => (of_decide_eq_true he).2.2)
  · exact ite_bal_self w _ a _ (fun he => by cases he)
  · exact ite_bal_self w _ a _ (fun he => by rw [of_decide_eq_true he]; rfl)
  · exact ite_bal_self w _ a _ (fun he => by
      rw [Bool.and_eq_true] at he
      rw [of_decide_eq_true he.2]; rfl)

/-- **A write moves the total by what it does to the written balance.** -/
theorem totalEther_writeAccount (w : State) (r : EmptyRule) (a : Address) (f : Account → Account) :
    totalEther (w.writeAccount r a f) + bal w a = totalEther w + (f (w.get a)).balance.toNat := by
  rw [← writeAccount_bal_self w r a f]
  exact totalEther_update a (fun b hb => by rw [bal, bal, writeAccount_get_ne w r f hb])

/-- A write that keeps the balance keeps the total. -/
theorem totalEther_writeAccount_of_balance (w : State) (r : EmptyRule) (a : Address)
    (f : Account → Account) (hf : (f (w.get a)).balance = (w.get a).balance) :
    totalEther (w.writeAccount r a f) = totalEther w := by
  have := totalEther_writeAccount w r a f
  rw [hf] at this
  exact Nat.add_right_cancel this

theorem totalEther_erase (w : State) (a : Address) : totalEther (w.erase a) + bal w a = totalEther w := by
  have := totalEther_update (s := w) (s' := w.erase a) a
    (fun b hb => by rw [bal, bal, erase_get_ne w hb])
  have h0 : bal (w.erase a) a = 0 := by rw [bal, erase_get_self]; rfl
  rw [h0] at this
  exact this

theorem totalEther_erase_le (w : State) (a : Address) : totalEther (w.erase a) ≤ totalEther w := by
  have := totalEther_erase w a; omega

theorem totalEther_setBalance (w : State) (a : Address) (v : U256) :
    totalEther (w.setBalance a v) + bal w a = totalEther w + v.toNat :=
  totalEther_writeAccount w .erase a _

theorem totalEther_incrementNonce (w : State) (a : Address) :
    totalEther (w.incrementNonce a) = totalEther w :=
  totalEther_writeAccount_of_balance w .erase a _ rfl

theorem totalEther_setStorage (w : State) (a : Address) (st : Storage) :
    totalEther (w.setStorage a st) = totalEther w :=
  totalEther_writeAccount_of_balance w .keepIfPresent a _ rfl

theorem totalEther_setStorageValue (w : State) (a : Address) (k v : U256) :
    totalEther (w.setStorageValue a k v) = totalEther w :=
  totalEther_writeAccount_of_balance w .keepIfPresent a _ rfl

theorem totalEther_setCode (w : State) (a : Address) (c : ByteArray) :
    totalEther (w.setCode a c) = totalEther w :=
  totalEther_writeAccount_of_balance w .erase a _ rfl

/-- A debit lowers the total by exactly its amount. -/
theorem totalEther_subtractBalance {w w' : State} {a : Address} {v : U256}
    (h : w.subtractBalance a v = some w') : totalEther w' + v.toNat = totalEther w ∧ v.toNat ≤ bal w a := by
  unfold State.subtractBalance at h
  split at h
  · cases h
  · rename_i hlt
    cases h
    have hle : v ≤ w.balance a := U256.not_lt.mp hlt
    have hv := U256.toNat_sub_eq_of_le _ _ hle
    have := totalEther_setBalance w a (w.balance a - v)
    rw [hv] at this
    have hb : (w.balance a).toNat = bal w a := rfl
    have hle' := U256.toNat_le_toNat hle
    rw [hb] at this hle'
    exact ⟨by omega, hle'⟩

/-- **A credit that fits adds exactly.** If the balance plus the amount is below `2^256`, the
credited balance is their sum as natural numbers, and so is the total's increase. -/
theorem bal_addBalance_self {w : State} {a : Address} {v : U256} (h : bal w a + v.toNat < 2 ^ 256) :
    bal (w.addBalance a v) a = bal w a + v.toNat := by
  rw [State.addBalance, State.setBalance, writeAccount_bal_self]
  show (w.balance a + v).toNat = _
  rw [U256.toNat_add, Nat.lowBits]
  exact Nat.mod_eq_of_lt h

theorem totalEther_addBalance {w : State} {a : Address} {v : U256} (h : bal w a + v.toNat < 2 ^ 256) :
    totalEther (w.addBalance a v) = totalEther w + v.toNat := by
  have := totalEther_update (s := w) (s' := w.addBalance a v) a
    (fun b hb => by rw [bal, bal, State.addBalance, State.setBalance, writeAccount_get_ne w _ _ hb])
  rw [bal_addBalance_self h] at this
  omega

/-- A credit into a state whose total plus the amount is below `2^256` fits. -/
theorem totalEther_addBalance_of_lt {w : State} {a : Address} {v : U256}
    (h : totalEther w + v.toNat < 2 ^ 256) :
    totalEther (w.addBalance a v) = totalEther w + v.toNat ∧
      bal (w.addBalance a v) a = bal w a + v.toNat := by
  have hb : bal w a + v.toNat < 2 ^ 256 := Nat.lt_of_le_of_lt (Nat.add_le_add_right (bal_le_totalEther w a) _) h
  exact ⟨totalEther_addBalance hb, bal_addBalance_self hb⟩

/-! ### Value moves between two accounts -/

theorem totalEther_world_addBalance (w : World) (a : Address) (v : U256) :
    totalEther (w.addBalance a v).state = totalEther (w.state.addBalance a v) := rfl

/-- A debit followed by a credit of the same amount keeps the total, and the credit fits, when
the total is below `2^256`. -/
theorem totalEther_move {w w' : State} {a b : Address} {v : U256}
    (hw : w.subtractBalance a v = some w') (hB : totalEther w < 2 ^ 256) :
    totalEther (w'.addBalance b v) = totalEther w ∧
      bal (w'.addBalance b v) b = bal w' b + v.toNat := by
  obtain ⟨ht, _⟩ := totalEther_subtractBalance hw
  have hlt : totalEther w' + v.toNat < 2 ^ 256 := by omega
  obtain ⟨h1, h2⟩ := totalEther_addBalance_of_lt (a := b) hlt
  exact ⟨by omega, h2⟩

/-- **A value transfer at a frame's entry keeps the total** (`Message.transfer`), when it is below
`2^256`: the caller is debited, the recipient credited with no wrap. -/
theorem totalEther_transfer {m : Message} {w w' : World} (h : m.transfer w = .ok w')
    (hB : totalEther w.state < 2 ^ 256) : totalEther w'.state = totalEther w.state := by
  unfold Message.transfer at h
  split at h
  · split at h
    · cases h
    · rename_i w1 h1
      cases h
      unfold World.subtractBalance at h1
      cases hs : w.state.subtractBalance m.context.caller m.context.value with
      | none => rw [hs] at h1; cases h1
      | some st =>
        rw [hs] at h1
        cases h1
        exact (totalEther_move hs hB).1
  · cases h; rfl

/-! ### The frame invariant: the total stays at most `B`

`FLe B s` says the frame state's total is at most `B`. With `B < 2^256` every step of a frame keeps
it (`step_fle`), entry and settlement keep it, and resumption keeps it given the child's result
and the saved checkpoint keep it. This is the structure of Jaune's `Frame.Running.Canonical`
proof (`Jaune/MessageCall/Canonical.lean`), with the total in place of canonicality. -/

/-- The total of the frame state's world is at most `B`. -/
abbrev FLe (B : Nat) (s : Frame.State) : Prop := totalEther s.world.state ≤ B

section Walks

variable {B : Nat}

private theorem liftFLe {ε : Type} {s : Frame.State} (h : FLe B s)
    (f : Machine → Except (ε × Machine) Machine) :
    Walk (FLe B) (FLe B) (s.liftMachine f) := by
  unfold Frame.State.liftMachine
  split <;> exact h

private theorem liftValueFLe {ε α : Type} {s : Frame.State} (h : FLe B s)
    (f : Machine → Except (ε × Machine) (α × Machine)) :
    Walk (FLe B) (fun p => FLe B p.2) (s.liftMachineValue f) := by
  unfold Frame.State.liftMachineValue
  split <;> exact h

private theorem storageValue_fle {s : Frame.State} (h : FLe B s) (a : Address) (k v : U256) :
    FLe B (s.setStorageValue a k v) := by
  show totalEther (s.world.state.setStorageValue a k v) ≤ B
  rw [totalEther_setStorageValue]; exact h

private theorem transientValue_fle {s : Frame.State} (h : FLe B s) (a : Address) (k v : U256) :
    FLe B (s.setTransientValue a k v) := h

private theorem incrementNonce_fle {s : Frame.State} (h : FLe B s) (a : Address) :
    FLe B (s.incrementNonce a) := by
  show totalEther (s.world.state.incrementNonce a) ≤ B
  rw [totalEther_incrementNonce]; exact h

private theorem accessDelegation_world (rules : ForkRules) (s : Frame.State) (a : Address) :
    (ForkRules.accessDelegation rules s a).2.2.2.2.world = s.world := by
  unfold ForkRules.accessDelegation GasSchedule.accessDelegation
  split
  · dsimp only
    split <;> rfl
  · rfl

private theorem completeDelegation_world (s : Frame.State) (b : Bool) (a : Address) :
    (completeDelegationAccess s b a).2.world = s.world := by
  cases b <;> rfl

local macro "fle_leaf" : tactic => `(tactic| first
  | assumption
  | (with_reducible apply storageValue_fle; assumption)
  | (with_reducible apply transientValue_fle; assumption)
  | (with_reducible apply incrementNonce_fle; assumption)
  | (solve | simp only [FLe, accessDelegation_world, completeDelegation_world,
      Frame.State.addAccessedAddress, Frame.State.recordAccountRead, Frame.State.withTrail,
      Frame.State.withSubstate] at * <;> assumption)
  | exact True.intro)

private theorem fle_push (x : U256) {s : Frame.State} (h : FLe B s) :
    Walk (FLe B) (FLe B) (s.push x) := liftFLe h _
private theorem fle_pop {s : Frame.State} (h : FLe B s) :
    Walk (FLe B) (fun p => FLe B p.2) (s.pop) := liftValueFLe h _
private theorem fle_chargeGas (cost : Nat) {s : Frame.State} (h : FLe B s) :
    Walk (FLe B) (FLe B) (s.chargeGas cost) := liftFLe h _
private theorem fle_chargeStateGas (amount : Nat) {s : Frame.State} (h : FLe B s) :
    Walk (FLe B) (FLe B) (s.chargeStateGas amount) := liftFLe h _
private theorem fle_popToNat {s : Frame.State} (h : FLe B s) :
    Walk (FLe B) (fun p => FLe B p.2) (s.popToNat) := liftValueFLe h _
private theorem fle_popToAddress {s : Frame.State} (h : FLe B s) :
    Walk (FLe B) (fun p => FLe B p.2) (s.popToAddress) := liftValueFLe h _
private theorem fle_popList (k : Nat) {s : Frame.State} (h : FLe B s) :
    Walk (FLe B) (fun p => FLe B p.2) (s.popList k) := liftValueFLe h _
private theorem fle_pushItem (x : U256) (cost : Nat) {s : Frame.State} (h : FLe B s) :
    Walk (FLe B) (FLe B) (s.pushItem x cost) := liftFLe h _
private theorem fle_applyUnary (f : U256 → U256) (cost : Nat) {s : Frame.State} (h : FLe B s) :
    Walk (FLe B) (FLe B) (s.applyUnary f cost) := liftFLe h _
private theorem fle_applyBinary (f : U256 → U256 → U256) (cost : Nat) {s : Frame.State}
    (h : FLe B s) : Walk (FLe B) (FLe B) (s.applyBinary f cost) := liftFLe h _
private theorem fle_applyTernary (f : U256 → U256 → U256 → U256) (cost : Nat) {s : Frame.State}
    (h : FLe B s) : Walk (FLe B) (FLe B) (s.applyTernary f cost) := liftFLe h _
private theorem fle_assertDynamic (ctx : CallContext) {s : Frame.State} (h : FLe B s) :
    Walk (FLe B) (fun _ => True) (s.assertDynamic ctx) := Walk.assert h

open Lean Elab Tactic Meta in
elab "fle_primitive" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  unless target.isAppOf ``Walk do throwError "expected a state walk"
  let x := target.appArg!.headBeta
  let bound := x.isAppOf ``Bind.bind
  let op := if bound then (x.getArg! 4).headBeta else x
  let some head := op.getAppFn.constName? | throwError "expected a primitive"
  if head == ``Frame.State.liftMachine && !bound then
    evalTactic (← `(tactic| exact liftFLe (by fle_leaf) _))
    return
  let some (rule, arity, pair) :=
      (if head == ``Frame.State.push then some (``fle_push, 1, false)
      else if head == ``Frame.State.pop then some (``fle_pop, 0, true)
      else if head == ``Frame.State.chargeGas then some (``fle_chargeGas, 1, false)
      else if head == ``Frame.State.chargeStateGas then some (``fle_chargeStateGas, 1, false)
      else if head == ``Frame.State.popToNat then some (``fle_popToNat, 0, true)
      else if head == ``Frame.State.popToAddress then some (``fle_popToAddress, 0, true)
      else if head == ``Frame.State.popList then some (``fle_popList, 1, true)
      else if head == ``Frame.State.pushItem then some (``fle_pushItem, 2, false)
      else if head == ``Frame.State.applyUnary then some (``fle_applyUnary, 2, false)
      else if head == ``Frame.State.applyBinary then some (``fle_applyBinary, 2, false)
      else if head == ``Frame.State.applyTernary then some (``fle_applyTernary, 2, false)
      else if head == ``Frame.State.assertDynamic then some (``fle_assertDynamic, 1, false)
      else if head == ``Except.assert then some (``Walk.assert, 0, false)
      else none : Option (Name × Nat × Bool))
    | throwError "expected a machine or state operation"
  let rule := mkIdent rule
  let fact ← match arity with
    | 0 => `($rule (by fle_leaf))
    | 1 => `($rule _ (by fle_leaf))
    | _ => `($rule _ _ (by fle_leaf))
  let combinator := mkIdent (if bound then ``Walk.bind else ``Walk.mono)
  if pair then
    evalTactic (← `(tactic| (refine $combinator $fact ?_; intro ⟨_, _⟩ _; try dsimp only at *)))
  else
    evalTactic (← `(tactic| (refine $combinator $fact ?_; intro _ _; try dsimp only at *)))

local macro "fle_walk" : tactic => `(tactic| repeat' first
  | fle_primitive
  | simp only [Walk.ok_iff, Walk.error_iff]
  | fle_leaf
  | dsimp only
  | split)

private theorem applyStoreTouch_fle (rules : ForkRules) (a : Address) (t : StoreTouch)
    {s : Frame.State} (h : FLe B s) : FLe B (s.applyStoreTouch rules a t) := by
  rcases t with ⟨readStorage, warmKey, newRefund, readAccount, write⟩
  have hp : FLe B
      (let s := match readStorage with | none => s | some k => s.recordStorageRead rules a k
       let s := match warmKey with | none => s | some k => s.addAccessedStorageKey a k
       let s := match newRefund with | none => s | some r => s.withRefund r
       if readAccount then s.recordAccountRead rules a else s) := by
    rcases readStorage with _ | k <;> rcases warmKey with _ | k' <;> rcases newRefund with _ | r <;>
      cases readAccount <;> exact h
  unfold Frame.State.applyStoreTouch
  dsimp only at hp ⊢
  rcases write with _ | ⟨k, v⟩ | ⟨k, v⟩
  · exact hp
  · exact storageValue_fle hp _ _ _
  · exact transientValue_fle hp _ _ _

private theorem liftStore_fle (rules : ForkRules) (a : Address)
    (core : Machine → Except (ExceptionalHalt × Machine × StoreTouch) (Machine × StoreTouch))
    {s : Frame.State} (h : FLe B s) :
    Walk (FLe B) (FLe B) (s.liftStore rules a core) := by
  unfold Frame.State.liftStore
  split
  · exact applyStoreTouch_fle rules a _ (s := s.withMachine _) h
  · exact applyStoreTouch_fle rules a _ (s := s.withMachine _) h

theorem Family.run_fle (f : Family) {x : Frame.Running} (h : FLe B x.state) :
    Walk (FLe B) (FLe B) (f.step x) := by
  cases f with
  | word row => exact liftFLe h _
  | shuffle row => exact liftFLe h _
  | memory row => exact liftFLe h _
  | log row =>
    have hk := Frame.State.liftLog_keeps x.state (row.step x.context x.state.machine)
    show Walk _ _ (x.state.liftLog (row.step x.context x.state.machine))
    revert hk
    generalize x.state.liftLog (row.step x.context x.state.machine) = r
    intro hk
    cases r with
    | error p =>
      obtain ⟨e, s'⟩ := p
      show totalEther s'.world.state ≤ B
      rw [show s'.world = x.state.world from hk.1]; exact h
    | ok s' =>
      show totalEther s'.world.state ≤ B
      rw [show s'.world = x.state.world from hk.1]; exact h
  | read row =>
    have hk := Frame.State.liftRead_keeps x.context.block.rules
      (row.step x.context.block.rules x.context x.state.readView) x.state
    show Walk _ _ (x.state.liftRead x.context.block.rules
      (row.step x.context.block.rules x.context x.state.readView))
    revert hk
    generalize x.state.liftRead x.context.block.rules
      (row.step x.context.block.rules x.context x.state.readView) = r
    intro hk
    cases r with
    | error p =>
      obtain ⟨e, s'⟩ := p
      show totalEther s'.world.state ≤ B
      rw [show s'.world = x.state.world from hk.1]; exact h
    | ok s' =>
      show totalEther s'.world.state ≤ B
      rw [show s'.world = x.state.world from hk.1]; exact h
  | store kind => cases kind <;> exact liftStore_fle _ _ _ h

theorem PlainOp.runCore_fle (pc : Nat) (ctx : CallContext) {s : Frame.State} (h : FLe B s)
    (op : Jaune.PlainOp) : Walk (FLe B) (FLe B) (PlainOp.stepCore pc ctx s op) :=
  Family.run_fle (PlainOp.family op) (x := ⟨pc, ctx, s⟩) h

theorem JumpOp.runCore_fle (pc : Nat) (ctx : CallContext) {s : Frame.State} (h : FLe B s)
    (op : Jaune.JumpOp) :
    Walk (FLe B) (fun p => FLe B p.2) (JumpOp.stepCore pc ctx s op) := by
  cases op <;> simp only [JumpOp.stepCore] <;> fle_walk


/-- A world debit lowers the total by exactly its amount. -/
theorem totalEther_world_subtractBalance {w w' : World} {a : Address} {v : U256}
    (h : w.subtractBalance a v = some w') : totalEther w'.state + v.toNat = totalEther w.state := by
  unfold World.subtractBalance at h
  cases hs : w.state.subtractBalance a v with
  | none => rw [hs] at h; cases h
  | some st =>
    rw [hs] at h
    cases h
    exact (totalEther_subtractBalance hs).1

private theorem creditBeneficiary_fle {s : Frame.State} (rules : ForkRules) (a : Address) (v : U256)
    (h : totalEther s.world.state + v.toNat ≤ B) (hB : B < 2 ^ 256) :
    FLe B (s.creditBeneficiary rules a v) := by
  unfold Frame.State.creditBeneficiary
  split
  · show totalEther (s.world.state.addBalance a v) ≤ B
    rw [(totalEther_addBalance_of_lt (a := a) (by omega)).1]; exact h
  · show totalEther (s.world.state.setPresent a
      ((s.world.state.get a).withBalance (s.world.state.balance a + v))) ≤ B
    have hw := totalEther_writeAccount s.world.state .keep a
      (fun _ => (s.world.state.get a).withBalance (s.world.state.balance a + v))
    have hb : bal s.world.state a + v.toNat < 2 ^ 256 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_right (bal_le_totalEther _ a) _) (by omega)
    have hv : ((s.world.state.get a).withBalance (s.world.state.balance a + v)).balance.toNat =
        bal s.world.state a + v.toNat := by
      show (s.world.state.balance a + v).toNat = _
      rw [U256.toNat_add, Nat.lowBits]
      exact Nat.mod_eq_of_lt hb
    rw [hv] at hw
    show totalEther (s.world.state.writeAccount .keep a _) ≤ B
    omega

private theorem setBalance_zero_fle {s : Frame.State} (h : FLe B s) (a : Address) :
    FLe B (s.setBalance a 0) := by
  show totalEther (s.world.state.setBalance a 0) ≤ B
  have := totalEther_setBalance s.world.state a 0
  have h0 : (0 : U256).toNat = 0 := rfl
  rw [h0] at this
  show totalEther (s.world.state.setBalance a 0) ≤ B
  have : totalEther (s.world.state.setBalance a 0) ≤ totalEther s.world.state := by omega
  exact Nat.le_trans this h

private theorem selfdestructRefund_fle {s : Frame.State} (h : FLe B s)
    (rules : ForkRules) (p : Prop) [Decidable p] (a : Address) :
    FLe B ((s.addSelfDestruct a).creditSelfdestructRefund rules p) := by
  unfold Frame.State.creditSelfdestructRefund
  split <;> exact h

private theorem debit_credit_fle {u : Frame.State} {w : World} {a : Address} {v : U256}
    (hu : FLe B u) (hb : u.world.subtractBalance a v = some w) (hB : B < 2 ^ 256)
    (rules : ForkRules) (b : Address) : FLe B ((u.withWorld w).creditBeneficiary rules b v) := by
  have := totalEther_world_subtractBalance hb
  exact creditBeneficiary_fle rules b v (show totalEther w.state + v.toNat ≤ B by omega) hB

private theorem debit_add_fle {u : Frame.State} {w : World} {a : Address} {v : U256}
    (hu : FLe B u) (hb : u.world.subtractBalance a v = some w) (hB : B < 2 ^ 256)
    (b : Address) : FLe B ((u.withWorld w).addBalance b v) := by
  have := totalEther_world_subtractBalance hb
  show totalEther (w.state.addBalance b v) ≤ B
  rw [(totalEther_addBalance_of_lt (by omega)).1]; omega

private def ExitFLe (B : Nat) : Except Fault Frame.Exit → Prop
  | .error _ => True
  | .ok e => FLe B e.state

private theorem catchHalt_fle {body : Except (ExceptionalHalt × Frame.State) (Except Fault Frame.Exit)}
    (h : Walk (FLe B) (ExitFLe B) body) : ExitFLe B (Frame.Exit.catchHalt body) := by
  cases body with
  | error e => cases e; exact h
  | ok result => exact h

private theorem selfdestruct_fle (ctx : CallContext) {s : Frame.State} (h : FLe B s)
    (hB : B < 2 ^ 256) : ExitFLe B (HaltOp.step ctx s .selfdestruct) := by
  cases hs : ctx.block.rules.stateGas with
  | none =>
    simp only [HaltOp.step, hs]
    apply catchHalt_fle
    refine Walk.bind (liftValueFLe h _) ?_
    rintro ⟨donee, t⟩ ht
    cases ctx.block.rules.access <;> simp only
    all_goals repeat' split
    all_goals
      refine Walk.bind (liftFLe (by exact ht) _) ?_
      intro u hu
      refine Walk.bind (Walk.assert (H := FLe B) hu) ?_
      intro _ _
      unfold Frame.State.subtractBalance
      cases hb : u.world.subtractBalance ctx.recipient _ with
      | none => trivial
      | some w =>
        simp only [Option.map]
        split
        · exact selfdestructRefund_fle
            (setBalance_zero_fle (debit_credit_fle hu hb hB _ _) _) _ _ _
        · exact debit_credit_fle hu hb hB _ _
  | some state =>
    simp only [HaltOp.step, hs]
    apply catchHalt_fle
    refine Walk.bind (Walk.assert (H := FLe B) h) ?_
    intro _ _
    refine Walk.bind (liftValueFLe h _) ?_
    rintro ⟨donee, t⟩ ht
    refine Walk.bind (Walk.assert (H := FLe B) ht) ?_
    intro _ _
    split <;> refine Walk.bind (liftFLe (by exact ht) _) ?_ <;>
      intro u hu <;> refine Walk.bind (liftFLe hu _) ?_ <;> intro v hv
    all_goals
      unfold Frame.State.subtractBalance
      cases hb : v.world.subtractBalance ctx.recipient _ with
      | none => trivial
      | some w =>
        simp only [Option.map]
        unfold Frame.State.emitTransferLog
        repeat' split
        all_goals exact debit_add_fle hv hb hB _
theorem HaltOp.run_fle (ctx : CallContext) {s : Frame.State} (hs : FLe B s) (hB : B < 2 ^ 256)
    (op : Jaune.HaltOp) {e : Frame.Exit} (h : HaltOp.step ctx s op = .ok e) : FLe B e.state := by
  suffices hp : ExitFLe B (HaltOp.step ctx s op) by rw [h] at hp; exact hp
  cases op with
  | stop => exact hs
  | selfdestruct => exact selfdestruct_fle _ hs hB
  | revert | return_ => apply catchHalt_fle; fle_walk

/-- What a completed instruction or a spawn keeps: the walk, or the child's checkpoint. -/
def OutcomeFLe (B : Nat) : MessageOp.Outcome → Prop
  | .done x => Walk (FLe B) (FLe B) x
  | .spawn child _ => FLe B child.checkpoint

theorem outcome_ofExcept_fle {x : Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (h : Walk (FLe B) (OutcomeFLe B) x) : OutcomeFLe B (MessageOp.Outcome.ofExcept x) := by
  cases x <;> exact h

private theorem pushZero_fle {s : Frame.State} (h : FLe B s) :
    Walk (FLe B) (OutcomeFLe B) (do
      let t ← s.push 0
      return .done (.ok t)) := by
  refine Walk.bind (liftFLe h _) ?_
  intro t ht
  exact ht

theorem prepareCall.step_fle (ctx : CallContext) (s : Frame.State) (gas : Nat) (value : U256)
    (caller target codeAddress : Address) (transfersValue isStaticcall : Bool)
    (inputIndex inputSize outputIndex outputSize : Nat) (code : ByteArray) (disablePrecompiles : Bool)
    (h : FLe B s) :
    OutcomeFLe B (prepareCall.step ctx s gas value caller target codeAddress transfersValue
      isStaticcall inputIndex inputSize outputIndex outputSize code disablePrecompiles) := by
  unfold prepareCall.step
  split
  · apply outcome_ofExcept_fle
    exact pushZero_fle h
  · exact h

theorem prepareCallAmsterdam.step_fle (ctx : CallContext) (state : StateGasRules)
    (s : Frame.State) (gas reservoir : Nat) (value : U256) (caller target codeAddress : Address)
    (transfersValue isStaticcall : Bool) (inputIndex inputSize outputIndex outputSize : Nat)
    (code : ByteArray) (disablePrecompiles newAccountCharged insufficientBalance : Bool)
    (h : FLe B s) :
    OutcomeFLe B (prepareCallAmsterdam.step ctx state
      s gas reservoir value caller target codeAddress transfersValue isStaticcall inputIndex
      inputSize outputIndex outputSize code disablePrecompiles newAccountCharged insufficientBalance) := by
  unfold prepareCallAmsterdam.step
  split
  · apply outcome_ofExcept_fle
    cases newAccountCharged <;> exact pushZero_fle h
  · exact h

theorem prepareCreate.step_fle (ctx : CallContext) (s : Frame.State) (endowment : U256)
    (address : Address) (offset size : Nat) (h : FLe B s) :
    OutcomeFLe B (prepareCreate.step ctx s endowment address offset size) := by
  unfold prepareCreate.step
  apply outcome_ofExcept_fle
  refine Walk.bind (Walk.assert (H := FLe B) h) ?_
  intro _ _
  refine Walk.bind (Walk.assert (H := FLe B) h) ?_
  intro _ _
  dsimp only
  split
  · exact pushZero_fle h
  · split
    · exact pushZero_fle (incrementNonce_fle h _)
    · exact incrementNonce_fle h _

theorem prepareCreateAmsterdam.step_fle (ctx : CallContext) (rules : StateGasRules)
    (s : Frame.State) (endowment : U256) (address : Address) (offset size : Nat) (h : FLe B s) :
    OutcomeFLe B (prepareCreateAmsterdam.step ctx rules s endowment address offset size) := by
  unfold prepareCreateAmsterdam.step
  apply outcome_ofExcept_fle
  dsimp only
  split
  · exact pushZero_fle h
  · split
    · refine Walk.bind (fle_chargeStateGas _ (by exact h)) ?_
      intro t ht
      split
      · exact pushZero_fle (incrementNonce_fle ht _)
      · exact incrementNonce_fle ht _
    · simp only [bind, Except.bind]
      split
      · exact pushZero_fle (incrementNonce_fle h _)
      · exact incrementNonce_fle h _

private theorem bind_ok {ε α β : Type} (a : α) (f : α → Except ε β) :
    ((Except.ok a : Except ε α) >>= f) = f a := rfl

local macro "fle_message " name:ident " for " op:term : command =>
  `(private theorem $name (ctx : CallContext) (s : Frame.State)
      (h : FLe B s) : OutcomeFLe B (MessageOp.step ctx s $op) := by
    simp only [MessageOp.step]
    repeat' first
      | fle_primitive
      | simp only [pure, Except.pure, Walk.ok_iff, Walk.error_iff]
      | (with_reducible apply outcome_ofExcept_fle)
      | (solve | fle_leaf)
      | simp only [bind_ok]
      | dsimp only
      | split
    all_goals first
      | (apply prepareCall.step_fle <;> assumption)
      | (apply prepareCallAmsterdam.step_fle <;> assumption)
      | (apply prepareCreate.step_fle <;> assumption)
      | (apply prepareCreateAmsterdam.step_fle <;> assumption))

fle_message fle_call for .call
fle_message fle_callcode for .callcode
fle_message fle_delegatecall for .delegatecall
fle_message fle_staticcall for .staticcall
fle_message fle_create for .create
fle_message fle_create2 for .create2

theorem MessageOp.step_fle (ctx : CallContext) (s : Frame.State)
    (h : FLe B s) (op : Jaune.MessageOp) : OutcomeFLe B (MessageOp.step ctx s op) := by
  cases op with
  | call => exact fle_call _ _ h
  | callcode => exact fle_callcode _ _ h
  | delegatecall => exact fle_delegatecall _ _ h
  | staticcall => exact fle_staticcall _ _ h
  | create => exact fle_create _ _ h
  | create2 => exact fle_create2 _ _ h

/-- What a step keeps: the next state, the exit state, or the child's checkpoint. -/
def StepFLe (B : Nat) : Step → Prop
  | .next _ s => FLe B s
  | .exit e => FLe B e.state
  | .spawn child _ _ => FLe B child.checkpoint

theorem step_ofHalt_fle {pc : Nat} {x}
    (h : Walk (FLe B) (FLe B) x) : StepFLe B (Step.ofHalt pc x) := by
  cases x with
  | error e => cases e; exact h
  | ok _ => exact h

theorem outcome_toStep_fle {pc : Nat} {o : MessageOp.Outcome}
    (h : OutcomeFLe B o) : StepFLe B (o.toStep pc) := by
  cases o with
  | done _ => exact step_ofHalt_fle h
  | spawn _ _ => exact h

theorem NextOp.step_fle {r : Frame.Running} (h : FLe B r.state) (op : Jaune.NextOp) :
    StepFLe B (NextOp.step r op) := by
  cases op with
  | plain p => exact step_ofHalt_fle (PlainOp.runCore_fle _ _ h p)
  | message m => exact outcome_toStep_fle (MessageOp.step_fle _ _ h m)
  | push xs _ => exact step_ofHalt_fle (Family.run_fle _ h)
  | dupn imm | swapn imm | exchange imm => exact step_ofHalt_fle (Family.run_fle _ h)

/-- **Every step keeps the total at most `B`** (below `2^256`). -/
theorem step_fle {r : Frame.Running} (h : FLe B r.state) (hB : B < 2 ^ 256) {out : Step}
    (hs : step r = .ok out) : StepFLe B out := by
  unfold step at hs
  split at hs
  · cases hs; exact h
  · cases hs; exact NextOp.step_fle h _
  · rename_i j _
    have hj := JumpOp.runCore_fle r.pc r.context h j
    unfold JumpOp.step at hs
    split at hs
    · rename_i p he; rw [he] at hj; cases hs; cases p; exact hj
    · rename_i pc s he; rw [he] at hj; cases hs; exact hj
  · rename_i op _
    cases he : HaltOp.step r.context r.state op with
    | error f => rw [he] at hs; cases hs
    | ok exit => rw [he] at hs; cases hs; exact HaltOp.run_fle _ h hB op he


/-! ### Entry, settlement, resumption -/

/-- A result keeps the bound: a success's world. -/
def ResultFLe (B : Nat) : Frame.Result → Prop
  | .success _ _ _ world _ _ => totalEther world.state ≤ B
  | _ => True

theorem totalEther_createSetUp (w : World) (a : Address) :
    totalEther (w.createSetUp a).state = totalEther w.state := by
  show totalEther ((w.state.setStorage a .empty).incrementNonce a) = _
  rw [totalEther_incrementNonce, totalEther_setStorage]

theorem totalEther_enteredWorld (f : Frame) :
    totalEther f.enteredWorld.state = totalEther f.checkpoint.world.state := by
  unfold Frame.enteredWorld
  split
  · rfl
  · exact totalEther_createSetUp _ _

theorem settle_fle {f : Frame} {e : Frame.Exit} (hi : FLe B e.state) {r : Frame.Result}
    (h : settle f e = .ok r) : ResultFLe B r := by
  cases e with
  | halted reason s => cases h; trivial
  | reverted bytes s => cases h; trivial
  | finished bytes s =>
    simp only [settle] at h
    split at h
    · cases h; exact hi
    · split at h
      · rename_i t ht
        unfold depositCode at ht
        cases hd : chargeDeposit _ _ _ with
        | error p => rw [hd] at ht; cases ht
        | ok w =>
          rw [hd] at ht
          cases ht; cases h
          show totalEther (w.world.state.setCode _ _) ≤ B
          rw [totalEther_setCode, chargeDeposit_world hd]
          exact hi
      · cases h; trivial

/-- What entering keeps: the running frame's state, or the result at entry. -/
def EntryFLe (B : Nat) : Frame.Entry → Prop
  | .run r => FLe B r.state
  | .done (.ok result) => ResultFLe B result
  | .done (.error _) => True

private theorem runPrecompile_fle {run : Frame.Running} (a : Address) {e : Frame.Exit}
    (hi : FLe B run.state) (h : runPrecompile run a = .ok e) : FLe B e.state := by
  unfold runPrecompile Frame.Exit.ofPrecompileResult at h
  split at h
  · cases h; exact hi
  · split at h <;> cases h <;> exact hi

/-- **Entering keeps the bound**: the value moves with the total unchanged. -/
theorem enterWith_fle {f : Frame} (hf : FLe B f.checkpoint) (hB : B < 2 ^ 256)
    (start : Frame.State) : EntryFLe B (enterWith f start) := by
  unfold enterWith
  dsimp only
  split
  · trivial
  · rename_i world hw
    have he : totalEther f.enteredWorld.state ≤ B := by rw [totalEther_enteredWorld]; exact hf
    have hi : FLe B (Frame.entered f start world).state := by
      show totalEther world.state ≤ B
      rw [totalEther_transfer hw (by omega)]; exact he
    split
    · split
      · cases hr : runPrecompile (Frame.entered f start world) _ with
        | error fault => trivial
        | ok e =>
          change EntryFLe B (.done (settle f e))
          cases hs : settle f e with
          | error fault => trivial
          | ok r => exact settle_fle (runPrecompile_fle _ hi hr) hs
      · exact hi
    · exact hi

theorem enter_fle {f : Frame} (hf : FLe B f.checkpoint) (hB : B < 2 ^ 256) :
    EntryFLe B (enter f) := enterWith_fle hf hB _

theorem resume_fle {rules : ForkRules} {p : Pending} {saved : Frame.State} {r : Frame.Result}
    (hs : FLe B saved) (hr : ResultFLe B r) {x}
    (h : resume rules p saved r = .ok x) : Walk (FLe B) (FLe B) x := by
  unfold resume at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals cases h
  all_goals first | exact hs | exact hr

/-- The exit of a raw outcome keeps the bound (a fault keeps nothing to bound). -/
def ExitOk (B : Nat) : Except Fault Frame.Exit → Prop
  | .error _ => True
  | .ok e => FLe B e.state

theorem resumeCaller_fle {rules : ForkRules} {child : Frame} {pending : Pending}
    {res : Except Fault Frame.Result} (hs : FLe B child.checkpoint)
    (hr : ∀ r, res = .ok r → ResultFLe B r) :
    (∀ state, resumeCaller rules child pending res = .ok state → FLe B state) ∧
      (∀ out, resumeCaller rules child pending res = .error out → ExitOk B out) := by
  unfold resumeCaller
  split
  · exact ⟨(fun _ h => by cases h), (fun _ h => by cases h; trivial)⟩
  · rename_i result
    have hres := hr result rfl
    cases hx : resume rules pending child.checkpoint result with
    | error f => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h; trivial)⟩
    | ok y =>
      have hw := resume_fle hs hres hx
      cases y with
      | error p =>
        obtain ⟨reason, st⟩ := p
        exact ⟨(fun _ h => by cases h), (fun _ h => by cases h; exact hw)⟩
      | ok st => exact ⟨(fun _ h => by cases h; exact hw), (fun _ h => by cases h)⟩


/-! ### Along a frame run -/

/-- What the end of a run keeps. -/
def EndOk (B : Nat) : Frame.Run.End → Prop
  | .at s => FLe B s.state
  | .exit out => ExitOk B out

/-- The child's result after it ran keeps the bound when its raw exit does. -/
theorem settled_fle {child : Frame} {raw : Except Fault Frame.Exit} (h : ExitOk B raw) :
    ∀ r, (raw >>= settle child) = .ok r → ResultFLe B r := by
  intro r hr
  cases raw with
  | error f => cases hr
  | ok e => exact settle_fle h hr

/-- The child's result at entry keeps the bound when its checkpoint does. -/
theorem done_fle {child : Frame} {res : Except Fault Frame.Result} (hB : B < 2 ^ 256)
    (hf : FLe B child.checkpoint) (he : enter child = .done res) :
    ∀ r, res = .ok r → ResultFLe B r := by
  intro r hr
  have := enter_fle (B := B) hf hB
  rw [he, hr] at this
  exact this

/-- The child's running start keeps the bound when its checkpoint does. -/
theorem run_start_fle {child : Frame} {cr : Frame.Running} (hB : B < 2 ^ 256)
    (hf : FLe B child.checkpoint) (he : enter child = .run cr) : FLe B cr.state := by
  have := enter_fle (B := B) hf hB
  rw [he] at this
  exact this

/-- **A frame run keeps the bound to its end**, children included. -/
theorem run_fle (hB : B < 2 ^ 256) {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e)
    (h : FLe B r.state) : EndOk B e := by
  induction t with
  | stop => exact h
  | halt hs =>
    rename_i r out
    cases out with
    | error f => trivial
    | ok ex =>
      have := step_fle h hB hs
      exact this
  | next hs rest ih => exact ih (step_fle h hB hs)
  | callDone hs he hr rest ih =>
    have hf : FLe B _ := step_fle h hB hs
    exact ih ((resumeCaller_fle hf (done_fle hB hf he)).1 _ hr)
  | callRan hs he child hr rest ihc ih =>
    have hf : FLe B _ := step_fle h hB hs
    have hraw : ExitOk B _ := ihc (run_start_fle hB hf he)
    exact ih ((resumeCaller_fle hf (settled_fle hraw)).1 _ hr)
  | callDoneEnd hs he hr =>
    have hf : FLe B _ := step_fle h hB hs
    exact (resumeCaller_fle hf (done_fle hB hf he)).2 _ hr
  | callRanEnd hs he child hr ihc =>
    have hf : FLe B _ := step_fle h hB hs
    have hraw : ExitOk B _ := ihc (run_start_fle hB hf he)
    exact (resumeCaller_fle hf (settled_fle hraw)).2 _ hr


/-- What a run's first step leaves keeps the bound: the next state, or the caller's resumed
state after a child. -/
def HeadOk (B : Nat) : Frame.Run.Head → Prop
  | .next _ s => FLe B s
  | .callDone _ _ _ s => FLe B s
  | .callRan _ _ _ _ s => FLe B s
  | _ => True

/-- A node keeps the bound at its start, after its first step, and at its exit. -/
def NodeOk (B : Nat) (n : Frame.Run.Node) : Prop :=
  FLe B n.start.state ∧ HeadOk B n.head ∧ ExitOk B n.exit

/-- An event's visit (or, at a return boundary, its caller) keeps the bound. -/
def EventOk (B : Nat) : Frame.Run.Event → Prop
  | .visit v => NodeOk B v.node
  | .exit v => NodeOk B v.node

theorem node_ok (hB : B < 2 ^ 256) {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (h : FLe B r.state) : NodeOk B ⟨r, out, t⟩ := by
  refine ⟨h, ?_, run_fle hB t h⟩
  cases t with
  | halt => trivial
  | next hs rest => exact step_fle h hB hs
  | callDone hs he hr rest =>
    have hf : FLe B _ := step_fle h hB hs
    exact (resumeCaller_fle hf (done_fle hB hf he)).1 _ hr
  | callRan hs he child hr rest =>
    have hf : FLe B _ := step_fle h hB hs
    exact (resumeCaller_fle hf (settled_fle (run_fle hB child (run_start_fle hB hf he)))).1 _ hr
  | callDoneEnd => trivial
  | callRanEnd => trivial

/-- **Every event of a frame run keeps the bound**: every visit, kept or not, every return
boundary, children included. -/
theorem eventsFrom_ok (hB : B < 2 ^ 256) {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (path : List Nat) (kept fs : Bool) (enc : List CallContext)
    (c : Nat) (h : FLe B r.state) :
    ∀ ev ∈ Frame.Run.eventsFrom t path kept fs enc c, EventOk B ev := by
  have hn := node_ok hB t h
  intro ev hev
  match t with
  | .halt hs =>
    rw [Frame.Run.eventsFrom] at hev
    rcases List.mem_singleton.mp hev with rfl
    exact hn
  | .callDoneEnd hs he hr =>
    rw [Frame.Run.eventsFrom] at hev
    rcases List.mem_singleton.mp hev with rfl
    exact hn
  | .next hs rest =>
    rw [Frame.Run.eventsFrom] at hev
    rcases List.mem_cons.mp hev with rfl | hev
    · exact hn
    · exact eventsFrom_ok hB rest _ _ _ _ _ hn.2.1 ev hev
  | .callDone hs he hr rest =>
    rw [Frame.Run.eventsFrom] at hev
    rcases List.mem_cons.mp hev with rfl | hev
    · exact hn
    · exact eventsFrom_ok hB rest _ _ _ _ _ hn.2.1 ev hev
  | .callRan hs he child hr rest =>
    have hf : FLe B _ := step_fle h hB hs
    rw [Frame.Run.eventsFrom] at hev
    rcases List.mem_cons.mp hev with rfl | hev
    · exact hn
    rcases List.mem_append.mp hev with hev | hev
    · exact eventsFrom_ok hB child _ _ _ _ _ (run_start_fle hB hf he) ev hev
    rcases List.mem_cons.mp hev with rfl | hev
    · exact hn
    · exact eventsFrom_ok hB rest _ _ _ _ _ hn.2.1 ev hev
  | .callRanEnd hs he child hr =>
    have hf : FLe B _ := step_fle h hB hs
    rw [Frame.Run.eventsFrom] at hev
    rcases List.mem_cons.mp hev with rfl | hev
    · exact hn
    rcases List.mem_append.mp hev with hev | hev
    · exact eventsFrom_ok hB child _ _ _ _ _ (run_start_fle hB hf he) ev hev
    rcases List.mem_singleton.mp hev with rfl
    exact hn
termination_by sizeOf t

theorem events_ok (hB : B < 2 ^ 256) {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (h : FLe B r.state) :
    ∀ ev ∈ Frame.Run.events t, EventOk B ev :=
  eventsFrom_ok hB t _ _ _ _ _ h

end Walks

/-! ### The top-level message (forks without state gas) -/

section TopLevel

variable {B : Nat}

theorem totalEther_writeDelegation (s : Frame.State) (a t : Address) :
    totalEther (s.writeDelegation a t).world.state = totalEther s.world.state := by
  show totalEther ((s.world.state.setCode a _).incrementNonce a) = _
  rw [totalEther_incrementNonce, totalEther_setCode]

theorem authorizationStep_fle {auth : Authorization} {input input' : TopLevel.Input}
    {refund refund' : U256} (hi : FLe B input.checkpoint)
    (h : TopLevel.authorizationStep auth input refund = .ok (input', refund')) :
    FLe B input'.checkpoint := by
  unfold TopLevel.authorizationStep at h
  dsimp only at h
  cases c1 : (auth.chainId != input.message.context.block.chainId.toU256 && auth.chainId != 0)
  · rw [c1] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases c2 : auth.nonce = UInt64.max
    · simp only [c2, ↓reduceIte] at h
      cases h; exact hi
    · simp only [c2, ↓reduceIte] at h
      split at h
      · cases h; exact hi
      · cases h
      · rename_i authority _
        have ha : FLe B (input.checkpoint.addAccessedAddress authority) := hi
        split at h
        · cases h; exact ha
        · cases c3 : (((input.checkpoint.addAccessedAddress authority).world.state.get authority).nonce !=
            auth.nonce)
          · rw [c3] at h
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            cases h
            show totalEther ((input.checkpoint.addAccessedAddress authority).writeDelegation _ _).world.state ≤ B
            rw [totalEther_writeDelegation]; exact ha
          · rw [c3] at h
            simp only [↓reduceIte] at h
            cases h; exact ha
  · rw [c1] at h
    simp only [↓reduceIte] at h
    cases h; exact hi

theorem authorizationLoop_fle : ∀ (auths : List Authorization) {input input' : TopLevel.Input}
    {refund refund' : U256}, FLe B input.checkpoint →
    TopLevel.authorizationLoop auths input refund = .ok (input', refund') → FLe B input'.checkpoint
  | [], _, _, _, _, hi, h => by cases h; exact hi
  | auth :: rest, input, input', refund, refund', hi, h => by
    unfold TopLevel.authorizationLoop at h
    obtain ⟨⟨mid, r⟩, hm, h⟩ := Except.bind_eq_ok h
    exact authorizationLoop_fle rest (authorizationStep_fle hi hm) h

theorem applyAuthorizations_fle {input input' : TopLevel.Input} {refund : Nat}
    (hi : FLe B input.checkpoint) (h : TopLevel.applyAuthorizations input = .ok (input', refund)) :
    FLe B input'.checkpoint := by
  unfold TopLevel.applyAuthorizations at h
  split at h
  · cases h; exact hi
  · obtain ⟨⟨mid, r⟩, hm, h⟩ := Except.bind_eq_ok h
    have hmid := authorizationLoop_fle _ hi hm
    dsimp only at h
    split at h
    · cases h
    · cases h; exact hmid

/-- **Preparation keeps the bound** (no state gas): the authorization list writes codes and
nonces only. -/
theorem prepare_fle {input : TopLevel.Input} {m : Message} {cp : Frame.State} {refund : Nat}
    (hs : input.message.context.block.rules.stateGas = none) (hi : FLe B input.checkpoint)
    (h : TopLevel.prepare input = .ok (.frame m cp refund)) : FLe B cp := by
  have hp : TopLevel.prepare input = TopLevel.prepareWithoutStateGas input := by
    unfold TopLevel.prepare; rw [hs]
  rw [hp] at h
  unfold TopLevel.prepareWithoutStateGas at h
  split at h
  · cases c : accountHasCodeOrNonce input.checkpoint.world.state input.message.context.recipient
    · rw [c] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases h; exact hi
    · rw [c] at h
      simp only [↓reduceIte] at h
      cases h
  · cases ha : TopLevel.applyAuthorizations input with
    | error => rw [ha] at h; cases h
    | ok v =>
      rw [ha] at h
      obtain ⟨mid, r⟩ := v
      cases h
      have hm := applyAuthorizations_fle hi ha
      unfold TopLevel.resolveCodeDelegation
      dsimp only
      split
      · exact hm
      · exact hm

/-- What a top-level run keeps: its frame's checkpoint, its settled result, and its root's start. -/
def TopOk (B : Nat) : TopLevel.Result → Prop
  | .refused _ => True
  | .frame f _ result => FLe B f.checkpoint ∧ ResultFLe B result ∧
      ∀ root, f.topLevelExecution? = some root → FLe B root.running.state

theorem runTopWithRoot_ok {f : Frame} {result : Frame.Result} (hB : B < 2 ^ 256)
    (hf : FLe B f.checkpoint) (h : f.runTop = .ok result) :
    ResultFLe B result ∧ ∀ root, f.topLevelExecution? = some root → FLe B root.running.state := by
  have he := enterWith_fle hf hB f.checkpoint
  unfold Frame.runTop at h
  cases hent : enterWith f f.checkpoint with
  | done settled =>
    rw [hent] at h he
    dsimp only at h
    cases settled with
    | error => cases h
    | ok v =>
      cases h
      refine ⟨he, fun root hr => ?_⟩
      obtain ⟨running, entered, -⟩ := Frame.topLevelExecution?_eq_some hr
      rw [hent] at entered
      cases entered
  | run r =>
    rw [hent] at h he
    dsimp only at h
    cases hx : Frame.run r >>= settle f with
    | error => rw [hx] at h; cases h
    | ok v =>
      rw [hx] at h
      cases h
      refine ⟨?_, fun root hr => ?_⟩
      · cases hex : Frame.run r with
        | error => rw [hex] at hx; cases hx
        | ok ex =>
          rw [hex] at hx
          have hrun : ExitOk B (Frame.run r) := run_fle hB (Frame.Run.canonical r) he
          rw [hex] at hrun
          exact settle_fle hrun hx
      · obtain ⟨running, entered, rfl⟩ := Frame.topLevelExecution?_eq_some hr
        have same : Frame.Entry.run running = .run r := entered.symm.trans hent
        cases same
        exact he

/-- **A top-level message keeps the bound** (no state gas). -/
theorem topLevel_ok {input : TopLevel.Input} {run : TopLevel.Result} (hB : B < 2 ^ 256)
    (hs : input.message.context.block.rules.stateGas = none) (hi : FLe B input.checkpoint)
    (h : TopLevel.run input = .ok run) : TopOk B run := by
  unfold TopLevel.run at h
  obtain ⟨prepared, hp, h⟩ := Except.bind_eq_ok h
  cases prepared with
  | refused => cases h; trivial
  | frame m cp refund =>
    have hcp := prepare_fle hs hi hp
    simp only [TopLevel.Prepared.toPreparation, TopLevel.Preparation.run] at h
    cases ht : Frame.runTop ⟨m, cp⟩ with
    | error => rw [ht] at h; cases h
    | ok top =>
      rw [ht] at h
      cases h
      exact ⟨hcp, runTopWithRoot_ok hB hcp ht⟩

/-- The settled state of a top-level run keeps the bound. -/
theorem settlement_le {input : TopLevel.Input} {run : TopLevel.Result}
    (hi : FLe B input.checkpoint) (ho : TopOk B run) :
    totalEther (run.settlement input).state ≤ B := by
  cases run with
  | refused reason => cases reason <;> exact hi
  | frame f refund result =>
    obtain ⟨hf, hr, _⟩ := ho
    unfold TopLevel.Result.settlement
    cases hsg : input.message.context.block.rules.stateGas <;>
      (cases result <;> first | exact hr | exact hf)

end TopLevel

/-! ### Admission: what the fee debit covers (forks without state gas) -/

section Admission

private theorem mapError_ok {ε δ α : Type} {f : ε → δ} {x : Except ε α} {a : α}
    (h : x.mapError f = .ok a) : x = .ok a := by
  cases x with
  | error => cases h
  | ok => cases h; rfl

/-- Fact (b), its admission half: the calldata floor is within the gas limit. -/
theorem validate_floor_le {rules : ForkRules} {tx : Jaune.Transaction} {sender : Address}
    {ig floor : Nat} (hs : rules.stateGas = none)
    (h : validateTransaction rules tx sender = .ok (ig, floor)) : floor ≤ tx.gasLimit := by
  unfold validateTransaction at h
  rw [hs] at h
  dsimp only at h
  generalize Transaction.intrinsicGas rules tx sender = p at h
  obtain ⟨a, b⟩ := p
  dsimp only at h
  by_cases hc : max a b > tx.gasLimit
  · simp only [hc, ↓reduceIte] at h
    cases h
  · simp only [hc, ↓reduceIte] at h
    repeat' first
      | (cases h; done)
      | (split at h)
      | (obtain ⟨_, _, h⟩ := Except.bind_eq_ok h)
    all_goals (cases h; omega)

/-- The gas-fee check bounds the execution fee by the maximum fee it returns. -/
theorem gasFee_le {block : BlockContext} {tx : Jaune.Transaction} {price mgf : Nat}
    (h : checkTransactionGasFee block tx = .ok (price, mgf)) : tx.gasLimit * price ≤ mgf := by
  unfold checkTransactionGasFee at h
  have legacy : ∀ {b g gp : Nat}, checkTransactionLegacyGasFee b g gp = .ok (price, mgf) →
      g * price ≤ mgf := by
    intro b g gp hl
    unfold checkTransactionLegacyGasFee at hl
    dsimp only at hl
    split at hl
    · cases hl
    · split at hl
      · cases hl
      · cases hl; exact Nat.le_refl _
  have dynamic : ∀ {b g mp mf : Nat}, checkTransactionDynamicGasFee b g mp mf = .ok (price, mgf) →
      g * price ≤ mgf := by
    intro b g mp mf hd
    unfold checkTransactionDynamicGasFee at hd
    split at hd
    · cases hd
    · split at hd
      · cases hd
      · rename_i h1 h2
        dsimp only at hd
        split at hd
        · cases hd
        · cases hd
          apply Nat.mul_le_mul_left
          omega
  split at h
  · exact legacy h
  · exact legacy h
  · exact dynamic h
  · exact dynamic h
  · exact dynamic h

/-- The blob-data check adds the most the blob fee can be. -/
theorem blobData_le {block : BlockContext} {tx : Jaune.Transaction} {mgf mgf' : Nat}
    {hashes : List Hash32} (h : checkTransactionBlobData block tx mgf = .ok (mgf', hashes)) :
    mgf + (if tx.isEip4844 then calculateDataFee block.rules.blob block.excessBlobGas tx else 0) ≤
      mgf' := by
  unfold checkTransactionBlobData at h
  split at h
  · rename_i ht
    have he : tx.isEip4844 = true := by unfold Transaction.isEip4844; rw [ht]
    rw [he]
    simp only [↓reduceIte]
    dsimp only at h
    split at h
    · obtain ⟨_, h0, _⟩ := Except.bind_eq_ok h
      cases h0
    · obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
      split at h
      · cases h
      · split at h
        · cases h
        · cases h
          unfold calculateDataFee
          apply Nat.add_le_add_left
          apply Nat.mul_le_mul_left
          omega
  · rename_i ht
    have he : tx.isEip4844 = false := by
      unfold Transaction.isEip4844
      split
      · rename_i h4; exact absurd h4 (ht _ _ _ _ _ _ _)
      · rfl
    rw [he]
    cases h
    exact Nat.le_refl _

/-- The sender check: the balance covers the maximum fee. -/
theorem senderAccount_le {rules : ForkRules} {acct : Account} {tx : Jaune.Transaction} {mgf : Nat}
    (h : checkTransactionSenderAccountFor rules acct tx mgf = .ok ()) : mgf ≤ acct.balance.toNat := by
  unfold checkTransactionSenderAccountFor at h
  obtain ⟨_, h1, _⟩ := Except.bind_eq_ok h
  unfold checkTransactionSenderAccount at h1
  split at h1
  · cases h1
  · split at h1
    · cases h1
    · split at h1
      · cases h1
      · omega

/-- What admission establishes for the fee debit and the gas settlement. -/
structure AdmitFacts (block : BlockContext) (state : State) (tx : Jaune.Transaction)
    (a : Transaction.Admitted) : Prop where
  floor : a.calldataFloorGasCost ≤ tx.gasLimit
  fee : tx.gasLimit * a.effectiveGasPrice +
      (if tx.isEip4844 then calculateDataFee block.rules.blob block.excessBlobGas tx else 0) ≤
    bal state a.sender

theorem admit_facts {block : BlockContext} {state : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {a : Transaction.Admitted}
    (hs : block.rules.stateGas = none) (h : Transaction.admit block state bout tx index = .ok a) :
    AdmitFacts block state tx a := by
  unfold Transaction.admit at h
  obtain ⟨bout', _, h⟩ := Except.bind_eq_ok h
  obtain ⟨vs, _, h⟩ := Except.bind_eq_ok h
  obtain ⟨⟨ig, floor⟩, hv, h⟩ := Except.bind_eq_ok h
  dsimp only at h
  obtain ⟨⟨sender, price, hashes, blob⟩, hc, h⟩ := Except.bind_eq_ok h
  dsimp only at h
  cases h
  refine ⟨validate_floor_le hs (mapError_ok hv), ?_⟩
  unfold checkTransaction at hc
  obtain ⟨_, _, hc⟩ := Except.bind_eq_ok hc
  obtain ⟨_, _, hc⟩ := Except.bind_eq_ok hc
  obtain ⟨snd, _, hc⟩ := Except.bind_eq_ok hc
  dsimp only at hc
  obtain ⟨⟨p, m⟩, hfee, hc⟩ := Except.bind_eq_ok hc
  dsimp only at hc
  obtain ⟨⟨m', hs'⟩, hblob, hc⟩ := Except.bind_eq_ok hc
  dsimp only at hc
  obtain ⟨_, _, hc⟩ := Except.bind_eq_ok hc
  obtain ⟨_, _, hc⟩ := Except.bind_eq_ok hc
  obtain ⟨⟨⟩, hsend, hc⟩ := Except.bind_eq_ok hc
  cases hc
  have h1 := gasFee_le (mapError_ok hfee)
  have h2 := blobData_le (mapError_ok hblob)
  have h3 := senderAccount_le (mapError_ok hsend)
  show tx.gasLimit * price + _ ≤ (state.get sender).balance.toNat
  omega

end Admission

/-! ### Lemma T: one transaction (forks without state gas) -/

section Transaction

/-- The refund the sender is credited at settlement, as a natural number. -/
def refundOf (run : Transaction.Result) : Nat := run.gasSettlement.gasLeft * run.effectiveGasPrice

/-- The priority fee the coinbase is credited at settlement, as a natural number. -/
def tipOf (run : Transaction.Result) : Nat :=
  run.gasSettlement.gasUsed * (run.effectiveGasPrice - run.entry.message.context.block.baseFeePerGas)

/-- The state after the refund credit (`Transaction.settleRun`'s first credit). -/
def refundState (run : Transaction.Result) : State :=
  (run.messageResult.settlement run.entry).state.addBalance run.sender (refundOf run).toU256

/-- The state after the tip credit (`Transaction.settleRun`'s second credit). -/
def tipState (run : Transaction.Result) : State :=
  (refundState run).addBalance run.entry.message.context.block.coinbase (tipOf run).toU256

/-- **Lemma T's invariant for one transaction**, under the bound `B0 < 2^256` (the total of the
state it starts from): the world after the fee debit, every world of its message run (`TopOk`),
and the settled world are at most `B1`; `B1` plus the refund and the tip is at most `B0`; and the
transaction's final state is the sweep of the self-destruct settlement of the tip state. -/
structure TxBound (B0 : Nat) (run : Transaction.Result) : Prop where
  lt : B0 < 2 ^ 256
  orig : totalEther run.entry.message.context.tx.originalState = B0
  frames : ∃ B1, FLe B1 run.entry.checkpoint ∧ TopOk B1 run.messageResult ∧
    B1 + refundOf run + tipOf run ≤ B0
  final : run.state = sweepTouchedAccounts run.entry.message.context.block.rules
    (run.messageResult.settlement run.entry).touchedAccounts.toList
    (settleSelfDestructs run.entry.message.context.block.rules
      (run.messageResult.settlement run.entry).accountsToDelete.toList (tipState run))

theorem gas_settle_le {rules : ForkRules} (hs : rules.stateGas = none) {txGas floor gl sgl rc : Nat}
    {nsu : Int} (hf : floor ≤ txGas) :
    (settleTransactionGas rules txGas floor gl sgl rc nsu).gasLeft +
      (settleTransactionGas rules txGas floor gl sgl rc nsu).gasUsed = txGas := by
  unfold settleTransactionGas
  rw [hs]
  dsimp only
  generalize min ((txGas - gl) / rules.settlement.refundQuotient) rc = r
  omega

private theorem fee_cover {B1 B0 gl price base fee : Nat} (g : TransactionGasSettlement)
    (hg : g.gasLeft + g.gasUsed = gl) (hfee : gl * price ≤ fee) (hd : B1 + fee = B0) :
    B1 + g.gasLeft * price + g.gasUsed * (price - base) ≤ B0 := by
  have h1 : g.gasUsed * (price - base) ≤ g.gasUsed * price := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h2 : g.gasLeft * price + g.gasUsed * price = gl * price := by
    rw [← Nat.add_mul, hg]
  omega

/-- **Lemma T** (the transaction part). An accepted transaction on a fork without state gas,
from a state whose total is below `2^256`, satisfies `TxBound` with `B0` that total. -/
theorem transaction_bound {block : BlockContext} {state : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {run : Transaction.Result} {out : BlockOutput}
    (hs : block.rules.stateGas = none) (hB : totalEther state < 2 ^ 256)
    (h : Transaction.run block state bout tx index = .ok (run, out)) :
    TxBound (totalEther state) run := by
  unfold Transaction.run at h
  obtain ⟨admitted, ha, h⟩ := Except.bind_eq_ok h
  obtain ⟨prepared, hp, h⟩ := Except.bind_eq_ok h
  obtain ⟨message, hm, h⟩ := Except.bind_eq_ok h
  have facts := admit_facts hs ha
  have hstate := Transaction.settle_state admitted prepared tx index message h
  unfold Transaction.settle at h
  obtain ⟨refund, _, h⟩ := Except.bind_eq_ok h
  cases h
  unfold Transaction.prepare at hp
  obtain ⟨st1, hst1, hp⟩ := Except.bind_eq_ok hp
  cases hp
  -- the fee debit
  have hsub : (state.incrementNonce admitted.sender).subtractBalance admitted.sender
      (tx.gasLimit * admitted.effectiveGasPrice +
        (if tx.isEip4844 then calculateDataFee block.rules.blob block.excessBlobGas tx else 0)).toU256 =
      some st1 := by
    revert hst1
    cases hx : (state.incrementNonce admitted.sender).subtractBalance admitted.sender _ with
    | none => intro h; cases h
    | some w => intro h; cases h; rfl
  have hbal : bal state admitted.sender < 2 ^ 256 :=
    Nat.lt_of_le_of_lt (bal_le_totalEther _ _) hB
  have hFlt := facts.fee
  have hF : (tx.gasLimit * admitted.effectiveGasPrice +
      (if tx.isEip4844 then calculateDataFee block.rules.blob block.excessBlobGas tx else 0)).toU256.toNat =
      tx.gasLimit * admitted.effectiveGasPrice +
        (if tx.isEip4844 then calculateDataFee block.rules.blob block.excessBlobGas tx else 0) :=
    U256.toNat_toU256_of_lt (by omega)
  have hdebit := (totalEther_subtractBalance hsub).1
  rw [hF, totalEther_incrementNonce] at hdebit
  -- the gas settlement
  have hgas := fun gl sgl rc nsu =>
    gas_settle_le (txGas := tx.gasLimit) (gl := gl) (sgl := sgl) (rc := rc) (nsu := nsu) hs facts.floor
  refine ⟨hB, rfl, ⟨totalEther st1, le_refl _, ?_, ?_⟩, hstate⟩
  · exact topLevel_ok (by omega) hs (le_refl _) (mapError_ok hm)
  · unfold refundOf tipOf
    exact fee_cover _ (hgas _ _ _ _) (Nat.le_add_right _ _) hdebit

/-- A fold of total-lowering steps lowers the total, at every prefix. -/
theorem scanl_le {α : Type} (f : State → α → State) (hf : ∀ s a, totalEther (f s a) ≤ totalEther s) :
    ∀ (L : List α) (s t : State), t ∈ L.scanl f s → totalEther t ≤ totalEther s
  | [], s, t, ht => by
    rw [List.scanl_nil, List.mem_singleton] at ht
    rw [ht]
  | a :: L, s, t, ht => by
    rw [List.scanl_cons, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact le_refl _
    · exact (scanl_le f hf L (f s a) t ht).trans (hf s a)

theorem foldl_le {α : Type} (f : State → α → State) (hf : ∀ s a, totalEther (f s a) ≤ totalEther s) :
    ∀ (L : List α) (s : State), totalEther (L.foldl f s) ≤ totalEther s
  | [], _ => le_refl _
  | a :: L, s => (foldl_le f hf L (f s a)).trans (hf s a)

theorem totalEther_destroyAccount_le (s : State) (a : Address) :
    totalEther (destroyAccount s a) ≤ totalEther s := totalEther_erase_le s a

theorem totalEther_sweepStep_le (s : State) (a : Address) :
    totalEther (if accountExistsAndIsEmpty s a then destroyAccount s a else s) ≤ totalEther s := by
  split
  · exact totalEther_destroyAccount_le s a
  · exact le_refl _

theorem totalEther_settleSelfDestructs_le {rules : ForkRules} (hs : rules.stateGas = none)
    (L : List Address) (s : State) : totalEther (settleSelfDestructs rules L s) ≤ totalEther s := by
  unfold settleSelfDestructs
  rw [hs]
  exact foldl_le _ totalEther_destroyAccount_le L s

theorem totalEther_sweep_le (rules : ForkRules) (L : List Address) (s : State) :
    totalEther (sweepTouchedAccounts rules L s) ≤ totalEther s := by
  unfold sweepTouchedAccounts
  split
  · exact foldl_le _ totalEther_sweepStep_le L s
  · exact le_refl _

namespace TxBound

variable {B0 : Nat} {run : Transaction.Result}

/-- The settled world of the message is at most `B0` less the refund and the tip. -/
theorem settled (hb : TxBound B0 run) :
    totalEther (run.messageResult.settlement run.entry).state + refundOf run + tipOf run ≤ B0 := by
  obtain ⟨B1, h1, h2, h3⟩ := hb.frames
  have := settlement_le h1 h2
  omega

/-- **The refund credit is exact and the total stays at most `B0`.** -/
theorem refund (hb : TxBound B0 run) :
    totalEther (refundState run) = totalEther (run.messageResult.settlement run.entry).state + refundOf run ∧
      bal (refundState run) run.sender =
        bal (run.messageResult.settlement run.entry).state run.sender + refundOf run := by
  have hs := hb.settled
  have hlt := hb.lt
  have hv : (refundOf run).toU256.toNat = refundOf run := U256.toNat_toU256_of_lt (by omega)
  have := totalEther_addBalance_of_lt (w := (run.messageResult.settlement run.entry).state)
    (a := run.sender) (v := (refundOf run).toU256) (by omega)
  rw [hv] at this
  exact this

/-- **The tip credit is exact and the total stays at most `B0`.** -/
theorem tip (hb : TxBound B0 run) :
    totalEther (tipState run) = totalEther (refundState run) + tipOf run ∧
      bal (tipState run) run.entry.message.context.block.coinbase =
        bal (refundState run) run.entry.message.context.block.coinbase + tipOf run := by
  have hs := hb.settled
  have hlt := hb.lt
  have hr := hb.refund.1
  have hv : (tipOf run).toU256.toNat = tipOf run := U256.toNat_toU256_of_lt (by omega)
  have := totalEther_addBalance_of_lt (w := refundState run)
    (a := run.entry.message.context.block.coinbase) (v := (tipOf run).toU256) (by omega)
  rw [hv] at this
  exact this

theorem refund_le (hb : TxBound B0 run) : totalEther (refundState run) ≤ B0 := by
  have := hb.settled; have := hb.refund.1; omega

theorem tip_le (hb : TxBound B0 run) : totalEther (tipState run) ≤ B0 := by
  have := hb.settled; have := hb.refund.1; have := hb.tip.1; omega

/-- **Lemma T, its conclusion**: the transaction ends at most where it began. -/
theorem final_le (hb : TxBound B0 run)
    (hs : run.entry.message.context.block.rules.stateGas = none) : totalEther run.state ≤ B0 := by
  rw [hb.final]
  exact (totalEther_sweep_le _ _ _).trans
    ((totalEther_settleSelfDestructs_le hs _ _).trans hb.tip_le)

end TxBound

end Transaction

/-! ### System and request calls -/

section System

/-- A system call's run keeps the total of the state it starts on (`TopLevel.systemInput`
carries no value; its frames are ordinary frame runs). -/
theorem systemRun_bound {block : BlockContext} {state : State} {target : Address} {code : ByteArray}
    {data : Bytes} {sr : SystemCall.Result} (hs : block.rules.stateGas = none)
    (hB : totalEther state < 2 ^ 256)
    (h : SystemCall.run block state target code data = .ok sr) :
    totalEther sr.input.checkpoint.world.state = totalEther state ∧
      TopOk (totalEther state) sr.messageResult := by
  unfold SystemCall.run at h
  obtain ⟨run, hr, h⟩ := Except.bind_eq_ok h
  obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
  cases h
  exact ⟨rfl, topLevel_ok hB hs (le_refl _) hr⟩

theorem checkedSystemRun_ok {block : BlockContext} {state : State} {target : Address} {data : Bytes}
    {sr : SystemCall.Result} (h : SystemCall.runChecked block state target data = .ok sr) :
    SystemCall.run block state target (state.getCode target) data = .ok sr := by
  unfold SystemCall.runChecked at h
  dsimp only at h
  split at h
  · obtain ⟨_, h0, _⟩ := Except.bind_eq_ok h
    cases h0
  · obtain ⟨run, hr, h⟩ := Except.bind_eq_ok h
    have hrun := mapError_ok hr
    split at h
    · cases h
    · cases h; exact hrun

end System

/-! ### Lemma W: the withdrawal fold -/

section Withdrawals

theorem withdrawal_amount_toNat (wd : Withdrawal) (h : wd.amount.toNat * 10 ^ 9 < 2 ^ 256) :
    (wd.amount * (10 ^ 9 : Nat).toU256).toNat = wd.amount.toNat * 10 ^ 9 := by
  rw [U256.toNat_mul, U256.toNat_toU256_of_lt (by decide), Nat.lowBits]
  exact Nat.mod_eq_of_lt h

/-- **Lemma W.** If the total plus the withdrawals, as naturals, is below `2^256`, every credit
of the fold is exact, and every state of the fold has total exactly the start's plus the
withdrawals credited so far. -/
theorem withdrawals_exact : ∀ (ws : List Withdrawal) (σ : State),
    totalEther σ + withdrawalTotal ws < 2 ^ 256 →
    totalEther (processWithdrawalsState σ ws) = totalEther σ + withdrawalTotal ws ∧
      ∀ t ∈ (ws.scanl withdrawalStep σ), totalEther t ≤ totalEther σ + withdrawalTotal ws
  | [], σ, _ => by
    refine ⟨?_, ?_⟩
    · show totalEther σ = totalEther σ + 0; rfl
    · intro t ht
      rw [List.scanl_nil, List.mem_singleton] at ht
      rw [ht]; exact Nat.le_add_right _ _
  | wd :: ws, σ, h => by
    have hw : withdrawalTotal (wd :: ws) = wd.amount.toNat * 10 ^ 9 + withdrawalTotal ws := by
      unfold withdrawalTotal; rw [List.map_cons, List.sum_cons]
    rw [hw] at h ⊢
    have hv := withdrawal_amount_toNat wd (by omega)
    have hstep := (totalEther_addBalance_of_lt (w := σ) (a := wd.address)
      (v := wd.amount * (10 ^ 9 : Nat).toU256) (by omega)).1
    rw [hv] at hstep
    have ih := withdrawals_exact ws (withdrawalStep σ wd) (by
      show totalEther (σ.addBalance _ _) + _ < _
      omega)
    have hst : totalEther (withdrawalStep σ wd) = totalEther σ + wd.amount.toNat * 10 ^ 9 := hstep
    refine ⟨?_, ?_⟩
    · show totalEther (processWithdrawalsState (withdrawalStep σ wd) ws) = _
      rw [ih.1, hst, Nat.add_assoc]
    · intro t ht
      rw [List.scanl_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact Nat.le_add_right _ _
      · have := ih.2 t ht; omega

/-- Every withdrawal credit of the fold is exact. -/
theorem withdrawal_credit_exact (σ : State) (wd : Withdrawal)
    (h : totalEther σ + wd.amount.toNat * 10 ^ 9 < 2 ^ 256) :
    bal (withdrawalStep σ wd) wd.address = bal σ wd.address + wd.amount.toNat * 10 ^ 9 := by
  have hv := withdrawal_amount_toNat wd (by omega)
  have := (totalEther_addBalance_of_lt (w := σ) (a := wd.address)
      (v := wd.amount * (10 ^ 9 : Nat).toU256) (by omega)).2
  rw [hv] at this
  exact this

end Withdrawals

/-! ### Lemma B: a block's operations -/

section Block

/-- What one accepted operation record establishes, from the state it started on. -/
def RecValid (block : BlockContext) (σ : State) : Body.OperationResult → Prop
  | .systemCall _ addr sr => ∃ code data, SystemCall.run block σ addr code data = .ok sr
  | .requestCall _ _ addr sr => SystemCall.runChecked block σ addr [] = .ok sr
  | .transaction run => ∃ bout tx index out, Transaction.run block σ bout tx index = .ok (run, out)
  | .rewards .. => False
  | _ => True

/-- The withdrawals a record credits, as naturals. -/
def recW : Body.OperationResult → Nat
  | .withdrawals _ ws => withdrawalTotal ws
  | _ => 0

/-- The withdrawals an operation credits, as naturals. -/
def opW : BodyOperation → Nat
  | .withdrawals ws _ => withdrawalTotal ws
  | _ => 0

/-- An operation that is not a proof-of-work reward. -/
def NotReward : BodyOperation → Prop
  | .rewards .. => False
  | _ => True

theorem stepRun_facts {block : BlockContext} {p next : Body.InterimResult} {op : BodyOperation}
    {rec : Body.OperationResult} (hop : NotReward op)
    (h : Body.stepRecorded block p op = .ok (rec, next)) :
    RecValid block p.state rec ∧ next.state = opAfter p.state rec ∧ recW rec = opW op := by
  cases op with
  | systemCall address data index =>
    unfold Body.stepRecorded Body.stepWith at h
    obtain ⟨d, _, h⟩ := Except.bind_eq_ok h
    obtain ⟨m, hm, h⟩ := Except.bind_eq_ok h
    cases h
    exact ⟨⟨_, _, mapError_ok hm⟩, rfl, rfl⟩
  | transaction tx index =>
    unfold Body.stepRecorded Body.stepWith at h
    obtain ⟨⟨run, bout⟩, hr, h⟩ := Except.bind_eq_ok h
    cases h
    exact ⟨⟨_, _, _, _, hr⟩, rfl, rfl⟩
  | withdrawals ws index =>
    unfold Body.stepRecorded Body.stepWith at h
    cases h
    exact ⟨trivial, rfl, rfl⟩
  | depositRequests =>
    unfold Body.stepRecorded Body.stepWith at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h
    exact ⟨trivial, rfl, rfl⟩
  | requestCall type address index =>
    unfold Body.stepRecorded Body.stepWith at h
    obtain ⟨m, hm, h⟩ := Except.bind_eq_ok h
    cases h
    exact ⟨hm, rfl, rfl⟩
  | rewards => exact absurd hop id
  | buildAccessList =>
    unfold Body.stepRecorded Body.stepWith at h
    cases h
    exact ⟨trivial, rfl, rfl⟩
  | checkAccessListLimit =>
    unfold Body.stepRecorded Body.stepWith at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h
    exact ⟨trivial, rfl, rfl⟩

/-- The records of a body run, threaded from the state each starts on. -/
def Threaded (block : BlockContext) : State → List Body.OperationResult → State → Prop
  | σ, [], τ => τ = σ
  | σ, r :: rs, τ => RecValid block σ r ∧ Threaded block (opAfter σ r) rs τ

theorem bodyRun_threaded {block : BlockContext} :
    ∀ (ops : List BodyOperation) (p : Body.InterimResult) (records : List Body.OperationResult)
      (final : Body.InterimResult), (∀ op ∈ ops, NotReward op) →
      Body.runRecorded block p ops = .ok ⟨records, final⟩ →
        Threaded block p.state records final.state ∧ (records.map recW).sum = (ops.map opW).sum
  | [], p, records, final, _, h => by
    cases h; exact ⟨rfl, rfl⟩
  | op :: ops, p, records, final, hops, h => by
    unfold Body.runRecorded at h
    obtain ⟨⟨rec, next⟩, hs, h⟩ := Except.bind_eq_ok h
    obtain ⟨⟨recs, fin⟩, hr, h⟩ := Except.bind_eq_ok h
    cases h
    obtain ⟨hv, hn, hw⟩ := stepRun_facts (hops op List.mem_cons_self) hs
    obtain ⟨ht, hsum⟩ :=
      bodyRun_threaded ops next recs fin (fun o ho => hops o (List.mem_cons_of_mem _ ho)) hr
    refine ⟨⟨hv, ?_⟩, ?_⟩
    · rw [← hn]; exact ht
    · rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, hw, hsum]

end Block


/-! ### The bound at every point of a history (`History.points`) -/

section Points

variable {B : Nat}

theorem exitWorld_le {out : Except Fault Frame.Exit} {w : World} (ho : ExitOk B out)
    (hw : totalEther w.state ≤ B) : totalEther ((exitWorld? out).getD w).state ≤ B := by
  cases out with
  | error => exact hw
  | ok e => cases e <;> exact ho

theorem head_callRanEnd_exit {n : Frame.Run.Node} {f : Frame} {cr : Frame.Running}
    {raw out : Except Fault Frame.Exit} (h : n.head = .callRanEnd f cr raw out) : out = n.exit := by
  obtain ⟨r, e, t⟩ := n
  cases t <;> (unfold Frame.Run.Node.head at h; cases h)
  rfl

theorem eventPoint_le {b : Nat} {commits : Bool} {outer : List (List Address)} {e : Frame.Run.Event}
    (he : EventOk B e) : totalEther (eventPoint b commits outer e).1.world.state ≤ B := by
  cases e with
  | visit v => exact he.1
  | exit caller =>
    obtain ⟨hs, hh, hx⟩ := he
    unfold eventPoint
    dsimp only
    split
    · rename_i heq
      rw [heq] at hh
      exact hh
    · rename_i heq
      rw [← head_callRanEnd_exit heq] at hx
      exact exitWorld_le hx hs
    · exact hs

theorem eventPoints_le {b : Nat} {commits : Bool} :
    ∀ (evs : List Frame.Run.Event) (outer : List (List Address)), (∀ e ∈ evs, EventOk B e) →
      ∀ pt ∈ eventPoints b commits outer evs, totalEther pt.world.state ≤ B
  | [], _, _, pt, hpt => by cases hpt
  | e :: es, outer, he, pt, hpt => by
    unfold eventPoints at hpt
    rcases List.mem_cons.mp hpt with rfl | hpt
    · exact eventPoint_le (he e List.mem_cons_self)
    · exact eventPoints_le es _ (fun e' h' => he e' (List.mem_cons_of_mem _ h')) pt hpt

theorem rootPoints_le (hB : B < 2 ^ 256) {b : Nat} (root : TopLevel.Execution)
    (hf : FLe B root.frame.checkpoint) (hr : FLe B root.running.state) :
    ∀ pt ∈ rootPoints b root, totalEther pt.world.state ≤ B := by
  intro pt hpt
  unfold rootPoints at hpt
  rcases List.mem_append.mp hpt with hpt | hpt
  · exact eventPoints_le _ _ (events_ok hB root.run hr) pt hpt
  · have hx : ExitOk B (Frame.run root.running) := run_fle hB root.run hr
    rcases List.mem_cons.mp hpt with rfl | hpt
    · exact exitWorld_le hx hr
    rcases List.mem_singleton.mp hpt with rfl
    show totalEther (settledWorld root).state ≤ B
    unfold settledWorld TopLevel.Execution.settled
    split
    · rename_i heq
      change Frame.run root.running >>= settle root.frame = _ at heq
      cases hex : Frame.run root.running with
      | error => rw [hex] at heq; cases heq
      | ok ex =>
        rw [hex] at hx heq
        exact settle_fle hx heq
    · exact hf

theorem topPoints_le (hB : B < 2 ^ 256) {b : Nat} {run : TopLevel.Result} (ho : TopOk B run) :
    ∀ pt ∈ topPoints b run, totalEther pt.world.state ≤ B := by
  intro pt hpt
  cases run with
  | refused => cases hpt
  | frame f refund result =>
    obtain ⟨hf, hres, hroot⟩ := ho
    unfold topPoints at hpt
    rcases List.mem_cons.mp hpt with rfl | hpt
    · exact hf
    revert hpt
    cases hr : f.topLevelExecution? with
    | some root =>
      intro hpt
      have hstart := hroot root hr
      obtain ⟨running, entered, rfl⟩ := Frame.topLevelExecution?_eq_some hr
      exact rootPoints_le hB _ hf hstart pt hpt
    | none =>
      intro hpt
      rcases List.mem_singleton.mp hpt with rfl
      show totalEther (resultWorld f result).state ≤ B
      revert hres
      cases result <;> intro hres <;> first | exact hres | exact hf

theorem selfDestructStep_le {rules : ForkRules} (hs : rules.stateGas = none) (s : State) (a : Address) :
    totalEther (selfDestructStep rules s a) ≤ totalEther s := by
  unfold selfDestructStep
  rw [hs]
  exact totalEther_destroyAccount_le s a

theorem sweepStep_le (rules : ForkRules) (s : State) (a : Address) :
    totalEther (sweepStep rules s a) ≤ totalEther s := by
  unfold sweepStep
  split
  · exact totalEther_sweepStep_le s a
  · exact le_refl _

theorem getLast_getD_le {L : List State} {d : State} {C : Nat} (hd : totalEther d ≤ C)
    (hL : ∀ t ∈ L, totalEther t ≤ C) : totalEther (L.getLast?.getD d) ≤ C := by
  cases h : L.getLast? with
  | none => exact hd
  | some t => exact hL t (List.mem_of_getLast? h)

/-- **Every point of a transaction is at most `B0`.** -/
theorem txPoints_le {B0 : Nat} {b : Nat} {run : Transaction.Result} (hb : TxBound B0 run)
    (hs : run.entry.message.context.block.rules.stateGas = none) :
    ∀ pt ∈ txPoints b run, totalEther pt.world.state ≤ B0 := by
  obtain ⟨B1, h1, h2, h3⟩ := hb.frames
  have hlt := hb.lt
  have hB1 : B1 < 2 ^ 256 := by omega
  have hs2 : totalEther (tipState run) ≤ B0 := hb.tip_le
  have hdest : ∀ t ∈ (run.messageResult.settlement run.entry).accountsToDelete.toList.scanl
      (selfDestructStep run.entry.message.context.block.rules) (tipState run), totalEther t ≤ B0 :=
    fun t ht => (scanl_le _ (selfDestructStep_le hs) _ _ t ht).trans hs2
  have hs3 := getLast_getD_le hs2 hdest
  have hswept : ∀ t ∈ (run.messageResult.settlement run.entry).touchedAccounts.toList.scanl
      (sweepStep run.entry.message.context.block.rules)
      (((run.messageResult.settlement run.entry).accountsToDelete.toList.scanl
        (selfDestructStep run.entry.message.context.block.rules) (tipState run)).getLast?.getD
          (tipState run)), totalEther t ≤ B0 :=
    fun t ht => (scanl_le _ (sweepStep_le _) _ _ t ht).trans hs3
  intro pt hpt
  unfold txPoints at hpt
  dsimp only at hpt
  rcases List.mem_cons.mp hpt with rfl | hpt
  · exact le_of_eq hb.orig
  rcases List.mem_cons.mp hpt with rfl | hpt
  · exact h1.trans (by omega)
  rcases List.mem_append.mp hpt with hpt | hpt
  rcases List.mem_append.mp hpt with hpt | hpt
  rcases List.mem_append.mp hpt with hpt | hpt
  · exact (topPoints_le hB1 h2 pt hpt).trans (by omega)
  · rcases List.mem_cons.mp hpt with rfl | hpt
    · exact hb.refund_le
    rcases List.mem_singleton.mp hpt with rfl
    exact hs2
  · obtain ⟨⟨t, i⟩, hm, rfl⟩ := List.mem_map.mp hpt
    exact hdest t (List.mem_of_mem_tail (List.mem_zipIdx_iff_getElem?.mp hm |> fun h =>
      List.mem_of_getElem? h))
  · obtain ⟨t, hm, rfl⟩ := List.mem_map.mp hpt
    exact hswept t (List.mem_of_mem_tail hm)

theorem transaction_block {block : BlockContext} {state : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {run : Transaction.Result} {out : BlockOutput}
    (h : Transaction.run block state bout tx index = .ok (run, out)) :
    run.entry.message.context.block = block := by
  unfold Transaction.run at h
  obtain ⟨admitted, _, h⟩ := Except.bind_eq_ok h
  obtain ⟨prepared, hp, h⟩ := Except.bind_eq_ok h
  obtain ⟨message, _, h⟩ := Except.bind_eq_ok h
  unfold Transaction.settle at h
  obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
  cases h
  unfold Transaction.prepare at hp
  obtain ⟨_, _, hp⟩ := Except.bind_eq_ok hp
  cases hp
  rfl

theorem sysPoints_le {b : Nat} {sr : SystemCall.Result} {σ : State} (hB : totalEther σ < 2 ^ 256)
    (hc : totalEther sr.input.checkpoint.world.state = totalEther σ)
    (ho : TopOk (totalEther σ) sr.messageResult) :
    (∀ pt ∈ sysPoints b sr, totalEther pt.world.state ≤ totalEther σ) ∧
      totalEther sr.settlement.state ≤ totalEther σ := by
  refine ⟨?_, settlement_le (le_of_eq hc) ho⟩
  intro pt hpt
  unfold sysPoints at hpt
  rcases List.mem_cons.mp hpt with rfl | hpt
  · exact le_of_eq hc
  · exact topPoints_le hB ho pt hpt

/-- **One operation of a block**: every point is at most `C`, and the operation ends at most at
its start plus the withdrawals it credits. -/
theorem recPoints_le {block : BlockContext} {b : Nat} {σ : State} {r : Body.OperationResult} {C : Nat}
    (hv : RecValid block σ r) (hs : block.rules.stateGas = none)
    (hC : totalEther σ + recW r ≤ C) (hM : C < 2 ^ 256) :
    (∀ pt ∈ opPoints b σ r, totalEther pt.world.state ≤ C) ∧
      totalEther (opAfter σ r) ≤ totalEther σ + recW r := by
  have hσ : totalEther σ < 2 ^ 256 := by omega
  cases r with
  | systemCall i addr sr =>
    obtain ⟨code, data, h⟩ := hv
    obtain ⟨hc, ho⟩ := systemRun_bound hs hσ h
    obtain ⟨hp, ha⟩ := sysPoints_le (b := b) hσ hc ho
    exact ⟨fun pt hpt => (hp pt hpt).trans (by omega), ha.trans (Nat.le_add_right _ _)⟩
  | requestCall i ty addr sr =>
    obtain ⟨hc, ho⟩ := systemRun_bound hs hσ (checkedSystemRun_ok hv)
    obtain ⟨hp, ha⟩ := sysPoints_le (b := b) hσ hc ho
    exact ⟨fun pt hpt => (hp pt hpt).trans (by omega), ha.trans (Nat.le_add_right _ _)⟩
  | transaction run =>
    obtain ⟨bout, tx, index, out, h⟩ := hv
    have hb := transaction_bound hs hσ h
    have hs' : run.entry.message.context.block.rules.stateGas = none := by
      rw [transaction_block h]; exact hs
    exact ⟨fun pt hpt => (txPoints_le hb hs' pt hpt).trans (by omega),
      (hb.final_le hs').trans (Nat.le_add_right _ _)⟩
  | withdrawals i ws =>
    have hr : recW (.withdrawals i ws) = withdrawalTotal ws := rfl
    rw [hr] at hC ⊢
    have hw := withdrawals_exact ws σ (by omega)
    refine ⟨?_, le_of_eq hw.1⟩
    intro pt hpt
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hpt
    exact (hw.2 t (List.mem_of_mem_tail ht)).trans hC
  | rewards => exact absurd hv id
  | depositRequests => exact ⟨(fun _ h => by cases h), Nat.le_add_right _ _⟩
  | buildAccessList => exact ⟨(fun _ h => by cases h), Nat.le_add_right _ _⟩
  | checkAccessListLimit => exact ⟨(fun _ h => by cases h), Nat.le_add_right _ _⟩

/-- **Lemma B, over a block's operation records**: from a state `σ`, with `C` at least `σ`'s
total plus the withdrawals the records credit and below `2^256`, every point is at most `C` and
the block ends at most at `σ`'s total plus those withdrawals. -/
theorem opsPoints_le {block : BlockContext} {b : Nat} (hs : block.rules.stateGas = none) :
    ∀ (rs : List Body.OperationResult) (σ τ : State) (C : Nat), Threaded block σ rs τ →
      totalEther σ + (rs.map recW).sum ≤ C → C < 2 ^ 256 →
      (∀ pt ∈ opsPoints b σ rs, totalEther pt.world.state ≤ C) ∧
        totalEther τ ≤ totalEther σ + (rs.map recW).sum
  | [], σ, τ, C, ht, _, _ => by
    refine ⟨(fun _ h => by cases h), ?_⟩
    have ht' : τ = σ := ht
    rw [ht']; exact Nat.le_add_right _ _
  | r :: rs, σ, τ, C, ht, hC, hM => by
    obtain ⟨hv, ht⟩ := ht
    rw [List.map_cons, List.sum_cons] at hC ⊢
    obtain ⟨hp, ha⟩ := recPoints_le (b := b) hv hs (by omega) hM
    obtain ⟨hp', ha'⟩ := opsPoints_le hs rs (opAfter σ r) τ C ht (by omega) hM
    refine ⟨?_, by omega⟩
    intro pt hpt
    unfold opsPoints at hpt
    rcases List.mem_append.mp hpt with hpt | hpt
    · exact hp pt hpt
    · exact hp' pt hpt

private theorem sum_map_opW_eq_zero {L : List BodyOperation} (h : ∀ op ∈ L, opW op = 0) :
    (L.map opW).sum = 0 := by
  induction L with
  | nil => rfl
  | cons op L ih =>
    rw [List.map_cons, List.sum_cons, h op List.mem_cons_self,
      ih (fun o ho => h o (List.mem_cons_of_mem _ ho))]

/-- A block's operations, without proof-of-work: no reward, and at most the block's withdrawals. -/
theorem operations_facts {block : BlockContext} (hpow : block.rules.proofOfWork = none)
    (decoded : List Jaune.Transaction) (ommers : List Header) (wds : List Withdrawal) :
    (∀ op ∈ Body.operations block decoded ommers wds, NotReward op) ∧
      ((Body.operations block decoded ommers wds).map opW).sum ≤ withdrawalTotal wds := by
  have hpre : ∀ op ∈ Body.preExecutionOperations block, NotReward op ∧ opW op = 0 := by
    intro op hop
    unfold Body.preExecutionOperations at hop
    dsimp only at hop
    rcases List.mem_append.mp hop with hop | hop <;>
      (split at hop
       · rcases List.mem_singleton.mp hop with rfl; exact ⟨trivial, rfl⟩
       · cases hop)
  have htx : ∀ op ∈ Body.transactionOperations decoded, NotReward op ∧ opW op = 0 := by
    intro op hop
    unfold Body.transactionOperations at hop
    obtain ⟨⟨i, tx⟩, _, rfl⟩ := List.mem_map.mp hop
    exact ⟨trivial, rfl⟩
  have hreq : ∀ op ∈ Body.requestOperations block (decoded.length + 1),
      NotReward op ∧ opW op = 0 := by
    intro op hop
    unfold Body.requestOperations at hop
    split at hop
    · rcases List.mem_cons.mp hop with rfl | hop
      · exact ⟨trivial, rfl⟩
      · obtain ⟨⟨k, a⟩, _, rfl⟩ := List.mem_map.mp hop
        exact ⟨trivial, rfl⟩
    · cases hop
  have hfin : ∀ op ∈ Body.finalOperations block ommers, NotReward op ∧ opW op = 0 := by
    intro op hop
    unfold Body.finalOperations at hop
    rw [hpow] at hop
    rcases List.mem_append.mp hop with hop | hop
    · cases hop
    · rcases List.mem_cons.mp hop with rfl | hop
      · exact ⟨trivial, rfl⟩
      rcases List.mem_singleton.mp hop with rfl
      exact ⟨trivial, rfl⟩
  have hwd : ∀ op ∈ Body.withdrawalOperations block (decoded.length + 1) wds, NotReward op := by
    intro op hop
    unfold Body.withdrawalOperations at hop
    split at hop
    · rcases List.mem_singleton.mp hop with rfl; trivial
    · cases hop
  have hwsum : ((Body.withdrawalOperations block (decoded.length + 1) wds).map opW).sum ≤
      withdrawalTotal wds := by
    unfold Body.withdrawalOperations
    split
    · show withdrawalTotal wds + 0 ≤ _; exact le_refl _
    · exact Nat.zero_le _
  unfold Body.operations Body.postExecutionOperations
  refine ⟨?_, ?_⟩
  · intro op hop
    rcases List.mem_append.mp hop with hop | hop
    rcases List.mem_append.mp hop with hop | hop
    · exact (hpre op hop).1
    · exact (htx op hop).1
    rcases List.mem_append.mp hop with hop | hop
    · exact hwd op hop
    rcases List.mem_append.mp hop with hop | hop
    · exact (hreq op hop).1
    · exact (hfin op hop).1
  · rw [List.map_append, List.map_append, List.map_append, List.map_append, List.sum_append,
      List.sum_append, List.sum_append, List.sum_append,
      sum_map_opW_eq_zero (fun o h => (hpre o h).2), sum_map_opW_eq_zero (fun o h => (htx o h).2),
      sum_map_opW_eq_zero (fun o h => (hreq o h).2), sum_map_opW_eq_zero (fun o h => (hfin o h).2)]
    omega

/-- **Lemma B, for an accepted block** without state gas or proof-of-work rewards: if the parent's total
plus the block's withdrawals is below `2^256`, every point of the block's operations is at most
that sum, and so is the block's post-state. -/
theorem blockRun_bound {cfg : ChainConfig} (r : Block.Run cfg) (i : Nat)
    (hf : r.fork.ruleSet.stateGas = none ∧ r.fork.ruleSet.proofOfWork = none)
    (hW : totalEther r.parent.state + withdrawalTotal r.block.withdrawals < 2 ^ 256) :
    (∀ pt ∈ opsPoints i r.parent.state r.body.operationResults,
        totalEther pt.world.state ≤ totalEther r.parent.state + withdrawalTotal r.block.withdrawals) ∧
      totalEther r.post.state ≤ totalEther r.parent.state + withdrawalTotal r.block.withdrawals := by
  have executed := r.run_eq
  have finalState := r.post_state
  obtain ⟨hs, hpow⟩ := hf
  unfold Block.runBodyRecorded at executed
  obtain ⟨decoded, _, executed⟩ := Except.bind_eq_ok executed
  obtain ⟨⟨ops, final⟩, hr, executed⟩ := Except.bind_eq_ok executed
  rw [← Except.ok.inj executed] at finalState ⊢
  obtain ⟨hnr, hsum⟩ := operations_facts (block := initBlockContext r.fork r.parent r.block.header) hpow
    decoded r.block.ommers r.block.withdrawals
  obtain ⟨ht, hrec⟩ := bodyRun_threaded _ _ _ _ hnr hr
  have hle : totalEther r.parent.state + (ops.map recW).sum ≤
      totalEther r.parent.state + withdrawalTotal r.block.withdrawals := by omega
  obtain ⟨hp, ha⟩ := opsPoints_le (block := initBlockContext r.fork r.parent r.block.header) (b := i) hs
    ops r.parent.state final.state _ ht hle hW
  refine ⟨hp, ?_⟩
  rw [← finalState]
  exact ha.trans hle

end Points


/-! ### The corollary over a history -/

section HistoryBound

theorem eventPoint_block {b : Nat} {commits : Bool} {outer : List (List Address)}
    (e : Frame.Run.Event) : (eventPoint b commits outer e).1.block = b := by
  cases e with
  | visit v => rfl
  | exit caller =>
    unfold eventPoint
    dsimp only
    split <;> rfl

theorem eventPoints_block {b : Nat} {commits : Bool} :
    ∀ (evs : List Frame.Run.Event) (outer : List (List Address)),
      ∀ pt ∈ eventPoints b commits outer evs, pt.block = b
  | [], _, pt, hpt => by cases hpt
  | e :: es, outer, pt, hpt => by
    unfold eventPoints at hpt
    rcases List.mem_cons.mp hpt with rfl | hpt
    · exact eventPoint_block e
    · exact eventPoints_block es _ pt hpt

theorem rootPoints_block {b : Nat} (root : TopLevel.Execution) : ∀ pt ∈ rootPoints b root, pt.block = b := by
  intro pt hpt
  unfold rootPoints at hpt
  rcases List.mem_append.mp hpt with hpt | hpt
  · exact eventPoints_block _ _ pt hpt
  · rcases List.mem_cons.mp hpt with rfl | hpt
    · rfl
    rcases List.mem_singleton.mp hpt with rfl
    rfl

theorem topPoints_block {b : Nat} (run : TopLevel.Result) : ∀ pt ∈ topPoints b run, pt.block = b := by
  intro pt hpt
  cases run with
  | refused => cases hpt
  | frame f refund result =>
    unfold topPoints at hpt
    rcases List.mem_cons.mp hpt with rfl | hpt
    · rfl
    revert hpt
    cases f.topLevelExecution? with
    | some r => exact rootPoints_block _ pt
    | none => intro hpt; rcases List.mem_singleton.mp hpt with rfl; rfl

theorem txPoints_block {b : Nat} (run : Transaction.Result) : ∀ pt ∈ txPoints b run, pt.block = b := by
  intro pt hpt
  unfold txPoints at hpt
  dsimp only at hpt
  rcases List.mem_cons.mp hpt with rfl | hpt
  · rfl
  rcases List.mem_cons.mp hpt with rfl | hpt
  · rfl
  rcases List.mem_append.mp hpt with hpt | hpt
  rcases List.mem_append.mp hpt with hpt | hpt
  rcases List.mem_append.mp hpt with hpt | hpt
  · exact topPoints_block _ pt hpt
  · rcases List.mem_cons.mp hpt with rfl | hpt
    · rfl
    rcases List.mem_singleton.mp hpt with rfl
    rfl
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hpt; rfl
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hpt; rfl

theorem opsPoints_block {b : Nat} :
    ∀ (rs : List Body.OperationResult) (σ : State), ∀ pt ∈ opsPoints b σ rs, pt.block = b
  | [], _, pt, hpt => by cases hpt
  | r :: rs, σ, pt, hpt => by
    unfold opsPoints at hpt
    rcases List.mem_append.mp hpt with hpt | hpt
    · cases r with
      | systemCall _ _ sr =>
        unfold opPoints sysPoints at hpt
        rcases List.mem_cons.mp hpt with rfl | hpt
        · rfl
        · exact topPoints_block _ pt hpt
      | requestCall _ _ _ sr =>
        unfold opPoints sysPoints at hpt
        rcases List.mem_cons.mp hpt with rfl | hpt
        · rfl
        · exact topPoints_block _ pt hpt
      | transaction run => exact txPoints_block run pt hpt
      | withdrawals _ ws =>
        unfold opPoints at hpt
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hpt; rfl
      | rewards =>
        unfold opPoints at hpt
        rcases List.mem_singleton.mp hpt with rfl; rfl
      | depositRequests => cases hpt
      | buildAccessList => cases hpt
      | checkAccessListLimit => cases hpt
    · exact opsPoints_block rs _ pt hpt

/-- The points of the blocks from index `k` on, in order, have nondecreasing block numbers, all at
least `k`: the points of block `i` all carry `i`, its tip carries `i + 1`. -/
theorem runs_flatMap_block {cfg : ChainConfig} (rs : List (Block.Run cfg)) :
    ∀ k : Nat,
      ((rs.zipIdx k).flatMap fun (r, i) =>
          opsPoints i r.parent.state r.body.operationResults ++ [tipPoint (i + 1) r.post.state]).Pairwise
        (fun a b => a.block ≤ b.block) ∧
      ∀ pt ∈ (rs.zipIdx k).flatMap (fun (r, i) =>
          opsPoints i r.parent.state r.body.operationResults ++ [tipPoint (i + 1) r.post.state]), k ≤ pt.block := by
  induction rs with
  | nil => intro k; exact ⟨List.Pairwise.nil, fun pt h => by cases h⟩
  | cons r rs ih =>
    intro k
    obtain ⟨ihp, ihb⟩ := ih (k + 1)
    rw [List.zipIdx_cons, List.flatMap_cons]
    have hseg : ∀ pt ∈ opsPoints k r.parent.state r.body.operationResults ++ [tipPoint (k + 1) r.post.state],
        k ≤ pt.block ∧ pt.block ≤ k + 1 := by
      intro pt hpt
      rcases List.mem_append.mp hpt with hpt | hpt
      · rw [opsPoints_block _ _ pt hpt]; exact ⟨Nat.le_refl k, Nat.le_succ k⟩
      · rcases List.mem_singleton.mp hpt with rfl
        exact ⟨Nat.le_succ k, Nat.le_refl _⟩
    refine ⟨List.pairwise_append.mpr ⟨?_, ihp, ?_⟩, ?_⟩
    · refine List.pairwise_append.mpr ⟨?_, List.pairwise_singleton _ _, ?_⟩
      · exact List.pairwise_of_forall_mem_list fun a ha b hb => by
          rw [opsPoints_block _ _ a ha, opsPoints_block _ _ b hb]
      · intro a ha b hb
        rcases List.mem_singleton.mp hb with rfl
        rw [opsPoints_block _ _ a ha]
        exact Nat.le_succ k
    · intro a ha b hb
      exact Nat.le_trans (hseg a ha).2 (ihb b hb)
    · intro pt hpt
      rcases List.mem_append.mp hpt with hpt | hpt
      · exact (hseg pt hpt).1
      · exact Nat.le_trans (Nat.le_succ k) (ihb pt hpt)

end HistoryBound

end Blanc.Chain

namespace Jaune

open Blanc.Chain

/-- **The points of a history are in block order**: their block numbers never decrease. -/
theorem History.points_pairwise_block (hist : History) :
    hist.points.Pairwise (fun a b => a.block ≤ b.block) := by
  unfold History.points
  refine List.Pairwise.cons (fun b hb => ?_) (runs_flatMap_block hist.runs 0).1
  exact Nat.zero_le _

/-- **An earlier place of a history is in an earlier or the same block** (the lemma that lets
`History.totalEther_lt` apply from `p ≤ q`). -/
theorem History.block_mono (hist : History) {p q : hist.Place} (h : p ≤ q) :
    (hist.pt p).block ≤ (hist.pt q).block := by
  rcases Nat.lt_or_ge p.val q.val with hlt | hge
  · exact List.pairwise_iff_getElem.mp hist.points_pairwise_block p.val q.val p.isLt q.isLt hlt
  · have : p = q := Fin.ext (Nat.le_antisymm h hge)
    rw [this]

/-- **The corollary for `v4_solvent_ether`.** Under the per-block ether premise from `p` on,
the total ether is below `2^256` at every place `q` of a block from `p`'s on: every point of the
block's execution (a point that is not a tip, in block `(hist.pt p).block` or later) and every tip
after such a block. So every balance there is below `2^256` with room for the block's credits:
a value transfer (`totalEther_move`, `totalEther_transfer`), a self-destruct's credit after its
debit (`totalEther_move`), the refund and the tip (`TxBound.refund`, `TxBound.tip`) and each
withdrawal (`withdrawal_credit_exact`) add exactly as natural numbers. -/
theorem History.totalEther_lt (hist : History) (hcov : hist.ForksSatisfy (fun f => f.ruleSet.stateGas = none ∧ f.ruleSet.proofOfWork = none)) (p : hist.Place)
    (h : hist.EtherBelowFrom p) (q : hist.Place)
    (hq : ((hist.pt q).tip = false ∧ (hist.pt p).block ≤ (hist.pt q).block) ∨
      (hist.pt p).block < (hist.pt q).block) :
    totalEther (hist.world q).state < 2 ^ 256 := by
  have hmem : hist.pt q ∈ hist.points := List.get_mem _ _
  unfold History.world
  revert hq hmem
  generalize hist.pt q = pt
  intro hq hmem
  unfold History.points at hmem
  rcases List.mem_cons.mp hmem with rfl | hmem
  · exfalso
    rcases hq with ⟨ht, _⟩ | hl
    · cases ht
    · exact Nat.not_lt_zero _ hl
  obtain ⟨⟨r, i⟩, hki, hpt⟩ := List.mem_flatMap.mp hmem
  have hget := List.mem_zipIdx_iff_getElem?.mp hki
  have hi : i < hist.runs.length := (List.getElem?_eq_some_iff.mp hget).1
  have hr : hist.runs[i] = r := (List.getElem?_eq_some_iff.mp hget).2
  have hf := hcov r (List.mem_of_getElem? hget)
  rcases List.mem_append.mp hpt with hpt | hpt
  · have hb : pt.block = i := opsPoints_block _ _ pt hpt
    have hpi : (hist.pt p).block ≤ i := by
      rcases hq with ⟨_, hl⟩ | hl <;> omega
    have hW := h i hi hpi
    rw [hr] at hW
    exact Nat.lt_of_le_of_lt ((blockRun_bound r i hf hW).1 pt hpt) hW
  · rcases List.mem_singleton.mp hpt with rfl
    have hpi : (hist.pt p).block ≤ i := by
      rcases hq with ⟨ht, _⟩ | hl
      · cases ht
      · exact Nat.le_of_lt_succ hl
    have hW := h i hi hpi
    rw [hr] at hW
    exact Nat.lt_of_le_of_lt (blockRun_bound r i hf hW).2 hW

/-- **The ether corollary from `p ≤ q`**: under the per-block ether premise from `p` on, the total
ether at every place `q` at or after `p` is below `2^256`, unless `q` is a tip in the block of
`p` itself (that tip is `p`'s own; see `History.totalEther_lt`). -/
theorem History.totalEther_lt_of_le (hist : History) (hcov : hist.ForksSatisfy (fun f => f.ruleSet.stateGas = none ∧ f.ruleSet.proofOfWork = none)) {p q : hist.Place}
    (h : hist.EtherBelowFrom p)
    (hpq : p ≤ q) (hq : (hist.pt q).tip = false ∨ (hist.pt p).block < (hist.pt q).block) :
    totalEther (hist.world q).state < 2 ^ 256 :=
  History.totalEther_lt hist hcov p h q (by
    rcases hq with ht | hl
    · exact Or.inl ⟨ht, hist.block_mono hpq⟩
    · exact Or.inr hl)

/-- Every balance at such a place is at most the total, hence below `2^256` with the total. -/
theorem History.bal_le_total (hist : History) (q : hist.Place) (a : Address) :
    bal (hist.world q).state a ≤ totalEther (hist.world q).state := bal_le_totalEther _ _

end Jaune

namespace Blanc.Chain

open Jaune

/-- **A value transfer's credit is exact** when the world's total is below `2^256` and the value
moves between distinct accounts (`Message.transfer` at a frame's entry). -/
theorem transfer_credit_exact {m : Message} {w w' : World} (h : m.transfer w = .ok w')
    (hB : totalEther w.state < 2 ^ 256) (hmove : m.transfersValue = true ∧ m.context.value ≠ 0)
    (hne : m.context.caller ≠ m.context.recipient) :
    bal w'.state m.context.recipient = bal w.state m.context.recipient + m.context.value.toNat := by
  unfold Message.transfer at h
  rw [ite_eq_left_of_eq_true _ _ (eq_true hmove)] at h
  split at h
  · cases h
  · rename_i w1 h1
    cases h
    unfold World.subtractBalance at h1
    cases hs : w.state.subtractBalance m.context.caller m.context.value with
    | none => rw [hs] at h1; cases h1
    | some st =>
      rw [hs] at h1
      cases h1
      have hm := (totalEther_move (b := m.context.recipient) hs hB).2
      have hr : bal st m.context.recipient = bal w.state m.context.recipient := by
        unfold State.subtractBalance at hs
        split at hs
        · cases hs
        · cases hs
          exact congrArg (fun ac => ac.balance.toNat)
            (writeAccount_get_ne w.state .erase _ (Ne.symm hne))
      show bal (st.addBalance _ _) _ = _
      rw [hm, hr]

end Blanc.Chain

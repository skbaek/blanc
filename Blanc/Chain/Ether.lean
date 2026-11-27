import Blanc.Uniswap.V4.History
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Blanc.V4

open Jaune

/-- The ether in existence in a state, as a natural number: the sum of every account's balance.
(Jaune has no total-ether notion.) -/
def totalEther (s : State) : Nat := s.foldl (fun acc _ a => acc + a.balance.toNat) 0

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
    Walk (FLe B) (FLe B) (f.run x) := by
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
    (op : Jaune.PlainOp) : Walk (FLe B) (FLe B) (PlainOp.runCore pc ctx s op) :=
  Family.run_fle (PlainOp.family op) (x := ⟨pc, ctx, s⟩) h

theorem JumpOp.runCore_fle (pc : Nat) (ctx : CallContext) {s : Frame.State} (h : FLe B s)
    (op : Jaune.JumpOp) :
    Walk (FLe B) (fun p => FLe B p.2) (JumpOp.runCore pc ctx s op) := by
  cases op <;> simp only [JumpOp.runCore] <;> fle_walk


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
    (hB : B < 2 ^ 256) : ExitFLe B (HaltOp.run ctx s .selfdestruct) := by
  cases hs : ctx.block.rules.stateGas with
  | none =>
    simp only [HaltOp.run, hs]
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
    simp only [HaltOp.run, hs]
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
    (op : Jaune.HaltOp) {e : Frame.Exit} (h : HaltOp.run ctx s op = .ok e) : FLe B e.state := by
  suffices hp : ExitFLe B (HaltOp.run ctx s op) by rw [h] at hp; exact hp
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
    unfold JumpOp.run at hs
    split at hs
    · rename_i p he; rw [he] at hj; cases hs; cases p; exact hj
    · rename_i pc s he; rw [he] at hj; cases hs; exact hj
  · rename_i op _
    cases he : HaltOp.run r.context r.state op with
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

/-! ### The ether premise -/

/-- The ether a list of validator withdrawals pays out, each amount times `10^9`, as naturals. -/
def withdrawalTotal (ws : List Withdrawal) : Nat := (ws.map fun wd => wd.amount.toNat * 10 ^ 9).sum

/-- **The ether premise, per block** (the user, 2026-11-28, item A): at every block from the one
`p` lies in on, the ether in existence at its start (its parent tip), together with the validator
withdrawals the block pays out, added as natural numbers, is below `2^256` wei. -/
def History.EtherBelowFrom (tr : History) (p : tr.Place) : Prop :=
  ∀ (i : Nat) (h : i < tr.blocks.length), (tr.pt p).block ≤ i →
    totalEther (tr.blocks[i].parent.state) + withdrawalTotal tr.blocks[i].block.withdrawals < 2 ^ 256

end Blanc.V4

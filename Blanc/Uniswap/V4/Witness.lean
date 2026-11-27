import Blanc.Uniswap.V4.History

/-!
# The rooting premise is satisfiable on the real starting state (finding B)

The review found that the first landing's root asked every storage key, as a natural number, to
read as the owner's slot or zero, and so, at the key `2^256` (which reads slot 0), that the owner
be zero: no place of mainnet's history was rooted and every statement was vacuous there. The
witness S1 asks for had been argued, not executed.

Here it is executed. `createdHistory` is a history (Jaune's `KeptHistory.refl`, under mainnet's
chain configuration) whose only place is a tip whose world holds the manager's account as
mainnet's creation leaves it: the deployed runtime (`managerCode`), slot 0 holding mainnet's owner
`0x1a9c8182c09f50c8318d769245bea52c32be35bc` and nothing else, and no transient storage.
`createdHistory_rooted` proves that place rooted; `rooted_not_imp_owner_zero` is the check the
review names, in its negative form: the premise does not imply that slot 0 reads zero.

The creation frame's end on mainnet is a different place (a return boundary inside the factory's
transaction); that it is rooted is the creation lemma's, not this module's. What this module shows
is that the premise's storage and code clauses, read at every one of the `2^256` slots, are met by
mainnet's own post-creation account, and that the point clauses are met by a quiet point.
-/

namespace Blanc.V4

open Jaune Blanc.Chain

/-- Mainnet's owner of the manager (the constructor's argument word, `w1b/manager-creation.md`). -/
def mainnetOwner : Address := 0x1a9c8182c09f50c8318d769245bea52c32be35bc

/-- The manager's storage after its creation: the owner at slot 0, nothing else. -/
def createdStorage : Storage := (Std.TreeMap.empty : Std.TreeMap U256 U256 compare).insert 0 mainnetOwner.toU256

/-- The manager's account after its creation (nonce 1, no ether). -/
def createdAccount : Account := ⟨1, 0, createdStorage, managerCode⟩

/-- A state holding the manager's account as its creation leaves it, and nothing else. -/
def createdState : State := (Std.TreeMap.empty : State).insert manager createdAccount

/-- A chain at that state. -/
def createdChain : BlockChain := ⟨[], createdState, 1⟩

/-- The history of no blocks from that chain, under mainnet's configuration. -/
def createdHistory : History where
  cfg := mainnetChainConfig
  start := createdChain
  blocks := []
  now := createdChain
  kept := .refl
  covered := by simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true]

/-- Its one place, the tip. -/
def createdPlace : createdHistory.Place := ⟨0, by simp only [History.points, List.length_cons,
  List.length_flatMap, List.length_append, List.length_nil, zero_add, lt_add_iff_pos_left,
  add_pos_iff, zero_lt_one, or_true]⟩

theorem createdHistory_world : createdHistory.world createdPlace = stateWorld createdState := rfl

theorem createdHistory_pt : createdHistory.pt createdPlace = tipPoint 0 createdState := rfl

theorem createdState_get : createdState.get manager = createdAccount := by
  simp only [State.get, createdState, Std.TreeMap.empty_eq_emptyc, Std.TreeMap.getD_insert_self]

theorem createdStorage_get (k : Nat) (hk : k < 2 ^ 256) :
    (createdStorage.get k.toU256).toNat = if k = 0 then mainnetOwner.toU256.toNat else 0 := by
  unfold createdStorage Storage.get
  rw [Std.TreeMap.getD_insert]
  by_cases h0 : k = 0
  · subst h0
    have : (Nat.toU256 0) = 0 := U256.toNat_inj _ _ (by rw [U256.toNat_toU256_of_lt (by norm_num only)]; rfl)
    simp only [this, Std.compare_self, ↓reduceIte]
  · have hne : (0 : U256) ≠ k.toU256 := by
      intro e
      have := congrArg U256.toNat e
      rw [U256.toNat_toU256_of_lt hk] at this
      exact h0 (by rw [← this]; rfl)
    have hc : compare (0 : U256) k.toU256 ≠ .eq := fun e => hne (Std.LawfulEqCmp.eq_of_compare e)
    simp only [hc, ↓reduceIte, h0, Std.TreeMap.empty_eq_emptyc, Std.TreeMap.getD_emptyc]
    rfl

/-- **The witness**: the tip of `createdHistory` is rooted. -/
theorem createdHistory_rooted : Rooted manager managerCode OwnerOnly createdHistory createdPlace := by
  refine ⟨⟨?_, fun k hk => ?_, fun k _ => ?_⟩, ?_, ?_, ?_⟩
  · rw [createdHistory_world]
    show (createdState.get manager).code = managerCode
    rw [createdState_get]; rfl
  · rw [createdHistory_world]
    unfold OwnerOnly ownerSlot sload
    show k = 0 ∨ ((createdState.get manager).storage.get k.toU256).toNat = 0
    rw [createdState_get]
    by_cases h0 : k = 0
    · exact Or.inl h0
    · refine Or.inr ?_
      rw [show createdAccount.storage = createdStorage from rfl, createdStorage_get k hk]
      simp only [h0, ↓reduceIte]
  · rw [createdHistory_world]
    show (((Std.TreeMap.empty : TransientStorage).getD manager Storage.empty).get k.toU256).toNat = 0
    rw [Std.TreeMap.getD_of_isEmpty (by rfl)]
    show ((Std.TreeMap.empty : Std.TreeMap U256 U256 compare).getD k.toU256 0).toNat = 0
    rw [Std.TreeMap.getD_of_isEmpty (by rfl)]
    rfl
  · rfl
  · intro ctx h; simp only [createdHistory_pt, tipPoint, List.not_mem_nil] at h
  · simp only [createdHistory_pt, tipPoint, List.not_mem_nil, not_false_eq_true]

/-- The owner word is not zero. -/
theorem mainnetOwner_ne_zero : mainnetOwner.toU256.toNat ≠ 0 := by decide

/-- **The review's check, negative form**: the rooting premise does not imply that the manager's
slot 0 reads zero (so it admits mainnet's owner). -/
theorem rooted_not_imp_owner_zero :
    ¬ ∀ (tr : History) (p : tr.Place), Rooted manager managerCode OwnerOnly tr p →
      sload manager (tr.world p) 0 = 0 := by
  intro h
  have h0 := h createdHistory createdPlace createdHistory_rooted
  have := createdStorage_get 0 (by norm_num only)
  rw [createdHistory_world] at h0
  unfold sload at h0
  rw [show (stateWorld createdState).state = createdState from rfl, createdState_get] at h0
  rw [show createdAccount.storage = createdStorage from rfl, this] at h0
  exact mainnetOwner_ne_zero h0

/-- The witness place is also observed (a tip) and the manager locked there, so the place a
solvency statement reads at can be the root itself. -/
theorem createdPlace_observed : createdHistory.Observed createdPlace := Or.inl rfl

theorem createdPlace_locked : Locked (createdHistory.world createdPlace) :=
  createdHistory_rooted.1.2.2 _ (by unfold unlockedSlot stringSlot; exact Nat.mod_lt _ (by norm_num only))

end Blanc.V4

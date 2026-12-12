import Blanc.Composition.Uniswap.V4.Usdc.V2AuthorizationKeys
import Blanc.Composition.Uniswap.V4.Usdc.V2RoleFrame

/-! # Separation of USDC authorization writes

One hash covers balances and permit nonces. Two hashes cover allowances and
replay markers. For a nested key both preimages must occur in the frame.
Each result uses separation for just the word it watches. -/

namespace Blanc.V4.Usdc.Authorization

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.Lift.Keys Blanc.V4.Headline

variable {F x : Frame.Run.Node} {act : Action} {codes : UsdcCodes} {v : UsdcVersion} {fork : Fork}

def Path (F x : Frame.Run.Node) (act : Action) : Prop :=
  ∃ key : U256, ∃ base : Nat, base < 2 ^ 256 ∧
    (mapPre key.toBytes base, 0) ∈ usdcFrameRefs F ∧
    (SStoreKey x).toNat = hashSlot (mapPre key.toBytes base) 0 ∧
    ((act = .pay ∧ base = 9) ∨ (act = .grant ∧ base = 17) ∨
      ∃ owner : U256, ∃ root : Nat, (root = 16 ∨ (act = .grant ∧ root = 10)) ∧
        (mapPre owner.toBytes root, 0) ∈ usdcFrameRefs F ∧
        base = hashSlot (mapPre owner.toBytes root) 0)

theorem path (asUsdc : RunsAs usdc F.start.context = true) (check : Accepted F (accepts act) x) :
    Path F x act := by
  obtain ⟨shape, ok, hit⟩ := check
  unfold accepts at ok
  split at ok
  · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    obtain ⟨⟨rfl, rfl⟩, root⟩ := ok
    simp only [SVal.Matches, U256.add_zero] at hit
    obtain ⟨key, slot, _, ⟨owner, base, _, fixed, inner, address⟩, outer, store⟩ := hit
    subst slot
    obtain ⟨_, seen, eq⟩ := frameMapping asUsdc outer store
    refine ⟨key, _, U256.toNat_lt _, seen, eq, .inr (.inr ⟨owner, base.toNat, ?_, ?_, ?_⟩)⟩
    · rcases root with rfl | ⟨kind, rfl⟩
      · exact .inl (by rw [fixed]; rfl)
      · exact .inr ⟨kind, by rw [fixed]; rfl⟩
    · unfold mapPre wordOf
      rw [toU256_toNat]
      exact frameHashSeen asUsdc inner
    · rw [hashSlot_zero]
      unfold mapPre wordOf
      rw [toU256_toNat]
      rfl
  · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    obtain ⟨rfl, kind⟩ := ok
    simp only [SVal.Matches, U256.add_zero] at hit
    obtain ⟨key, base, _, fixed, seen, store⟩ := hit
    obtain ⟨_, used, eq⟩ := frameMapping asUsdc seen store
    refine ⟨key, base.toNat, U256.toNat_lt _, used, eq, ?_⟩
    rcases kind with ⟨pay, rfl⟩ | ⟨grant, rfl⟩
    · exact .inl ⟨pay, by rw [fixed]; rfl⟩
    · exact .inr (.inl ⟨grant, by rw [fixed]; rfl⟩)
  · cases ok

theorem Path.supply {refs : List (Bytes × Nat)} (store : Path F x act)
    (apart : UsdcFrameApart F refs) : 11 ≠ (SStoreKey x).toNat := by
  obtain ⟨_, _, _, seen, eq, _⟩ := store
  rw [eq]
  exact Ne.symm (apart.2 _ (List.mem_append_left _ seen) 11 (by decide))

theorem Path.balance {a : Address} (store : Path F x act) (noPay : act ≠ .pay)
    (apart : UsdcFrameApart F [(mapPre (addrWord a) 9, 0)]) :
    hashSlot (mapPre (addrWord a) 9) 0 ≠ (SStoreKey x).toNat := by
  obtain ⟨key, base, small, seen, eq, kind⟩ := store
  intro same
  have pre : mapPre (addrWord a) 9 = mapPre key.toBytes base :=
    congrArg Prod.fst (apart.1 _ (List.mem_append_right _ List.mem_cons_self)
      _ (List.mem_append_left _ seen) (same.trans eq))
  have nine : 9 = base := Blanc.V4.Proof.mapPre_base_eq (addrWord_length a)
    (U256.length_toBytes key) (by decide) small pre
  rcases kind with ⟨pay, _⟩ | ⟨_, other⟩ | ⟨_, _, _, inner, slot⟩
  · exact noPay pay
  · omega
  · exact apart.2 _ (List.mem_append_left _ inner) 9 (by decide) (nine.trans slot).symm

theorem Path.allowance {a b : Address} (store : Path F x act) (noGrant : act ≠ .grant)
    (apart : UsdcFrameApart F [(mapPre (addrWord a) 10, 0), (usdcAllowancePre a b, 0)]) :
    hashSlot (usdcAllowancePre a b) 0 ≠ (SStoreKey x).toNat := by
  obtain ⟨key, base, small, seen, eq, kind⟩ := store
  intro same
  have pre : usdcAllowancePre a b = mapPre key.toBytes base :=
    congrArg Prod.fst (apart.1 _ (List.mem_append_right _ (List.Mem.tail _ (List.mem_singleton_self _)))
      _ (List.mem_append_left _ seen) (same.trans eq))
  have nested : hashSlot (mapPre (addrWord a) 10) 0 = base :=
    Blanc.V4.Proof.mapPre_base_eq (addrWord_length b)
      (U256.length_toBytes key) (Nat.mod_lt _ (by decide)) small pre
  rcases kind with ⟨_, plain⟩ | ⟨grant, _⟩ | ⟨owner, root, type, inner, slot⟩
  · exact apart.2 _ (List.mem_append_right _ List.mem_cons_self) 9 (by decide) (nested.trans plain)
  · exact noGrant grant
  · rcases type with rfl | ⟨grant, _⟩
    · have keys : mapPre (addrWord a) 10 = mapPre owner.toBytes 16 :=
        congrArg Prod.fst (apart.1 _ (List.mem_append_right _ List.mem_cons_self)
          _ (List.mem_append_left _ inner) (nested.trans slot))
      exact (show 10 ≠ (16 : Nat) by decide) (Blanc.V4.Proof.mapPre_base_eq
        (addrWord_length a) (U256.length_toBytes owner) (by decide) (by decide) keys)
    · exact noGrant grant

theorem Guard.paths (checked : Guard F v act) (frame : UsdcRuns codes v fork F) :
    SpineSStoreP F (fun x => Path F x act) :=
  fun x mem st => path frame.runsAs (checked.writes x mem st)

end Blanc.V4.Usdc.Authorization

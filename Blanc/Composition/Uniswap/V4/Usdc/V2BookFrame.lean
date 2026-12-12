import Blanc.Composition.Uniswap.V4.Usdc.V2BookKeys

/-! # Classifying USDC ledger writes from hashed keys

For every single mapping the base is a plain slot. The inner hash of a
watched allowance is separate from every such slot, including the balance
base used by the packed blacklist. -/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.Lift.Keys Blanc.V4.Headline

variable {F x : Frame.Run.Node} {codes : UsdcCodes} {fork : Fork} {v : UsdcVersion}

theorem NestedWrites.kinds (writes : NestedWrites F) (frame : UsdcRuns codes v fork F) :
    SpineSStoreP F (UsdcStoreKind F) := by
  intro x mem st
  obtain ⟨shape, ok, hit⟩ := writes x mem st
  unfold nestedKey at ok
  split at ok
  · cases beq_iff_eq.mp ok
    rw [SVal.Matches] at hit
    obtain ⟨key, base, _, _, seen, store⟩ := hit
    rw [U256.add_zero] at store
    exact (frameMapping frame.runsAs seen store).1
  · cases ok

private theorem singleStore (asUsdc : RunsAs usdc F.start.context = true)
    (accepted : Accepted F singleKey x) :
    UsdcStoreKind F x ∧ ∀ a b : Address,
      UsdcFrameApart F [(mapPre (addrWord a) 10, 0), (usdcAllowancePre a b, 0)] →
      hashSlot (usdcAllowancePre a b) 0 ≠ (SStoreKey x).toNat := by
  obtain ⟨shape, ok, hit⟩ := accepted
  unfold singleKey at ok
  split at ok
  · rename_i k
    change SStoreKey x = k at hit
    simp only [Bool.or_eq_true, beq_iff_eq] at ok
    have small : (SStoreKey x).toNat < usdcPlainSlots := by
      rw [hit]
      unfold usdcPlainSlots
      omega
    refine ⟨.plain small ?_ ?_, fun a b apart => apart.2 _
      (List.mem_append_right _ (List.Mem.tail _ (List.mem_singleton_self _))) _ small⟩
    · rw [hit]
      intro eq
      omega
    · simp only [hit, usdcStringSlots, List.mem_cons, List.not_mem_nil, or_false]
      intro mem
      omega
  · rename_i _ base _
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    obtain ⟨rfl, small⟩ := ok
    rw [SVal.Matches] at hit
    obtain ⟨key, slot, _, fixed, seen, store⟩ := hit
    change slot = base at fixed
    subst slot
    rw [U256.add_zero] at store
    obtain ⟨kind, used, address⟩ := frameMapping asUsdc seen store
    refine ⟨kind, ?_⟩
    intro a b apart eq
    have pre : usdcAllowancePre a b = mapPre key.toBytes base.toNat :=
      congrArg Prod.fst (apart.1 _
        (List.mem_append_right _ (List.Mem.tail _ (List.mem_singleton_self _)))
        _ (List.mem_append_left _ used) (eq.trans address))
    exact apart.2 _ (List.mem_append_right _ List.mem_cons_self) _ small
      (Blanc.V4.Proof.mapPre_base_eq (addrWord_length b) (U256.length_toBytes key)
        (Nat.mod_lt _ (by decide)) (lt_trans small (by decide)) pre)
  · cases ok

theorem SingleFrame.kinds (single : SingleFrame F) (frame : UsdcRuns codes v fork F) :
    SpineSStoreP F (UsdcStoreKind F) :=
  fun x mem st => (singleStore frame.runsAs (single.writes x mem st)).1

theorem SingleFrame.allowance (single : SingleFrame F) (frame : UsdcFrame codes v fork F)
    {w : World} (exit : exitWorld? F.exit = some w) {a b : Address}
    (apart : UsdcFrameApart F [(mapPre (addrWord a) 10, 0), (usdcAllowancePre a b, 0)]) :
    usdcBook.allowance w a b = usdcBook.allowance F.start.state.world a b := by
  refine localKeeps frame single.internal exit (hashSlot (usdcAllowancePre a b) 0) ?_
  intro x mem st eq
  apply (singleStore frame.runsAs (single.writes x mem st)).2 a b apart
  rw [eq, U256.toNat_toU256_of_lt (show hashSlot (usdcAllowancePre a b) 0 < 2 ^ 256 from
    Nat.mod_lt _ (by decide))]

end Blanc.V4.Usdc

import Blanc.Composition.Uniswap.V4.Usdc.AllowanceStore
import Blanc.Composition.Uniswap.V4.Usdc.V2ApprovalKeys

/-! # USDC direct approval frames

The checker's distinguished word is the caller. Both the inner and outer
hash inputs are witnessed before the store. No assumption on the allowance
value or a particular arithmetic return is needed. -/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.Lift.Keys Blanc.V4.Headline
open Blanc.Lift.UniswapV4.PoolManager (mask160 mask160_and_toAddress_toU256)

variable {F x : Frame.Run.Node} {codes : UsdcCodes} {fork : Fork} {v : UsdcVersion}
  {w : World}

/-- Each store uses an allowance key under the same owner. -/
def AllowanceWrites (F : Frame.Run.Node) (owner : Address) : Prop :=
  SpineSStoreP F fun x => ∃ spender, AllowancePath F owner spender ∧
    (SStoreKey x).toNat = hashSlot (usdcAllowancePre owner spender) 0

private theorem approvalPath (asUsdc : RunsAs usdc F.start.context = true)
    (accepted : AcceptedAt F.start.context.caller.toU256 F directApprovalKey x) :
    ∃ spender, AllowancePath F F.start.context.caller spender ∧
      (SStoreKey x).toNat = hashSlot (usdcAllowancePre F.start.context.caller spender) 0 := by
  obtain ⟨shape, ok, hit⟩ := accepted
  unfold directApprovalKey at ok
  split at ok
  · simp only [Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := ok
    simp only [SVal.Matches, U256.add_zero] at hit
    obtain ⟨sp, slot, ⟨raw, _, spEq⟩, ⟨ow, base, ⟨who, caller, owEq⟩,
      baseEq, inner, innerKey⟩, outer, store⟩ := hit
    subst who base sp ow slot
    rw [show Nat.toU256 (2 ^ 160 - 1) = mask160 from rfl, mask160_and_toAddress_toU256,
      toAddress_toU256] at inner
    have innerSeen : (mapPre (addrWord F.start.context.caller) 10, 0) ∈ usdcFrameRefs F :=
      frameHashSeen asUsdc inner
    have pre : usdcAllowancePre F.start.context.caller raw.toAddress =
        (raw &&& mask160).toBytes ++
        (keccakTwoWords (F.start.context.caller.toU256 &&& mask160) 10).toBytes := by
      rw [mask160_and_toAddress_toU256, mask160_and_toAddress_toU256, toAddress_toU256,
        usdcAllowancePre, hashSlot_zero]
      unfold mapPre wordOf keccakN
      rw [toU256_toNat]
      rfl
    refine ⟨raw.toAddress, ⟨innerSeen, frameHashSeen asUsdc ?_⟩, ?_⟩
    · rw [pre]
      exact outer
    · rw [store, hashSlot_zero, pre]
      rfl
  · cases ok

theorem DirectApproval.owner (approval : DirectApproval F) (frame : UsdcRuns codes v fork F) :
    AllowanceWrites F F.start.context.caller :=
  fun x mem st => approvalPath frame.runsAs (approval.writes x mem st)

variable {owner : Address}

theorem AllowanceWrites.kinds (writes : AllowanceWrites F owner) :
    SpineSStoreP F (UsdcStoreKind F) := by
  intro x mem st
  obtain ⟨b, path, key⟩ := writes x mem st
  exact .mapping _ (mapPre_length b _) path.slotSeen key

/-- A change to a watched pair identifies its owner, even across multiple stores. -/
theorem AllowanceWrites.changed (writes : AllowanceWrites F owner)
    (ops : LocalOps F none) (frame : UsdcFrame codes v fork F) (exit : exitWorld? F.exit = some w)
    {a b : Address} (apart : UsdcFrameApart F [(mapPre (addrWord a) 10, 0), (usdcAllowancePre a b, 0)])
    (diff : usdcBook.allowance w a b ≠ usdcBook.allowance F.start.state.world a b) :
    a = owner := by
  by_contra ne
  apply diff
  refine localKeeps frame ops exit (hashSlot (usdcAllowancePre a b) 0) ?_
  intro x mem st eq
  obtain ⟨other, path, key⟩ := writes x mem st
  apply ne
  rw [eq, U256.toNat_toU256_of_lt (show hashSlot (usdcAllowancePre a b) 0 < 2 ^ 256 from
    Nat.mod_lt _ (by decide))] at key
  exact (path.identifies apart key).1

/-- No supply or balance word changes on an approval-only path. -/
theorem AllowanceWrites.ledger (writes : AllowanceWrites F owner)
    (ops : LocalOps F none) (frame : UsdcFrame codes v fork F) (exit : exitWorld? F.exit = some w)
    (apart : ∀ a : Address, UsdcFrameApart F [(mapPre (addrWord a) 9, 0)])
    (covered : BalancesWithin (usdcTokenOf v) F.start.state.world
      (sload usdc F.start.state.world 11)) :
    BalancesWithin (usdcTokenOf v) w (sload usdc w 11) := by
  have supply : sload usdc w 11 = sload usdc F.start.state.world 11 := by
    refine localKeeps frame ops exit 11 ?_
    intro x mem st eq
    obtain ⟨b, path, key⟩ := writes x mem st
    rw [eq] at key
    exact (apart owner).2 _ (List.mem_append_left _ path.slotSeen) 11 (by decide) key.symm
  rw [supply]
  refine covered.of_changed ∅ ?_ ?_
  · intro a _
    have same : usdcWord w a = usdcWord F.start.state.world a := by
      refine localKeeps frame ops exit (hashSlot (mapPre (addrWord a) 9) 0) ?_
      intro x mem st eq
      obtain ⟨b, path, key⟩ := writes x mem st
      rw [eq, U256.toNat_toU256_of_lt (show hashSlot (mapPre (addrWord a) 9) 0 < 2 ^ 256 from
        Nat.mod_lt _ (by decide))] at key
      exact path.balance_ne (apart a) key
    cases v <;> first | exact same | exact congrArg (fun n : Nat => n % 2 ^ 255) same
  · rw [Finset.sum_empty, Finset.sum_empty]

end Blanc.V4.Usdc

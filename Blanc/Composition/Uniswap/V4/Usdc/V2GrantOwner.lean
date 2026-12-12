import Blanc.Composition.Uniswap.V4.Usdc.V2GrantKeys
import Blanc.Composition.Uniswap.V4.Usdc.V2AuthorizationFrame
import Blanc.Composition.Uniswap.V4.Usdc.AllowanceStore

/-! # A changed allowance identifies the owner signed for in calldata -/

namespace Blanc.V4.Usdc.Authorization.Grant

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.Lift.Keys Blanc.V4.Headline
open Blanc.Lift.UniswapV4.PoolManager (mask160 mask160_and_toAddress_toU256)

variable {F x : Frame.Run.Node} {a b : Address} {fork : Fork} {v : UsdcVersion} {w : World}

def owner (F : Frame.Run.Node) : Address := (calldataWord F.start.context 4).toAddress

private theorem baseEq {raw slot : U256}
    (asUsdc : RunsAs usdc F.start.context = true)
    (apart : UsdcFrameApart F [(mapPre (addrWord a) 10, 0), (usdcAllowancePre a b, 0)])
    (same : hashSlot (usdcAllowancePre a b) 0 = (SStoreKey x).toNat)
    (outer : raw.toBytes ++ slot.toBytes ∈ (Frame.Run.spine F.run).flatMap nodePre)
    (store : SStoreKey x = keccakTwoWords raw slot) :
    hashSlot (mapPre (addrWord a) 10) 0 = slot.toNat := by
  obtain ⟨_, seen, eq⟩ := frameMapping asUsdc outer store
  have pre : usdcAllowancePre a b = mapPre raw.toBytes slot.toNat :=
    congrArg Prod.fst (apart.1 _ (List.mem_append_right _ (List.Mem.tail _ (List.mem_singleton_self _)))
      _ (List.mem_append_left _ seen) (same.trans eq))
  exact Blanc.V4.Proof.mapPre_base_eq (addrWord_length b) (U256.length_toBytes raw)
    (Nat.mod_lt _ (by decide)) (U256.toNat_lt _) pre

theorem identifies (asUsdc : RunsAs usdc F.start.context = true)
    (accepted : AcceptedAt (calldataWord F.start.context 4) F key x)
    (apart : UsdcFrameApart F [(mapPre (addrWord a) 10, 0), (usdcAllowancePre a b, 0)])
    (same : hashSlot (usdcAllowancePre a b) 0 = (SStoreKey x).toNat) : a = owner F := by
  obtain ⟨shape, ok, hit⟩ := accepted
  unfold key at ok
  split at ok
  · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨rfl, rfl⟩, kind⟩ := ok
    simp only [SVal.Matches, U256.add_zero] at hit
    obtain ⟨raw, slot, _, ⟨who, base, arg, fixed, inner, address⟩, outer, store⟩ := hit
    have sameBase := baseEq asUsdc apart same outer store
    subst slot
    have pre : mapPre (addrWord a) 10 = mapPre who.toBytes base.toNat := by
      have eq : hashSlot (mapPre (addrWord a) 10) 0 = hashSlot (mapPre who.toBytes base.toNat) 0 := by
        rw [sameBase, hashSlot_zero]
        unfold mapPre wordOf
        rw [toU256_toNat]
        rfl
      have seen : (mapPre who.toBytes base.toNat, 0) ∈ usdcFrameRefs F := by
        unfold mapPre wordOf
        rw [toU256_toNat]
        exact frameHashSeen asUsdc inner
      exact congrArg Prod.fst (apart.1 _ (List.mem_append_right _ List.mem_cons_self)
        _ (List.mem_append_left _ seen) eq)
    have ten := Blanc.V4.Proof.mapPre_base_eq (addrWord_length a) (U256.length_toBytes who)
      (by decide) (U256.toNat_lt _) pre
    rcases kind with rfl | ⟨rfl, rfl⟩
    · rw [fixed] at ten
      cases ten
    · simp only [ownerWord, SVal.Matches, U256.add_zero] at arg
      obtain ⟨_, ⟨_, rfl, rfl⟩, rfl⟩ := arg
      rw [show Nat.toU256 (2 ^ 160 - 1) = mask160 from rfl, mask160_and_toAddress_toU256,
        mask160_and_toAddress_toU256, toAddress_toU256, ← ten] at pre
      exact mapPre_addr_eq pre
  · simp only [Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    simp only [SVal.Matches, U256.add_zero] at hit
    obtain ⟨_, _, _, fixed, outer, store⟩ := hit
    have sameBase := baseEq asUsdc apart same outer store
    rw [fixed] at sameBase
    exact (apart.2 _ (List.mem_append_right _ List.mem_cons_self) 17 (by decide) sameBase).elim
  · cases ok

theorem changed (writes : Writes F) (checked : Guard F v .grant)
    (scope : UsdcForkScope fork) (frame : UsdcFrame mainnetCodes v fork F)
    (exit : exitWorld? F.exit = some w)
    (apart : UsdcFrameApart F [(mapPre (addrWord a) 10, 0), (usdcAllowancePre a b, 0)])
    (diff : usdcBook.allowance w a b ≠ usdcBook.allowance F.start.state.world a b) :
    a = owner F := by
  by_contra ne
  apply diff
  refine checked.keepsAt (usdcScope_noStateGas scope) frame exit _ (Nat.mod_lt _ (by decide)) ?_
  intro x mem st same
  exact ne (identifies frame.runsAs (writes x mem st) apart same)

/-- Across every signed grant handler the owner of an allowance that
changes is the first address in the original frame's calldata. -/
theorem mainnetOwner (scope : UsdcForkScope fork) (frame : UsdcFrame mainnetCodes v fork F)
    (which : word F.start.context.calldata ∈ selectors v .grant)
    (exit : exitWorld? F.exit = some w)
    (apart : UsdcFrameApart F [(mapPre (addrWord a) 10, 0), (usdcAllowancePre a b, 0)])
    (diff : usdcBook.allowance w a b ≠ usdcBook.allowance F.start.state.world a b) :
    a = owner F := by
  cases v with
  | v1 => cases which
  | v2 =>
    exact changed (v2 frame.toUsdcRuns rfl which) (v2Grant frame.toUsdcRuns rfl which)
      scope frame exit apart diff
  | v21 =>
    exact changed (v21 frame.toUsdcRuns rfl which) (v21Grant frame.toUsdcRuns rfl which)
      scope frame exit apart diff
  | v22 =>
    exact changed (v22 frame.toUsdcRuns rfl which) (v22Grant frame.toUsdcRuns rfl which)
      scope frame exit apart diff

end Blanc.V4.Usdc.Authorization.Grant

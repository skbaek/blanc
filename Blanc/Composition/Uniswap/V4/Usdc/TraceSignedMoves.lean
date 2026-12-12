import Blanc.Composition.Uniswap.V4.Usdc.TraceTransferMoves
import Blanc.Composition.Uniswap.V4.Usdc.SignedTransfer
import Blanc.Composition.Uniswap.V4.Usdc.V22SignedPayFrame

/-! # Signed payments cannot debit the manager

The authenticated account is the very source used in the two balance
stores. The only remaining write marks the replay nonce.
-/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.BinaryDispatch
open Blanc.V4.Headline Authorization

variable {hist : History} {run : List Item} {r : Address} {F : Frame.Run.Node}
    {fork : Fork} (apart : UsdcSlotsApart hist run r) (t : Tracks hist run F)
include apart t

private theorem marked_moves {pre mid post : World} {a b : Address} {amount : Nat}
    (other : a ≠ manager) (mark : Marked F pre mid)
    (change : Packed.Transfer F mid post a b amount)
    (bound : (Frame.Run.spine F.run).countP isSStore ≤ 3) : SpineSStoreP F (Moving F) := by
  obtain ⟨owner, nonce, v, inner, outer, written⟩ := mark
  obtain ⟨z, dz⟩ := written.site
  obtain ⟨x, y, sites⟩ := change.sites
  have moves := transfer_moves apart t sites (fun eq _ => (other eq).elim)
  have seen := t.seen (by rw [mapPre, List.length_append, U256.length_toBytes, wordOf,
    U256.length_toBytes]) outer
  have sep {c : Address} (hc : watch hist run r c) :
      v1BalanceSlot c ≠ hashSlot (mapPre nonce.toBytes (hashSlot (mapPre owner.toBytes 16) 0)) 0 :=
    base_ne_balance apart seen (U256.length_toBytes nonce) (Nat.mod_lt _ (by decide))
      (nested_ne (key := owner) apart t inner) hc
  obtain ⟨_, order⟩ := sites.cover_with dz (sep (t.balance sites.sourceSeen))
    (sep (t.balance sites.targetSeen)) bound
  intro n mem st
  have node := order.mem_iff.mp (List.mem_filter.mpr ⟨mem, isSStore_iff.mpr st⟩)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at node
  rcases node with rfl | rfl | rfl
  · exact moves.1
  · exact moves.2
  refine Movement.site (Movement.neutral ?_ ?_) dz
  · have same : usdcWord mid manager = usdcWord pre manager :=
      written.other _ (Nat.mod_lt _ (by decide)) (sep (.inr (.inl rfl)))
    exact (congrArg (· % 2 ^ 255) same).ge
  intro s
  exact (written.other _ (Nat.mod_lt _ (by decide))
    (allowance_nested_ne (spender := s) apart t (U256.length_toBytes nonce)
      (U256.length_toBytes owner) (by decide) (by decide) inner outer)).le

theorem signed_moves (scope : fork.ruleSet.stateGas = none)
    (frame : UsdcFrame mainnetCodes .v22 fork F)
    (which : word F.start.context.calldata ∈ selectors .v22 .pay)
    (cannot : ¬ Signature.Accepted F manager) : SpineSStoreP F (Moving F) := by
  obtain ⟨auth, n, z, sig, nonce, expiry, start, value, recipient, raw, rest,
    loc, cont, stack, owner⟩ := SignedPay22.checked scope frame which
  obtain ⟨mid, mark, change⟩ := signedTransfer cont (beq_iff_eq.mp frame.runsAs) stack loc
  have other : raw.toAddress ≠ manager := by
    intro eq
    rw [← owner, eq] at auth
    exact cannot auth
  exact marked_moves apart t other mark change (Packed.payStoreCount frame which)

end Blanc.V4.Usdc.Trace

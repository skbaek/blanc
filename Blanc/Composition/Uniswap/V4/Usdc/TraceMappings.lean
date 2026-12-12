import Blanc.Composition.Uniswap.V4.Usdc.PackedMint
import Blanc.Composition.Uniswap.V4.Usdc.PackedTransferFrame
import Blanc.Composition.Uniswap.V4.Usdc.TraceLedger

/-! # USDC V2.2 words that cannot be balances

A mapping at a plain slot other than 9, or at another hash, cannot be a
balance mapping. This covers the quota write after minting and the allowance
write after a delegated transfer.
-/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.V4.Headline

variable {hist : History} {run : List Item} {r a b : Address} {F : Frame.Run.Node}
    {before after : World} {value base : Nat} {key : Bytes}

variable (apart : UsdcSlotsApart hist run r) (t : Tracks hist run F)
include apart

theorem base_ne_balance (seen : mapPre key base ∈ inputs hist run) (length : key.length = 32)
    (bound : base < 2 ^ 256) (ne : base ≠ 9) (ha : watch hist run r a) :
    v1BalanceSlot a ≠ hashSlot (mapPre key base) 0 := by
  intro eq
  have names := same (spender := manager) apart (balance_mem ha)
    (y := mapPre key base) (List.mem_append_left _ seen) eq
  exact ne (Blanc.V4.Proof.mapPre_base_eq length (addrWord_length a) bound (by decide) names.symm)

theorem Covered.mapping (h : Covered hist run r before) (length : key.length = 32)
    (bound : base < 2 ^ 256) (ne : base ≠ 9) (seen : mapPre key base ∈ inputs hist run)
    (written : WordStore usdc (hashSlot (mapPre key base) 0) value before after) :
    Covered hist run r after := by
  have clear : hashSlot (mapPre key base) 0 ≠ 11 :=
    outside (spender := manager) apart (x := mapPre key base)
      (List.mem_append_left _ seen) (by decide)
  refine h.kept (written.other 11 (by decide) clear.symm) fun _ ha => ?_
  exact congrArg (· % 2 ^ 255) (written.other _ (Nat.mod_lt _ (by decide))
    (base_ne_balance apart seen length bound ne ha))

include t

theorem allowance (write : AllowanceStore F a b value before after)
    (h : Covered hist run r before) : Covered hist run r after := by
  have diff : hashSlot (mapPre (addrWord a) 10) 0 ≠ 9 :=
    outside (spender := manager) (x := mapPre (addrWord a) 10) apart
      (List.mem_append_left _ (t.seen (mapPre_length a 10) write.ownerSeen)) (by decide)
  exact h.mapping apart (addrWord_length b) (Nat.mod_lt _ (by decide)) diff
    (t.seen (mapPre_length b _) write.slotSeen) write.written

theorem mint (effect : Packed.Mint F after) (h : Covered hist run r F.start.state.world) :
    Covered hist run r after := by
  obtain ⟨_, _, change, seen, _, written⟩ := effect
  exact (supply apart t change h).mapping apart (addrWord_length _) (by decide) (by decide)
    (t.seen (mapPre_length _ 13) seen) written

theorem delegated (effect : Packed.Delegated F after) (h : Covered hist run r F.start.state.world) :
    Covered hist run r after := by
  obtain ⟨_, _, _, _, _, move, write, _⟩ := effect
  exact allowance apart t write.toAllowanceStore (transfer apart t move h)

end Blanc.V4.Usdc.Trace

import Blanc.Composition.Uniswap.V4.Usdc.TraceFrames
import Blanc.Composition.Uniswap.V4.Usdc.PackedBurn
import Blanc.Composition.Uniswap.V4.Usdc.PackedFlagFrame

/-! # USDC availability through the packed stores

Keeping a payment possible only requires two blacklist bits, the pause
byte and the supply. A normal balance write clears its high bit. A flag
write at either endpoint must clear the bit. Mint needs the bound on
the requested quantity, and burn only lowers supply.
-/

namespace Blanc.V4.Usdc.Trace.Usable

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.V4.Headline

variable {hist : History} {run : List Item} {r a b : Address} {F : Frame.Run.Node}
    {before mid after : World} {value amount : Nat}

theorem kept (h : UsdcUsable before r)
    (pause : sload usdc after 1 = sload usdc before 1)
    (supply : sload usdc after 11 = sload usdc before 11)
    (balances : ∀ b, b = manager ∨ b = r → usdcWord after b = usdcWord before b) :
    UsdcUsable after r := by
  unfold UsdcUsable UsdcOpen
  rw [pause, supply, balances manager (.inl rfl), balances r (.inr rfl)]
  exact h

variable (apart : UsdcSlotsApart hist run r)
include apart

theorem supply (written : WordStore usdc 11 value before after) (bound : value < 2 ^ 127)
    (h : UsdcUsable before r) : UsdcUsable after r := by
  have eq (b : Address) (hb : b = manager ∨ b = r) : usdcWord after b = usdcWord before b :=
    written.other _ (Nat.mod_lt _ (by decide)) (balance_clear apart (.inr hb) (by decide))
  unfold UsdcUsable UsdcOpen
  rw [written.other 1 (by decide) (by decide), written.writes, eq manager (.inl rfl), eq r (.inr rfl)]
  exact ⟨h.1, bound⟩

theorem balance (written : V1BalanceStore a value before after) (ha : watch hist run r a)
    (bound : a = manager ∨ a = r → value < 2 ^ 255)
    (h : UsdcUsable before r) : UsdcUsable after r := by
  have openAt (b : Address) (hb : b = manager ∨ b = r) (prior : usdcWord before b < 2 ^ 255) :
      usdcWord after b < 2 ^ 255 := by
    by_cases same : b = a
    · subst b
      rw [written.writes]
      exact bound hb
    exact lt_of_eq_of_lt (written.other _ (Nat.mod_lt _ (by decide))
      (balance_ne apart (.inr hb) ha same)) prior
  refine ⟨⟨?_, openAt manager (.inl rfl) h.1.2.1, openAt r (.inr rfl) h.1.2.2⟩, ?_⟩
  · rw [written.other 1 (by decide) (balance_clear apart ha (by decide)).symm]
    exact h.1.1
  · rw [written.other 11 (by decide) (balance_clear apart ha (by decide)).symm]
    exact h.2

theorem mapping {key : Bytes} {base : Nat} (length : key.length = 32)
    (bound : base < 2 ^ 256) (ne : base ≠ 9) (seen : mapPre key base ∈ inputs hist run)
    (written : WordStore usdc (hashSlot (mapPre key base) 0) value before after)
    (h : UsdcUsable before r) : UsdcUsable after r := by
  have diff {k : Nat} (small : k < usdcPlainSlots) : k ≠ hashSlot (mapPre key base) 0 :=
    (outside (spender := manager) apart (List.mem_append_left _ seen) small).symm
  refine kept h (written.other 1 (by decide) (diff (by decide)))
    (written.other 11 (by decide) (diff (by decide))) ?_
  intro b hb
  exact written.other _ (Nat.mod_lt _ (by decide)) (base_ne_balance apart seen length bound ne (.inr hb))

variable (t : Tracks hist run F)
include t

theorem store (change : Packed.Store F a value before after) (h : UsdcUsable before r) :
    UsdcUsable after r :=
  balance apart change.written (t.balance change.seen) (fun _ => change.below) h

theorem transfer (change : Packed.Transfer F before after a b amount) (h : UsdcUsable before r) :
    UsdcUsable after r := by
  obtain ⟨_, _, _, debit, credit, _⟩ := change
  exact store apart t credit.toStore (store apart t debit.toStore h)

theorem delegated (change : Packed.Delegated F after) (h : UsdcUsable F.start.state.world r) :
    UsdcUsable after r := by
  obtain ⟨a, _, _, _, _, move, write, _⟩ := change
  exact mapping apart (addrWord_length F.start.context.caller) (Nat.mod_lt _ (by decide))
    (nested_ne (key := a.toU256) apart t write.ownerSeen)
    (t.seen (mapPre_length _ _) write.slotSeen) write.written (transfer apart t move h)

theorem burn (change : Packed.Burn F before after) (h : UsdcUsable before r) :
    UsdcUsable after r := by
  obtain ⟨_, _, _, written, change, le, _⟩ := change
  exact store apart t change (supply apart written.toWordStore (le.trans_lt h.2) h)

theorem mint {x : U256} (change : Packed.Issued F a x after)
    (limit : Packed.IsMinter F → sload usdc F.start.state.world 11 + x.toNat < 2 ^ 127)
    (h : UsdcUsable F.start.state.world r) : UsdcUsable after r := by
  obtain ⟨role, _, _, _, first, second, ⟨seen, _, quota⟩, _⟩ := change
  exact mapping apart (addrWord_length F.start.context.caller) (by decide) (by decide)
    (t.seen (mapPre_length _ 13) seen) quota.toWordStore
    (store apart t second (supply apart first.toWordStore (limit role) h))

theorem flag {bit : U256} (change : Packed.FlagResult F a bit before after)
    (clear : a = manager ∨ a = r → bit = 0) (h : UsdcUsable before r) :
    UsdcUsable after r := by
  obtain ⟨⟨seen, _, written, _⟩, reset⟩ := change
  refine balance apart written.toV1BalanceStore (t.balance seen) ?_ h
  intro endpoint
  rw [← written.writes]
  exact reset (clear endpoint)

end Blanc.V4.Usdc.Trace.Usable

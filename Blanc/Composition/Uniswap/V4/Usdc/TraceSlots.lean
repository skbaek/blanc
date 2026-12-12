import Blanc.Chain.HashPremiseFacts
import Blanc.Chain.MappingWords
import Blanc.Composition.Uniswap.V4.Proof.TokenBalanceBound
import Blanc.Composition.Uniswap.V4.Usdc.V1TransferLedger

/-! # Hash separation for the V2.2 books after the manager's creation

Only the balances in the hash trace, the manager's and the payee's need
to be counted. Each address mapping preimage has two words. The extra
references in the historical frame interface, which name the tails of long
strings, have a single-word preimage and cannot supply such a witness.
-/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.V4.Headline

def inputs (hist : History) (run : List Item) : List Bytes :=
  (hist.runs.flatMap fun b => hashedBy usdc (blockDid b)) ++ hashedBy usdc run

def watch (hist : History) (run : List Item) (r a : Address) : Prop :=
  mapPre (addrWord a) 9 ∈ inputs hist run ∨ a = manager ∨ a = r

def keys (hist : History) (run : List Item) (r spender : Address) : List Bytes :=
  inputs hist run ++ [mapPre (addrWord manager) 9, mapPre (addrWord r) 9,
    mapPre (addrWord manager) 10, usdcAllowancePre manager spender,
    usdcImplSlotName, usdcAdminSlotName]

def Tracks (hist : History) (run : List Item) (F : Frame.Run.Node) : Prop :=
  ∀ p ∈ hashedBy usdc (did F.run), p ∈ inputs hist run

variable {hist : History} {run : List Item} {r a b spender : Address} {F : Frame.Run.Node}

private theorem tail_length {p : Bytes} {i : Nat} {w : World}
    (h : (p, i) ∈ usdcStringTails w) : p.length = 32 := by
  obtain ⟨s, _, mem⟩ := List.mem_flatMap.mp h
  obtain ⟨_, _, eq⟩ := List.mem_map.mp mem
  have e : wordOf s = p := congrArg Prod.fst eq
  rw [← e, wordOf, U256.length_toBytes]

theorem Tracks.seen (t : Tracks hist run F) {p : Bytes} (size : p.length = 64)
    (seen : (p, 0) ∈ usdcFrameRefs F) : p ∈ inputs hist run := by
  rcases List.mem_append.mp seen with left | right
  · rcases List.mem_append.mp left with hashed | tail
    · obtain ⟨x, hx, eq⟩ := List.mem_map.mp hashed
      have e : x = p := congrArg Prod.fst eq
      exact e ▸ t x hx
    · exact absurd (size.symm.trans (tail_length tail)) (by decide)
  · obtain ⟨_, _, tail⟩ := List.mem_flatMap.mp right
    exact absurd (size.symm.trans (tail_length tail)) (by decide)

theorem Tracks.balance (t : Tracks hist run F) (seen : (mapPre (addrWord a) 9, 0) ∈ usdcFrameRefs F) :
    watch hist run r a :=
  Or.inl (t.seen (mapPre_length a 9) seen)

theorem balance_mem (ha : watch hist run r a) :
    mapPre (addrWord a) 9 ∈ keys hist run r spender := by
  rcases ha with input | rfl | rfl
  · exact List.mem_append_left _ input
  · exact List.mem_append_right _ List.mem_cons_self
  · exact List.mem_append_right _ (List.Mem.tail _ List.mem_cons_self)

theorem same {x y : Bytes} (apart : UsdcSlotsApart hist run r)
    (hx : x ∈ keys hist run r spender) (hy : y ∈ keys hist run r spender)
    (eq : hashSlot x 0 = hashSlot y 0) : x = y := by
  have sep : SlotsApart usdcPlainSlots (keys hist run r spender) := apart spender
  exact ((hashSlotsApart_of_spacing sep.1 sep.2 (fun _ h => h)).1 x hx y hy
    0 (by decide) 0 (by decide) eq).1

theorem outside {x : Bytes} (apart : UsdcSlotsApart hist run r)
    (hx : x ∈ keys hist run r spender) {n : Nat} (hn : n < usdcPlainSlots) :
    hashSlot x 0 ≠ n := by
  have sep : SlotsApart usdcPlainSlots (keys hist run r spender) := apart spender
  exact (hashSlotsApart_of_spacing sep.1 sep.2 (fun _ h => h)).2 x hx 0 (by decide) n hn

theorem balance_ne (apart : UsdcSlotsApart hist run r) (ha : watch hist run r a)
    (hb : watch hist run r b) (ne : a ≠ b) : v1BalanceSlot a ≠ v1BalanceSlot b :=
  fun eq => ne (mapPre_addr_eq (same (spender := manager) apart (balance_mem ha) (balance_mem hb) eq))

theorem balance_clear (apart : UsdcSlotsApart hist run r) (ha : watch hist run r a)
    {n : Nat} (hn : n < usdcPlainSlots) : v1BalanceSlot a ≠ n :=
  outside (spender := manager) apart (balance_mem ha) hn

end Blanc.V4.Usdc.Trace

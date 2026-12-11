import Blanc.Chain.Account
import Blanc.Chain.AddrWords
import Blanc.Lift.StepFacts

/-! Read back an address key and the natural-number storage effect of a single SSTORE. -/

namespace Blanc.Lift

open Jaune Blanc.Chain

/-- The first word of a mapping preimage identifies the address, even if the two
base slots are not yet known to agree. -/
theorem mapPre_addr_eq {a b : Address} {i j : Nat}
    (pre : mapPre (addrWord a) i = mapPre (addrWord b) j) : a = b := by
  unfold mapPre at pre
  have keys := congrArg
    (fun bs : Bytes => wordAddr (Bytes.toU256 ((bs.drop (32 * 0)).take 32)).toNat) pre
  change wordAddr (Bytes.toU256 (((addrWord a ++ wordOf i).drop (32 * 0)).take 32)).toNat =
    wordAddr (Bytes.toU256 (((addrWord b ++ wordOf j).drop (32 * 0)).take 32)).toNat at keys
  rwa [wordAddr_word0, wordAddr_word0] at keys

/-- Natural-number view of the changed word and all other words in its account. -/
structure WordStore (a : Address) (slot value : Nat) (before after : World) : Prop where
  writes : sload a after slot = value
  other : ∀ k : Nat, k < 2 ^ 256 → k ≠ slot → sload a after k = sload a before k

/-- Extract both facts from the executed step. A bounded read key cannot wrap onto the store. -/
theorem WordStore.of_sstore {ctx : CallContext} {s s' : Frame.State}
    {a : Address} {slot : Nat} {key value : U256} {rest : List U256}
    (recipient : ctx.recipient = a) (atSlot : key.toNat = slot)
    (stack : s.stack = key :: value :: rest)
    (step : NextOp.Run ctx s (.plain .sstore) s') :
    WordStore a slot value.toNat s.world s'.world := by
  obtain ⟨_, _, _, writes, other, _, _⟩ := step_sstore_world stack step
  have slotWord : slot.toU256 = key := by rw [← atSlot, toU256_toNat]
  rw [recipient] at writes other
  constructor
  · unfold sload
    rw [slotWord, writes]
  · intro k bounded distinct
    have wordDistinct : k.toU256 ≠ key := by
      intro eq
      apply distinct
      have readBack := congrArg U256.toNat eq
      rwa [U256.toNat_toU256_of_lt bounded, atSlot] at readBack
    unfold sload
    rw [other _ wordDistinct]

end Blanc.Lift

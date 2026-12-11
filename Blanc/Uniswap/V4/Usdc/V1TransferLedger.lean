import Blanc.Chain.AddrWords
import Blanc.Lift.StepFacts
import Blanc.Uniswap.V4.Proof.TokenBalanceCoverage
import Blanc.Uniswap.V4.Usdc.FrameInterface

/-! Accounting for V1's ordered balance stores. The credit reads the word after the debit,
so a transfer to the same holder restores the original word. -/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Headline

/-- V1 stores the entire balance word at the holder's mapping entry. -/
def v1BalanceSlot (a : Address) : Nat := hashSlot (mapPre (addrWord a) 9) 0

private theorem v1BalanceSlot_lt (a : Address) : v1BalanceSlot a < 2 ^ 256 :=
  Nat.mod_lt _ (by decide)

/-- One balance store with the exact new word and the values read at other storage keys. -/
structure V1BalanceStore (a : Address) (value : Nat) (before after : World) : Prop where
  writes : usdcWord after a = value
  other : ∀ k : Nat, k < 2 ^ 256 → k ≠ v1BalanceSlot a →
    sload usdc after k = sload usdc before k

/-- Read the two storage effects directly from an executed V1 `SSTORE`. -/
theorem V1BalanceStore.of_sstore {ctx : CallContext} {s s' : Frame.State}
    {a : Address} {key value : U256} {rest : List U256}
    (recipient : ctx.recipient = usdc) (slot : key.toNat = v1BalanceSlot a)
    (stack : s.stack = key :: value :: rest)
    (step : NextOp.Run ctx s (.plain .sstore) s') :
    V1BalanceStore a value.toNat s.world s'.world := by
  obtain ⟨_, _, _, writes, other, _, _⟩ := step_sstore_world stack step
  have slotWord : (v1BalanceSlot a).toU256 = key := by rw [← slot, toU256_toNat]
  rw [recipient] at writes other
  constructor
  · change ((s'.world.state.get usdc).storage.get (v1BalanceSlot a).toU256).toNat = _
    rw [slotWord, writes]
  · intro k bounded distinct
    have wordDistinct : k.toU256 ≠ key := by
      intro eq
      apply distinct
      have readBack := congrArg U256.toNat eq
      rwa [U256.toNat_toU256_of_lt bounded, slot] at readBack
    unfold sload
    rw [other _ wordDistinct]

/-- The frame's own balance hash is separated from each watched holder and from total supply by
the ledger interface's per-holder premise. -/
theorem v1BalanceSlot_apart {F : Frame.Run.Node} {source : Address}
    (hashed : (mapPre (addrWord source) 9, 0) ∈ usdcFrameRefs F)
    (apart : ∀ a : Address, UsdcFrameApart F [(mapPre (addrWord a) 9, 0)]) :
    (∀ a, a ≠ source → v1BalanceSlot a ≠ v1BalanceSlot source) ∧
      11 ≠ v1BalanceSlot source := by
  constructor
  · intro a distinct eq
    have preimages := (apart a).1 _ (List.mem_append_right _ (List.mem_singleton_self _))
      _ (List.mem_append_left _ hashed) eq
    have words := congrArg Prod.fst preimages
    change mapPre (addrWord a) 9 = mapPre (addrWord source) 9 at words
    have holders := congrArg
      (fun pre : Bytes => wordAddr (Bytes.toU256 ((pre.drop (32 * 0)).take 32)).toNat) words
    change wordAddr (Bytes.toU256 (((addrWord a ++ wordOf 9).drop (32 * 0)).take 32)).toNat =
      wordAddr (Bytes.toU256 (((addrWord source ++ wordOf 9).drop (32 * 0)).take 32)).toNat at holders
    exact distinct (by rwa [wordAddr_word0, wordAddr_word0] at holders)
  · exact Ne.symm ((apart source).2 _ (List.mem_append_left _ hashed) 11 (by decide))

/-- The two checked stores preserve coverage. The arithmetic premises express subtraction and
addition in natural numbers, with the recipient's addend read from the intermediate world. -/
theorem v1Transfer_preserves_balances {before mid after : World} {source target : Address}
    {amount debit credit : Nat}
    (covered : BalancesWithin (usdcTokenOf .v1) before (sload usdc before 11))
    (first : V1BalanceStore source debit before mid)
    (second : V1BalanceStore target credit mid after)
    (less : debit + amount = usdcWord before source)
    (more : credit = usdcWord mid target + amount)
    (apartSource : ∀ a, a ≠ source → v1BalanceSlot a ≠ v1BalanceSlot source)
    (apartTarget : ∀ a, a ≠ target → v1BalanceSlot a ≠ v1BalanceSlot target)
    (supplySource : 11 ≠ v1BalanceSlot source) (supplyTarget : 11 ≠ v1BalanceSlot target) :
    BalancesWithin (usdcTokenOf .v1) after (sload usdc after 11) := by
  have supply := (second.other 11 (by decide) supplyTarget).trans
    (first.other 11 (by decide) supplySource)
  have balanceFirst (a : Address) (different : a ≠ source) :
      usdcWord mid a = usdcWord before a :=
    first.other _ (v1BalanceSlot_lt a) (apartSource a different)
  have balanceSecond (a : Address) (different : a ≠ target) :
      usdcWord after a = usdcWord mid a :=
    second.other _ (v1BalanceSlot_lt a) (apartTarget a different)
  rw [supply]
  by_cases same : source = target
  · subst target
    refine covered.of_changed {source} ?_ ?_
    · intro a absent
      have different : a ≠ source := by simpa only [Finset.mem_singleton] using absent
      exact (balanceSecond a different).trans (balanceFirst a different)
    · simp only [Finset.sum_singleton]
      change usdcWord after source + sload usdc before 11 ≤
        usdcWord before source + sload usdc before 11
      rw [second.writes, more, first.writes, less]
  · refine covered.of_changed {source, target} ?_ ?_
    · intro a absent
      have notSource : a ≠ source := fun eq => absent (eq.symm ▸ Finset.mem_insert_self source {target})
      have notTarget : a ≠ target := fun eq => absent (eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self target))
      exact (balanceSecond a notTarget).trans (balanceFirst a notSource)
    · have absent : source ∉ ({target} : Finset Address) := by simpa only [Finset.mem_singleton] using same
      rw [Finset.sum_insert absent, Finset.sum_insert absent, Finset.sum_singleton,
        Finset.sum_singleton]
      change usdcWord after source + usdcWord after target + sload usdc before 11 ≤
        usdcWord before source + usdcWord before target + sload usdc before 11
      rw [balanceSecond source same, first.writes, second.writes, more,
        balanceFirst target (Ne.symm same)]
      omega

end Blanc.V4.Usdc

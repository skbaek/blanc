import Blanc.Lift.Usdc.Impl.GasRequest
import Blanc.Lift.StepFacts
import Jaune.WordBits
import Jaune.WordFacts

/-! # Instruction steps shared by the successful transfer's internal routines -/

namespace Blanc.Lift.Usdc.Impl.Payment

open Jaune Blanc.Lift

abbrev addressMask : U256 := 0xffffffffffffffffffffffffffffffffffffffff
abbrev balanceMask : U256 := 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

theorem maskAddress (a : Address) : addressMask &&& a.toU256 = a.toU256 := by
  apply U256.toNat_inj
  change (U256.and addressMask a.toU256).toNat = a.toU256.toNat
  rw [U256.toNat_and, Nat.and_comm, ← U256.toNat_and]
  exact congrArg U256.toNat (Blanc.Lift.Address.toU256_and_mask160 a)

theorem addressMaskRight (a : Address) : a.toU256 &&& addressMask = a.toU256 :=
  Blanc.Lift.Address.toU256_and_mask160 a

theorem maskBalance {w : U256} (h : w.toNat < 2 ^ 255) : balanceMask &&& w = w := by
  apply U256.toNat_inj
  change (U256.and balanceMask w).toNat = w.toNat
  rw [U256.toNat_and, Nat.and_comm,
    show balanceMask.toNat = 2 ^ 255 - 1 by decide +kernel, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt h]

theorem blacklistClear {w : U256} (h : w.toNat < 2 ^ 255) : w >>> 255 = 0 := by
  apply U256.toNat_inj
  rw [U256.toNat_shiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]
  rfl

-- Each tactic extends a CPS walk by one decoded instruction. The next shape is
-- again called h, and the pc and stack are inferred from the current goal.
set_option hygiene false in
scoped macro "usdc_dest" : tactic =>
  `(tactic| (
  refine h.jumpdest hc (jumpAt_trie (by decide +kernel))
    (by omega) _ rfl fun _ h => ?_))

set_option hygiene false in
scoped macro "usdc_push" bs:term:max v:term:max : tactic =>
  `(tactic| (
  refine h.push hc $bs (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by (try simp only [List.length_cons, List.length_nil, List.length_set]); omega)
    $v _ (by decide +kernel) rfl fun _ h => ?_))

set_option hygiene false in
scoped macro "usdc_dup" n:term:max : tactic =>
  `(tactic| (
  refine h.dup hc $n rfl (nextAt_trie (by decide +kernel))
    (by omega) (by (try simp only [List.length_cons, List.length_nil, List.length_set]); omega) _ rfl fun _ h => ?_))

set_option hygiene false in
scoped macro "usdc_swap" n:term:max : tactic =>
  `(tactic| (
  refine h.swap hc $n rfl (nextAt_trie (by decide +kernel))
    (by omega) _ rfl fun _ h => ?_))

set_option hygiene false in
scoped macro "usdc_pop" : tactic =>
  `(tactic| (
  refine h.pop hc (nextAt_trie (by decide +kernel)) (by omega) _ rfl fun _ h => ?_))

set_option hygiene false in
scoped macro "usdc_bin" op:term:max val:term:max fact:term:max : tactic =>
  `(tactic| (
  refine h.bin hc (op := $op) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by (try simp only [List.length_cons, List.length_nil, List.length_set]); omega)
    $val $fact _ rfl fun _ h => ?_))

set_option hygiene false in
scoped macro "usdc_un" op:term:max val:term:max fact:term:max : tactic =>
  `(tactic| (
  refine h.un hc (op := $op) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by (try simp only [List.length_cons, List.length_nil, List.length_set]); omega)
    $val $fact _ rfl fun _ h => ?_))

set_option hygiene false in
scoped macro "usdc_jump" dest:term:max ok:term:max : tactic =>
  `(tactic| (
  refine h.jump hc (jumpAt_trie (by decide +kernel)) $ok
    (by omega) $dest _ rfl rfl fun _ h => ?_))

set_option hygiene false in
scoped macro "usdc_taken" dest:term:max ok:term:max cond:term:max : tactic =>
  `(tactic| (
  refine h.jumpi_taken hc (jumpAt_trie (by decide +kernel)) $cond $ok
    (by omega) $dest _ rfl rfl fun _ h => ?_))

end Blanc.Lift.Usdc.Impl.Payment

import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerSlippage
import Blanc.Composition.Uniswap.V4.Headline.IntegrityAdditions
import Blanc.Composition.Uniswap.V4.Headline.IntegrityRemovals
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalExactOwed

/-!
# The position manager's slippage checks, read as the statements' bounds

The increase and the decrease hand their return nodes the manager's reply words `v2`
(`callerDelta`) and `v1` (`feesAccrued`), the fact that `v2 - v1` fits two `int128`s
(`PrincipalFits`), and the comparison the code made on the packed difference (`MaxIn` for an
increase, `MinOut` for a decrease). The headlines state the same comparison in numbers:
`netOfFees out side` is the reply's first word less its second, read signed on the side, and the
bound is the maximum or the minimum named.

* `principal_bound`: an increase's check gives `Charged`'s first clause,
  `∀ side, -netOfFees out side ≤ ask.maxOn side`;
* `principal_bound_min`: a decrease's check gives `Credited`'s first clause,
  `∀ side, (ask.minOn side : Int) ≤ netOfFees out side`;
* `principal_bound_mint`: the mint compares the reply's first word itself with the maxima, and
  gives `Charged`'s first clause when the reply reports no fees.

Each takes the reply words as `replyWord out 0` and `replyWord out 1`; `replyWords_of_take`
reads them from `ModReply`'s form, and `principal_bound_of_take` / `principal_bound_min_of_take`
take that form directly. The maxima and minima words are the asked amounts (`toNat`), as the
handler loads them.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.Lift Blanc.Lift.UniswapV4
open Blanc.Lift.UniswapV4.PositionManager.HandlerSlippage (principal PrincipalFits MinOut MaxIn)
open Blanc.Lift.UniswapV4.PositionManager.HandlerBurnCall (amt0 amt1 mask128 packDelta)

/-! ### Words -/

private theorem zeroWord : Bytes.toU256 [] = 0 := by decide

private theorem toNat_and_mask (x : U256) : (x.and mask128).toNat = x.toNat % 2 ^ 128 :=
  PoolManager.toNat_and_mask128 x

private theorem toNat_mask_and (x : U256) : (mask128.and x).toNat = x.toNat % 2 ^ 128 := by
  rw [U256.toNat_and, Nat.and_comm, ← U256.toNat_and, toNat_and_mask]

private theorem inI_part (x : Nat) (i : Fin 2) : Blanc.CL.InI 128 (balanceDeltaPart x i) := by
  unfold balanceDeltaPart
  split <;> exact Blanc.CL.wrapI_inI (by decide) _

private theorem amt0_toInt (v : U256) : (amt0 v).toInt = balanceDeltaPart v.toNat 0 := by
  unfold amt0
  rw [show (Bytes.toU256 [128]).toNat = 128 by decide]
  exact (balanceDeltaPart_word v).1.symm

private theorem amt1_toInt (v : U256) : (amt1 v).toInt = balanceDeltaPart v.toNat 1 := by
  unfold amt1
  rw [show Bytes.toU256 [15] = (0xf : U256) by decide]
  exact (balanceDeltaPart_word v).2.symm

private theorem inI_of_amt1 {w : U256} (h : amt1 w = w) : Blanc.CL.InI 128 w.toInt := by
  apply inI128_of_signextend_eq
  unfold amt1 at h
  rw [show Bytes.toU256 [15] = (0xf : U256) by decide] at h
  exact h

private theorem amt1_of_inI {w : U256} (h : Blanc.CL.InI 128 w.toInt) : amt1 w = w := by
  apply WordBits.U256.toInt_inj
  unfold amt1
  rw [PoolManager.toInt_sx15]
  exact PoolManager.bmod_eq_self (k := 128) (by decide) h.1 h.2

private theorem toInt_sub_small {x y : U256} (hx : Blanc.CL.InI 128 x.toInt)
    (hy : Blanc.CL.InI 128 y.toInt) : (x - y).toInt = x.toInt - y.toInt := by
  rw [WordBits.U256.toInt_sub]
  unfold Blanc.CL.InI at hx hy
  norm_num only at hx hy
  exact PoolManager.bmod_eq_self (k := 256) (by decide) (by norm_num only; omega)
    (by norm_num only; omega)

private theorem principal_eq (v1 v2 : U256) :
    principal v1 v2 = PoolManager.feesDeltaWord (amt0 v2 - amt0 v1) (amt1 v2 - amt1 v1) := rfl

private theorem amt0_eq (x : U256) : amt0 x = x.arithmeticShiftRight 128 := by
  unfold amt0
  rw [show (Bytes.toU256 [128]).toNat = 128 by decide]

private theorem amt1_eq (x : U256) : amt1 x = U256.signextend 0xf x := by
  unfold amt1
  rw [show Bytes.toU256 [15] = (0xf : U256) by decide]

/-- The halves of the principal word, when the difference fits. -/
private theorem principal_halves {v1 v2 : U256} (fits : PrincipalFits v1 v2) :
    Blanc.CL.InI 128 (amt0 (principal v1 v2)).toInt ∧
      (amt0 (principal v1 v2)).toInt = balanceDeltaPart v2.toNat 0 - balanceDeltaPart v1.toNat 0 ∧
      Blanc.CL.InI 128 (amt1 (principal v1 v2)).toInt ∧
      (amt1 (principal v1 v2)).toInt = balanceDeltaPart v2.toNat 1 - balanceDeltaPart v1.toNat 1 := by
  obtain ⟨f0, f1⟩ := fits
  have iA := inI_of_amt1 f0
  have iB := inI_of_amt1 f1
  have eA : (amt0 v2 - amt0 v1).toInt = balanceDeltaPart v2.toNat 0 - balanceDeltaPart v1.toNat 0 := by
    rw [toInt_sub_small (by rw [amt0_toInt]; exact inI_part _ _)
      (by rw [amt0_toInt]; exact inI_part _ _), amt0_toInt, amt0_toInt]
  have eB : (amt1 v2 - amt1 v1).toInt = balanceDeltaPart v2.toNat 1 - balanceDeltaPart v1.toNat 1 := by
    rw [toInt_sub_small (by rw [amt1_toInt]; exact inI_part _ _)
      (by rw [amt1_toInt]; exact inI_part _ _), amt1_toInt, amt1_toInt]
  have hHi : (amt0 (principal v1 v2)).toInt = (amt0 v2 - amt0 v1).toInt := by
    rw [principal_eq, amt0_eq (PoolManager.feesDeltaWord _ _)]
    exact packedHigh_toInt (amt1 v2 - amt1 v1) iA
  have hLo : (amt1 (principal v1 v2)).toInt = (amt1 v2 - amt1 v1).toInt := by
    rw [principal_eq, amt1_eq (PoolManager.feesDeltaWord _ _)]
    exact packedLow_toInt (amt0 v2 - amt0 v1) iB
  rw [hHi, hLo]
  exact ⟨iA, eA, iB, eB⟩

/-- One side of `validateMaxIn`: a negative `int128` amount's negation, compared unsigned with the
maximum's low bits, is at most the maximum. -/
private theorem neg_le_of_maxIn {X m Z : U256}
    (hZ : X.toInt < 0 → (Z.toNat : Int) = -X.toInt)
    (h : X.sltCheck (Bytes.toU256 []) ≠ 0 → (m.and mask128).ltCheck Z = 0) :
    -X.toInt ≤ ((m.toNat % 2 ^ 128 : Nat) : Int) := by
  by_cases neg : X.toInt < 0
  · have c := h (by
      rw [WordBits.sltCheck_eq, zeroWord, show (0 : U256).toInt = 0 from rfl, ite_eq_left neg]
      decide)
    rw [WordBits.ltCheck_eq] at c
    split at c
    · exact absurd c (by decide)
    · rename_i hn
      rw [toNat_and_mask] at hn
      have := hZ neg
      omega
  · omega

/-- The negation of a negative `int128`, as a word and masked to 128 bits, reads its size. -/
private theorem negWord_toNat {X : U256} (hX : Blanc.CL.InI 128 X.toInt) (neg : X.toInt < 0) :
    (((Bytes.toU256 [] - X).and mask128).toNat : Int) = -X.toInt := by
  unfold Blanc.CL.InI at hX
  norm_num only at hX
  have hs : (Bytes.toU256 [] - X).toInt = -X.toInt := by
    rw [zeroWord, WordBits.U256.toInt_sub, show (0 : U256).toInt = 0 from rfl, Int.zero_sub]
    exact PoolManager.bmod_eq_self (k := 256) (by decide) (by norm_num only; omega)
      (by norm_num only; omega)
  have hn := WordBits.toNat_eq_toInt_of_nonneg (v := Bytes.toU256 [] - X) (by omega)
  rw [toNat_and_mask]
  omega

/-- One side of `validateMinOut`: a non-negative `int128` amount, compared unsigned in its low bits
with the minimum's low bits, is at least the minimum. -/
private theorem ge_of_minOut {X b : U256} (hX : Blanc.CL.InI 128 X.toInt)
    (h1 : X.sltCheck (Bytes.toU256 []) = 0)
    (h2 : ((mask128.and X).and mask128).ltCheck (b.and mask128) = 0) :
    ((b.toNat % 2 ^ 128 : Nat) : Int) ≤ X.toInt := by
  have nn : 0 ≤ X.toInt := by
    rw [WordBits.sltCheck_eq, zeroWord, show (0 : U256).toInt = 0 from rfl] at h1
    split at h1
    · exact absurd h1 (by decide)
    · omega
  unfold Blanc.CL.InI at hX
  norm_num only at hX
  have hn := WordBits.toNat_eq_toInt_of_nonneg nn
  rw [WordBits.ltCheck_eq, toNat_and_mask, toNat_mask_and, toNat_and_mask] at h2
  split at h2
  · exact absurd h2 (by decide)
  · rename_i hc
    omega

/-! ### The checks as bounds on the reply's words -/

/-- **`validateMaxIn` on the principal word bounds each side's charge, net of fees**, by the
maximum's low 128 bits. -/
theorem maxIn_sides {v1 v2 m0 m1 : U256} (fits : PrincipalFits v1 v2)
    (checked : MaxIn (principal v1 v2) m0 m1) :
    -(balanceDeltaPart v2.toNat 0 - balanceDeltaPart v1.toNat 0) ≤ ((m0.toNat % 2 ^ 128 : Nat) : Int) ∧
      -(balanceDeltaPart v2.toNat 1 - balanceDeltaPart v1.toNat 1) ≤
        ((m1.toNat % 2 ^ 128 : Nat) : Int) := by
  obtain ⟨i0, e0, i1, e1⟩ := principal_halves fits
  obtain ⟨c0, c1⟩ := checked
  rw [amt1_of_inI i0] at c0
  have g0 := neg_le_of_maxIn (negWord_toNat i0) c0
  have g1 := neg_le_of_maxIn (fun neg => by
    have h := negWord_toNat i1 neg
    have b := i1
    unfold Blanc.CL.InI at b
    norm_num only at b
    rw [toNat_and_mask]
    omega) c1
  rw [e0] at g0
  rw [e1] at g1
  exact ⟨g0, g1⟩

/-- **`validateMinOut` on the principal word bounds each side's credit, net of fees**, from below
by the minimum's low 128 bits. -/
theorem minOut_sides {v1 v2 m0 m1 : U256} (fits : PrincipalFits v1 v2)
    (checked : MinOut (principal v1 v2) m0 m1) :
    ((m0.toNat % 2 ^ 128 : Nat) : Int) ≤ balanceDeltaPart v2.toNat 0 - balanceDeltaPart v1.toNat 0 ∧
      ((m1.toNat % 2 ^ 128 : Nat) : Int) ≤
        balanceDeltaPart v2.toNat 1 - balanceDeltaPart v1.toNat 1 := by
  obtain ⟨i0, e0, i1, e1⟩ := principal_halves fits
  obtain ⟨s0, c0, s1, c1⟩ := checked
  rw [amt1_of_inI i0] at s0
  rw [amt1_of_inI i1] at s1
  have g0 := ge_of_minOut i0 s0 c0
  have g1 := ge_of_minOut i1 s1 c1
  rw [e0] at g0
  rw [e1] at g1
  exact ⟨g0, g1⟩

/-! ### The headlines' clauses -/

/-- **`ModReply`'s reply words are the headline's `replyWord`s.** -/
theorem replyWords_of_take {out : Bytes} {v1 v2 : U256} (len : 64 ≤ out.length)
    (h2 : v2 = Bytes.toU256 (out.take 32)) (h1 : v1 = Bytes.toU256 ((out.drop 32).take 32)) :
    v2.toNat = replyWord out 0 ∧ v1.toNat = replyWord out 1 := by
  unfold replyWord
  subst h2 h1
  rw [Nat.mul_zero, List.drop_zero, List.take_append_of_le_length (by omega),
    Nat.mul_one, List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  exact ⟨rfl, rfl⟩

/-- **An increase's checked reply is within the maxima** (`Charged`, clause 1): from the handler's
facts on the reply words `v2`, `v1` and the maxima words `m0`, `m1` it compared, which are the
asked maxima. -/
theorem principal_bound {ask : Headline.AddAsk} {out : Bytes} {v1 v2 m0 m1 : U256}
    (fits : PrincipalFits v1 v2) (checked : MaxIn (principal v1 v2) m0 m1)
    (r2 : v2.toNat = replyWord out 0) (r1 : v1.toNat = replyWord out 1)
    (a0 : m0.toNat = ask.max0.val) (a1 : m1.toNat = ask.max1.val) :
    ∀ side, -Headline.netOfFees out side ≤ ask.maxOn side := by
  obtain ⟨b0, b1⟩ := maxIn_sides fits checked
  rw [a0, Nat.mod_eq_of_lt ask.max0.isLt, r2, r1] at b0
  rw [a1, Nat.mod_eq_of_lt ask.max1.isLt, r2, r1] at b1
  intro side
  cases side
  · exact b0
  · exact b1

/-- **A decrease's checked reply meets the minima** (`Credited`, clause 1): from the handler's
facts on the reply words `v2`, `v1` and the minima words `m0`, `m1` it compared, which are the
asked minima. -/
theorem principal_bound_min {ask : Headline.RemoveAsk} {out : Bytes} {v1 v2 m0 m1 : U256}
    (fits : PrincipalFits v1 v2) (checked : MinOut (principal v1 v2) m0 m1)
    (r2 : v2.toNat = replyWord out 0) (r1 : v1.toNat = replyWord out 1)
    (a0 : m0.toNat = ask.min0.val) (a1 : m1.toNat = ask.min1.val) :
    ∀ side, (ask.minOn side : Int) ≤ Headline.netOfFees out side := by
  obtain ⟨b0, b1⟩ := minOut_sides fits checked
  rw [a0, Nat.mod_eq_of_lt ask.min0.isLt, r2, r1] at b0
  rw [a1, Nat.mod_eq_of_lt ask.min1.isLt, r2, r1] at b1
  intro side
  cases side
  · exact b0
  · exact b1

/-- `principal_bound`, with the reply words in `ModReply`'s form. -/
theorem principal_bound_of_take {ask : Headline.AddAsk} {out : Bytes} {v1 v2 m0 m1 : U256}
    (fits : PrincipalFits v1 v2) (checked : MaxIn (principal v1 v2) m0 m1) (len : 64 ≤ out.length)
    (h2 : v2 = Bytes.toU256 (out.take 32)) (h1 : v1 = Bytes.toU256 ((out.drop 32).take 32))
    (a0 : m0.toNat = ask.max0.val) (a1 : m1.toNat = ask.max1.val) :
    ∀ side, -Headline.netOfFees out side ≤ ask.maxOn side :=
  let r := replyWords_of_take len h2 h1
  principal_bound fits checked r.1 r.2 a0 a1

/-- `principal_bound_min`, with the reply words in `ModReply`'s form. -/
theorem principal_bound_min_of_take {ask : Headline.RemoveAsk} {out : Bytes} {v1 v2 m0 m1 : U256}
    (fits : PrincipalFits v1 v2) (checked : MinOut (principal v1 v2) m0 m1) (len : 64 ≤ out.length)
    (h2 : v2 = Bytes.toU256 (out.take 32)) (h1 : v1 = Bytes.toU256 ((out.drop 32).take 32))
    (a0 : m0.toNat = ask.min0.val) (a1 : m1.toNat = ask.min1.val) :
    ∀ side, (ask.minOn side : Int) ≤ Headline.netOfFees out side :=
  let r := replyWords_of_take len h2 h1
  principal_bound_min fits checked r.1 r.2 a0 a1

/-- A zero word has no part on either side. -/
private theorem balanceDeltaPart_zero (i : Fin 2) : balanceDeltaPart 0 i = 0 := by
  unfold balanceDeltaPart bits Blanc.CL.wrapI
  split <;> simp only [Nat.zero_div, Nat.zero_mod, Nat.cast_zero, Int.zero_emod] <;> decide

/-- **A mint's checked reply is within the maxima** (`Charged`, clause 1). The mint handler compares
the reply's first word `v2` itself with the maxima words `m0`, `m1` (`validateMaxIn`), which are the
asked maxima; with no fees reported (the reply's second word zero), that word is the charge net of
fees. -/
theorem principal_bound_mint {ask : Headline.AddAsk} {out : Bytes} {v2 m0 m1 : U256}
    (checked : MaxIn v2 m0 m1) (r2 : v2.toNat = replyWord out 0) (noFees : replyWord out 1 = 0)
    (a0 : m0.toNat = ask.max0.val) (a1 : m1.toNat = ask.max1.val) :
    ∀ side, -Headline.netOfFees out side ≤ ask.maxOn side := by
  have i0 : Blanc.CL.InI 128 (amt0 v2).toInt := by rw [amt0_toInt]; exact inI_part _ _
  have i1 : Blanc.CL.InI 128 (amt1 v2).toInt := by rw [amt1_toInt]; exact inI_part _ _
  obtain ⟨c0, c1⟩ := checked
  rw [amt1_of_inI i0] at c0
  have b0 := neg_le_of_maxIn (negWord_toNat i0) c0
  have b1 := neg_le_of_maxIn (fun neg => by
    have h := negWord_toNat i1 neg
    have b := i1
    unfold Blanc.CL.InI at b
    norm_num only at b
    rw [toNat_and_mask]
    omega) c1
  rw [amt0_toInt, a0, Nat.mod_eq_of_lt ask.max0.isLt, r2] at b0
  rw [amt1_toInt, a1, Nat.mod_eq_of_lt ask.max1.isLt, r2] at b1
  intro side
  cases side
  · unfold Headline.netOfFees
    rw [noFees, balanceDeltaPart_zero, Int.sub_zero]
    exact b0
  · unfold Headline.netOfFees
    rw [noFees, balanceDeltaPart_zero, Int.sub_zero]
    exact b1

/-- `principal_bound_mint`, with the reply words in `ModReply`'s form and the fees word zero. -/
theorem principal_bound_mint_of_take {ask : Headline.AddAsk} {out : Bytes} {v1 v2 m0 m1 : U256}
    (checked : MaxIn v2 m0 m1) (len : 64 ≤ out.length)
    (h2 : v2 = Bytes.toU256 (out.take 32)) (h1 : v1 = Bytes.toU256 ((out.drop 32).take 32))
    (noFees : v1 = 0) (a0 : m0.toNat = ask.max0.val) (a1 : m1.toNat = ask.max1.val) :
    ∀ side, -Headline.netOfFees out side ≤ ask.maxOn side := by
  obtain ⟨r2, r1⟩ := replyWords_of_take len h2 h1
  rw [noFees] at r1
  exact principal_bound_mint checked r2 r1.symm a0 a1

end Blanc.V4.Proof

import Blanc.Lift.AlmProxy.Frame
import Blanc.Lift.UniswapV4.PoolManager.LayoutBridge
import Blanc.Uniswap.V4.Headline.GasFigure
import Blanc.Uniswap.V4.Headline.WithdrawalVia
import Blanc.Uniswap.V4.Proof.WithdrawalEntryGas
import Blanc.Uniswap.V4.Proof.WithdrawalModifyGas

/-!
# `ALMProxy.doCall`: the gas it needs

`Lp.almProxyFigure L n`, the gas a `doCall` frame with a request of `L` bytes needs for the child
its `CALL` opens to be given at least `n` and for the frame to finish after it:

* `preCall L` before the `CALL` (`SLOAD` of the role priced cold, `2100`), then the `CALL`'s
  access (`2600`, cold), then the larger of `Lp.passing n` (all but one 64th of it is at least
  `n`) and `64 · postCall` (one 64th of it, which the `CALL` keeps, covers the `3104` the frame
  spends after the call, `EXTCODESIZE` priced cold).

`Lp.almProxyFigure_bound` is what `doCall_finishes` asks of the gas; the withdrawal requests
(`676` bytes unsubscribed, `964` subscribed) meet its length premise `2 ≤ rounds L`
(`rounds_676`, `rounds_964`).

The walk's premises from the statement's terms:

* `doCallReq_of`: a frame running the lifted runtime (`Blanc.Lift.AlmProxy.code`, lifted from
  the input whose hex is `almProxyRuntimeHex`) on `doCallData target data`, moving no value,
  under a walked fork, is a `DoCallReq` with `L = data.length`; its target word is the target
  (`tgtW_doCall`), and its request is `data` (`request_doCall`).
* `roleBits_of`: `HasControllerRole` of the caller makes the role byte the walk branches on
  nonzero, in a frame whose account is `almProxy`.
-/

namespace Blanc.V4

open Jaune Blanc.Lift Blanc.Lift.AlmProxy.Walk

/-- **The gas a `doCall` frame needs**, for a request of `L` bytes whose forwarded call needs `n`. -/
def Lp.almProxyFigure (L n : Nat) : Nat :=
  preCall L + 2600 + max (Lp.passing n) (64 * postCall)

/-- **What the figure gives**: at a start figure `G'` at least `G ≥ Lp.almProxyFigure L n` and an
access price `acc ≤ 2600`, the walk to the `CALL` and the access are paid, the child is given at
least `n`, and the frame keeps `postCall` after the child, whatever it returns. -/
theorem Lp.almProxyFigure_bound {L n G G' acc : Nat} (hG : Lp.almProxyFigure L n ≤ G)
    (h1 : G ≤ G') (hacc : acc ≤ 2600) :
    preCall L + 2600 ≤ G ∧ n ≤ except64th (G' - preCall L - acc) ∧
      ∀ g, postCall ≤ G' - preCall L - (except64th (G' - preCall L - acc) + acc) + g := by
  unfold Lp.almProxyFigure Lp.passing at hG
  unfold except64th
  unfold postCall at hG ⊢
  refine ⟨by omega, by omega, fun g => by omega⟩

theorem rounds_676 : 2 ≤ rounds 676 := by decide
theorem rounds_964 : 2 ≤ rounds 964 := by decide

/-! ### The call data -/

open Headline Blanc.Chain

theorem selDoCall_bytes : (wordOf selDoCall).drop 28 = [0x3a, 0xad, 0xa4, 0xd2] := by
  decide +kernel

/-- The window at the end of a prefix of length `m` reads the rest from its start. -/
theorem sliceD_append_drop {A B : Bytes} {m n : Nat} (hA : A.length = m) (d : UInt8) :
    (A ++ B).sliceD m n d = B.sliceD 0 n d := by
  unfold List.sliceD
  rw [List.drop_left' hA, List.drop_zero]

theorem sliceD_self (B : Bytes) (d : UInt8) : B.sliceD 0 B.length d = B :=
  sliceD_append_right (A := []) rfl rfl d

/-- A word at the head of what follows a prefix of length `m`. -/
theorem word_after {A : Bytes} {m : Nat} (x : U256) (rest : Bytes) (hA : A.length = m) :
    Bytes.toU256 ((A ++ (x.toBytes ++ rest)).sliceD m 32 0) = x := by
  have e := sliceD_self x.toBytes 0
  rw [U256.length_toBytes] at e
  rw [sliceD_append_drop hA, sliceD_append_left (by rw [U256.length_toBytes]) 0, e,
    U256.toU256_toBytes]

theorem addrWord_length (a : Address) : (addrWord a).length = 32 := U256.length_toBytes _
theorem wordOf_length (x : Nat) : (wordOf x).length = 32 := U256.length_toBytes _

theorem doCallData_length (target : Address) (data : Bytes) :
    (doCallData target data).length = 0x64 + 32 * rounds data.length := by
  unfold doCallData
  rw [List.length_append, List.length_append, List.length_append, Lp.abiBytes_length,
    selDoCall_bytes, addrWord_length, wordOf_length]
  unfold rounds
  simp only [List.length_cons, List.length_nil]
  omega

/-- `doCallData target data`, right-associated with the request's length word split off. -/
theorem doCallData_eq (target : Address) (data : Bytes) :
    doCallData target data = [0x3a, 0xad, 0xa4, 0xd2] ++ (target.toU256.toBytes ++
      ((Nat.toU256 64).toBytes ++ (data.length.toU256.toBytes ++ (data ++
        List.replicate ((32 - data.length % 32) % 32) 0)))) := by
  unfold doCallData Lp.abiBytes
  rw [selDoCall_bytes]
  simp only [List.append_assoc]
  rfl

/-- **The walk's request from the statement's call**. -/
theorem doCallReq_of {ctx : CallContext} {target : Address} {data : Bytes}
    (hcd : ctx.calldata = doCallData target data) (hc : ctx.code = Blanc.Lift.AlmProxy.code)
    (hf : WalkRules ctx.block.fork) (hv : ctx.value = 0) (hL : data.length < 2 ^ 32) :
    DoCallReq ctx data.length where
  code := hc
  fork := hf
  size := by rw [hcd, doCallData_length]
  sel := by
    rw [hcd, doCallData, selDoCall_bytes, show U256.toNat 0x0 = 0 from by decide +kernel,
      show U256.toNat 0xe0 = 224 from by decide +kernel]
    exact (selector_of_cons4 0x3a 0xad 0xa4 0xd2 _).trans (by decide +kernel)
  target := by
    rw [hcd, doCallData_eq, show U256.toNat 0x4 = 4 from by decide +kernel, word_after (m := 4) _ _ rfl]
    exact Address.toU256_toNat_lt target
  w24 := by
    rw [hcd, doCallData_eq, show U256.toNat 0x24 = 4 + 32 from by decide +kernel,
      ← List.append_assoc, word_after _ _ (by rw [List.length_append, U256.length_toBytes]; rfl)]
    rfl
  w44 := by
    rw [hcd, doCallData_eq, show U256.toNat 0x44 = 4 + 32 + 32 from by decide +kernel,
      ← List.append_assoc (target.toU256.toBytes), ← List.append_assoc]
    exact word_after _ _ (by simp only [List.length_append, U256.length_toBytes, List.length_cons, List.length_nil])
  len := hL
  value := hv

theorem tgtW_doCall {ctx : CallContext} {target : Address} {data : Bytes}
    (hcd : ctx.calldata = doCallData target data) : tgtW ctx = target.toU256 := by
  unfold tgtW
  rw [hcd, doCallData_eq, show U256.toNat 0x4 = 4 from by decide +kernel]
  exact word_after (m := 4) _ _ rfl

/-- The `CALL`'s data is the request. -/
theorem request_doCall {ctx : CallContext} {target : Address} {data : Bytes}
    (hcd : ctx.calldata = doCallData target data) (hL : data.length < 2 ^ 32) :
    ctx.calldata.sliceD (U256.toNat 0x64) data.length.toU256.toNat 0 = data := by
  rw [toNat_lit (by omega), hcd, doCallData_eq, show U256.toNat 0x64 = 4 + 32 + 32 + 32 from by
    decide +kernel, ← List.append_assoc (Nat.toU256 64).toBytes,
    ← List.append_assoc (target.toU256.toBytes), ← List.append_assoc]
  rw [sliceD_append_drop (by simp only [List.length_append, U256.length_toBytes, List.length_cons, List.length_nil]),
    sliceD_append_left (by omega) 0, sliceD_self]

/-! ### The role -/

theorem almControllerRole_word : almControllerRole.toU256 = roleW := by decide +kernel

/-- **`HasControllerRole` is the role byte the walk branches on.** -/
theorem roleBits_of {ctx : CallContext} {W : World} (hr : ctx.recipient = almProxy)
    (h : HasControllerRole W ctx.caller) : roleBits W ctx ≠ 0 := by
  unfold HasControllerRole at h
  have inner : hashSlot (mapPre (wordOf almControllerRole) 0) 0 =
      (keccakTwoWords roleW 0).toNat := by
    rw [wordOf, almControllerRole_word]
    exact Blanc.Lift.UniswapV4.PoolManager.hashSlot_mapPre_zero roleW 0
  rw [inner, addrWord, Blanc.Lift.UniswapV4.PoolManager.hashSlot_mapPre_zero, sload, toU256_toNat, bits, Nat.pow_zero,
    Nat.div_one] at h
  unfold roleBits roleWord
  rw [hr]
  intro e
  apply h
  have := congrArg U256.toNat e
  rw [U256.toNat_and, show (0xff : U256).toNat = 2 ^ 8 - 1 from by decide, Nat.and_comm,
    Nat.and_two_pow_sub_one_eq_mod, show (0 : U256).toNat = 0 from by decide] at this
  exact this

end Blanc.V4

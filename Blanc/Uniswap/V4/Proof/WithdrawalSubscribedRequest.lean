import Blanc.Uniswap.V4.Proof.WithdrawalRunSubscribed
import Blanc.Uniswap.V4.Headline.Withdrawal

/-!
# A subscribed position's request, as the multicall walk reads it

The headline's request for a position with a subscriber is `bundle (unsubscribeCall t) removal`
(`requestOf`); the multicall walk (`Lp.subscribed_run`) reads its call data as
`bundleCalldata (Lp.unsubscribeCalldata t) removal`. For a 676-byte removal call the two are the
same bytes (`bundle_unsubscribe_eq`).
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4
open Blanc.Lift.UniswapV4.PositionManager.GasMulticall (bundleCalldata bundleHead pad28)

/-- The headline's unsubscribe call is the walk's. -/
theorem unsubscribeCall_eq (t : U256) : unsubscribeCall t = Lp.unsubscribeCalldata t := by
  unfold unsubscribeCall Lp.unsubscribeCalldata
  rw [show (wordOf selUnsubscribe).drop 28 = [0xad, 0x0b, 0x27, 0xfb] by decide +kernel]
  unfold wordOf
  rw [toU256_toNat]

/-- **The bundled request is the walk's bundle**: for a 676-byte removal call, the headline's
`bundle (unsubscribeCall t) removal` is `bundleCalldata (Lp.unsubscribeCalldata t) removal`. -/
theorem bundle_unsubscribe_eq (t : U256) {removal : Bytes} (h : removal.length = 676) :
    bundle (unsubscribeCall t) removal = bundleCalldata (Lp.unsubscribeCalldata t) removal := by
  rw [unsubscribeCall_eq]
  have first : Lp.abiBytes (Lp.unsubscribeCalldata t) =
      wordOf 36 ++ Lp.unsubscribeCalldata t ++ pad28 := by
    unfold Lp.abiBytes
    rw [Lp.unsubscribeCalldata_length]
    rfl
  have second : Lp.abiBytes removal = wordOf 676 ++ removal ++ pad28 := by
    unfold Lp.abiBytes
    rw [h]
    rfl
  have size : (wordOf 36 ++ Lp.unsubscribeCalldata t ++ pad28).length = 96 := by
    rw [List.length_append, List.length_append, Lp.unsubscribeCalldata_length]
    rfl
  unfold bundle bundleCalldata
  simp only [first, second, size]
  rw [show bundleHead = (wordOf selMulticall).drop 28 ++ wordOf 32 ++
      (wordOf 2 ++ wordOf 64 ++ wordOf (64 + 96)) ++ wordOf 36 by decide +kernel,
    show wordOf 676 = (0x2a4 : U256).toBytes by decide +kernel]
  simp only [List.append_assoc]

end Blanc.V4.Headline

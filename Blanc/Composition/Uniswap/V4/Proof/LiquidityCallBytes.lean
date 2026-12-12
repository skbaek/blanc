import Blanc.Composition.Uniswap.V4.Proof.WithdrawalModifyCalldata
import Blanc.Composition.Uniswap.V4.Headline.IntegrityAdditions
import Blanc.Composition.Uniswap.V4.Headline.IntegrityRemovals
import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerModifyCall

/-!
# The increase's and decrease's call data, read as the headline's encoding

The increase and decrease handlers hand the manager's `modifyLiquidity` the call data
`posmCall st t liq d` (`HandlerSlippageWalks.decreaseWalkP` / `increaseWalkP`): `callBytes` over
the key words the position read at `0x2669` lays from the storage words filed under the token's
record, the record's two ticks, the liquidity change, the token as salt and the hook data. For the
position manager's storage (`Posm.word W`) this module reads those bytes as the headline's
encodings (`posmCall_add`, `posmCall_remove`): `addCalldata (Lp.position W t) ask` for a positive
change and `removeCalldata (Lp.position W t) ask` for a negative one, by the rewrites of
`Lp.modifyCalldata_eq`.
-/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4
open Blanc.Lift.UniswapV4.PositionManager.HandlerModifyCall (callBytes tickWord mask160 keyWords
  posmCall)
open Blanc.Lift.UniswapV4.PositionManager.HandlerFmp (keySlot)
open Blanc.Lift.UniswapV4.PositionManager.HandlerBurnCall (selBytes)
open Blanc.V4.Headline (addCalldata removeCalldata AddAsk RemoveAsk)

/-- **The key words of the call, from the position manager's storage, are the token's pool key's
id preimage** (`Lp.poolKey`). -/
theorem keyWords_idPre (W : World) (t : U256) :
    ((keyWords (Posm.word W) (Posm.word W (keccakTwoWords t (Bytes.toU256 [9])))).map
      U256.toBytes).flatten = (Lp.poolKey W t).idPre := by
  have m : mask160 = addrMask := by decide +kernel
  have p : Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 0, 0, 0, 0, 0, 0, 0] =
      0xffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000 := by decide +kernel
  have c1 : Bytes.toU256 [1] = 0x1 := by decide +kernel
  have c2 : Bytes.toU256 [2] = 0x2 := by decide +kernel
  have c9 : Bytes.toU256 [9] = 0x9 := by decide +kernel
  have c10 : Bytes.toU256 [10] = 0xa := by decide +kernel
  have c160 : Bytes.toU256 [160] = 0xa0 := by decide +kernel
  have c184 : Bytes.toU256 [184] = 0xb8 := by decide +kernel
  have cf : Bytes.toU256 [255, 255, 255] = 0xffffff := by decide +kernel
  unfold keyWords keySlot
  simp only [m, p, c1, c2, c9, c10, c160, c184, cf]
  unfold Lp.poolKey filedUnder Posm.decodeKey PoolKey.idPre
  simp only [show mapPre (wordOf (bits (Posm.info W t) 56 200 * 2 ^ 56)) Posm.poolKeysBase =
    Posm.poolKeyPre W t from rfl]
  simp only [Lp.poolKey_word0, Lp.poolKey_word1, Lp.poolKey_word2]
  rw [and_and_mask160, and_and_mask160, and_and_mask24, and_mask160_and_mask160,
    signextend_two_idem, signextend_two_idem]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.append_assoc]
  rw [signextend_toBytes]
  rfl

/-- The call's bytes after its key words: the two ticks of the token's record, the liquidity
word `l`, the token as salt and the hook data, as the headline encodes them. -/
theorem posmCall_eq (W : World) (t l : U256) (d : Bytes) :
    posmCall (Posm.word W) t l d =
      (wordOf selModifyLiquidity).drop 28 ++ (Lp.poolKey W t).idPre ++ intWord (Lp.position W t).lo ++
        intWord (Lp.position W t).hi ++ l.toBytes ++ (Lp.position W t).salt.toBytes ++
        wordOf 0x140 ++ Lp.abiBytes d := by
  have hsel : (wordOf selModifyLiquidity).drop 28 = selBytes := by decide +kernel
  have c2 : Bytes.toU256 [2] = 0x2 := by decide +kernel
  have c8 : Bytes.toU256 [8] = 0x8 := by decide +kernel
  have c9 : Bytes.toU256 [9] = 0x9 := by decide +kernel
  have c32 : Bytes.toU256 [32] = 0x20 := by decide +kernel
  have off : Bytes.toU256 [1, 64] = Nat.toU256 0x140 := by decide +kernel
  unfold posmCall callBytes
  rw [List.map_append, List.flatten_append, keyWords_idPre, hsel]
  unfold tickWord Lp.position Posm.decodePosition Lp.abiBytes
  simp only [c2, c8, c9, c32, off, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil]
  rw [signextend_two_idem, signextend_two_idem, signextend_toBytes, signextend_toBytes, Posm.info_eq]
  simp only [List.append_assoc]
  rfl

/-- **An increase's call is the headline's encoding of the addition**: with the liquidity word the
figure asked, the call's bytes from the position manager's storage at `W` are
`addCalldata (Lp.position W t) ask`. -/
theorem posmCall_add (W : World) (t : U256) (ask : AddAsk) :
    posmCall (Posm.word W) t (Nat.toU256 ask.liquidity.val) ask.hookData =
      addCalldata (Lp.position W t) ask := by
  rw [posmCall_eq]
  rfl

/-- **A decrease's call is the headline's encoding of the removal**: with the liquidity change the
negated amount asked, the call's bytes from the position manager's storage at `W` are
`removeCalldata (Lp.position W t) ask`. -/
theorem posmCall_remove (W : World) (t : U256) (ask : RemoveAsk) :
    posmCall (Posm.word W) t (Bytes.toU256 [] - Nat.toU256 ask.liquidity.val) ask.hookData =
      removeCalldata (Lp.position W t) ask := by
  rw [posmCall_eq, show Bytes.toU256 [] = 0x0 from by decide +kernel, zero_sub_toBytes]
  rfl

end Blanc.V4

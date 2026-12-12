import Blanc.Uniswap.V4.Proof.HistoricalBurnRead
import Blanc.Composition.Uniswap.V4.Proof.LiquidityCallBytes
import Blanc.Composition.Lift.UniswapV4.PositionManager.BurnLiquidityQuery

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.V4
open Blanc.Lift.UniswapV4.PoolManager
  (intW intW_tickOf encode160_ofV4 liftBase poolId)
open Blanc.Lift.UniswapV4.PositionManager.HandlerFmp (PosKeyMem liquidityQuerySlot)
open Blanc.Lift.UniswapV4.PositionManager.HandlerModifyCall (keyWords mask160)

private theorem mask_idem (x mask : U256) : (x.and mask).and mask = x.and mask := by
  apply WordBits.U256.eq_of_encode
  simp only [WordBits.encode_and, BitVec.and_assoc, BitVec.and_self]

private theorem mask_idem_left (x mask : U256) :
    (mask.and (mask.and x)).and mask = mask.and (mask.and x) := by
  apply WordBits.U256.eq_of_encode
  simp only [WordBits.encode_and]
  nth_rw 1 [BitVec.and_comm]
  rw [← BitVec.and_assoc, BitVec.and_self]

/-- The same-round key reader lays the pool id preimage that the liquidity helper hashes. -/
theorem burnRead_poolKeyBytes {M : Memory} {ptr t : U256} {w : World}
    (key : PosKeyMem M ptr (Posm.word w) (Posm.word w (keccakTwoWords t (Bytes.toU256 [9])))) :
    (M.read ptr.toNat 160).1 = (Lp.poolKey w t).idPre := by
  rw [← keyWords_idPre w t,
    Blanc.Lift.UniswapV4.PoolManager.Memory.read_five_words_eq _ _ key.w0 key.w1 key.w2 key.w3 key.w4]
  unfold keyWords
  simp only [mask160, mask_idem, mask_idem_left, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil]
  simp only [show Bytes.toU256 [2] = (2 : U256) from rfl, signextend_two_idem, List.append_assoc]

/-- The helper's actual four inputs at the burn encode the position in the token's record. -/
theorem burnReadSlot_of_positionKeyMem {M : Memory} {ptr t : U256} {w : World}
    (key : PosKeyMem M ptr (Posm.word w) (Posm.word w (keccakTwoWords t (Bytes.toU256 [9])))) :
    let info := Posm.word w (keccakTwoWords t (Bytes.toU256 [9]))
    liquidityQuerySlot M ptr Posm.addr (U256.signextend 2 (info >>> 8))
      (U256.signextend 2 (info >>> 32)) t = burnReadSlot (Lp.position w t) := by
  intro info
  have infoEq : info.toNat = Posm.info w t := (Posm.info_eq w t).symm
  unfold liquidityQuerySlot burnReadSlot liftBase poolId
  rw [burnRead_poolKeyBytes key, encode160_ofV4]
  rw [← intW_tickOf, ← intW_tickOf, tickOf_shiftRight, tickOf_shiftRight, infoEq]
  rfl

end Blanc.V4.Proof

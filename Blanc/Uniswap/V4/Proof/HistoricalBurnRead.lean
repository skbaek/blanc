import Blanc.Lift.UniswapV4.PoolManager.ExtsloadReply
import Blanc.Lift.UniswapV4.PoolManager.LayoutBridge

/-! The persistent word read by the burn's liquidity query, in the position layout. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.V4
open Blanc.Lift.UniswapV4.PoolManager (liftBase positionSlot positionWord positionPre_intW intW)
open Blanc.Lift.UniswapV4.PoolManager.ExtsloadReply (extsload_staticcall_reply)

/-- The word requested by the position manager's liquidity query for a position. -/
def burnReadSlot (p : Pos) : U256 :=
  positionSlot (liftBase p.key) p.owner (intW p.lo.val) (intW p.hi.val) p.salt

theorem burnReadSlot_toNat (p : Pos) :
    (burnReadSlot p).toNat = hashSlot (positionPre p) 0 := by
  have slot := (positionPre_intW p (0 : Fin 3)).symm
  rw [positionWord, show Nat.toU256 (0 : Fin 3).val = (0 : U256) from rfl, U256.add_zero] at slot
  exact slot

/-- The low 128 bits of the queried slot give the position's liquidity. -/
theorem burnReadSlot_liquidity (w : World) (p : Pos) :
    ((w.state.get manager).storage.get (burnReadSlot p)).toNat % 2 ^ 128 = positionLiquidity w p := by
  unfold positionLiquidity sload bits
  rw [show 2 ^ (0 : Nat) = 1 from rfl, Nat.div_one, ← burnReadSlot_toNat, Jaune.toU256_toNat]

/-- The burn's successful static query returns the position's raw liquidity word from the
world at the call site. -/
theorem burnRead_reply {nd : Frame.Run.Node} {sp : Spawn} {p : Pos}
    {gas target ii size oi os : U256} {rest : List U256}
    (opcode : nd.start.context.code.getOp nd.start.pc = some (.next (.message .staticcall)))
    (stack : nd.start.state.stack = gas :: target :: ii :: size :: oi :: os :: rest)
    (rules : nd.start.context.block.rules.stateGas = none) (spawn : nodeSpawn nd = some sp)
    (targetManager : target.toAddress = manager)
    (callee : sp.child.message.codeAddress = some manager)
    (ordinary : ¬ sp.child.message.context.block.rules.isPrecompile manager)
    (codeEq : sp.child.message.context.code = managerCode)
    (packet : sp.child.message.context.calldata = [0x1e, 0x2e, 0xae, 0xaf] ++ (burnReadSlot p).toBytes)
    {data : Bytes} {g : Nat} {meter : StateGasMeter} {w : World} {sub : Substate} {trail : Trail}
    (success : sp.result = .ok (.success data g meter w sub trail)) :
    data.length = 32 ∧ (Bytes.toU256 data).toNat % 2 ^ 128 = positionLiquidity nd.start.state.world p := by
  have reply := extsload_staticcall_reply opcode stack rules spawn callee ordinary
    (codeEq.trans Blanc.Lift.UniswapV4.PoolManager.code_eq_managerCode.symm) packet success
  rw [targetManager] at reply
  rw [reply, U256.length_toBytes, U256.toU256_toBytes]
  exact ⟨rfl, burnReadSlot_liquidity _ _⟩

end Blanc.V4.Proof

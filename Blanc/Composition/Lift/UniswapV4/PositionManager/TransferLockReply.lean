import Blanc.Lift.UniswapV4.PoolManager.ExttloadReply
import Blanc.Composition.Lift.UniswapV4.PositionManager.GasUnsubscribe

/-!
# The transfer guard's lock reply, at any gas

The position manager's lock check (`0x2f9c`, `TransferWalk.lockCheck`) is a `STATICCALL` of the
manager's `exttload(lockSlot)` that reverts unless the reply word is zero. `AtNode.staticcallReply`
(`TransferKit`) hands the walk, on the flag-`1` branch, the spawned child, its call data and its
success with the return data as output. This file turns that data into the word the guard decodes:
**the first 32 bytes of the reply are the manager's transient lock word in the world at the
guard**, whatever gas the `STATICCALL` granted (`ExttloadReply.exttload_staticcall_word`). The
child is entered on that world (a static spawn keeps it: `staticcallReply`'s `enteredWorld`), so
the same word is the one in the child's entered world.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.TransferLockReply

open Jaune Blanc.Lift Blanc.Chain
open Blanc.Lift.UniswapV4.PositionManager.GasToCall (managerWord)
open Blanc.Lift.UniswapV4.PositionManager.GasUnsubscribe (lockSlot)
open Blanc.Lift.UniswapV4.PoolManager.ExttloadReply (exttload_staticcall_word transientWord)

/-- **The lock reply at the guard**: at a `STATICCALL` node to the manager (its deployed code
installed at `managerWord`, not a precompile), whose input window holds `exttload(lockSlot)`'s call
data, a child that received that window and succeeded with output `returnData` replied with 32
bytes whose word is the manager's transient lock word in the world at the node. -/
theorem lockReply_word {nd : Frame.Run.Node} {mem : Memory} {gas ii size oi os : U256}
    {rest : List U256} {returnData : Bytes}
    (hop : nd.start.context.code.getOp nd.start.pc = some (.next (.message .staticcall)))
    (hst : nd.start.state.stack = gas :: managerWord :: ii :: size :: oi :: os :: rest)
    (rules : nd.start.context.block.rules.stateGas = none)
    (installed : (nd.start.state.world.state.get managerWord.toAddress).code = PoolManager.code)
    (notPrecompile : ¬ nd.start.context.block.rules.isPrecompile managerWord.toAddress)
    (packet : (mem.read ii.toNat size.toNat).1 = [0xf1, 0x35, 0xba, 0xaa] ++ lockSlot.toBytes)
    (reply : ∃ sp, nodeSpawn nd = some sp ∧
      sp.child.message.context.calldata = (mem.read ii.toNat size.toNat).1 ∧
      ∃ g meter w sub trail, sp.result = .ok (.success returnData g meter w sub trail)) :
    returnData.length = 32 ∧
      Bytes.toU256 (returnData.take 32) =
        (nd.start.state.world.transientStorage.getD managerWord.toAddress .empty).get lockSlot := by
  obtain ⟨sp, hsp, data, g, meter, w, sub, trail, success⟩ := reply
  exact exttload_staticcall_word hop hst rules hsp installed notPrecompile (data.trans packet) success

end Blanc.Lift.UniswapV4.PositionManager.TransferLockReply

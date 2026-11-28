import Blanc.Uniswap.V4.History
import Blanc.Chain.TokenPremise

/-!
# The PoolManager message classes for the token rule book

The recipient is the storage account, the target is the address selected by the call, and the
code address may differ under delegation. The opcode is read at the spawning visit. An entered
child can finish at entry and need not commit.
-/

namespace Blanc.V4

open Jaune Blanc.Chain

/-- The callbacks that the PoolManager sends to a pool's hook. -/
inductive HookCallback
  | beforeInitialize | afterInitialize
  | beforeAddLiquidity | afterAddLiquidity
  | beforeRemoveLiquidity | afterRemoveLiquidity
  | beforeSwap | afterSwap | beforeDonate | afterDonate

/-- The ABI selector for each hook callback. -/
def HookCallback.selector : HookCallback → Nat
  | .beforeInitialize => Chain.selector ("beforeInitialize(address," ++ keySig ++ ",uint160)")
  | .afterInitialize => Chain.selector ("afterInitialize(address," ++ keySig ++ ",uint160,int24)")
  | .beforeAddLiquidity =>
    Chain.selector ("beforeAddLiquidity(address," ++ keySig ++ ",(int24,int24,int256,bytes32),bytes)")
  | .afterAddLiquidity => selAfterAdd
  | .beforeRemoveLiquidity =>
    Chain.selector ("beforeRemoveLiquidity(address," ++ keySig ++ ",(int24,int24,int256,bytes32),bytes)")
  | .afterRemoveLiquidity => selAfterRemove
  | .beforeSwap => selBeforeSwap
  | .afterSwap => selAfterSwap
  | .beforeDonate => selBeforeDonate
  | .afterDonate => Chain.selector ("afterDonate(address," ++ keySig ++ ",uint256,uint256,bytes)")

/-- A message sent by the PoolManager, named by the target's role. -/
inductive Sent
  | transfer (currency recipient : Address) (amount : U256)
  | balanceOf (currency : Address)
  | hook (key : PoolKey) (callback : HookCallback)
  | unlockCallback (opener : Address)
  | payEther (recipient : Address) (amount : U256)

def Sent.isTransfer : Sent → Bool
  | .transfer .. => true
  | _ => false

/-- The observed opcode at a PoolManager spawn, including a child that finishes at entry. -/
def sentOpcode (v : Frame.Run.Visit) : UInt8 :=
  v.node.start.context.code[v.node.start.pc]?.getD 0

/-- An outbound site that enters the selected storage account through CALL or STATICCALL. -/
def DirectCallSite (v : Frame.Run.Visit) : Prop :=
  sentOpcode v = 0xf1 ∨ sentOpcode v = 0xfa

/-- The kind, target, storage context, value and calldata of a classified outbound message.
The original site also retains the selected code address. -/
def Sent.Matches (role : Sent) (v : Frame.Run.Visit) (sp : Spawn) : Prop :=
  let ctx := v.node.start.context
  let msg := sp.child.message
  let cd := msg.context.calldata
  let target := fun a => msg.target = some a ∧ msg.context.recipient = a
  ctx.recipient = manager ∧ msg.context.caller = manager ∧ msg.kind = .call ∧
    match role with
    | .transfer currency recipient amount =>
      sentOpcode v = 0xf1 ∧ target currency ∧ currency ≠ 0 ∧
        msg.context.isStatic = false ∧ msg.context.value = 0 ∧
        cd = (wordOf selTransfer).drop 28 ++ addrWord recipient ++ amount.toBytes
    | .balanceOf currency =>
      sentOpcode v = 0xfa ∧ target currency ∧ currency ≠ 0 ∧
        msg.context.isStatic = true ∧ msg.context.value = 0 ∧
        cd = (wordOf selBalanceOf).drop 28 ++ addrWord manager
    | .hook key cb =>
      sentOpcode v = 0xf1 ∧ target key.hooks ∧ msg.context.value = 0 ∧
        calldataSelector cd = cb.selector ∧ calldataKey cd 1 = key
    | .unlockCallback opener =>
      sentOpcode v = 0xf1 ∧ target opener ∧ opener = ctx.caller ∧ msg.context.value = 0 ∧
        calldataSelector cd = selector "unlockCallback(bytes)"
    | .payEther recipient amount =>
      sentOpcode v = 0xf1 ∧ target recipient ∧ msg.context.value = amount ∧ cd = []

end Blanc.V4

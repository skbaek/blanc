import Blanc.Lift.GasWalkPriced
import Blanc.Lift.Usdc.Impl.CheckTrie

/-! # Inputs to the USDC V2.2 transfer gas walk -/

namespace Blanc.Lift.Usdc.Impl.Payment

open Jaune Blanc.Lift

def balanceKey (a : Address) : U256 := keccakTwoWords a.toU256 9

abbrev word (ctx : CallContext) (W : World) (key : U256) : U256 :=
  (W.state.get ctx.recipient).storage.get key

abbrev balanceWord (ctx : CallContext) (W : World) (a : Address) : U256 :=
  word ctx W (balanceKey a)

/-- Inputs of the successful `transfer` branch as seen by the implementation frame. -/
structure Request (ctx : CallContext) (W : World) (y : Address) (x : U256) : Prop where
  runtime : ctx.code = Impl.code
  fork : WalkRules ctx.block.fork
  size : ctx.calldata.length = 68
  selector : Bytes.toU256 (ctx.calldata.sliceD 0 32 0) >>> 224 = 0xa9059cbb
  target : (Bytes.toU256 (ctx.calldata.sliceD 4 32 0)).toAddress = y
  amount : Bytes.toU256 (ctx.calldata.sliceD 36 32 0) = x
  value : ctx.value = 0
  nonstatic : ctx.isStatic = false
  unpaused : (word ctx W 1 / Nat.toU256 (2 ^ 160)) &&& 0xff = 0
  sourceBound : (balanceWord ctx W ctx.caller).toNat < 2 ^ 255
  fits : x.toNat ≤ (balanceWord ctx W ctx.caller).toNat
  creditBound : (balanceWord ctx W y).toNat + x.toNat < 2 ^ 255
  distinct : balanceKey ctx.caller ≠ balanceKey y
  sender : ctx.caller ≠ 0
  receiver : y ≠ 0

/-- The entry gas sufficient for the implementation, according to the recipient's word. -/
def budget (ctx : CallContext) (W : World) (y : Address) : Nat :=
  if balanceWord ctx W y = 0 then 33823 else 16722

theorem nextAt_trie {pc : Nat} {n : NextOp}
    (h : nextAtD (getOpT 15 codeTrie.bytes) pc n = true) : nextAt code pc n = true :=
  nextAt_of_agree (getOpT_eq codeTrie) h

theorem jumpAt_trie {pc : Nat} {j : JumpOp}
    (h : jumpAtD (getOpT 15 codeTrie.bytes) pc j = true) : jumpAt code pc j = true :=
  jumpAt_of_agree (getOpT_eq codeTrie) h

end Blanc.Lift.Usdc.Impl.Payment

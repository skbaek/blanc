import Blanc.Composition.Uniswap.V4.Exec.WithdrawalCheck

/-!
# The widened request reproduces a real withdrawal's calldata

Mainnet transaction `0x877164026c3076153a0966ac5dca9396dc29c4a06adaf270470593e093360275` (block
26,505,970, index 115), type 2, nonce `0x170`, from `0xf156d173e3d6b29d145aa82518781b8ddad6ee90`
to the position manager, removes all the liquidity of position 484266. Its data, 676 bytes, is
copied below verbatim from the node's `eth_getTransactionByHash` reply (the evidence file
`application/484266-26505969/signed-transaction.json` of the goal's private record), one ABI
word per line after the selector.

The check: `requestOf held ask` (`Headline/Withdrawal.lean`) is exactly those bytes, for

* `held`: position 484266, owned by the sender, in the pool whose key was read from its
  `Initialize` event at block 26,186,893 (ether and USDC, dynamic fee `0x800000`, tick spacing 4,
  the hook `0x000022ec…3cc0`), with liquidity 322159311521136 at the end of block 26,505,969 and
  no subscriber;
* `ask`: that whole liquidity, paid to the owner, named by the sender's alias `1` (`toSender`),
  deadline 1795777417, a minimum of 1190205209557287740 wei of ether and none of USDC.

So the statements' request covers what Uniswap's interface sent. The controls below show that the
check bites: a deadline one second later, the owner named plainly instead of by the alias, and no
minima each give other bytes.

Only the request's bytes are checked here, by evaluation (`#guard`). The block's header
(timestamp 1795775627, so `NotPastIn` holds with 1790 seconds to spare) and the run of the
transaction are not.
-/

namespace Blanc.V4.Witness.WidenedRequest

open Jaune Blanc.V4 Blanc.V4.Headline Blanc.V4.Witness.Withdrawal

/-- The data of the transaction, verbatim. -/
def txData : String :=
    "dd46508f" ++
    "0000000000000000000000000000000000000000000000000000000000000040" ++
    "000000000000000000000000000000000000000000000000000000006b096389" ++
    "0000000000000000000000000000000000000000000000000000000000000240" ++
    "0000000000000000000000000000000000000000000000000000000000000040" ++
    "0000000000000000000000000000000000000000000000000000000000000080" ++
    "0000000000000000000000000000000000000000000000000000000000000002" ++
    "0111000000000000000000000000000000000000000000000000000000000000" ++
    "0000000000000000000000000000000000000000000000000000000000000002" ++
    "0000000000000000000000000000000000000000000000000000000000000040" ++
    "0000000000000000000000000000000000000000000000000000000000000120" ++
    "00000000000000000000000000000000000000000000000000000000000000c0" ++
    "00000000000000000000000000000000000000000000000000000000000763aa" ++
    "000000000000000000000000000000000000000000000000000125008f530570" ++
    "00000000000000000000000000000000000000000000000010847555057b433c" ++
    "0000000000000000000000000000000000000000000000000000000000000000" ++
    "00000000000000000000000000000000000000000000000000000000000000a0" ++
    "0000000000000000000000000000000000000000000000000000000000000000" ++
    "0000000000000000000000000000000000000000000000000000000000000060" ++
    "0000000000000000000000000000000000000000000000000000000000000000" ++
    "000000000000000000000000a0b86991c6218b36c1d19d4a2e9eb0ce3606eb48" ++
    "0000000000000000000000000000000000000000000000000000000000000001"

/-- The position's owner, the transaction's sender. -/
def owner : Address := 0xf156d173e3d6b29d145aa82518781b8ddad6ee90

/-- The pool, from its `Initialize` event at block 26,186,893. -/
def pool : PoolKey where
  currency0 := 0
  currency1 := 0xa0b86991c6218b36c1d19d4a2e9eb0ce3606eb48
  fee := ⟨0x800000, by decide⟩
  tickSpacing := tickIx 4
  hooks := 0x000022ec4ebd6b12294396e852e4c3876b253cc0

/-- The position as read at the end of block 26,505,969. -/
def held : Holding where
  t := (484266 : Nat).toU256
  owner := owner
  pool := pool
  liquidity := 322159311521136
  subscribed := false

/-- What the owner asked for. -/
def ask : Ask where
  amount := 322159311521136
  recipient := owner
  gas := ⟨0, 0⟩
  deadline := 1795777417
  min0 := ⟨1190205209557287740, by decide⟩
  min1 := ⟨0, by decide⟩
  toSender := true

-- The data is 676 bytes.
#guard (Hex.toBytes txData).map List.length == some 676

-- The request for the ask is the transaction's data.
#guard Hex.toBytes txData == some (requestOf held ask)

-- The ask fits the position as read (`askFits_of_check`): the amount, the liquidity, the
-- recipient (the alias names the owner) and the pool.
#guard askFitsB held ask

-- Controls: each one-word change gives other bytes.
#guard Hex.toBytes txData != some (requestOf held { ask with deadline := ask.deadline + 1 })
#guard Hex.toBytes txData != some (requestOf held { ask with toSender := false })
#guard Hex.toBytes txData != some (requestOf held { ask with min0 := ⟨0, by decide⟩ })
-- The earlier statements' request (no deadline, no minima, the recipient named plainly) is not it.
#guard Hex.toBytes txData != some (requestFor held ask.amount ask.recipient noDeadline)

end Blanc.V4.Witness.WidenedRequest

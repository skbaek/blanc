import Blanc.Uniswap.V4.Layout

/-!
# Checks that the layout's constants are the deployed contract's

Each `#guard` evaluates a constant the statements use and compares it with a value read
independently (the Python check in `evidence/blanc-uniswap-line-v1/statements/v4/`, which found
each of them in the deployed runtime: the four transient slots as `PUSH32` operands, the outgoing
selectors as left-aligned `PUSH32` operands, the incoming ones in the dispatcher). A wrong string,
signature or hash fails the module.
-/

namespace Blanc.V4

-- The runtime has its recorded length.
#guard managerCode.size = 24009

-- The runtime embeds the manager's address at bytes 13,618 to 13,637 (the immutable at 13,606).
#guard (managerCode.toList.drop 13618).take 20 = (addrWord manager).drop 12

-- The transient constants.
#guard unlockedSlot = 0xc090fc4683624cfc3884e9d8de5eca132f2d0ec062aff75d43c0465d5ceeab23
#guard countSlot = 0x7d4b3164c6e45b97e7d87b7125a44c5828d005af88f9d751cfd78729c5d99a0b
#guard syncedReserveSlot = 0x1e0745a7db1623981f0b2a5d4232364c00787266eb75ad546f190e6cebe9bd95
#guard syncedCurrencySlot = 0x27e098c505d44ec3574004bca052aabf76bd35004c182099d8c575fb238593b9

-- The selectors.
#guard selTransfer = 0xa9059cbb
#guard selBalanceOf = 0x70a08231
#guard selSwap = 0xf3cd914c
#guard selDonate = 0x234266d7
#guard selBeforeSwap = 0x575e24b4
#guard selAfterSwap = 0xb47b2fb1
#guard selBeforeDonate = 0xb6a8b0fa
#guard selAfterAdd = 0x9f063efc
#guard selAfterRemove = 0x6c2bbe7e

-- The pool-id encoding: the ETH/USDC 0.05% pool (currency0 ether, currency1 USDC, fee 500, tick
-- spacing 10, no hook) has the id the manager reports for it on mainnet.
#guard (PoolKey.mk 0 0xa0b86991c6218b36c1d19d4a2e9eb0ce3606eb48 500 10 0).idPre.length = 160
#guard (PoolKey.mk 0 0xa0b86991c6218b36c1d19d4a2e9eb0ce3606eb48 500 10 0).id =
  0x21c67e77068de97969ba93d4aab21826d33ca12bb9f565d8496e8fda8a82ca27

-- The position key and a tick record's slot, with negative ticks, against the Python encoding.
#guard (Pos.mk (PoolKey.mk 0 0xa0b86991c6218b36c1d19d4a2e9eb0ce3606eb48 500 10 0)
  0xbD216513d74C8cf14cf4747E6AaA6420FF64ee9e (-887270) 887270 12345).keyPre.length = 58
#guard (Pos.mk (PoolKey.mk 0 0xa0b86991c6218b36c1d19d4a2e9eb0ce3606eb48 500 10 0)
  0xbD216513d74C8cf14cf4747E6AaA6420FF64ee9e (-887270) 887270 12345).key32 =
  0x95f828b5060ad983db3f2b8bf8f3a3ecebfa259188c0e5df3db3abdf6b394fe9
#guard hashSlot (tickPre (PoolKey.mk 0 0xa0b86991c6218b36c1d19d4a2e9eb0ce3606eb48 500 10 0) (-887270)) 0 =
  0xcc9c250da8f54017fe4b8d73e8fb283f749b91c6e2c874540fb2cf552132d564

end Blanc.V4

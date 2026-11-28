import Blanc.Uniswap.V4.Layout
import Blanc.Chain.TokenPremise

/-!
# Checks that the layout's constants are the deployed contract's

Each `#guard` evaluates a constant the statements use and compares it with a value read
independently (the Python check in `evidence/blanc-uniswap-line-v1/statements/v4/`, which found
each of them in the deployed runtime: the four transient slots as `PUSH32` operands, the outgoing
selectors as left-aligned `PUSH32` operands, the incoming ones in the dispatcher). A wrong string,
signature or hash fails the module.
-/

namespace Blanc.V4

open Jaune Blanc.Chain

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
#guard (PoolKey.mk 0 0xa0b86991c6218b36c1d19d4a2e9eb0ce3606eb48 500 (tickIx 10) 0).idPre.length = 160
#guard (PoolKey.mk 0 0xa0b86991c6218b36c1d19d4a2e9eb0ce3606eb48 500 (tickIx 10) 0).id =
  0x21c67e77068de97969ba93d4aab21826d33ca12bb9f565d8496e8fda8a82ca27

-- The position key and a tick record's slot, with negative ticks, against the Python encoding
-- (the author's own; the chain check below is the independent one).
#guard (Pos.mk (PoolKey.mk 0 0xa0b86991c6218b36c1d19d4a2e9eb0ce3606eb48 500 (tickIx 10) 0)
  0xbD216513d74C8cf14cf4747E6AaA6420FF64ee9e (tickIx (-887270)) (tickIx 887270) 12345).keyPre.length = 58
#guard (Pos.mk (PoolKey.mk 0 0xa0b86991c6218b36c1d19d4a2e9eb0ce3606eb48 500 (tickIx 10) 0)
  0xbD216513d74C8cf14cf4747E6AaA6420FF64ee9e (tickIx (-887270)) (tickIx 887270) 12345).key32 =
  0x95f828b5060ad983db3f2b8bf8f3a3ecebfa259188c0e5df3db3abdf6b394fe9
#guard hashSlot (tickPre (PoolKey.mk 0 0xa0b86991c6218b36c1d19d4a2e9eb0ce3606eb48 500 (tickIx 10) 0) (-887270)) 0 =
  0xcc9c250da8f54017fe4b8d73e8fb283f749b91c6e2c874540fb2cf552132d564

/-! ### The contract's widths exclude the review's aliases (finding C)

The raw encoders reduce a field modulo its width, so out of width two "different" values read the
same words. A key's fee is a `UInt24`, its spacing and a position's ticks `TickIndex`es (`int24`s)
and a salt a `U256`, so no key or position the statements range over is out of width: the
aliasing values below are not values of those types. -/

/-- The ETH/USDC 0.05% pool's key. -/
def ethUsdc : PoolKey := PoolKey.mk 0 0xa0b86991c6218b36c1d19d4a2e9eb0ce3606eb48 500 (tickIx 10) 0

/-- The position manager, the owner of every position it mints. -/
def posm : Address := 0xbD216513d74C8cf14cf4747E6AaA6420FF64ee9e

-- A salt `2^256` higher encodes the same word; a `U256` salt cannot be it.
#guard wordOf (12345 + 2 ^ 256) = wordOf 12345
#guard (Nat.toU256 (12345 + 2 ^ 256)).toNat = 12345
-- A tick `2^24` higher packs to the same three bytes of the position key, and is not an `int24`.
#guard (wordOf (Blanc.CL.wrapU 24 (-887270 + 2 ^ 24))).drop 29 = (wordOf (Blanc.CL.wrapU 24 (-887270))).drop 29
#guard ¬ Blanc.CL.InI 24 (-887270 + 2 ^ 24)
-- A tick `2^256` higher reads the same tick record, and is not an `int24`.
#guard tickPre ethUsdc (-887270 + 2 ^ 256) = tickPre ethUsdc (-887270)
#guard ¬ Blanc.CL.InI 24 (-887270 + 2 ^ 256)
-- A fee `2^256` higher encodes the same word, and is not a `uint24`.
#guard wordOf (500 + 2 ^ 256) = wordOf 500
#guard ¬ (500 + 2 ^ 256 < 2 ^ 24)

/-! ### The layout against the chain (finding E, item 6)

At block 26,509,023 (`0x1947edf`, hash `0x33827564…5d75b`), dRPC and PublicNode answered
identically (`evidence/blanc-uniswap-line-v1/statements/v4/data/chain-layout.json`, fetched and
checked by `scripts/chain_layout.py`): the PoolManager's `extsload` at the slots below returned the
words below, and the deployed StateView lens (`getPositionInfo`, `getTickInfo`, `getSlot0`, which
compute the slots with the deployed `StateLibrary`) returned the decoded values below. The live
position is the position manager's, ticks `[-202540, -201640)`, salt `0x826c2` (its token id), on
the ETH/USDC 0.05% pool, from a `ModifyLiquidity` log with a positive delta.

The guards check that the Lean layout computes those slots, and that the Lean readers, run on a
world holding exactly those words at those slots, decode StateView's values. -/

/-- The live position. -/
def chainPos : Pos := Pos.mk ethUsdc posm (tickIx (-202540)) (tickIx (-201640)) 0x826c2
#guard poolBase ethUsdc = 0xda8cac368d67cd2f2d8aaa5cc531768e0fa3b1d205c5c5de60da078e1f59bdfc
#guard chainPos.key32 = 0x0a16bf03656ff8c299576076c07f751e15730d0147975d5c49ab60fd91b9b9eb
#guard hashSlot (positionPre chainPos) 0 = 0xa10a605f787d7b9caa75e8830ab867ebf24572bc8e5a0dad75bfd44ed63b0db0
#guard hashSlot (tickPre ethUsdc (-202540)) 0 = 0x97d204b6d3169abeceecf2918ed8f5a91af4e2d07df7c9a8ae4cc262e4a2f79d

/-- The words `extsload` returned, at the slots the script queried. -/
def chainWords : List (Nat × Nat) :=
  [ (0xda8cac368d67cd2f2d8aaa5cc531768e0fa3b1d205c5c5de60da078e1f59bdfc,
      0x1f407d07dfcea5d00000000000000000002ac8132726499c5e1cecc),
    (0xa10a605f787d7b9caa75e8830ab867ebf24572bc8e5a0dad75bfd44ed63b0db0, 0x17da90977ee9),
    (0xa10a605f787d7b9caa75e8830ab867ebf24572bc8e5a0dad75bfd44ed63b0db1,
      0x460824113e3f3025dcbf4a2167a973d78bf),
    (0xa10a605f787d7b9caa75e8830ab867ebf24572bc8e5a0dad75bfd44ed63b0db2,
      0x310fac0672b349a6f5aad2bde97a),
    (0x97d204b6d3169abeceecf2918ed8f5a91af4e2d07df7c9a8ae4cc262e4a2f79d,
      0x20a0c70444135000000000000000000020a0c70444135),
    (0x97d204b6d3169abeceecf2918ed8f5a91af4e2d07df7c9a8ae4cc262e4a2f79e,
      0x113366e250bcafe43a09ed405745cb0fb3b),
    (0x97d204b6d3169abeceecf2918ed8f5a91af4e2d07df7c9a8ae4cc262e4a2f79f,
      0x78b4f54b1094ec65a5b06930e53) ]

/-- A world whose manager holds exactly those words. -/
def chainWorld : World :=
  let st : Storage := chainWords.foldl (fun (m : Std.TreeMap U256 U256 compare) (k, v) =>
    m.insert k.toU256 v.toU256) Std.TreeMap.empty
  ⟨(Std.TreeMap.empty : State).insert manager ⟨1, 0, st, managerCode⟩, .empty, .emptyWithCapacity⟩

-- StateView's `getPositionInfo`: liquidity and both fee snapshots.
#guard positionLiquidity chainWorld chainPos = 26227496156905
#guard positionLast chainWorld chainPos 0 = 0x460824113e3f3025dcbf4a2167a973d78bf
#guard positionLast chainWorld chainPos 1 = 0x310fac0672b349a6f5aad2bde97a
-- StateView's `getTickInfo` of the lower tick.
#guard (tickInfo chainWorld ethUsdc (-202540)).liquidityGross = 573998492827957
#guard (tickInfo chainWorld ethUsdc (-202540)).liquidityNet = 573998492827957
#guard (tickInfo chainWorld ethUsdc (-202540)).feeGrowthOutside0 = 0x113366e250bcafe43a09ed405745cb0fb3b
#guard (tickInfo chainWorld ethUsdc (-202540)).feeGrowthOutside1 = 0x78b4f54b1094ec65a5b06930e53
-- StateView's `getSlot0`: price, tick, protocol fee, LP fee.
#guard sqrtPrice chainWorld ethUsdc = 0x2ac8132726499c5e1cecc
#guard tick chainWorld ethUsdc = -202147
#guard protocolFee chainWorld ethUsdc = 0x7d07d
#guard lpFee chainWorld ethUsdc = 500

end Blanc.V4

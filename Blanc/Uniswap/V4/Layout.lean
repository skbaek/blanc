import Jaune.FrameRun.CallsHistory
import Jaune.MessageCall.KeccakFacts
import Blanc.CL.Swap
import Blanc.Chain.Slots
import Blanc.Chain.Account
import Blanc.Chain.StorageWord
import Blanc.Uniswap.V4.Code

/-!
# The PoolManager's storage, as the deployed contract lays it out (v4-core `v4.0.0`)

Every reader below reads one or more words of the manager's persistent storage
(`World.state`, the account at `manager`) or of its transient storage (`World.transientStorage`),
at the slot the deployed source computes, and decodes the word at the contract's own width.
Nothing here is a model: each reader is a function of the world.

**Where each slot comes from** (v4-core `v4.0.0`; `PoolManager is IPoolManager, ProtocolFees,
NoDelegateCall, ERC6909Claims, Extsload, Exttload`, `ProtocolFees is IProtocolFees, Owned`):

| reader | slot | source |
|---|---|---|
| `owner` | 0 | `Owned.owner` |
| `protocolFeesAccrued c` | `keccak(c ‖ 1)` | `ProtocolFees.protocolFeesAccrued` |
| `claimBalance h c` | `keccak(id ‖ keccak(h ‖ 4))`, `id = uint160(c)` | `ERC6909.balanceOf`, `CurrencyLibrary.toId` |
| a pool's state | base `b = keccak(poolId ‖ 6)` | `PoolManager._pools`; `StateLibrary.POOLS_SLOT = 6` |
| `slot0` | `b` | price `[0,160)`, tick `[160,184)` (int24), protocol fee `[184,208)`, LP fee `[208,232)` |
| `feeGrowthGlobal0/1` | `b + 1`, `b + 2` | `Pool.State` |
| `liquidity` | `b + 3`, low 128 bits | `Pool.State` |
| a tick record | `keccak(tick ‖ (b + 4))`, then `+1`, `+2` | gross low 128, net high 128 (int128); outside growths |
| a bitmap word | `keccak(wordPos ‖ (b + 5))` | `Pool.State.tickBitmap` |
| a position | `keccak(positionKey ‖ (b + 6))`, then `+1`, `+2` | liquidity (uint128); both fee snapshots |
| transient: unlocked | `keccak("Unlocked") − 1` | `Lock.IS_UNLOCKED_SLOT` |
| transient: count | `keccak("NonzeroDeltaCount") − 1` | `NonzeroDeltaCount` |
| transient: delta | `keccak(target ‖ currency)` | `CurrencyDelta._computeSlot` |
| transient: synced currency, reserve | `keccak("Currency") − 1`, `keccak("ReservesOf") − 1` | `CurrencyReserves` |

The four transient constants are computed here from their strings, as the source defines them;
each was found as a `PUSH32` in the deployed runtime (`evidence/.../statements/v4/`). The
persistent bases 1, 4 and 6 and the slot-0 packing are read from the source's declarations and
libraries, not from the bytes; the sheet lists that check as open. A mapping key of a signed type
(`int24` tick, `int16` word position) is its two's-complement 256-bit word; an address key is
left-padded.

**Hash preimages.** Each reader names the byte strings it hashes (`…Pre`), so that the hash premise
(`Blanc.V4.HashesApart`: `Blanc.Chain.SlotsApart` pinned to the manager) can range over exactly the words a statement reads.
-/

namespace Blanc.V4

open Jaune Blanc.Chain

/-! ### Addresses and words -/

/-- The PoolManager's mainnet address, which its runtime embeds (bytes 13,618 to 13,637). -/
def manager : Address := 0x000000000004444c5dc75cB358380D2e3dE08A90

/-! ### Reading words

The readers below read the manager's words with `Blanc.Chain.sload manager` and
`Blanc.Chain.tload manager` (`Blanc/Chain/Account.lean`). -/

/-! ### The contract's widths, as types

The key and position fields carry the contract's widths in their types, so a key or position
the statements range over is always one the contract can hold (finding C of the review: the
encoders reduce a field modulo its width, so a field outside its width would alias one inside
it). On these types the encodings (`PoolKey.idPre`, `Pos.keyPre`, `tickPre`) are injective. The
layout readers below take the raw `Int` and `Nat` values (`↑t`, `x.toNat`). -/

/-- **A tick index**, or a tick spacing: an `int24`, from `-2^23` to `2^23 - 1`. -/
abbrev TickIndex : Type := {t : Int // Blanc.CL.InI 24 t}

/-- **A `uint24`**: a number below `2^24` (a pool's fee). -/
abbrev UInt24 : Type := Fin (2 ^ 24)

/-- **A side of a pool**: its `currency0` or its `currency1`. -/
inductive Side where
  | token0
  | token1
deriving DecidableEq, Repr

/-- A side's index in the contract's pairs (`amount0`/`amount1`, `feeGrowthGlobal0/1`). -/
def Side.idx : Side → Fin 2
  | .token0 => 0
  | .token1 => 1

/-- An `int24` from an integer, wrapped at 24 bits (it is the integer itself when that is an
`int24`). Used by the execution harness, whose ticks are `Int`s, and by the withdrawal statement
(`Blanc/Uniswap/V4/Withdrawal.lean`) to read the packed ticks and tick spacing of the position
manager's records. -/
def TickIndex.ofInt (t : Int) : TickIndex := ⟨Blanc.CL.wrapI 24 t, Blanc.CL.wrapI_inI (by decide) t⟩

/-- A tick index literal, its width decided (for the harness and the checks). -/
def tickIx (t : Int) (h : Blanc.CL.InI 24 t := by decide) : TickIndex := ⟨t, h⟩

/-! ### Keys -/

/-- A pool key (`PoolKey`): the two currencies, the fee (a `uint24`), the tick spacing (an
`int24`) and the hook. The currency `0` is native ether. -/
structure PoolKey where
  currency0 : Address
  currency1 : Address
  fee : UInt24
  tickSpacing : TickIndex
  hooks : Address
deriving DecidableEq

/-- The 160 bytes `PoolId.toId` hashes: the key's five fields as memory words (`int24`
sign-extended). -/
def PoolKey.idPre (k : PoolKey) : Bytes :=
  addrWord k.currency0 ++ addrWord k.currency1 ++ wordOf k.fee ++ intWord k.tickSpacing ++
    addrWord k.hooks

/-- The pool id, `keccak256(key)`. -/
def PoolKey.id (k : PoolKey) : Nat := keccakN k.idPre

/-- The side of `k` that currency `c` is: `0` for `currency0`, `1` for `currency1`, none if `k`
does not trade `c`. -/
def PoolKey.side (k : PoolKey) (c : Address) : Option (Fin 2) :=
  if c = k.currency0 then some 0 else if c = k.currency1 then some 1 else none

/-- A position in the manager's books: a pool, its owner (for a liquidity provider through the
position manager, the position manager), its two ticks (`int24`s, in either order: the contract
refuses `lo ≥ hi` when liquidity is added, and a position it never accepted holds nothing) and its
salt (a `bytes32`). -/
structure Pos where
  key : PoolKey
  owner : Address
  lo : TickIndex
  hi : TickIndex
  salt : U256
deriving DecidableEq

/-- The 58 bytes `Position.calculatePositionKey` hashes: `abi.encodePacked(owner, tickLower,
tickUpper, salt)`, the ticks as three-byte two's complement. -/
def Pos.keyPre (p : Pos) : Bytes :=
  (addrWord p.owner).drop 12 ++ (wordOf (Blanc.CL.wrapU 24 p.lo)).drop 29 ++
    (wordOf (Blanc.CL.wrapU 24 p.hi)).drop 29 ++ wordOf p.salt.toNat

/-- The position key. -/
def Pos.key32 (p : Pos) : Nat := keccakN p.keyPre

/-! ### The persistent layout -/

/-- `owner`: slot 0. -/
def ownerSlot : Nat := 0

/-- Preimage of `protocolFeesAccrued[c]`. -/
def feesPre (c : Address) : Bytes := mapPre (addrWord c) 1

/-- The accrued protocol fees of currency `c`, as stored (a `uint256`, added to unchecked). -/
def protocolFeesAccrued (w : World) (c : Address) : Nat := sload manager w (hashSlot (feesPre c) 0)

/-- The ERC-6909 id of a currency: `uint256(uint160(c))`. -/
def currencyId (c : Address) : Nat := c.toU256.toNat

/-- Preimages of `balanceOf[h][id]`: the inner `keccak(h ‖ 4)` and the outer `keccak(id ‖ inner)`. -/
def claimInnerPre (h : Address) : Bytes := mapPre (addrWord h) 4
def claimOuterPre (h : Address) (c : Address) : Bytes :=
  mapPre (wordOf (currencyId c)) (keccakN (claimInnerPre h))

/-- The ERC-6909 claim balance of holder `h` in currency `c`. -/
def claimBalance (w : World) (c : Address) (h : Address) : Nat :=
  sload manager w (hashSlot (claimOuterPre h c) 0)

/-- Preimage of a pool's base slot, `_pools[id]`. -/
def poolPre (k : PoolKey) : Bytes := mapPre (wordOf k.id) 6

/-- A pool's base slot. -/
def poolBase (k : PoolKey) : Nat := hashSlot (poolPre k) 0

/-- `slot0` of a pool. -/
def slot0 (w : World) (k : PoolKey) : Nat := sload manager w (poolBase k)

/-- The stored price, `slot0.sqrtPriceX96`. -/
def sqrtPrice (w : World) (k : PoolKey) : Nat := bits (slot0 w k) 0 160

/-- The stored tick, `slot0.tick` (int24). -/
def tick (w : World) (k : PoolKey) : Int := Blanc.CL.wrapI 24 (bits (slot0 w k) 160 24)

/-- The packed protocol fee, `slot0.protocolFee`. -/
def protocolFee (w : World) (k : PoolKey) : Nat := bits (slot0 w k) 184 24

/-- The LP fee, `slot0.lpFee`. -/
def lpFee (w : World) (k : PoolKey) : Nat := bits (slot0 w k) 208 24

/-- A side's global fee growth, `feeGrowthGlobal{0,1}X128`. -/
def feeGrowthGlobal (w : World) (k : PoolKey) (i : Fin 2) : Nat :=
  sload manager w ((poolBase k + 1 + i.val) % 2 ^ 256)

/-- The active liquidity, `liquidity` (uint128). -/
def liquidity (w : World) (k : PoolKey) : Nat := bits (sload manager w ((poolBase k + 3) % 2 ^ 256)) 0 128

/-- Preimage of the tick record of tick `t`. -/
def tickPre (k : PoolKey) (t : Int) : Bytes := mapPre (intWord t) ((poolBase k + 4) % 2 ^ 256)

/-- A tick's gross liquidity, the low 128 bits of its first storage word. -/
def tickLiquidityGrossAt (s : State) (k : PoolKey) (t : Int) : Nat :=
  bits (storageWord manager s (hashSlot (tickPre k t) 0)) 0 128

/-- A tick record, `ticks[t]`: gross liquidity (low 128 bits), net liquidity (high 128 bits,
int128), and the two outside growths. -/
def tickInfo (w : World) (k : PoolKey) (t : Int) : Blanc.CL.TickInfo :=
  let w0 := sload manager w (hashSlot (tickPre k t) 0)
  { liquidityGross := bits w0 0 128
    liquidityNet := Blanc.CL.wrapI 128 (bits w0 128 128)
    feeGrowthOutside0 := sload manager w (hashSlot (tickPre k t) 1)
    feeGrowthOutside1 := sload manager w (hashSlot (tickPre k t) 2) }

/-- Preimage of the bitmap word at word position `pos` (int16). -/
def bitmapPre (k : PoolKey) (pos : Int) : Bytes := mapPre (intWord pos) ((poolBase k + 5) % 2 ^ 256)

/-- A bitmap word, `tickBitmap[pos]`. -/
def bitmapWord (w : World) (k : PoolKey) (pos : Int) : Nat := sload manager w (hashSlot (bitmapPre k pos) 0)

/-- Preimage of a position's record. -/
def positionPre (p : Pos) : Bytes := mapPre (wordOf p.key32) ((poolBase p.key + 6) % 2 ^ 256)

/-- A position's liquidity in persistent storage, the low 128 bits of its first word. -/
def positionLiquidityAt (s : State) (p : Pos) : Nat :=
  bits (storageWord manager s (hashSlot (positionPre p) 0)) 0 128

/-- A position's fee snapshot in persistent storage, the next word on each side. -/
def positionLastAt (s : State) (p : Pos) (i : Fin 2) : Nat :=
  storageWord manager s (hashSlot (positionPre p) (1 + i.val))

/-- A position's liquidity (uint128). -/
def positionLiquidity (w : World) (p : Pos) : Nat := bits (sload manager w (hashSlot (positionPre p) 0)) 0 128

/-- A position's fee snapshot on side `i`, `feeGrowthInside{0,1}LastX128`. -/
def positionLast (w : World) (p : Pos) (i : Fin 2) : Nat := sload manager w (hashSlot (positionPre p) (1 + i.val))

/-- A pool as a swap reads it (`Blanc.CL.PoolView`): the stored words, the key's tick spacing,
the bitmap and the tick records, read lazily. No field storage does not hold. -/
def poolView (w : World) (k : PoolKey) : Blanc.CL.PoolView where
  sqrtPrice := sqrtPrice w k
  tick := tick w k
  protocolFee := protocolFee w k
  lpFee := lpFee w k
  liquidity := liquidity w k
  feeGrowthGlobal0 := feeGrowthGlobal w k 0
  feeGrowthGlobal1 := feeGrowthGlobal w k 1
  tickSpacing := k.tickSpacing
  bitmap := bitmapWord w k
  ticks := tickInfo w k

/-- The fee growth inside `[lo, hi)` on side `i`, read from persistent state. -/
def feeGrowthInsideInState (s : State) (k : PoolKey) (i : Fin 2) (lo hi : Int) : Nat :=
  let read := storageWord manager s
  let currentTick := Blanc.CL.wrapI 24 (bits (read (poolBase k)) 160 24)
  let globalGrowth := read ((poolBase k + 1 + i.val) % 2 ^ 256)
  let outsideGrowth (t : Int) :=
    if i = 0 then read (hashSlot (tickPre k t) 1) else read (hashSlot (tickPre k t) 2)
  Blanc.CL.getFeeGrowthInside currentTick lo hi globalGrowth (outsideGrowth lo) (outsideGrowth hi)

/-- The fee growth inside `[lo, hi)` on side `i`, as `Pool.getFeeGrowthInside` computes it from the
stored tick, the global growth and the two ticks' outside growths, wrapping at 256 bits (the raw
reader, over any two ticks; the statement's reader is `feeGrowthInside`, over a range). -/
def feeGrowthInsideAt (w : World) (k : PoolKey) (i : Fin 2) (lo hi : Int) : Nat :=
  Blanc.CL.getFeeGrowthInside (tick w k) lo hi (feeGrowthGlobal w k i)
    ((tickInfo w k lo).outside i) ((tickInfo w k hi).outside i)

/-- **The fees owed to a position** in currency `c`: its uncollected fees, as the contract
computes them (`Blanc.CL.feesOwed`: the growth inside its range since its snapshot, times its
liquidity, over `2^128`, rounded down); zero unless `c` is one of its pool's currencies. -/
def feesOwedToPosition (w : World) (c : Address) (p : Pos) : Nat :=
  match p.key.side c with
  | none => 0
  | some i => Blanc.CL.feesOwed (feeGrowthInsideAt w p.key i p.lo p.hi) (positionLast w p i)
      (positionLiquidity w p)

/-- **What a position is owed** in currency `c`: its principal on that side, rounded down
(`Blanc.CL.principalDown`: what removing all its liquidity at the pool's price and tick credits),
plus the fees owed to it; zero unless `c` is one of its pool's currencies. -/
def owedToPosition (w : World) (c : Address) (p : Pos) : Nat :=
  match p.key.side c with
  | none => 0
  | some i =>
    Blanc.CL.principalDown i (positionLiquidity w p) p.lo p.hi (sqrtPrice w p.key) (tick w p.key) +
      feesOwedToPosition w c p

/-- The preimages what a position is owed reads through: the pool id, the pool's base, the two tick
records, the position key and the position's record. -/
def Pos.readPre (p : Pos) : List Bytes :=
  [p.key.idPre, poolPre p.key, tickPre p.key p.lo, tickPre p.key p.hi, p.keyPre, positionPre p]

/-! ### The transient layout -/

/-- `Lock.IS_UNLOCKED_SLOT`. -/
def unlockedSlot : Nat := stringSlot "Unlocked"

/-- `NonzeroDeltaCount`'s slot. -/
def countSlot : Nat := stringSlot "NonzeroDeltaCount"

/-- `CurrencyReserves.CURRENCY_SLOT`. -/
def syncedCurrencySlot : Nat := stringSlot "Currency"

/-- `CurrencyReserves.RESERVES_OF_SLOT`. -/
def syncedReserveSlot : Nat := stringSlot "ReservesOf"

/-- The strings the transient constants hash. -/
def constantPres : List Bytes := ["Unlocked", "NonzeroDeltaCount", "Currency", "ReservesOf"].map asciiBytes

/-- The manager's plain slots, `0` to `6`, the declared state variables: `owner` (0),
`protocolFeesAccrued` (1), `protocolFeeController` (2), ERC-6909's `isOperator` (3), `balanceOf`
(4), `allowance` (5), and `_pools` (6). The hash premise keeps every hashed word off them. -/
def plainSlots : Nat := 7

/-- The manager is unlocked: its lock word is nonzero (`Lock.isUnlocked`). -/
def Unlocked (w : World) : Prop := tload manager w unlockedSlot ≠ 0

/-- The manager is locked. -/
def Locked (w : World) : Prop := tload manager w unlockedSlot = 0

/-- The count of nonzero deltas. -/
def deltaCount (w : World) : Nat := tload manager w countSlot

/-- Preimage of `target`'s delta slot in `currency`. -/
def deltaPre (target currency : Address) : Bytes := addrWord target ++ addrWord currency

/-- `target`'s posted delta in `currency` (int256; positive: the manager owes `target`). -/
def delta (w : World) (target currency : Address) : Int :=
  Blanc.CL.wrapI 256 (tload manager w (hashSlot (deltaPre target currency) 0))

/-- The synced currency (`CurrencyReserves.getSyncedCurrency`), zero when none. -/
def syncedCurrency (w : World) : Address := wordAddr (tload manager w syncedCurrencySlot)

/-- The saved reserve (`CurrencyReserves.getSyncedReserves`). -/
def syncedReserve (w : World) : Nat := tload manager w syncedReserveSlot

/-! ### Calldata -/

/-- The pool key in ABI words `k .. k + 4` of a calldata. -/
def calldataKey (cd : Bytes) (k : Nat) : PoolKey where
  currency0 := wordAddr (calldataWord cd k)
  currency1 := wordAddr (calldataWord cd (k + 1))
  fee := ⟨bits (calldataWord cd (k + 2)) 0 24, Nat.mod_lt _ (Nat.two_pow_pos 24)⟩
  tickSpacing := TickIndex.ofInt (bits (calldataWord cd (k + 3)) 0 24)
  hooks := wordAddr (calldataWord cd (k + 4))

/-- The signatures the statements recognise (the ERC-20 `transfer` and `balanceOf` are
`Blanc.Chain.selTransfer`, `Blanc.Chain.selBalanceOf`). The pool key is `(address,address,uint24,int24,
address)`; a `BalanceDelta` is an `int256` in the ABI. -/
def keySig : String := "(address,address,uint24,int24,address)"
def selSwap : Nat := selector ("swap(" ++ keySig ++ ",(bool,int256,uint160),bytes)")
def selDonate : Nat := selector ("donate(" ++ keySig ++ ",uint256,uint256,bytes)")
def selBeforeSwap : Nat := selector ("beforeSwap(address," ++ keySig ++ ",(bool,int256,uint160),bytes)")
def selAfterSwap : Nat := selector ("afterSwap(address," ++ keySig ++ ",(bool,int256,uint160),int256,bytes)")
def selBeforeDonate : Nat := selector ("beforeDonate(address," ++ keySig ++ ",uint256,uint256,bytes)")
def selAfterAdd : Nat :=
  selector ("afterAddLiquidity(address," ++ keySig ++ ",(int24,int24,int256,bytes32),int256,int256,bytes)")
def selAfterRemove : Nat :=
  selector ("afterRemoveLiquidity(address," ++ keySig ++ ",(int24,int24,int256,bytes32),int256,int256,bytes)")

/-- A `BalanceDelta` word's component on side `i`: `amount0` is the high 128 bits, `amount1` the
low 128 bits, each `int128`. -/
def balanceDeltaPart (x : Nat) (i : Fin 2) : Int :=
  if i = 0 then Blanc.CL.wrapI 128 (bits x 128 128) else Blanc.CL.wrapI 128 (bits x 0 128)

/-- A hook's permission bit (`Hooks.hasPermission`: the address's low bits). -/
def hookHas (hooks : Address) (bit : Nat) : Bool := (bits (hooks.toU256.toNat) bit 1) = 1

/-- `BEFORE_SWAP_RETURNS_DELTA_FLAG = 1 << 3`. -/
def beforeSwapReturnsDeltaBit : Nat := 3

end Blanc.V4

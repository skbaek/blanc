import Jaune.FrameRun.CallsHistory
import Jaune.MessageCall.KeccakFacts
import Blanc.CL.Swap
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
(`Blanc.V4.SlotsApart`) can range over exactly the words a statement reads.
-/

namespace Blanc.V4

open Jaune

/-! ### Addresses and words -/

/-- The PoolManager's mainnet address, which its runtime embeds (bytes 13,618 to 13,637). -/
def manager : Address := 0x000000000004444c5dc75cB358380D2e3dE08A90

/-- A natural number as a 32-byte big-endian word (taken modulo `2^256`). -/
def wordOf (x : Nat) : Bytes := x.toU256.toBytes

/-- An address as a left-padded 32-byte word. -/
def addrWord (a : Address) : Bytes := a.toU256.toBytes

/-- A signed value as its two's-complement 32-byte word. -/
def intWord (x : Int) : Bytes := wordOf (Blanc.CL.wrapU 256 x)

/-- The Keccak-256 of a byte string as a number below `2^256` (Jaune's `Bytes.keccak`, which the
`KECCAK256` instruction computes: `MemoryEffect.apply_digest`). -/
def keccakN (pre : Bytes) : Nat := pre.keccak.toNat

/-- A slot at an offset from a hash: `keccak(pre) + off` modulo `2^256`. -/
def hashSlot (pre : Bytes) (off : Nat) : Nat := (keccakN pre + off) % 2 ^ 256

/-- The preimage of `mapping(K => V)`'s slot for a key word at base slot `base`. -/
def mapPre (key : Bytes) (base : Nat) : Bytes := key ++ wordOf base

/-- The ASCII bytes of a string. -/
def asciiBytes (s : String) : Bytes := s.toUTF8.toList

/-- A transient constant of the source, `bytes32(uint256(keccak256(s)) - 1)`. -/
def stringSlot (s : String) : Nat := (keccakN (asciiBytes s) + (2 ^ 256 - 1)) % 2 ^ 256

/-! ### Reading words -/

/-- The manager's persistent word at slot `k`. -/
def sload (w : World) (k : Nat) : Nat := ((w.state.get manager).storage.get k.toU256).toNat

/-- The manager's transient word at slot `k`. -/
def tload (w : World) (k : Nat) : Nat :=
  ((w.transientStorage.getD manager Storage.empty).get k.toU256).toNat

/-- Bits `[lo, lo + n)` of a word. -/
def bits (x lo n : Nat) : Nat := x / 2 ^ lo % 2 ^ n

/-- A word's low 160 bits as an address. -/
def wordAddr (x : Nat) : Address := (bits x 0 160).toU256.toAddress

/-! ### Keys -/

/-- A pool key (`PoolKey`): the two currencies, the fee, the tick spacing and the hook. The
currency `0` is native ether. -/
structure PoolKey where
  currency0 : Address
  currency1 : Address
  fee : Nat
  tickSpacing : Int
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
position manager, the position manager), its range and its salt. -/
structure Pos where
  key : PoolKey
  owner : Address
  lo : Int
  hi : Int
  salt : Nat
deriving DecidableEq

/-- The 58 bytes `Position.calculatePositionKey` hashes: `abi.encodePacked(owner, tickLower,
tickUpper, salt)`, the ticks as three-byte two's complement. -/
def Pos.keyPre (p : Pos) : Bytes :=
  (addrWord p.owner).drop 12 ++ (wordOf (Blanc.CL.wrapU 24 p.lo)).drop 29 ++
    (wordOf (Blanc.CL.wrapU 24 p.hi)).drop 29 ++ wordOf p.salt

/-- The position key. -/
def Pos.key32 (p : Pos) : Nat := keccakN p.keyPre

/-! ### The contract's widths

The key and position fields are numbers here, and the encoders reduce them modulo the contract's
widths, so a field out of its width aliases one in it (finding C of the review: a salt `s` and
`s + 2^256` read the same words). The statements quantify only over values in the contract's
widths: a fee is a `uint24`, a tick spacing and a tick an `int24`, a salt a `bytes32`. On these the
encodings (`PoolKey.idPre`, `Pos.keyPre`, `tickPre`, `bitmapPre`) are injective, so two different
keys or positions have different preimages, and under the hash premise different words. -/

/-- A tick or a tick spacing is an `int24`. -/
abbrev IsTick (t : Int) : Prop := Blanc.CL.InI 24 t

/-- A pool key's fields are in the contract's widths: the fee a `uint24`, the spacing an `int24`. -/
def PoolKey.InRange (k : PoolKey) : Prop := k.fee < 2 ^ 24 ∧ IsTick k.tickSpacing

instance (k : PoolKey) : Decidable k.InRange := by unfold PoolKey.InRange; infer_instance

/-- A position's fields are in the contract's widths: its key, both ticks `int24`, the salt a
`bytes32`. -/
def Pos.InRange (p : Pos) : Prop := p.key.InRange ∧ IsTick p.lo ∧ IsTick p.hi ∧ p.salt < 2 ^ 256

instance (p : Pos) : Decidable p.InRange := by unfold Pos.InRange; infer_instance

/-! ### The persistent layout -/

/-- `owner`: slot 0. -/
def ownerSlot : Nat := 0

/-- Preimage of `protocolFeesAccrued[c]`. -/
def feesPre (c : Address) : Bytes := mapPre (addrWord c) 1

/-- The accrued protocol fees of currency `c`, as stored (a `uint256`, added to unchecked). -/
def protocolFeesAccrued (w : World) (c : Address) : Nat := sload w (hashSlot (feesPre c) 0)

/-- The ERC-6909 id of a currency: `uint256(uint160(c))`. -/
def currencyId (c : Address) : Nat := c.toU256.toNat

/-- Preimages of `balanceOf[h][id]`: the inner `keccak(h ‖ 4)` and the outer `keccak(id ‖ inner)`. -/
def claimInnerPre (h : Address) : Bytes := mapPre (addrWord h) 4
def claimOuterPre (h : Address) (c : Address) : Bytes :=
  mapPre (wordOf (currencyId c)) (keccakN (claimInnerPre h))

/-- The ERC-6909 claim balance of holder `h` in currency `c`. -/
def claimBalance (w : World) (c : Address) (h : Address) : Nat :=
  sload w (hashSlot (claimOuterPre h c) 0)

/-- Preimage of a pool's base slot, `_pools[id]`. -/
def poolPre (k : PoolKey) : Bytes := mapPre (wordOf k.id) 6

/-- A pool's base slot. -/
def poolBase (k : PoolKey) : Nat := hashSlot (poolPre k) 0

/-- `slot0` of a pool. -/
def slot0 (w : World) (k : PoolKey) : Nat := sload w (poolBase k)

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
  sload w ((poolBase k + 1 + i.val) % 2 ^ 256)

/-- The active liquidity, `liquidity` (uint128). -/
def liquidity (w : World) (k : PoolKey) : Nat := bits (sload w ((poolBase k + 3) % 2 ^ 256)) 0 128

/-- Preimage of the tick record of tick `t`. -/
def tickPre (k : PoolKey) (t : Int) : Bytes := mapPre (intWord t) ((poolBase k + 4) % 2 ^ 256)

/-- A tick record, `ticks[t]`: gross liquidity (low 128 bits), net liquidity (high 128 bits,
int128), and the two outside growths. -/
def tickInfo (w : World) (k : PoolKey) (t : Int) : Blanc.CL.TickInfo :=
  let w0 := sload w (hashSlot (tickPre k t) 0)
  { liquidityGross := bits w0 0 128
    liquidityNet := Blanc.CL.wrapI 128 (bits w0 128 128)
    feeGrowthOutside0 := sload w (hashSlot (tickPre k t) 1)
    feeGrowthOutside1 := sload w (hashSlot (tickPre k t) 2) }

/-- Preimage of the bitmap word at word position `pos` (int16). -/
def bitmapPre (k : PoolKey) (pos : Int) : Bytes := mapPre (intWord pos) ((poolBase k + 5) % 2 ^ 256)

/-- A bitmap word, `tickBitmap[pos]`. -/
def bitmapWord (w : World) (k : PoolKey) (pos : Int) : Nat := sload w (hashSlot (bitmapPre k pos) 0)

/-- Preimage of a position's record. -/
def positionPre (p : Pos) : Bytes := mapPre (wordOf p.key32) ((poolBase p.key + 6) % 2 ^ 256)

/-- A position's liquidity (uint128). -/
def positionLiquidity (w : World) (p : Pos) : Nat := bits (sload w (hashSlot (positionPre p) 0)) 0 128

/-- A position's fee snapshot on side `i`, `feeGrowthInside{0,1}LastX128`. -/
def positionLast (w : World) (p : Pos) (i : Fin 2) : Nat := sload w (hashSlot (positionPre p) (1 + i.val))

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

/-- The fee growth inside `[lo, hi)` on side `i`, as `Pool.getFeeGrowthInside` computes it from the
stored tick, the global growth and the two ticks' outside growths, wrapping at 256 bits. -/
def feeGrowthInside (w : World) (k : PoolKey) (i : Fin 2) (lo hi : Int) : Nat :=
  Blanc.CL.getFeeGrowthInside (tick w k) lo hi (feeGrowthGlobal w k i)
    ((tickInfo w k lo).outside i) ((tickInfo w k hi).outside i)

/-- The position's uncollected fees in currency `c`, as the contract computes them
(`Blanc.CL.feesOwed`: the wrapped difference times the liquidity, over `2^128`, rounded down);
zero unless `c` is one of its pool's currencies. -/
def fees (w : World) (c : Address) (p : Pos) : Nat :=
  match p.key.side c with
  | none => 0
  | some i => Blanc.CL.feesOwed (feeGrowthInside w p.key i p.lo p.hi) (positionLast w p i)
      (positionLiquidity w p)

/-- **A position's claim** in currency `c`: its principal on that side rounded down
(`Blanc.CL.principalDown`, what removing all its liquidity at the stored price and tick credits)
plus its uncollected fees; zero unless `c` is one of its pool's currencies. -/
def claim (w : World) (c : Address) (p : Pos) : Nat :=
  match p.key.side c with
  | none => 0
  | some i =>
    Blanc.CL.principalDown i (positionLiquidity w p) p.lo p.hi (sqrtPrice w p.key) (tick w p.key) +
      fees w c p

/-- The preimages a position's claim reads through: the pool id, the pool's base, the two tick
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

/-- The manager is unlocked: its lock word is nonzero (`Lock.isUnlocked`). -/
def Unlocked (w : World) : Prop := tload w unlockedSlot ≠ 0

/-- The manager is locked. -/
def Locked (w : World) : Prop := tload w unlockedSlot = 0

/-- The count of nonzero deltas. -/
def deltaCount (w : World) : Nat := tload w countSlot

/-- Preimage of `target`'s delta slot in `currency`. -/
def deltaPre (target currency : Address) : Bytes := addrWord target ++ addrWord currency

/-- `target`'s posted delta in `currency` (int256; positive: the manager owes `target`). -/
def delta (w : World) (target currency : Address) : Int :=
  Blanc.CL.wrapI 256 (tload w (hashSlot (deltaPre target currency) 0))

/-- The synced currency (`CurrencyReserves.getSyncedCurrency`), zero when none. -/
def syncedCurrency (w : World) : Address := wordAddr (tload w syncedCurrencySlot)

/-- The saved reserve (`CurrencyReserves.getSyncedReserves`). -/
def syncedReserve (w : World) : Nat := tload w syncedReserveSlot

/-! ### Calldata -/

/-- The four-byte selector of a function signature, `bytes4(keccak256(sig))`, as a number. -/
def selector (sig : String) : Nat := keccakN (asciiBytes sig) / 2 ^ 224

/-- The selector of a calldata (its first four bytes, right-padded). -/
def calldataSelector (cd : Bytes) : Nat := (Bytes.toU256 ((cd ++ List.replicate 4 0).take 4)).toNat

/-- The `k`-th ABI word after the selector, read as `CALLDATALOAD` reads (right-padded). -/
def calldataWord (cd : Bytes) (k : Nat) : Nat :=
  (Bytes.toU256 ((cd.drop (4 + 32 * k) ++ List.replicate 32 0).take 32)).toNat

/-- The pool key in ABI words `k .. k + 4` of a calldata. -/
def calldataKey (cd : Bytes) (k : Nat) : PoolKey where
  currency0 := wordAddr (calldataWord cd k)
  currency1 := wordAddr (calldataWord cd (k + 1))
  fee := bits (calldataWord cd (k + 2)) 0 24
  tickSpacing := Blanc.CL.wrapI 24 (bits (calldataWord cd (k + 3)) 0 24)
  hooks := wordAddr (calldataWord cd (k + 4))

/-- The first word of a reply, as `abi.decode` reads it. -/
def replyWord (out : Bytes) (k : Nat) : Nat := (Bytes.toU256 ((out.drop (32 * k) ++ List.replicate 32 0).take 32)).toNat

/-- The signatures the statements recognise. The pool key is `(address,address,uint24,int24,
address)`; a `BalanceDelta` is an `int256` in the ABI. -/
def keySig : String := "(address,address,uint24,int24,address)"
def selTransfer : Nat := selector "transfer(address,uint256)"
def selBalanceOf : Nat := selector "balanceOf(address)"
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

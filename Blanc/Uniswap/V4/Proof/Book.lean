import Blanc.Uniswap.V4.Solvency
import Blanc.CL.Model.Export

/-!
# The book, the ghost and the history invariant at the root (H9), and fresh words (H2)

Goal `blanc-uniswap-line-v1`, unit hist-b. The history induction behind `v4_solvent` carries an
invariant `HistInvToken` (and `HistInvEther`) over the kept places from the rooted place `p`: a
ghost (one C2 model pool per pool key) related to the world, and the backing inequality for the
**book**, the manager's obligations and posted deltas read from storage masked to the preimages
the manager hashed since `p` (design `proof/interface.md`, sections 0, 3 and 6).

**Provisional definitions.** `PreApart`, `FreshZero`, `Attributed`, `wordAt`, `keyOfPre`,
`poolKeysOf`, `claimHoldersOf`, `deltaAccountsOf`, `deltaPresOf`, `nonzeroDeltas`, `posOf`,
`viewOn`, `poolStoreOn`, `Ghost`, `RelOn`, `book`, `HistInvToken` and `HistInvEther` are the
interface design's (`proof/Interface.lean.txt`, sections 2, 3 and 6), written here unchanged
(`posOf`'s owner and salt conversions spelled out) because H9 and H2 state them. The walk side is
reviewing that interface; if its review changes them, these change with it. `UnattributedKept` is
this unit's: what the induction will carry from the segment hypothesis's `frame` clause and Jaune
locality (J1), stated so that H2 can take it as a premise rather than build on a walk clause.

* `HistInvRootTokenStatement`, `HistInvRootEtherStatement` (H9): the invariant holds at the root.
* `FreshZeroAtStatement` (H2): a preimage the manager hashes after a place, and that is not one of
  the four transient constants' strings, has zero persistent and transient words at that place.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

noncomputable section

open Classical

/-! ## The hash side (provisional) -/

/-- **Hash separation over a list of preimages**: the body of `Blanc.Chain.SlotsApart` for the
manager's offsets and plain slots, over an explicit list. -/
def PreApart (P : List Bytes) : Prop :=
  (∀ x ∈ P, ∀ y ∈ P, ∀ i ∈ slotOffsets, ∀ j ∈ slotOffsets, hashSlot x i = hashSlot y j → x = y ∧ i = j) ∧
    ∀ x ∈ P, ∀ i ∈ slotOffsets, ∀ n < plainSlots, hashSlot x i ≠ n

/-- **Fresh words read zero**: every preimage in `new` that is not in `S` has zero persistent and
transient words at every record offset in `w`. -/
def FreshZero (S new : List Bytes) (w : World) : Prop :=
  ∀ x ∈ new, x ∉ S → ∀ j ∈ slotOffsets, sload manager w (hashSlot x j) = 0 ∧ tload manager w (hashSlot x j) = 0

/-- A slot is **attributed** to a list of preimages: a plain slot, or a record word of one of them. -/
def Attributed (P : List Bytes) (k : Nat) : Prop :=
  k < plainSlots ∨ ∃ x ∈ P, ∃ j ∈ slotOffsets, k = hashSlot x j

/-- **Unattributed words are kept from the root** (this unit's; what the induction carries): every
manager word below `2^256` whose slot is not attributed to what the manager hashed from `p` to `a`
or to the four transient constants holds at `a` what it held at `p`. -/
def UnattributedKept (hist : History) (p a : hist.Place) : Prop :=
  ∀ n < 2 ^ 256, ¬ Attributed (spanPre manager hist p a ++ constantPres) n →
    sload manager (hist.world a) n = sload manager (hist.world p) n ∧
      tload manager (hist.world a) n = tload manager (hist.world p) n

/-! ## The book (provisional) -/

/-- The `i`-th 32-byte word of a byte string, as a number. -/
def wordAt (x : Bytes) (i : Nat) : Nat := (Bytes.toU256 ((x.drop (32 * i)).take 32)).toNat

/-- The pool key a 160-byte id preimage encodes (fields read back at the contract's widths). -/
def keyOfPre (x : Bytes) : PoolKey where
  currency0 := wordAddr (wordAt x 0)
  currency1 := wordAddr (wordAt x 1)
  fee := ⟨wordAt x 2 % 2 ^ 24, Nat.mod_lt _ (Nat.two_pow_pos 24)⟩
  tickSpacing := TickIndex.ofInt (wordAt x 3 : Int)
  hooks := wordAddr (wordAt x 4)

/-- **The pools touched**: the keys whose id preimage is in `S`. -/
def poolKeysOf (S : List Bytes) : List PoolKey :=
  (S.filterMap fun x => if x.length = 160 ∧ (keyOfPre x).idPre = x then some (keyOfPre x) else none).dedup

/-- **The claim holders touched**: the holders whose inner claim preimage `h ‖ 4` is in `S`. -/
def claimHoldersOf (S : List Bytes) : List Address :=
  (S.filterMap fun x =>
    if x.length = 64 ∧ claimInnerPre (wordAddr (wordAt x 0)) = x then some (wordAddr (wordAt x 0)) else none).dedup

/-- **The accounts with a touched delta** in `c` (`Blanc.V4.deltaAccounts`, over a list). -/
def deltaAccountsOf (S : List Bytes) (c : Address) : List Address :=
  (S.filterMap fun x =>
    if x.length = 64 ∧ x.drop 32 = addrWord c then some (wordAddr (Bytes.toU256 (x.take 32)).toNat) else none).dedup

/-- The touched delta preimages `target ‖ currency` (both words address-shaped). -/
def deltaPresOf (S : List Bytes) : List Bytes :=
  (S.filter fun x => x.length = 64 ∧ deltaPre (wordAddr (wordAt x 0)) (wordAddr (wordAt x 1)) = x).dedup

/-- The number of nonzero touched delta words. -/
def nonzeroDeltas (S : List Bytes) (w : World) : Nat :=
  ((deltaPresOf S).filter fun x => tload manager w (hashSlot x 0) ≠ 0).length

/-- The position a key of the model's key type names in pool `key`. -/
def posOf (key : PoolKey) (k : Blanc.CL.Model.V4KeyW) : Pos :=
  ⟨key, k.1.owner.toU256.toAddress, ⟨k.1.lower, k.2.2.1⟩, ⟨k.1.upper, k.2.2.2.1⟩, k.1.salt.toU256⟩

/-- **A pool's stored words, masked to `S`**: a word whose preimage is not in `S` reads as zero. -/
def viewOn (S : List Bytes) (w : World) (key : PoolKey) : Blanc.CL.PoolView where
  sqrtPrice := if poolPre key ∈ S then sqrtPrice w key else 0
  tick := if poolPre key ∈ S then tick w key else 0
  protocolFee := if poolPre key ∈ S then protocolFee w key else 0
  lpFee := if poolPre key ∈ S then lpFee w key else 0
  liquidity := if poolPre key ∈ S then liquidity w key else 0
  feeGrowthGlobal0 := if poolPre key ∈ S then feeGrowthGlobal w key 0 else 0
  feeGrowthGlobal1 := if poolPre key ∈ S then feeGrowthGlobal w key 1 else 0
  tickSpacing := key.tickSpacing
  bitmap := fun pos => if bitmapPre key pos ∈ S then bitmapWord w key pos else 0
  ticks := fun t => if tickPre key t ∈ S then tickInfo w key t else ⟨0, 0, 0, 0⟩

/-- The masked store C2's relation is asked of. -/
def poolStoreOn (S : List Bytes) (w : World) (key : PoolKey) :
    Blanc.CL.Model.Store Blanc.CL.Model.V4KeyW where
  view := viewOn S w key
  positions := fun k =>
    if positionPre (posOf key k) ∈ S then
      ⟨positionLiquidity w (posOf key k), positionLast w (posOf key k) 0, positionLast w (posOf key k) 1⟩
    else ⟨0, 0, 0⟩

/-- **The ghost**: a C2 model pool for every pool key. -/
abbrev Ghost : Type := PoolKey → Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW

/-- **The ghost is related to the world** over `S`. -/
def RelOn (S : List Bytes) (w : World) (G : Ghost) : Prop :=
  ∀ key ∈ poolKeysOf S,
    (Blanc.CL.Model.Inv (G key) ∧ Blanc.CL.Model.Refines (poolStoreOn S w key) (G key)) ∨
      ((viewOn S w key).sqrtPrice = 0 ∧ (∀ k, ((poolStoreOn S w key).positions k).liquidity = 0) ∧
        ∀ i, (G key).potential i = 0)

/-- **The book** of currency `c`, every word masked to `S`. -/
def book (S : List Bytes) (w : World) (G : Ghost) (c : Address) : ℚ :=
  ((claimHoldersOf S).map fun h => if claimOuterPre h c ∈ S then (claimBalance w c h : ℚ) else 0).sum
    + (if feesPre c ∈ S then (protocolFeesAccrued w c : ℚ) else 0)
    + ((poolKeysOf S).map fun key => match key.side c with
        | some i => (G key).potential i
        | none => 0).sum
    + ((deltaAccountsOf S c).map fun a => (delta w a c : ℚ)).sum

/-! ## The history invariant (provisional) -/

/-- **The history invariant for a token** at a place `q` (the ledger started at `p`). -/
def HistInvToken (hist : History) (c : Token) (p q : hist.Place) : Prop :=
  ∃ G : Ghost, RelOn (spanPre manager hist p q) (hist.world q) G ∧
    let bal : World → Nat := fun w => c.balance w manager
    let lhs : ℚ := book (spanPre manager hist p q) (hist.world q) G c.addr +
      (unposted hist c.addr bal p q c.addr : ℚ) + (inProgress hist c.addr bal p q : ℚ)
    lhs ≤ (bal (hist.world q) : ℚ) ∧
      (syncedCurrency (hist.world q) = c.addr → lhs ≤ (syncedReserve (hist.world q) : ℚ))

/-- **The history invariant for ether** at a place `q`. -/
def HistInvEther (hist : History) (p q : hist.Place) : Prop :=
  ∃ G : Ghost, RelOn (spanPre manager hist p q) (hist.world q) G ∧
    book (spanPre manager hist p q) (hist.world q) G 0 +
        (unposted hist 0 etherBalance p q 0 : ℚ) + (etherInFlight hist q : ℚ)
      ≤ (etherBalance (hist.world q) : ℚ)

/-! ## Statements -/

/-- **H9 for a token**: at a rooted place the history invariant holds (from `p` to `p`). -/
def HistInvRootTokenStatement : Prop :=
  ∀ (hist : History) (c : Token) (p : hist.Place), ManagerRooted hist p → HistInvToken hist c p p

/-- **H9 for ether**: at a rooted place the history invariant holds (from `p` to `p`). -/
def HistInvRootEtherStatement : Prop :=
  ∀ (hist : History) (p : hist.Place), ManagerRooted hist p → HistInvEther hist p p

/-- **Owed: no manager site is open in the scan at the root.** The scan's open and just-closed call
sites at a rooted place are not sited in a frame running as the manager. Quiet says no manager
frame is open at `p`; tying the scan's stack to the open frames over the whole history (every
open site's frame is open, every closed site's frame is the point's) is a scan invariant this unit
did not prove. H9 is proved from it (`histInv_root_token`, `histInv_root_ether`). -/
def ScanQuietRootStatement : Prop :=
  ∀ (hist : History) (tok : Address) (bal : World → Nat) (p : hist.Place), ManagerRooted hist p →
    ∀ e ∈ (scan hist tok bal p p).stack ++ (scan hist tok bal p p).closed, RunsAs manager e.siteCtx = false

/-- **H2, fresh words at a place.** From a rooted `p`, under the hash premise from `p` to `b` over
any listed preimages, at a place `a` (with `p ≤ a ≤ b`) at which the unattributed words are kept
from the root: every preimage hashed from `p` to `b` or listed, that is neither hashed from `p` to
`a` nor one of the four transient constants' strings, has zero persistent and transient words at
every record offset at `a`. -/
def FreshZeroAtStatement : Prop :=
  ∀ (hist : History) (p a b : hist.Place) (L : Finset Bytes),
    ManagerRooted hist p → p ≤ a → a ≤ b → HashesApart hist p b L → UnattributedKept hist p a →
    ∀ x ∈ spanPre manager hist p b ++ L.toList, x ∉ spanPre manager hist p a → x ∉ constantPres →
      ∀ j ∈ slotOffsets, sload manager (hist.world a) (hashSlot x j) = 0 ∧
        tload manager (hist.world a) (hashSlot x j) = 0

/-- **H2, the design's form**: `FreshZero` over what the manager hashed up to `a`, for any new
preimages among those hashed up to `b` or listed, none of them a constant's string. -/
def FreshZeroDesignStatement : Prop :=
  ∀ (hist : History) (p a b : hist.Place) (L : Finset Bytes) (new : List Bytes),
    ManagerRooted hist p → p ≤ a → a ≤ b → HashesApart hist p b L → UnattributedKept hist p a →
    (∀ x ∈ new, x ∈ spanPre manager hist p b ++ L.toList ∧ x ∉ constantPres) →
      FreshZero (spanPre manager hist p a) new (hist.world a)

end

end Blanc.V4.Proof

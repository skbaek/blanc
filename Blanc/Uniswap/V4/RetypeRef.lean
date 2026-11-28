import Blanc.Uniswap.V4.Solvency
import Blanc.Uniswap.V4.FeeAccrual

/-!
# Reference copy for the retyping (temporary, not delivered; episode mac-uni-retype-20261128)

The five v4 statements and every definition beneath them whose type or body the retyping changes,
directly or through what it calls, with bodies verbatim from Blanc `claude/blanc-uniswap-line-v1`
at `20b29e5f` (docstrings dropped). The raw key and position records are copied too, so the
reference quantifies over the raw `Int`/`Nat` fields with their `InRange` side conditions, as the
reviewed statements do. Unchanged definitions are used from `Blanc.V4` and `Blanc.Chain`.
Not imported by `Blanc.lean`; deleted at the end of the unit, its text kept in the evidence.
-/

namespace Blanc.V4Ref

open Jaune Blanc.Chain
open Blanc.V4 (manager managerCode OwnerOnly constantPres plainSlots Locked Named etherBalance
  postedDeltas scan inProgress etherInFlight claimBalance protocolFeesAccrued feesPre claimInnerPre
  claimOuterPre balanceDeltaPart hookHas beforeSwapReturnsDeltaBit beforeCallback updatePlace
  seqOutcomes frameUpdate UpdatesBetween Credit syncedCurrency syncedReserve selSwap selDonate
  selBeforeSwap selBeforeDonate selAfterSwap selAfterAdd selAfterRemove)

/-! ### Layout (`Blanc/Uniswap/V4/Layout.lean`) -/

structure PoolKey where
  currency0 : Address
  currency1 : Address
  fee : Nat
  tickSpacing : Int
  hooks : Address
deriving DecidableEq

def PoolKey.idPre (k : PoolKey) : Bytes :=
  addrWord k.currency0 ++ addrWord k.currency1 ++ wordOf k.fee ++ intWord k.tickSpacing ++
    addrWord k.hooks

def PoolKey.id (k : PoolKey) : Nat := keccakN k.idPre

def PoolKey.side (k : PoolKey) (c : Address) : Option (Fin 2) :=
  if c = k.currency0 then some 0 else if c = k.currency1 then some 1 else none

structure Pos where
  key : PoolKey
  owner : Address
  lo : Int
  hi : Int
  salt : Nat
deriving DecidableEq

def Pos.keyPre (p : Pos) : Bytes :=
  (addrWord p.owner).drop 12 ++ (wordOf (Blanc.CL.wrapU 24 p.lo)).drop 29 ++
    (wordOf (Blanc.CL.wrapU 24 p.hi)).drop 29 ++ wordOf p.salt

def Pos.key32 (p : Pos) : Nat := keccakN p.keyPre

abbrev IsTick (t : Int) : Prop := Blanc.CL.InI 24 t

def PoolKey.InRange (k : PoolKey) : Prop := k.fee < 2 ^ 24 ∧ IsTick k.tickSpacing

instance (k : PoolKey) : Decidable k.InRange := by unfold PoolKey.InRange; infer_instance

def Pos.InRange (p : Pos) : Prop := p.key.InRange ∧ IsTick p.lo ∧ IsTick p.hi ∧ p.salt < 2 ^ 256

instance (p : Pos) : Decidable p.InRange := by unfold Pos.InRange; infer_instance

def poolPre (k : PoolKey) : Bytes := mapPre (wordOf k.id) 6

def poolBase (k : PoolKey) : Nat := hashSlot (poolPre k) 0

def slot0 (w : World) (k : PoolKey) : Nat := sload manager w (poolBase k)

def sqrtPrice (w : World) (k : PoolKey) : Nat := bits (slot0 w k) 0 160

def tick (w : World) (k : PoolKey) : Int := Blanc.CL.wrapI 24 (bits (slot0 w k) 160 24)

def protocolFee (w : World) (k : PoolKey) : Nat := bits (slot0 w k) 184 24

def lpFee (w : World) (k : PoolKey) : Nat := bits (slot0 w k) 208 24

def feeGrowthGlobal (w : World) (k : PoolKey) (i : Fin 2) : Nat :=
  sload manager w ((poolBase k + 1 + i.val) % 2 ^ 256)

def liquidity (w : World) (k : PoolKey) : Nat := bits (sload manager w ((poolBase k + 3) % 2 ^ 256)) 0 128

def tickPre (k : PoolKey) (t : Int) : Bytes := mapPre (intWord t) ((poolBase k + 4) % 2 ^ 256)

def tickInfo (w : World) (k : PoolKey) (t : Int) : Blanc.CL.TickInfo :=
  let w0 := sload manager w (hashSlot (tickPre k t) 0)
  { liquidityGross := bits w0 0 128
    liquidityNet := Blanc.CL.wrapI 128 (bits w0 128 128)
    feeGrowthOutside0 := sload manager w (hashSlot (tickPre k t) 1)
    feeGrowthOutside1 := sload manager w (hashSlot (tickPre k t) 2) }

def bitmapPre (k : PoolKey) (pos : Int) : Bytes := mapPre (intWord pos) ((poolBase k + 5) % 2 ^ 256)

def bitmapWord (w : World) (k : PoolKey) (pos : Int) : Nat := sload manager w (hashSlot (bitmapPre k pos) 0)

def positionPre (p : Pos) : Bytes := mapPre (wordOf p.key32) ((poolBase p.key + 6) % 2 ^ 256)

def positionLiquidity (w : World) (p : Pos) : Nat := bits (sload manager w (hashSlot (positionPre p) 0)) 0 128

def positionLast (w : World) (p : Pos) (i : Fin 2) : Nat := sload manager w (hashSlot (positionPre p) (1 + i.val))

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

def feeGrowthInside (w : World) (k : PoolKey) (i : Fin 2) (lo hi : Int) : Nat :=
  Blanc.CL.getFeeGrowthInside (tick w k) lo hi (feeGrowthGlobal w k i)
    ((tickInfo w k lo).outside i) ((tickInfo w k hi).outside i)

def fees (w : World) (c : Address) (p : Pos) : Nat :=
  match p.key.side c with
  | none => 0
  | some i => Blanc.CL.feesOwed (feeGrowthInside w p.key i p.lo p.hi) (positionLast w p i)
      (positionLiquidity w p)

def claim (w : World) (c : Address) (p : Pos) : Nat :=
  match p.key.side c with
  | none => 0
  | some i =>
    Blanc.CL.principalDown i (positionLiquidity w p) p.lo p.hi (sqrtPrice w p.key) (tick w p.key) +
      fees w c p

def Pos.readPre (p : Pos) : List Bytes :=
  [p.key.idPre, poolPre p.key, tickPre p.key p.lo, tickPre p.key p.hi, p.keyPre, positionPre p]

def calldataKey (cd : Bytes) (k : Nat) : PoolKey where
  currency0 := wordAddr (calldataWord cd k)
  currency1 := wordAddr (calldataWord cd (k + 1))
  fee := bits (calldataWord cd (k + 2)) 0 24
  tickSpacing := Blanc.CL.wrapI 24 (bits (calldataWord cd (k + 3)) 0 24)
  hooks := wordAddr (calldataWord cd (k + 4))

/-! ### Ledger (`Blanc/Uniswap/V4/Ledger.lean`) -/

def pendingAmount (c : Address) (e : Open) : Int :=
  let cd := e.sp.child.message.context.calldata
  let key := calldataKey cd 1
  if RunsAs manager e.siteCtx = false then 0
  else
    let part (k : Nat) : Int := match key.side c with
      | some i => balanceDeltaPart (calldataWord cd k) i
      | none => 0
    if calldataSelector cd = selAfterSwap then part 9
    else if calldataSelector cd = selAfterAdd ∨ calldataSelector cd = selAfterRemove then part 10
    else 0

def unposted (hist : History) (tok : Address) (bal : World → Nat) (p q : hist.Place) (c : Address) : Int :=
  let s := scan hist tok bal p q
  ((s.stack ++ s.closed).map (pendingAmount c)).sum

def obligations (w : World) (c : Address) (holders : List Address) (positions : List Pos) : Nat :=
  (holders.map (claimBalance w c)).sum + protocolFeesAccrued w c + (positions.map (claim w c)).sum

def listedPre (c : Address) (holders : List Address) (positions : List Pos) : List Bytes :=
  feesPre c :: (holders.flatMap fun h => [claimInnerPre h, claimOuterPre h c]) ++
    positions.flatMap Pos.readPre

/-! ### Solvency (`Blanc/Uniswap/V4/Solvency.lean`) -/

def BackedToken (hist : History) {c : Address} (R : Token.Reader c) (p q : hist.Place)
    (holders : List Address) (positions : List Pos) : Prop :=
  let w := hist.world q
  let bal : World → Nat := fun w => R.bal w manager
  let lhs : ℚ := (obligations w c holders positions : ℚ) + (postedDeltas hist p q c : ℚ) +
    (unposted hist c bal p q c : ℚ) + (inProgress hist c bal p q : ℚ)
  lhs ≤ (bal w : ℚ) ∧ (syncedCurrency w = c → lhs ≤ (syncedReserve w : ℚ))

def BackedEther (hist : History) (p q : hist.Place) (holders : List Address) (positions : List Pos) : Prop :=
  let w := hist.world q
  ((obligations w 0 holders positions : ℚ) + (postedDeltas hist p q 0 : ℚ) +
      (unposted hist 0 etherBalance p q 0 : ℚ) + (etherInFlight hist q : ℚ)) ≤ (etherBalance w : ℚ)

def v4_ledger_token : Prop :=
  ∀ (hist : History) (c : Address) (R : Token.Reader c), c ≠ 0 →
    ∀ p q : hist.Place, Rooted manager managerCode OwnerOnly hist p → p ≤ q → Named hist q →
      Token.HonestOn manager R hist p q →
      ∀ holders : List Address, holders.Nodup →
      ∀ positions : List Pos, (∀ x ∈ positions, x.InRange) → positions.Nodup →
        SlotsApart manager constantPres plainSlots hist p q (listedPre c holders positions) →
        BackedToken hist R p q holders positions

def v4_ledger_ether : Prop :=
  ∀ (hist : History) (p q : hist.Place), Rooted manager managerCode OwnerOnly hist p → p ≤ q →
    Named hist q → hist.EtherBelowFrom p →
    ∀ holders : List Address, holders.Nodup →
    ∀ positions : List Pos, (∀ x ∈ positions, x.InRange) → positions.Nodup →
      SlotsApart manager constantPres plainSlots hist p q (listedPre 0 holders positions) →
      BackedEther hist p q holders positions

def v4_solvent : Prop :=
  ∀ (hist : History) (c : Address) (R : Token.Reader c), c ≠ 0 →
    ∀ p q : hist.Place, Rooted manager managerCode OwnerOnly hist p → p ≤ q → hist.Observed q →
      Locked (hist.world q) →
      Token.HonestOn manager R hist p q →
      ∀ holders : List Address, holders.Nodup →
      ∀ positions : List Pos, (∀ x ∈ positions, x.InRange) → positions.Nodup →
        SlotsApart manager constantPres plainSlots hist p q (listedPre c holders positions) →
        obligations (hist.world q) c holders positions ≤ R.bal (hist.world q) manager

def v4_solvent_ether : Prop :=
  ∀ (hist : History) (p q : hist.Place), Rooted manager managerCode OwnerOnly hist p → p ≤ q →
    hist.Observed q → Locked (hist.world q) →
    hist.EtherBelowFrom p →
    ∀ holders : List Address, holders.Nodup →
    ∀ positions : List Pos, (∀ x ∈ positions, x.InRange) → positions.Nodup →
      SlotsApart manager constantPres plainSlots hist p q (listedPre 0 holders positions) →
      obligations (hist.world q) 0 holders positions ≤ etherBalance (hist.world q)

/-! ### Fee accrual (`Blanc/Uniswap/V4/FeeAccrual.lean`) -/

def swapParams (cd : Bytes) (k : PoolKey) (before : Option Spawn) : Option Blanc.CL.SwapParams :=
  let zeroForOne := calldataWord cd 5 ≠ 0
  let amount := Blanc.CL.wrapI 256 (calldataWord cd 6)
  let limit := bits (calldataWord cd 7) 0 160
  match before with
  | none => some ⟨amount, zeroForOne, limit, 0⟩
  | some sp =>
    match replyBytes? sp.result with
    | none => none
    | some out =>
      let specified := Blanc.CL.wrapI 128 (bits (replyWord out 1) 128 128)
      let amount' := if hookHas k.hooks beforeSwapReturnsDeltaBit then
          Blanc.CL.beforeSwapAmount amount specified else some amount
      amount'.map fun a => ⟨a, zeroForOne, limit, Blanc.CL.beforeSwapFeeOverride k.fee (replyWord out 2)⟩

def frameCredits (pts : List Point) (key : PoolKey) (i : Fin 2) (j : Nat) (pt : Point) :
    Blanc.CL.Outcome (List Credit) :=
  match pt.visit with
  | none => .ok []
  | some v =>
    let ctx := v.node.start.context
    let cd := ctx.calldata
    let k := calldataKey cd 0
    if v.frameStart = true ∧ v.kept = true ∧ pt.rootCommits = true ∧ RunsAs manager ctx = true ∧ k.id = key.id then
      if calldataSelector cd = selSwap then
        let before := (beforeCallback pts j v.path selBeforeSwap).map (·.1)
        let u := updatePlace pts j v.path selBeforeSwap
        let side : Fin 2 := if calldataWord cd 5 ≠ 0 then 0 else 1
        if side ≠ i then .ok []
        else match swapParams cd key before with
          | none => .revert
          | some q =>
            (Blanc.CL.swapCredits (poolView (worldAt pts u) key) q).map fun cs =>
              cs.map fun c => ⟨u, c.tick, c.growth⟩
      else if calldataSelector cd = selDonate then
        let u := updatePlace pts j v.path selBeforeDonate
        match Blanc.CL.donateCredit (poolView (worldAt pts u) key) (calldataWord cd 5) (calldataWord cd 6) i with
        | some c => .ok [⟨u, c.tick, c.growth⟩]
        | none => .revert
      else .ok []
    else .ok []

def credits (hist : History) (key : PoolKey) (i : Fin 2) (p r₁ r₂ : hist.Place) :
    Blanc.CL.Outcome (List Credit) :=
  seqOutcomes (((hist.points.zipIdx).filter fun (pt, j) =>
      decide (p.val ≤ j) && decide (UpdatesBetween hist.points r₁.val r₂.val j pt)).map fun (pt, j) =>
    frameCredits hist.points key i j pt)

def TicksInitialisedBetween (hist : History) (key : PoolKey) (lo hi : Int) (r₁ r₂ : hist.Place) :
    Prop :=
  ∀ r : hist.Place, r₁ ≤ r → r ≤ r₂ → (hist.pt r).kept = true →
    0 < (tickInfo (hist.world r) key lo).liquidityGross ∧ 0 < (tickInfo (hist.world r) key hi).liquidityGross

def v4_fees_accrue : Prop :=
  ∀ (hist : History) (key : PoolKey) (lo hi : Int) (i : Fin 2) (p r₁ r₂ : hist.Place),
    Rooted manager managerCode OwnerOnly hist p → p ≤ r₁ → r₁ ≤ r₂ →
    hist.Observed r₁ → hist.Observed r₂ →
    key.InRange → IsTick lo → IsTick hi → lo < hi →
    TicksInitialisedBetween hist key lo hi r₁ r₂ →
    SlotsApart manager constantPres plainSlots hist p r₂
      [key.idPre, poolPre key, tickPre key lo, tickPre key hi] →
    ∃ cs, credits hist key i p r₁ r₂ = .ok cs ∧
      feeGrowthInside (hist.world r₂) key i lo hi =
        (feeGrowthInside (hist.world r₁) key i lo hi +
          ((cs.filter fun c => decide (lo ≤ c.tick ∧ c.tick < hi)).map (·.growth)).sum) % 2 ^ 256

end Blanc.V4Ref

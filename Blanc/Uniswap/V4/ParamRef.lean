import Blanc.Uniswap.V4.Solvency
import Blanc.Uniswap.V4.FeeAccrual

/-!
# Reference copy (temporary, not delivered): the five statements and every definition whose body
the parametrisation (episode mac-uni-param-20261128) changes, as they stood at Blanc `1fae04ee`.

Bodies are verbatim; only the namespace is `Blanc.V4Ref`. Definitions the parametrisation does
not change (keys, positions, preimages, selectors of the hooks, the scan's data, the history view)
are used from `Blanc.V4` and `Blanc.Chain`. This module is deleted once the equivalences are proved.
-/

namespace Blanc.V4Ref

open Jaune Blanc.Chain
open Blanc.V4 hiding selTransfer selBalanceOf sload tload protocolFeesAccrued claimBalance slot0 sqrtPrice tick protocolFee lpFee feeGrowthGlobal liquidity tickInfo bitmapWord positionLiquidity positionLast poolView feeGrowthInside fees claim Unlocked Locked deltaCount delta syncedCurrency syncedReserve FreshManager Quiet Rooted InManager transferAmount? IsBalanceQuery arrive scanBefore scanAt HonestArrival Token.HonestOn spanPre SlotsApart Named deltaAccounts postedDeltas pendingAmount scan unposted inProgress etherInFlight obligations listedPre BackedToken BackedEther v4_ledger_token v4_ledger_ether v4_solvent v4_solvent_ether frameCredits credits TicksInitialisedBetween v4_fees_accrue

def selTransfer : Nat := selector "transfer(address,uint256)"
/-- `selBalanceOf` as it stood (Layout). -/
def selBalanceOf : Nat := selector "balanceOf(address)"

def sload (w : World) (k : Nat) : Nat := ((w.state.get manager).storage.get k.toU256).toNat

def tload (w : World) (k : Nat) : Nat :=
  ((w.transientStorage.getD manager Storage.empty).get k.toU256).toNat

def protocolFeesAccrued (w : World) (c : Address) : Nat := sload w (hashSlot (feesPre c) 0)

def claimBalance (w : World) (c : Address) (h : Address) : Nat :=
  sload w (hashSlot (claimOuterPre h c) 0)

def slot0 (w : World) (k : PoolKey) : Nat := sload w (poolBase k)

def sqrtPrice (w : World) (k : PoolKey) : Nat := bits (slot0 w k) 0 160

def tick (w : World) (k : PoolKey) : Int := Blanc.CL.wrapI 24 (bits (slot0 w k) 160 24)

def protocolFee (w : World) (k : PoolKey) : Nat := bits (slot0 w k) 184 24

def lpFee (w : World) (k : PoolKey) : Nat := bits (slot0 w k) 208 24

def feeGrowthGlobal (w : World) (k : PoolKey) (i : Fin 2) : Nat :=
  sload w ((poolBase k + 1 + i.val) % 2 ^ 256)

def liquidity (w : World) (k : PoolKey) : Nat := bits (sload w ((poolBase k + 3) % 2 ^ 256)) 0 128

def tickInfo (w : World) (k : PoolKey) (t : Int) : Blanc.CL.TickInfo :=
  let w0 := sload w (hashSlot (tickPre k t) 0)
  { liquidityGross := bits w0 0 128
    liquidityNet := Blanc.CL.wrapI 128 (bits w0 128 128)
    feeGrowthOutside0 := sload w (hashSlot (tickPre k t) 1)
    feeGrowthOutside1 := sload w (hashSlot (tickPre k t) 2) }

def bitmapWord (w : World) (k : PoolKey) (pos : Int) : Nat := sload w (hashSlot (bitmapPre k pos) 0)

def positionLiquidity (w : World) (p : Pos) : Nat := bits (sload w (hashSlot (positionPre p) 0)) 0 128

def positionLast (w : World) (p : Pos) (i : Fin 2) : Nat := sload w (hashSlot (positionPre p) (1 + i.val))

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

def Unlocked (w : World) : Prop := tload w unlockedSlot ≠ 0

def Locked (w : World) : Prop := tload w unlockedSlot = 0

def deltaCount (w : World) : Nat := tload w countSlot

def delta (w : World) (target currency : Address) : Int :=
  Blanc.CL.wrapI 256 (tload w (hashSlot (deltaPre target currency) 0))

def syncedCurrency (w : World) : Address := wordAddr (tload w syncedCurrencySlot)

def syncedReserve (w : World) : Nat := tload w syncedReserveSlot

def FreshManager (w : World) : Prop :=
  w.state.getCode manager = managerCode ∧
    (∃ owner : Nat, ∀ k < 2 ^ 256, sload w k = if k = ownerSlot then owner else 0) ∧
    ∀ k < 2 ^ 256, tload w k = 0

def Quiet (pt : Point) : Prop :=
  pt.kept = true ∧ (∀ ctx ∈ pt.openFrames, ctx.recipient ≠ manager) ∧ manager ∉ pt.deleting

def Rooted (tr : History) (p : tr.Place) : Prop :=
  FreshManager (tr.world p) ∧ Quiet (tr.pt p)

def InManager (ctx : CallContext) : Bool := ctx.recipient == manager

def transferAmount? (tok : Address) (ctx : CallContext) (sp : Spawn) : Option Nat :=
  let m := sp.child.message
  match m.kind with
  | .create => none
  | .call =>
    if InManager ctx = true ∧ m.context.isStatic = false ∧ m.context.recipient = tok ∧
        tok ≠ manager ∧ calldataSelector m.context.calldata = selTransfer then
      some (calldataWord m.context.calldata 1)
    else none

def IsBalanceQuery (tok : Address) (ctx : CallContext) (sp : Spawn) : Prop :=
  InManager ctx = true ∧ sp.child.message.kind = .call ∧ sp.child.message.context.recipient = tok ∧
    calldataSelector sp.child.message.context.calldata = selBalanceOf ∧
    calldataWord sp.child.message.context.calldata 0 = manager.toU256.toNat

def arrive (tok : Address) (bal : World → Nat) (start : Nat) (s : Scan) (pt : Point) : Scan :=
  let st1 := match s.prev with
    | some w =>
      if pt.restored = false ∧ start < s.pos ∧ bal pt.world < bal w then charge (bal w - bal pt.world) s.stack
      else s.stack
    | none => s.stack
  let markers := st1.takeWhile (·.sp.atEntry)
  let st2 := st1.dropWhile (·.sp.atEntry)
  let (ret, st3) : List Open × List Open :=
    if pt.closes then
      match st2 with
      | e :: es => ([e], if pt.restored then restoreAllows e.snapshot es else es)
      | [] => ([], [])
    else ([], st2)
  let st4 := match pt.visit with
    | some v =>
      match spawnOf v with
      | some sp =>
        { site := s.pos, siteCtx := v.node.start.context, sp,
          allow := if start ≤ s.pos then transferAmount? tok v.node.start.context sp else none,
          snapshot := allows st3 } :: st3
      | none => st3
    | none => st3
  { pos := s.pos + 1, prev := some pt.world, stack := st4, closed := markers ++ ret }

def scanBefore (tok : Address) (bal : World → Nat) (start : Nat) (pts : List Point) (j : Nat) : Scan :=
  (pts.take j).foldl (arrive tok bal start) {}

def scanAt (tok : Address) (bal : World → Nat) (start : Nat) (pts : List Point) (j : Nat) : Scan :=
  (pts.take (j + 1)).foldl (arrive tok bal start) {}

def HonestArrival {tok : Address} (R : Token.Reader tok) (start : Nat) (s : Scan) (pt : Point) : Prop :=
  let bal := fun w => R.bal w manager
  (∀ w, s.prev = some w → pt.restored = false → bal pt.world < bal w →
      ∃ a, innermostAllow s.stack = some a ∧ bal w - bal pt.world ≤ a) ∧
  (∀ e ∈ (arrive tok bal start s pt).closed, start ≤ e.site → IsBalanceQuery tok e.siteCtx e.sp →
      ∀ x, decodedWord? e.sp.result = some x → x = bal e.sp.child.enteredWorld)

def Token.HonestOn {tok : Address} (R : Token.Reader tok) (tr : History) (p q : tr.Place) : Prop :=
  ∀ j : tr.Place, p < j → j ≤ q →
    HonestArrival R p.val (scanBefore tok (fun w => R.bal w manager) p.val tr.points j.val) (tr.pt j)

def spanPre (tr : History) (p q : tr.Place) : List Bytes :=
  ((tr.points.zipIdx).filter fun (_, j) => p.val ≤ j ∧ j ≤ q.val).filterMap fun (pt, _) =>
    match pt.visit with
    | some v => if InManager v.node.start.context = true then hashedAt? v else none
    | none => none

def SlotsApart (tr : History) (p q : tr.Place) (listed : List Bytes) : Prop :=
  let P := spanPre tr p q ++ listed ++ constantPres
  (∀ x ∈ P, ∀ y ∈ P, ∀ i ∈ slotOffsets, ∀ j ∈ slotOffsets, hashSlot x i = hashSlot y j → x = y ∧ i = j) ∧
    ∀ x ∈ P, ∀ i ∈ slotOffsets, ∀ n < 7, hashSlot x i ≠ n

def Named (tr : History) (q : tr.Place) : Prop :=
  match (tr.pt q).frame with
  | none => True
  | some ctx =>
    InManager ctx = false ∨ (tr.pt q).closes = true ∨
      ∃ v, (tr.pt q).visit = some v ∧ (v.frameStart = true ∨ (spawnOf v).isSome = true ∨ FinishedHalt v)

def deltaAccounts (tr : History) (p q : tr.Place) (c : Address) : List Address :=
  ((spanPre tr p q).filterMap fun x =>
    if x.length = 64 ∧ x.drop 32 = addrWord c then some (wordAddr (Bytes.toU256 (x.take 32)).toNat) else none).dedup

def postedDeltas (tr : History) (p q : tr.Place) (c : Address) : Int :=
  ((deltaAccounts tr p q c).map fun a => delta (tr.world q) a c).sum

def pendingAmount (c : Address) (e : Open) : Int :=
  let cd := e.sp.child.message.context.calldata
  let key := calldataKey cd 1
  if InManager e.siteCtx = false then 0
  else
    let part (k : Nat) : Int := match key.side c with
      | some i => balanceDeltaPart (calldataWord cd k) i
      | none => 0
    if calldataSelector cd = selAfterSwap then part 9
    else if calldataSelector cd = selAfterAdd ∨ calldataSelector cd = selAfterRemove then part 10
    else 0

def scan (tr : History) (tok : Address) (bal : World → Nat) (p q : tr.Place) : Scan :=
  scanAt tok bal p.val tr.points q.val

def unposted (tr : History) (tok : Address) (bal : World → Nat) (p q : tr.Place) (c : Address) : Int :=
  let s := scan tr tok bal p q
  ((s.stack ++ s.closed).map (pendingAmount c)).sum

def inProgress (tr : History) (tok : Address) (bal : World → Nat) (p q : tr.Place) : Nat :=
  ((scan tr tok bal p q).stack.map fun e => e.allow.getD 0).sum

def etherInFlight (tr : History) (q : tr.Place) : Nat :=
  match (tr.pt q).visit with
  | some v =>
    if InManager v.node.start.context = true then
      match spawnOf v with
      | some sp => if sp.child.message.transfersValue then sp.child.message.context.value.toNat else 0
      | none => 0
    else 0
  | none => 0

def obligations (w : World) (c : Address) (holders : List Address) (positions : List Pos) : Nat :=
  (holders.map (claimBalance w c)).sum + protocolFeesAccrued w c + (positions.map (claim w c)).sum

def listedPre (c : Address) (holders : List Address) (positions : List Pos) : List Bytes :=
  feesPre c :: (holders.flatMap fun h => [claimInnerPre h, claimOuterPre h c]) ++
    positions.flatMap Pos.readPre

def BackedToken (tr : History) {c : Address} (R : Token.Reader c) (p q : tr.Place)
    (holders : List Address) (positions : List Pos) : Prop :=
  let w := tr.world q
  let bal : World → Nat := fun w => R.bal w manager
  let lhs : ℚ := (obligations w c holders positions : ℚ) + (postedDeltas tr p q c : ℚ) +
    (unposted tr c bal p q c : ℚ) + (inProgress tr c bal p q : ℚ)
  lhs ≤ (bal w : ℚ) ∧ (syncedCurrency w = c → lhs ≤ (syncedReserve w : ℚ))

def BackedEther (tr : History) (p q : tr.Place) (holders : List Address) (positions : List Pos) : Prop :=
  let w := tr.world q
  ((obligations w 0 holders positions : ℚ) + (postedDeltas tr p q 0 : ℚ) +
      (unposted tr 0 etherBalance p q 0 : ℚ) + (etherInFlight tr q : ℚ)) ≤ (etherBalance w : ℚ)

def v4_ledger_token : Prop :=
  ∀ (tr : History) (c : Address) (R : Token.Reader c), c ≠ 0 →
    ∀ p q : tr.Place, Rooted tr p → p ≤ q → Named tr q → Token.HonestOn R tr p q →
      ∀ holders : List Address, holders.Nodup →
      ∀ positions : List Pos, (∀ x ∈ positions, x.InRange) → positions.Nodup →
        SlotsApart tr p q (listedPre c holders positions) →
        BackedToken tr R p q holders positions

def v4_ledger_ether : Prop :=
  ∀ (tr : History) (p q : tr.Place), Rooted tr p → p ≤ q → Named tr q → tr.EtherBelowFrom p →
    ∀ holders : List Address, holders.Nodup →
    ∀ positions : List Pos, (∀ x ∈ positions, x.InRange) → positions.Nodup →
      SlotsApart tr p q (listedPre 0 holders positions) →
      BackedEther tr p q holders positions

def v4_solvent : Prop :=
  ∀ (tr : History) (c : Address) (R : Token.Reader c), c ≠ 0 →
    ∀ p q : tr.Place, Rooted tr p → p ≤ q → tr.Observed q → Locked (tr.world q) →
      Token.HonestOn R tr p q →
      ∀ holders : List Address, holders.Nodup →
      ∀ positions : List Pos, (∀ x ∈ positions, x.InRange) → positions.Nodup →
        SlotsApart tr p q (listedPre c holders positions) →
        obligations (tr.world q) c holders positions ≤ R.bal (tr.world q) manager

def v4_solvent_ether : Prop :=
  ∀ (tr : History) (p q : tr.Place), Rooted tr p → p ≤ q → tr.Observed q → Locked (tr.world q) →
    tr.EtherBelowFrom p →
    ∀ holders : List Address, holders.Nodup →
    ∀ positions : List Pos, (∀ x ∈ positions, x.InRange) → positions.Nodup →
      SlotsApart tr p q (listedPre 0 holders positions) →
      obligations (tr.world q) 0 holders positions ≤ etherBalance (tr.world q)

def frameCredits (pts : List Point) (key : PoolKey) (i : Fin 2) (j : Nat) (pt : Point) :
    Blanc.CL.Outcome (List Credit) :=
  match pt.visit with
  | none => .ok []
  | some v =>
    let ctx := v.node.start.context
    let cd := ctx.calldata
    let k := calldataKey cd 0
    if v.frameStart = true ∧ v.kept = true ∧ pt.rootCommits = true ∧ InManager ctx = true ∧ k.id = key.id then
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

def credits (tr : History) (key : PoolKey) (i : Fin 2) (p r₁ r₂ : tr.Place) :
    Blanc.CL.Outcome (List Credit) :=
  seqOutcomes (((tr.points.zipIdx).filter fun (pt, j) =>
      decide (p.val ≤ j) && decide (UpdatesBetween tr.points r₁.val r₂.val j pt)).map fun (pt, j) =>
    frameCredits tr.points key i j pt)

def TicksInitialisedBetween (tr : History) (key : PoolKey) (lo hi : Int) (r₁ r₂ : tr.Place) :
    Prop :=
  ∀ r : tr.Place, r₁ ≤ r → r ≤ r₂ → (tr.pt r).kept = true →
    0 < (tickInfo (tr.world r) key lo).liquidityGross ∧ 0 < (tickInfo (tr.world r) key hi).liquidityGross

def v4_fees_accrue : Prop :=
  ∀ (tr : History) (key : PoolKey) (lo hi : Int) (i : Fin 2) (p r₁ r₂ : tr.Place),
    Rooted tr p → p ≤ r₁ → r₁ ≤ r₂ → tr.Observed r₁ → tr.Observed r₂ →
    key.InRange → IsTick lo → IsTick hi → lo < hi →
    TicksInitialisedBetween tr key lo hi r₁ r₂ →
    SlotsApart tr p r₂ [key.idPre, poolPre key, tickPre key lo, tickPre key hi] →
    ∃ cs, credits tr key i p r₁ r₂ = .ok cs ∧
      feeGrowthInside (tr.world r₂) key i lo hi =
        (feeGrowthInside (tr.world r₁) key i lo hi +
          ((cs.filter fun c => decide (lo ≤ c.tick ∧ c.tick < hi)).map (·.growth)).sum) % 2 ^ 256

end Blanc.V4Ref

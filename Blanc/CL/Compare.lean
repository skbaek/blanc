import Blanc.CL.Swap
/-!
# The Lean side of C1's sampled comparison

Draws the samples of `data/c1_compare.py` (Plans, `evidence/blanc-uniswap-line-v1/model/`) from the
same LCG (seed 20261128) in the same order and checks the per-family checksums the Python
word-level transcription of v4-core `v4.0.0` prints (`data/c1_compare.out`). The checksums detect
a disagreement between the two transcriptions on the sampled inputs; they do not locate it. The
module is a check: nothing imports it, and a checksum that differs fails its build. The edge
families at the end mirror `data/c1_compare_edge.py` (output `data/c1_compare_edge.out`).
-/
namespace Blanc.CL.Compare
open Blanc.CL Blanc.CL.TickMath Blanc.CL.SqrtPriceMath Blanc.CL.SwapMath

def MM : Nat := 2 ^ 61 - 1
abbrev G := StateM Nat
def nxt : G Nat := modifyGet fun s =>
  let s' := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64; (s', s')
def rint (n : Nat) : G Nat := do return (← nxt) % n
def rbits (k : Nat) : G Nat := do
  let mut v := 0
  for _ in [0:(k + 63) / 64] do v := v * 2 ^ 64 + (← nxt)
  return v % 2 ^ k
def rsize (m : Nat) : G Nat := do let k ← rint (m + 1); rbits k
def rsigned (m : Nat) : G Int := do
  let c ← rint 16
  if c = 0 then return -((2 ^ m : Nat) : Int)
  if c = 1 then return ((2 ^ m - 1 : Nat) : Int)
  let v ← rsize m
  if (← rint 2) ≠ 0 then return -(v : Int) else return v
def rtick : G Int := do return ((← rint (2 * 887272 + 3)) : Int) - 887273
def rprice : G Nat := do
  let c ← rint 8
  if c = 0 then rsize 160 else return minSqrtPrice + (← rint (maxSqrtPrice - minSqrtPrice))
def rfee : G Nat := do
  let c ← rint 6
  let r ← rint (10 ^ 6 + 1)
  return [0, 1, 500, 3000, 10 ^ 6, r][c]!

def push (a : Nat) (x : Int) : Nat := (a * 1000003 + (x % (MM : Int)).toNat) % MM
def opt (a : Nat) : Option (List Int) → Nat
  | none => push a 0
  | some xs => xs.foldl push (push a 1)
def o1 (x : Option Nat) : Option (List Int) := x.map fun v => [(v : Int)]
def o1i (x : Option Int) : Option (List Int) := x.map fun v => [v]

def famFullMath (n : Nat) : G Nat := do
  let mut a := 0
  for _ in [0:n] do
    let x ← rsize 256; let y ← rsize 256
    let d ← if (← rint 8) ≠ 0 then rsize 256 else rint 3
    a := opt a (o1 (FullMath.mulDiv x y d)); a := opt a (o1 (FullMath.mulDivRoundingUp x y d))
    a := push a (UnsafeMath.divRoundingUp x d); a := push a (UnsafeMath.simpleMulDiv x y d)
  return a

def famNextPrice (n : Nat) : G Nat := do
  let mut a := 0
  for _ in [0:n] do
    let p ← rprice; let L ← rsize 128; let amt ← rsize 256
    let add := (← rint 2) = 1; let zf := (← rint 2) = 1
    a := opt a (o1 (getNextSqrtPriceFromAmount0RoundingUp p L amt add))
    a := opt a (o1 (getNextSqrtPriceFromAmount1RoundingDown p L amt add))
    a := opt a (o1 (getNextSqrtPriceFromInput p L amt zf))
    a := opt a (o1 (getNextSqrtPriceFromOutput p L amt zf))
  return a

def famAmounts (n : Nat) : G Nat := do
  let mut a := 0
  for _ in [0:n] do
    let pa ← rprice; let pb ← rprice; let L ← rsize 128; let d ← rsigned 127
    for r in [false, true] do
      a := opt a (o1 (getAmount0Delta pa pb L r)); a := opt a (o1 (getAmount1Delta pa pb L r))
    a := opt a (o1i (getAmount0DeltaSigned pa pb d)); a := opt a (o1i (getAmount1DeltaSigned pa pb d))
  return a

def famModify (n : Nat) : G Nat := do
  let mut a := 0
  for _ in [0:n] do
    let lo0 ← rtick; let hi0 ← rtick
    let (lo, hi) := if (← rint 4) = 0 then (min lo0 hi0, max lo0 hi0) else (lo0, hi0)
    let tick ← rtick; let sp ← rprice; let d ← rsigned 127; let act ← rsize 128
    a := opt a ((modifyLiquidityDelta tick lo hi sp d).map fun (x, y) => [x, y])
    a := opt a (o1 (modifyLiquidityActive tick lo hi act d))
  return a

def famFees (n : Nat) : G Nat := do
  let mut a := 0
  for _ in [0:n] do
    let tick ← rtick; let lo ← rtick; let hi ← rtick
    let gl ← rsize 256; let ol ← rsize 256; let oh ← rsize 256
    let L ← if (← rint 4) ≠ 0 then rsize 128 else pure 0
    let d ← if (← rint 4) ≠ 0 then rsigned 127 else pure 0
    let l0 ← rsize 256; let l1 ← rsize 256; let i1 ← rsize 256
    let ins := getFeeGrowthInside tick lo hi gl ol oh
    a := push a ins
    a := opt a ((positionUpdate L d ins i1 l0 l1).map fun (x, y, z) => [x, y, z])
    a := push a (crossOutside gl ol)
  return a

def famStep (n : Nat) : G Nat := do
  let mut a := 0
  for _ in [0:n] do
    let p ← rprice
    let tg ← if (← rint 2) ≠ 0 then rprice else do
      let e ← rsigned 100; pure (max 1 (min (2 ^ 160 - 1) ((p : Int) + e)).toNat)
    let L ← rsize 128; let rem ← rsigned 255; let fee ← rfee
    a := opt a ((computeSwapStep p tg L rem fee).map fun r =>
      [r.sqrtPriceNext, r.amountIn, r.amountOut, r.feeAmount])
    let zf := (← rint 2) = 1; let nx ← rprice; let lim ← rprice
    a := push a (getSqrtPriceTarget zf nx lim)
    let pf ← rint (2 ^ 24); let lp ← rint (2 ^ 24)
    a := push a (ProtocolFeeLibrary.calculateSwapFee pf lp)
    let o1v ← rint (2 ^ 24); let o2v ← rint (2 ^ 22); let o3v ← rint (10 ^ 6 + 1)
    let ov := [0, o1v, 0x400000 ||| o2v, 0x400000 ||| o3v][(← rint 4)]!
    let sl ← rint (10 ^ 6 + 1)
    a := opt a ((swapFees pf zf sl ov).map fun (x, y, z) => [x, y, z])
    let ai ← rsize 128; let fa ← rsize 128; let prf ← rint 1001; let sf ← rfee
    a := push a (protocolPart prf sf ai fa)
  return a

def spacings : List Int := [1, 10, 60, 200, 32767]
def rspacing : G Int := do
  if (← rint 4) ≠ 0 then return spacings[(← rint 5)]! else return ((← rint 32767) : Int) + 1

def rbitmap (center : Int) : G (List (Int × Nat)) := do
  let mut bm := []
  for w in [center - 1, center, center + 1] do
    let c ← rint 4
    if c = 0 then continue
    let v ← if c < 3 then do
        let x ← rbits 256; let y ← rbits 256; let z ← rbits 256; pure (x &&& y &&& z)
      else do pure (2 ^ (← rint 256))
    bm := bm ++ [(w, v)]
  return bm

def lookupD {β : Type} [Inhabited β] (l : List (Int × β)) (k : Int) : β :=
  (l.lookup k).getD default

def famBitmap (n : Nat) : G Nat := do
  let mut a := 0
  for _ in [0:n] do
    let sp ← rspacing; let tick ← rtick; let lte := (← rint 2) = 1
    let bm ← rbitmap (TickBitmap.compress tick sp >>> 8)
    let (nt, ini) := TickBitmap.nextInitializedTickWithinOneWord (lookupD bm) tick sp lte
    a := opt a (some [nt, if ini then 1 else 0])
    let x0 ← rsize 256; let x := if x0 = 0 then 1 else x0
    a := push a (BitMath.msb x); a := push a (BitMath.lsb x)
  return a

def upd (l : List (Int × TickInfo)) (k : Int) (v : TickInfo) : List (Int × TickInfo) :=
  if l.any (·.1 == k) then l.map fun (k', v') => if k' = k then (k, v) else (k', v') else l ++ [(k, v)]

def rpool : G (PoolView × List (Int × TickInfo)) := do
  let sp := spacings[(← rint 4)]!
  let t : Int := ((← rint (2 * 880000 + 1)) : Int) - 880000
  let width := 256 * sp.toNat * (1 + (← rint 4))
  let mut ticks : List (Int × TickInfo) := []
  let mut liq : Nat := 0
  for _ in [0:(← rint 6)] do
    let lo := (t - (← rint width)) / sp * sp
    let hi0 := (t + (← rint width)) / sp * sp
    let hi := if lo = hi0 then lo + sp else hi0
    if lo < -887272 ∨ hi > 887272 then continue
    let L := (← rsize 100) + 1
    for (tk, net) in [(lo, (L : Int)), (hi, -(L : Int))] do
      let d0 ← rsize 256; let d1 ← rsize 256
      let info := (ticks.lookup tk).getD ⟨0, 0, d0, d1⟩
      ticks := upd ticks tk { info with liquidityGross := info.liquidityGross + L,
                                        liquidityNet := info.liquidityNet + net }
    if lo ≤ t ∧ t < hi then liq := liq + L
  let mut bitmap : List (Int × Nat) := []
  for (tk, info) in ticks do
    if 0 < info.liquidityGross then
      let c := tk / sp
      let w := c >>> 8
      let cur := (bitmap.lookup w).getD 0
      bitmap := (w, cur ||| 2 ^ (c % 256).toNat) :: bitmap.filter (·.1 != w)
  let lower := sqrtPriceAtTick t; let upper := sqrtPriceAtTick (t + 1)
  let price := lower + (← rint (upper - lower))
  let pf1 ← rint 1001; let pf2 ← rint 1001; let pf3 ← rint (2 ^ 24)
  let pf := [0, pf1 ||| (pf2 <<< 12), pf3][(← rint 3)]!
  let lpr ← rint (10 ^ 6 + 1)
  let lp := [0, 500, 3000, 10 ^ 6, lpr][(← rint 5)]!
  let fg0 ← rbits 256; let fg1 ← rbits 256
  let bm := bitmap
  let tk := ticks
  return (⟨price, t, pf, lp, liq, fg0, fg1, sp, lookupD bm, lookupD tk⟩, ticks)

def famSwap (n : Nat) : G Nat := do
  let mut a := 0
  for _ in [0:n] do
    let (v, ticks) ← rpool
    let zf := (← rint 2) = 1
    let a1 ← rsize 120; let a2 ← rsize 120; let a3 ← rsize 250
    let amt : Int := [0, -(a1 : Int), a2, -((2 ^ 255 : Nat) : Int), a3][(← rint 5)]!
    let span ← rint 30000
    let c ← rint 8
    let lim ← if c = 0 then rprice
      else if zf then pure (sqrtPriceAtTick (max (-887272) (v.tick - span)) + 1)
      else pure (sqrtPriceAtTick (min 887272 (v.tick + 1 + span)) - 1)
    let ov1 ← rint (10 ^ 6 + 1); let ov2 ← rint (2 ^ 24)
    let ov := [0, 0x400000 ||| ov1, ov2][(← rint 3)]!
    let keys := (ticks.map (·.1)).mergeSort (· ≤ ·)
    let res : Option (List Int) := match swap v ⟨amt, zf, lim, ov⟩ with
      | .ok r => some ([r.delta.1, r.delta.2, r.amountToProtocol, r.swapFee, r.view.sqrtPrice,
          r.view.tick, r.view.liquidity, r.view.feeGrowthGlobal0, r.view.feeGrowthGlobal1,
          r.credits.length] ++ (r.credits.flatMap fun c => [c.tick, (c.growth.toNat : Int)]) ++
          (keys.flatMap fun k => [k, ((r.view.ticks k).feeGrowthOutside0 : Int),
            (r.view.ticks k).feeGrowthOutside1]))
      | .revert => none
      | .outOfFuel => some [-424242]
    a := opt a res
  return a

def famHook (n : Nat) : G Nat := do
  let mut a := 0
  for _ in [0:n] do
    let amt ← rsigned 255
    let hd ← if (← rint 3) ≠ 0 then rsigned 127 else pure 0
    a := opt a (o1i (beforeSwapAmount amt hd))
  return a

def all : G (List (String × Nat × Nat)) := do
  let f1 ← famFullMath 2000; let f2 ← famNextPrice 2000; let f3 ← famAmounts 2000
  let f4 ← famModify 1000; let f5 ← famFees 1000; let f6 ← famStep 3000
  let f7 ← famBitmap 1000; let f8 ← famSwap 300; let f9 ← famHook 500
  return [("fullmath", 2000, f1), ("nextprice", 2000, f2), ("amounts", 2000, f3),
    ("modify", 1000, f4), ("fees", 1000, f5), ("step", 3000, f6), ("bitmap", 1000, f7),
    ("swap", 300, f8), ("hook", 500, f9)]

#guard Id.run (all.run' 20261128) == [("fullmath", 2000, 228374274316335540),
  ("nextprice", 2000, 1902278727471272983), ("amounts", 2000, 1105896589271226992),
  ("modify", 1000, 1976816140485991554), ("fees", 1000, 154375602957325156),
  ("step", 3000, 604180719392488101), ("bitmap", 1000, 185782667123444107),
  ("swap", 300, 2005672923574014982), ("hook", 500, 420302727896411065)]

/-! ## Edge families

`data/c1_compare_edge.py` (unit c1-close): the branches the hostile review found the nine families
above do not reach. Same accumulator, a second seed (20261129). -/

def clampT (t : Int) : Int := max (-887272) (min 887272 t)

def edgeTick (lo hi : Int) : G Int := do return [lo - 1, lo, lo + 1, hi - 1, hi, hi + 1][(← rint 6)]!

def famFeesEdge (n : Nat) : G Nat := do
  let mut a := 0
  for _ in [0:n] do
    let lo ← rtick; let hi := lo + 1 + ((← rint 1000) : Int); let tick ← edgeTick lo hi
    let gl ← rsize 256; let ol ← rsize 256; let oh ← rsize 256
    a := push a (getFeeGrowthInside tick lo hi gl ol oh)
  return a

def famModifyEdge (n : Nat) : G Nat := do
  let mut a := 0
  for _ in [0:n] do
    let lo : Int := ((← rint (2 * 887272)) : Int) - 887272
    let hi : Int := min 887272 (lo + 1 + ((← rint 2000) : Int))
    let tick ← edgeTick lo hi
    let tc := max (-887272) (min 887271 tick); let lower := sqrtPriceAtTick tc
    let r ← rint (sqrtPriceAtTick (tc + 1) - lower)
    let sp := [lower, lower + 1, lower + r][(← rint 3)]!
    let d : Int ← if (← rint 2) ≠ 0 then rsigned 127 else do
      let v := (← rsize 80) + 1; if (← rint 2) ≠ 0 then pure (-(v : Int)) else pure (v : Int)
    let act ← rsize 128
    a := opt a ((modifyLiquidityDelta tick lo hi sp d).map fun (x, y) => [x, y])
    a := opt a (o1 (modifyLiquidityActive tick lo hi act d))
  return a

def famCasts (n : Nat) : G Nat := do
  let mut a := 0
  for _ in [0:n] do
    let x := 2 ^ 127 + (← rint 5) - 2
    let y0 : Int := ((2 ^ 127 + (← rint 5) - 2 : Nat) : Int); let y := if (← rint 2) ≠ 0 then -y0 else y0
    let z := 2 ^ 255 + (← rint 5) - 2
    let w := 2 ^ 160 + (← rint 5) - 2
    let lq := 2 ^ 128 - 1 - (← rint 4); let dl : Int := ((← rint 9) : Int) - 4
    a := opt a (o1i (toInt128U x)); a := opt a (o1i (toInt128 y)); a := opt a (o1i (toInt256 z))
    a := opt a (o1 (toUint160 w)); a := opt a (o1 (LiquidityMath.addDelta lq dl))
    let sx ← rint 3; let sy ← rint 4
    a := opt a (o1 (LiquidityMath.addDelta sx (-(sy : Int))))
  return a

def f257 : List Nat :=
  [535006138814359, 1155685395246619182673033, 374550598501810936581776630096313181393]

def famFullMathEdge (n : Nat) : G Nat := do
  let mut a := 0
  for _ in [0:n] do
    let (x, y, d) ← if (← rint 4) = 0 then do
        let m := 1 + (← rint 6)
        let x := (f257.zipIdx.filter fun (_, i) => (m >>> i) % 2 = 1).foldl (fun acc (f, _) => acc * f) 1
        pure (x, (2 ^ 257 - 1) / x, 2)
      else do
        let x := (← rbits 256) ||| 1; let d := 1 + (← rint 8)
        let t := (2 ^ 256 - 1 - (← rint 2)) * d + (← rint d)
        let y := (t / x + (← rint 3)) % 2 ^ 256
        pure (x, y, d)
    a := opt a (o1 (FullMath.mulDiv x y d)); a := opt a (o1 (FullMath.mulDivRoundingUp x y d))
  return a

def famNextPriceEdge (n : Nat) : G Nat := do
  let mut a := 0
  for _ in [0:n] do
    let L := (← rsize 128) + 1; let amt ← rsize 60
    let q := UnsafeMath.divRoundingUp (amt * 2 ^ 96) L
    let p := q + (← rint 3)
    a := opt a (o1 (getNextSqrtPriceFromAmount1RoundingDown p L amt false))
    let q0 ← rsize 160; let ad := (← rint 2) = 1
    a := opt a (o1 (getNextSqrtPriceFromAmount0RoundingUp q0 L amt ad))
  return a

def famStepEdge (n : Nat) : G Nat := do
  let mut a := 0
  for _ in [0:n] do
    let p ← rprice
    let tg ← if (← rint 4) = 0 then rprice else do
      let e ← rsigned 100; pure (max 1 (min (2 ^ 160 - 1) ((p : Int) + e)).toNat)
    let L ← rsize 128; let fee ← rfee; let off : Int := ((← rint 3) : Int) - 1
    let rem : Int ← if (← rint 2) ≠ 0 then do
        let need ← match (if tg ≤ p then getAmount0Delta tg p L true else getAmount1Delta p tg L true) with
          | some v => pure v
          | none => rsize 64
        let x ← if fee < 10 ^ 6 then pure ((need * 10 ^ 6 + (10 ^ 6 - fee) - 1) / (10 ^ 6 - fee))
          else rsize 64
        pure (-(max 0 ((x : Int) + off)))
      else do
        let out ← match (if tg ≤ p then getAmount1Delta tg p L false else getAmount0Delta p tg L false) with
          | some v => pure v
          | none => rsize 64
        pure (max 0 ((out : Int) + off))
    a := opt a ((computeSwapStep p tg L rem fee).map fun r =>
      [r.sqrtPriceNext, r.amountIn, r.amountOut, r.feeAmount])
  return a

def rpoolEdge : G (PoolView × List (Int × TickInfo)) := do
  let sp := spacings[(← rint 4)]!
  let e ← rint 4
  let t0 : Int ← if e = 0 then pure (-887272 + ((← rint (3 * sp.toNat)) : Int))
    else if e = 1 then pure (887271 - ((← rint (3 * sp.toNat)) : Int))
    else pure (((← rint (2 * 880000 + 1)) : Int) - 880000)
  let t := if (← rint 2) ≠ 0 then max (-887272) (t0 / sp * sp) else t0
  let width := 256 * sp.toNat * (1 + (← rint 2))
  let mut ticks : List (Int × TickInfo) := []
  let mut liq : Nat := 0
  for _ in [0:(← rint 6)] do
    let lo0 := (t - (← rint width)) / sp * sp
    let hi0 := (t + (← rint width)) / sp * sp
    let c ← rint 3
    let lo := if c = 0 then t / sp * sp else lo0
    let hi1 := if c = 1 then t / sp * sp + sp else hi0
    let hi := if lo ≥ hi1 then lo + sp else hi1
    if lo < -887272 ∨ hi > 887272 then continue
    let L := (← rsize 100) + 1
    for (tk, net) in [(lo, (L : Int)), (hi, -(L : Int))] do
      let d0 ← rsize 256; let d1 ← rsize 256
      let info := (ticks.lookup tk).getD ⟨0, 0, d0, d1⟩
      ticks := upd ticks tk { info with liquidityGross := info.liquidityGross + L,
                                        liquidityNet := info.liquidityNet + net }
    if lo ≤ t ∧ t < hi then liq := liq + L
  let mut bitmap : List (Int × Nat) := []
  for (tk, info) in ticks do
    if 0 < info.liquidityGross then
      let c := tk / sp
      let w := c >>> 8
      let cur := (bitmap.lookup w).getD 0
      bitmap := (w, cur ||| 2 ^ (c % 256).toNat) :: bitmap.filter (·.1 != w)
  let m ← rint 4
  let lower := sqrtPriceAtTick t; let upper := sqrtPriceAtTick (t + 1)
  let r ← rint (upper - lower)
  let price := [lower, upper, lower + r, upper - 1][m]!
  let pf1 ← rint 1001; let pf2 ← rint 1001; let pf3 ← rint (2 ^ 24)
  let pf := [0, pf1 ||| (pf2 <<< 12), pf3][(← rint 3)]!
  let lpr ← rint (10 ^ 6 + 1)
  let lp := [0, 500, 3000, 10 ^ 6, lpr][(← rint 5)]!
  let fg0 ← rbits 256; let fg1 ← rbits 256
  let bm := bitmap
  let tk := ticks
  return (⟨price, t, pf, lp, liq, fg0, fg1, sp, lookupD bm, lookupD tk⟩, ticks)

def famSwapEdge (n : Nat) : G Nat := do
  let mut a := 0
  for _ in [0:n] do
    let (v, ticks) ← rpoolEdge
    let zf := (← rint 2) = 1
    let a1 ← rsize 120; let a2 ← rsize 120; let a3 ← rint 1000; let a4 ← rint 1000
    let amt : Int := [0, -(a1 : Int), a2, -(1 + (a3 : Int)), 1 + a4, -((2 ^ 255 : Nat) : Int)][(← rint 6)]!
    let keys := (ticks.map (·.1)).mergeSort (· ≤ ·)
    let sp := v.tickSpacing
    let c ← rint 6
    let lim ← if c = 0 then
        (if keys.isEmpty then do
          let k : Int ← if zf then pure (-((← rint 200) : Int)) else pure (1 + ((← rint 200) : Int))
          pure (sqrtPriceAtTick (clampT (v.tick + k)))
        else do pure (sqrtPriceAtTick keys[(← rint keys.length)]!))
      else if c = 1 then
        (if zf then do pure (sqrtPriceAtTick (max (-887272) (v.tick - ((← rint (3 * sp.toNat)) : Int))))
        else do pure (sqrtPriceAtTick (min 887272 (v.tick + 1 + ((← rint (3 * sp.toNat)) : Int)))))
      else if c = 2 then do pure [minSqrtPrice, minSqrtPrice + 1, maxSqrtPrice - 1, maxSqrtPrice][(← rint 4)]!
      else if zf then do pure (sqrtPriceAtTick (max (-887272) (v.tick - ((← rint 30000) : Int))) + 1)
      else do pure (sqrtPriceAtTick (min 887272 (v.tick + 1 + ((← rint 30000) : Int))) - 1)
    let ov1 ← rint (10 ^ 6 + 1); let ov2 ← rint (2 ^ 24)
    let ov := [0, 0x400000 ||| ov1, ov2][(← rint 3)]!
    let res : Option (List Int) := match swap v ⟨amt, zf, lim, ov⟩ with
      | .ok r => some ([r.delta.1, r.delta.2, r.amountToProtocol, r.swapFee, r.view.sqrtPrice,
          r.view.tick, r.view.liquidity, r.view.feeGrowthGlobal0, r.view.feeGrowthGlobal1,
          r.credits.length] ++ (r.credits.flatMap fun c => [c.tick, (c.growth.toNat : Int)]) ++
          (keys.flatMap fun k => [k, ((r.view.ticks k).feeGrowthOutside0 : Int),
            (r.view.ticks k).feeGrowthOutside1]))
      | .revert => none
      | .outOfFuel => some [-424242]
    a := opt a res
  return a

def edge : G (List (String × Nat × Nat)) := do
  let e1 ← famFeesEdge 2000; let e2 ← famModifyEdge 2000; let e3 ← famCasts 500
  let e4 ← famFullMathEdge 1000; let e5 ← famNextPriceEdge 1000; let e6 ← famStepEdge 2000
  let e7 ← famSwapEdge 400
  return [("fees_edge", 2000, e1), ("modify_edge", 2000, e2), ("casts", 500, e3),
    ("fullmath_edge", 1000, e4), ("nextprice_edge", 1000, e5), ("step_edge", 2000, e6),
    ("swap_edge", 400, e7)]

#guard Id.run (edge.run' 20261129) == [("fees_edge", 2000, 429408534841822831),
  ("modify_edge", 2000, 2130185287013368506), ("casts", 500, 527801921863553082),
  ("fullmath_edge", 1000, 1320961436607362170), ("nextprice_edge", 1000, 1453848737993708742),
  ("step_edge", 2000, 1024004713646241390), ("swap_edge", 400, 1980898987843663127)]

end Blanc.CL.Compare

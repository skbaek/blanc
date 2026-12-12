import Blanc.CL.Model.Export
import Blanc.CL.Model.VectorData

/-!
# The Lean model on vectors exported from the Solidity transcription

Finding 4 of the model's review: `modifyLiquidity`'s bookkeeping had been compared with the
contract only through a Python mirror of the Lean, never by evaluating the Lean. Here the Lean
model itself (`initPool`, `modifyLiquidity`, `swap`, `donate`, `setProtocolFee`, `setLPFee`, on
`V4Key`) is run on the operations of `vectorData` (exported from the reviewer's harness, the
contract side being the Solidity transcription `model/c1-review/sol.py`) and compared after every
operation with what the contract did: revert or return; the charge with the protocol amount on
each side; and the storage image: `slot0` (price, tick, protocol fee, LP fee), the active
liquidity, both global growths modulo `2^256`, every tick record the contract holds or any
operation named (gross, net, both outside growths modulo `2^256`), every position named (liquidity,
both snapshots modulo `2^256`), and every bitmap word the contract holds or those ticks fall in.

The `#eval` below throws, failing the build, at the first difference; a difference is a finding
about the model, not something to adjust. Build-only: the module is not for the language server.
-/

namespace Blanc.CL.Model.Vectors

open Blanc.CL Blanc.CL.Model

abbrev MPool := Pool V4Key

def ints (ws : List String) (n : Nat) (ln : Nat) : IO (List Int) := do
  let xs := ws.filterMap String.toInt?
  if xs.length != ws.length || xs.length != n then
    throw (IO.userError s!"line {ln}: malformed")
  return xs

def fail {α : Type} (ln : Nat) (what : String) : IO α :=
  throw (IO.userError s!"MISMATCH at vector line {ln}: {what}")

def expectEq (ln : Nat) (what : String) (model contract : Int) : StateT Nat IO Unit := do
  modify (· + 1)
  if model != contract then
    fail ln s!"{what}: model {model}, contract {contract}"

/-- Compare the model pool with the storage image starting at line `i`; return the line after
the image's `E`. -/
def checkImage (L : Array String) (s : MPool) (i remaining : Nat) : StateT Nat IO Nat := do
  let .succ remaining := remaining | fail (i + 1) "missing end of storage image"
  let ln := i + 1
  let ws := (L[i]!.splitOn " ")
  match ws with
  | "E" :: _ => return i + 1
  | "G" :: r =>
    let x ← ints r 7 ln
    expectEq ln "sqrtPrice" s.sqrtPrice x[0]!
    expectEq ln "tick" s.tick x[1]!
    expectEq ln "protocolFee" s.protocolFee x[2]!
    expectEq ln "lpFee" s.lpFee x[3]!
    expectEq ln "liquidity" s.liquidity x[4]!
    expectEq ln "feeGrowthGlobal0" (wrapU 256 s.global0) x[5]!
    expectEq ln "feeGrowthGlobal1" (wrapU 256 s.global1) x[6]!
    checkImage L s (i + 1) remaining
  | "T" :: r =>
    let x ← ints r 5 ln
    let t := s.ticks x[0]!
    expectEq ln s!"tick {x[0]!} gross" t.gross x[1]!
    expectEq ln s!"tick {x[0]!} net" t.net x[2]!
    expectEq ln s!"tick {x[0]!} outside0" (wrapU 256 t.out0) x[3]!
    expectEq ln s!"tick {x[0]!} outside1" (wrapU 256 t.out1) x[4]!
    checkImage L s (i + 1) remaining
  | "K" :: r =>
    let x ← ints r 7 ln
    let k : V4Key := ⟨x[0]!.toNat, x[1]!, x[2]!, x[3]!.toNat⟩
    let p := s.pos k
    expectEq ln s!"position {repr k} liquidity" p.liquidity x[4]!
    expectEq ln s!"position {repr k} last0" (wrapU 256 p.last0) x[5]!
    expectEq ln s!"position {repr k} last1" (wrapU 256 p.last1) x[6]!
    checkImage L s (i + 1) remaining
  | "W" :: r =>
    let x ← ints r 2 ln
    expectEq ln s!"bitmap word {x[0]!}" (s.bitmapWord x[0]!) x[1]!
    checkImage L s (i + 1) remaining
  | _ => fail ln "unexpected line in an image"

/-- Run one operation of the model. -/
def runOp (s : MPool) (ws : List String) (ln : Nat) : IO (Option (MPool × Charge)) := do
  match ws with
  | "M" :: r =>
    let x ← ints r 5 ln
    return modifyLiquidity s ⟨x[0]!.toNat, x[1]!, x[2]!, x[3]!.toNat⟩ x[4]!
  | "S" :: r =>
    let x ← ints r 4 ln
    match Blanc.CL.Model.swap s ⟨x[0]!, x[1]! == 1, x[2]!.toNat, x[3]!.toNat⟩ with
    | .ok o => return some (o.pool, o.charge)
    | .revert => return none
    | .outOfFuel => fail ln "the model's swap ran out of fuel"
  | "D" :: r =>
    let x ← ints r 2 ln
    return Blanc.CL.Model.donate s x[0]!.toNat x[1]!.toNat
  | "P" :: r =>
    let x ← ints r 1 ln
    return (Blanc.CL.Model.setProtocolFee s x[0]!.toNat).map fun s' => (s', Charge.zero)
  | "L" :: r =>
    let x ← ints r 1 ln
    return (Blanc.CL.Model.setLPFee s x[0]!.toNat).map fun s' => (s', Charge.zero)
  | _ => fail ln "unexpected operation line"

structure Tally where
  pools : Nat := 0
  ops : Nat := 0
  reverts : Nat := 0
  checks : Nat := 0

/-- Run every vector; return the tally. -/
def runAll (L : Array String) (i : Nat) (s : MPool) (t : Tally) (remaining : Nat) : IO Tally := do
  if i ≥ L.size then return t
  -- Every operation consumes at least one line, even when it reverts.
  let .succ remaining := remaining | fail (i + 1) "vector cursor did not advance"
  let ln := i + 1
  let ws := L[i]!.splitOn " "
  match ws with
  | [""] => runAll L (i + 1) s t remaining
  | "I" :: r =>
    let x ← ints r 3 ln
    match (initPool x[0]!.toNat x[1]! x[2]!.toNat : Option MPool) with
    | none => fail ln "the model's initPool reverted"
    | some s0 =>
      let (j, n) ← (checkImage L s0 (i + 1) (L.size - (i + 1))).run 0
      runAll L j s0 { t with pools := t.pools + 1, checks := t.checks + n } remaining
  | _ =>
    let res ← runOp s ws ln
    let ws2 := L[i + 1]!.splitOn " "
    match ws2, res with
    | "R" :: _, none => runAll L (i + 2) s { t with ops := t.ops + 1, reverts := t.reverts + 1 } remaining
    | "R" :: _, some _ => fail ln "the contract reverted, the model returned"
    | "C" :: r, none => do
      let _ ← ints r 4 (ln + 1)
      fail ln "the model reverted, the contract returned"
    | "C" :: r, some (s', c) =>
      let x ← ints r 4 (ln + 1)
      let ((), n0) ← (do
        expectEq (ln + 1) "charge amount0" c.amount0 x[0]!
        expectEq (ln + 1) "charge amount1" c.amount1 x[1]!
        expectEq (ln + 1) "charge protocol0" c.protocol0 x[2]!
        expectEq (ln + 1) "charge protocol1" c.protocol1 x[3]! : StateT Nat IO Unit).run 0
      let (j, n) ← (checkImage L s' (i + 2) (L.size - (i + 2))).run 0
      runAll L j s' { t with ops := t.ops + 1, checks := t.checks + n0 + n } remaining
    | _, _ => fail (ln + 1) "expected R or C"

/-- An empty pool, the state before the first initialisation. -/
def empty : MPool :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, fun _ => default, ∅, fun _ => default⟩

#eval show IO Unit from do
  let L := (vectorData.splitOn "\n").toArray
  let t ← runAll L 0 empty {} L.size
  IO.println s!"VECTORS OK: {t.pools} pools, {t.ops} operations ({t.reverts} reverting on both \
    sides), {t.checks} field comparisons, 0 differences"

end Blanc.CL.Model.Vectors

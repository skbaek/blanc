import Blanc.Uniswap.V4.Exec.Cases

/-!
# Item 2: a hundred identical dust positions (the model's case A1), on the bytecode

A hundred positions of liquidity 1000 on `[-60, 60)` (salts 0 to 99) at price `Q` (tick 0), a
2-unit swap, a 2-unit donation, a 3-unit swap back, a 1-unit donation, then every position
removed: 204 sessions in lockstep with the model and the specification, every claim summed in
the solvency check after each.
-/

namespace Blanc.V4.Exec

open Jaune Blanc.V4 Blanc.Chain Blanc.CL

def caseDust : Case := ⟨"dust x100", key60,
  [.init Q] ++ (List.range 100).map (fun s => Act.modify (-60) 60 1000 s) ++
  [.swap true (-2) (TickMath.minSqrtPrice + 1), .donate 2 2,
   .swap false (-3) (TickMath.maxSqrtPrice - 1), .donate 1 1] ++
  (List.range 100).map (fun s => Act.modify (-60) 60 (-1000) s)⟩

#eval show IO Unit from do
  let _ ← runCase caseDust

end Blanc.V4.Exec

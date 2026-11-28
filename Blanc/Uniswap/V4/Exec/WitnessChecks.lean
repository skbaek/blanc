import Blanc.Uniswap.V4.Exec.WitnessHistory

namespace Blanc.V4.Witness

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Exec

#eval show IO Unit from do
  let t0 ← IO.monoMsNow
  let tr ← IO.ofExcept (witnessHistory?.mapError IO.userError)
  let t1 ← IO.monoMsNow
  IO.println s!"history: {tr.blocks.length} blocks, forks {tr.blocks.map (repr ·.fork |>.pretty)}, built in {t1 - t0} ms"
  for kb in tr.blocks do
    IO.println s!"block {kb.block.header.number} ts {kb.block.header.timestamp} gasUsed {kb.block.header.gasUsed}"
  let tp := pointsT tr
  IO.println s!"points: {tp.length} in {(← IO.monoMsNow) - t1} ms"

end Blanc.V4.Witness

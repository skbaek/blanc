import Blanc.Lift.UniswapV4.PoolManagerCreation.AbsSound
import Blanc.Lift.UniswapV4.PoolManagerCreation.Lift
import Blanc.Uniswap.V4.CreationCode

/-!
# The constructor's walk, abstractly

The abstract interpreter (`Blanc.Lift.Abs.absRun`) run on the lifted creation code from entry 0,
with the call value unknown: two outcomes, a revert, or a return of the 24,009 bytes at memory
`0xc0` after five writes (the free pointer at `0x40`, the argument word copied from code offset
24,194 to `0xa0`, the manager's address at `0x80`, the runtime copied from code offset 185 to
`0xc0`, the manager's address again at `0xc0 + 13,606`). One kernel decision
(`creation_absRun`); the code copies are descriptors, so no 24 KB image is materialised.
-/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.Abs

/-- The interpreter's view of the creation frame: the manager, an unknown value, the creation
code. -/
def creationEnv : Env := ⟨manager, none, managerCreation, 24226⟩

/-- The writes the constructor leaves before its `RETURN`, newest first. -/
def creationWrites : List (Nat × AWrite) :=
  [(0xc0 + immutableOffset, .bytes (addrWord manager)), (0xc0, .code ctorLength runtimeLength),
   (0x80, .bytes (addrWord manager)), (0xa0, .code (ctorLength + runtimeLength) 32),
   (0x40, .bytes (wordOf 0xc0))]

/-- **The constructor, abstractly**: it reverts (two ways), or returns `[0xc0, 0xc0 + 24009)` after
`creationWrites`. -/
theorem creation_absRun :
    absRun creationEnv Blanc.Lift.UniswapV4.PoolManagerCreation.cert.prog 200
      Blanc.Lift.UniswapV4.PoolManagerCreation.t_0000_c0 ⟨[], []⟩ =
      some [.ret 0xc0 runtimeLength creationWrites, .rev, .rev] := by
  decide +kernel

end Blanc.V4

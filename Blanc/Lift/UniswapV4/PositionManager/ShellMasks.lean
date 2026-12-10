import Blanc.Lift.UniswapV4.PositionManager.Check
import Blanc.Lift.SpineFinish

/-! # The request shells' helpers, decided

Goal `blanc-uniswap-line-v1`, row B2e. The walks of `modifyLiquiditiesWithoutUnlock` and
`modifyLiquidities` (`ShellLock.lean`) cross the shells' internal helpers without looking inside:

* `loopMask`: the action loop (`177`, at `0x376b`) and what it reaches, with the two calldata
  decoders (`157`, `176`), have no finishing leaf (`STOP`, `RETURN`); the loop's handlers call out.
* `quietMask`: the decoder `157`, the encoder `166` (the `unlock` call data), the reply decoders
  `118` and `191` and what they reach, and the reply bubbler `192`, have no finishing leaf and no
  message operation.
* `worldMask`: the decoders `157`, `176` and the encoder `166` write no world.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.ShellMasks

open Jaune Blanc.Lift

/-- The action loop and what it reaches, with the two calldata decoders. -/
def loopEntries : List Nat :=
  [2, 6, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55,
   56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 116, 118, 137, 138, 139, 140,
   141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 155, 157, 160, 161, 166, 167, 168,
   170, 176, 177, 184, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 226, 227, 228,
   229, 230, 231, 233, 239, 240, 243, 248, 249, 252, 253, 254, 255, 258, 259, 260, 261, 262, 263,
   264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282,
   283, 284, 285, 286, 287, 288, 289, 290, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303,
   304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322,
   323, 324, 325, 326, 327, 328, 329, 330, 331]

def loopMask : List Bool := (List.range cert.prog.length).map loopEntries.contains

theorem loop_checked : entriesNoFinish true cert.prog loopMask = true := by decide +kernel

/-- The helpers the `modifyLiquidities` shell crosses, and what they reach. -/
def quietMask : List Bool :=
  (List.range cert.prog.length).map [6, 116, 118, 157, 166, 191, 192, 199, 241].contains

theorem quiet_checked : entriesNoFinish false cert.prog quietMask = true := by decide +kernel

/-- The helpers that write no world. -/
def worldMask : List Bool := (List.range cert.prog.length).map [157, 166, 176].contains

theorem world_checked : entriesNoWorldWrite cert.prog worldMask = true := by decide +kernel

end Blanc.Lift.UniswapV4.PositionManager.ShellMasks

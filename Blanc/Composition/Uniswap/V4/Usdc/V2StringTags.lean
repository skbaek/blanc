import Blanc.Lift.SolcStringStore
import Blanc.Composition.Uniswap.V4.Usdc.V2Dispatch

/-! # The common calldata string writer in the three V2 runtimes -/

namespace Blanc.V4.Usdc

open Blanc.Lift Blanc.Lift.SolcStringStore

def v2StringTags : Tags :=
  ⟨(0x54, 0xa4), (0x54, 0x35), (0x54, 0xb6),
    (0x54, 0x41), (0x54, 0xd1), (0x54, 0xd2), 8, 86, 64, 82⟩

open Blanc.Lift.Usdc.ImplV2 in
theorem v2StringWriter :
    cert.prog[68]? = some (helper v2StringTags) ∧ Entries v2StringTags cert :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

def v21StringTags : Tags :=
  ⟨(0x4e, 0x2d), (0x4d, 0xbe), (0x4e, 0x3f),
    (0x4d, 0xca), (0x4e, 0x5a), (0x4e, 0x5b), 9, 80, 66, 81⟩

open Blanc.Lift.Usdc.ImplV2_1 in
theorem v21StringWriter :
    cert.prog[64]? = some (helper v21StringTags) ∧ Entries v21StringTags cert :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

def v22StringTags : Tags :=
  ⟨(0x55, 0xaa), (0x55, 0x3b), (0x55, 0xbc),
    (0x55, 0x47), (0x55, 0xd7), (0x55, 0xd8), 14, 105, 82, 108⟩

open Blanc.Lift.Usdc.Impl in
theorem v22StringWriter :
    cert.prog[74]? = some (helper v22StringTags) ∧ Entries v22StringTags cert :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end Blanc.V4.Usdc

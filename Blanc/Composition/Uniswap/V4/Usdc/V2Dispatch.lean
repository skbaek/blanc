import Blanc.Lift.BinaryDispatch
import Blanc.Lift.Usdc.ImplV2.Check
import Blanc.Lift.Usdc.ImplV2_1.Check
import Blanc.Lift.Usdc.Impl.Check
import Blanc.Composition.Uniswap.V4.Usdc.FrameInterface

/-! # FiatToken V2, V2.1 and V2.2 dispatch

The active lists include selectors whose handlers can make a message call.
Every other handler and its internal callees pass the storage test. -/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.V4.Headline

/-- A certificate with its exact search and conservative set
of selectors requiring further accounting proofs. -/
structure Routes (v : UsdcVersion) (c : Cert) where
  search : Search c
  active : List U256
  mask : List Bool
  checked : entriesOpsOk storageQuietOp c.prog mask = true
  covered : (verify (fun s i => mask.getD i false || active.contains s)
    search.fallback search.depth search.tree).isSome = true

variable {F : Frame.Run.Node} {codes : UsdcCodes} {fork : Fork}
  {v : UsdcVersion} {code : ByteArray} {c : Cert}

/-- All other selectors preserve storage even when the frame cuts short. -/
theorem Routes.passive (d : Routes v c) (frame : UsdcRuns codes v fork F)
    (runtime : codes.code v = code) (certified : Cert.check code c = true) (outside : word F.start.context.calldata ∉ d.active) :
    StorageQuiet F none :=
  d.search.quiet certified (frame.code.trans runtime) frame.entered d.checked d.covered outside

/-- Walk from entry directly to a selected body in the implementation. -/
theorem Routes.enter (d : Routes v c) {R : Frame.Run.Node → Option Frame.Run.Node → Prop}
    [SpineStep R] [SpineCut R] {sel : U256} {target : SFunc}
    (frame : UsdcRuns codes v fork F) (runtime : codes.code v = code) (certified : Cert.check code c = true)
    (selector : word F.start.context.calldata = sel)
    (lookup : c.prog[d.search.index sel]? = some target)
    (stop : ∀ x, SFunc.RunPrefix c x (.last .revert) none → R x none)
    (body : ∀ x, SFunc.RunPrefix c x target none → x.start.context = F.start.context →
      x.start.state.stack = [sel] → x.start.state.memory.ByteEq initial →
      x.start.state.world = F.start.state.world → R x none) : R F none :=
  d.search.toHandler certified (frame.code.trans runtime) frame.entered selector lookup stop body

open Blanc.Lift.Usdc.ImplV2 in
/-- Checked dispatcher and storage-preserving region of FiatTokenV2. -/
def v2Routes : Routes .v2 cert where
  search := {
    ds := [0x03, 0x4c]
    hd := by decide
    tree := .next (.plain (.dup 0)) (.next (.push [0x8a, 0x6d, 0xb9, 0xc3] (by decide))
      (.next (.plain .gt) (.next (.push [0x01, 0xbd] (by decide)) (.branch t_002b_c0 t_01bd_c0))))
    depth := 16
    fallback := 13
    start := rfl
    bad := rfl
    checked := by decide +kernel }
  active := [0x095ea7b3, 0x1a895266, 0x23b872dd, 0x2ab60045, 0x3092afd5, 0x3357162b, 0x39509351,
     0x3f4ba83a, 0x40c10f19, 0x42966c68, 0x4e44d956, 0x554bab3c, 0x5a049a70, 0x8456cb59,
     0xa457c2d7, 0xa9059cbb, 0xaa20e1e4, 0xad38bf22, 0xb0086095, 0xb2118a8d, 0xc237108f,
     0xd505accf, 0xd608ea64, 0xe1560fd3, 0xe3ee160e, 0xf2fde38b, 0xf9f92be4]
  mask := (List.range cert.prog.length).map fun i =>
    ![0, 6, 8, 10, 11, 14, 15, 18, 21, 23, 24, 25, 26, 28, 29, 33, 40, 41, 42, 43,
      44, 45, 48, 49, 51, 54, 55, 58, 59, 61, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74,
      75, 76, 79, 80, 81, 82, 84, 85, 86, 87, 90, 91, 92, 95, 100, 101, 103, 104, 106, 109,
      111, 112, 113, 114, 116, 117, 121, 128, 129, 130, 131, 132, 133, 136, 137, 139, 142, 143, 146, 147,
      149].contains i
  checked := by decide +kernel
  covered := by decide +kernel

open Blanc.Lift.Usdc.ImplV2_1 in
/-- Checked dispatcher and storage-preserving region of FiatTokenV2.1. -/
def v21Routes : Routes .v21 cert where
  search := {
    ds := [0x03, 0x36]
    hd := by decide
    tree := .next (.plain (.dup 0)) (.next (.push [0x7f, 0x2e, 0xec, 0xc3] (by decide))
      (.next (.plain .gt) (.next (.push [0x01, 0xb2] (by decide)) (.branch t_002b_c0 t_01b2_c0))))
    depth := 16
    fallback := 14
    start := rfl
    bad := rfl
    checked := by decide +kernel }
  active := [0x095ea7b3, 0x1a895266, 0x23b872dd, 0x2ab60045, 0x2fc81e09, 0x3092afd5, 0x3357162b,
     0x39509351, 0x3f4ba83a, 0x40c10f19, 0x42966c68, 0x4e44d956, 0x554bab3c, 0x5a049a70,
     0x8456cb59, 0xa457c2d7, 0xa9059cbb, 0xaa20e1e4, 0xad38bf22, 0xb2118a8d, 0xd505accf,
     0xd608ea64, 0xe3ee160e, 0xef55bec6, 0xf2fde38b, 0xf9f92be4]
  mask := (List.range cert.prog.length).map fun i =>
    ![0, 5, 7, 9, 10, 11, 12, 15, 19, 22, 24, 25, 27, 29, 30, 35, 37, 41, 44, 45,
      46, 47, 50, 52, 54, 55, 57, 58, 59, 61, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74,
      77, 78, 79, 80, 81, 83, 84, 85, 88, 89, 90, 93, 97, 98, 99, 101, 104, 107, 109, 110,
      112, 114, 115, 120, 122, 126, 128, 129, 130, 131, 134, 136, 138, 139, 141, 142, 143, 145].contains i
  checked := by decide +kernel
  covered := by decide +kernel

open Blanc.Lift.Usdc.Impl in
/-- Checked dispatcher and storage-preserving region of FiatTokenV2.2. -/
def v22Routes : Routes .v22 cert where
  search := {
    ds := [0x03, 0x6d]
    hd := by decide
    tree := .next (.plain (.dup 0)) (.next (.push [0x84, 0x56, 0xcb, 0x59] (by decide))
      (.next (.plain .gt) (.next (.push [0x01, 0xd3] (by decide)) (.branch t_002b_c0 t_01d3_c0))))
    depth := 16
    fallback := 19
    start := rfl
    bad := rfl
    checked := by decide +kernel }
  active := [0x095ea7b3, 0x1a895266, 0x23b872dd, 0x2ab60045, 0x2fc81e09, 0x3092afd5, 0x3357162b,
     0x39509351, 0x3f4ba83a, 0x40c10f19, 0x42966c68, 0x430239b4, 0x4e44d956, 0x554bab3c,
     0x5a049a70, 0x8456cb59, 0x88b7ab63, 0x9fd5a6cf, 0xa457c2d7, 0xa9059cbb, 0xaa20e1e4,
     0xad38bf22, 0xb2118a8d, 0xb7b72899, 0xcf092995, 0xd505accf, 0xd608ea64, 0xe3ee160e,
     0xef55bec6, 0xf2fde38b, 0xf9f92be4]
  mask := (List.range cert.prog.length).map fun i =>
    ![0, 5, 8, 9, 10, 11, 14, 15, 16, 17, 20, 24, 25, 28, 30, 31, 33, 34, 36, 37,
      41, 42, 43, 51, 52, 53, 54, 55, 56, 58, 59, 61, 64, 65, 67, 68, 69, 71, 74, 80,
      81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 99, 101, 102, 103, 104,
      105, 108, 109, 111, 113, 114, 116, 117, 118, 121, 125, 126, 127, 129, 132, 133, 136, 138, 139, 141,
      142, 144, 145, 149, 150, 151, 158, 159, 160, 161, 162, 163, 165, 166, 168, 171, 172, 174, 175, 176,
      178].contains i
  checked := by decide +kernel
  covered := by decide +kernel

end Blanc.V4.Usdc
